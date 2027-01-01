/-
  A lock for tokens that opens little by little. Between two dates the owner can take out the share of the
  tokens that the time passed gives, and no more. There is no admin and no way to change a date.

  Instructions (first byte of the data):
    0 create(bump, start, end)   vest(signer, new) owner mint vault
    1 withdraw(amount)           vest owner(signer) mint vault to authority tokenProgram

  The vesting account (136 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority
    [8] mint   [40] vault   [72] owner   [104] start   [112] end, both in seconds since 1970
    [120] total: what the vault held at the beginning   [128] taken: what the owner has taken out

  Tokens sent to the vault later are not part of the total. They can't be taken out.
-/
import LeanSVM

open LeanSVM LeanSVM.CPI LeanSVM.Math

namespace Vest.Program

abbrev tag : UInt32 := 0x74736576 -- "vest"
abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oOwner : UInt64 := 72
abbrev oStart : UInt64 := 104
abbrev oEnd : UInt64 := 112
abbrev oTotal : UInt64 := 120
abbrev oTaken : UInt64 := 128
abbrev vestSize : UInt64 := 136
/-- The network's clock is a signed number. Nothing above this is a date. -/
abbrev maxDate : UInt64 := 0x7fffffffffffffff

@[inline] def requireTokenOwned (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.ownerPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                   w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) Err.illegalOwner

/-- The vesting account is ours and in use. -/
@[noinline] def requireVest (vest : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vest
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vest) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vest) == vestSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vest 0) == 1) Err.uninitializedAccount

/-- `acc` is the account whose address the vesting account keeps at `off`. -/
@[noinline] def requireKept (vest acc : AccountView) (off : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vest + off) (AccountView.keyPtr acc)) Err.invalidAccountData

@[noinline] def create (vest : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 18) Err.invalidInstructionData
  AccountView.requireNonDup vest
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vest) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vest) == vestSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vest 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner vest) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vest) Err.invalidAccountData
  let owner ← AccountView.nextCursor vest
  let mint  ← AccountView.nextCursor owner
  let vault ← AccountView.nextCursor mint
  AccountView.requireNonDup owner
  AccountView.requireNonDup mint
  AccountView.requireNonDup vault
  -- the vault: a token account of this mint that only this program can move
  requireTokenOwned vault
  SolanaM.require ((← AccountView.dataLen vault) == 165) Err.invalidAccountData
  let v := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq v (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 v 108) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 109) == 0) Err.invalidAccountData -- not wrapped SOL
  SolanaM.require ((← loadU32 v 129) == 0) Err.invalidAccountData
  let total ← loadU64 v 64
  SolanaM.require (total > 0) Err.insufficientFunds
  let bump ← loadU8 ixPtr 1
  let start ← loadU64 ixPtr 2
  let stop ← loadU64 ixPtr 10
  SolanaM.require (start < stop) Err.invalidArgument
  SolanaM.require (stop <= maxDate) Err.invalidArgument
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU8  buf 4 bump
  storeU64 buf 8  buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr vest)
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  let rc ← createProgramAddress (buf + 8) 3 progId (buf + 56)
  SolanaM.require (rc == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (v + 32) (buf + 56)) Err.illegalOwner
  let l := AccountView.dataPtr vest
  AccountView.writeDataU8 vest 0 1
  AccountView.writeDataU8 vest 1 bump
  pubkeyCopy (l + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (l + oVault) (AccountView.keyPtr vault)
  pubkeyCopy (l + oOwner) (AccountView.keyPtr owner)
  AccountView.writeDataU64 vest oStart start
  AccountView.writeDataU64 vest oEnd stop
  AccountView.writeDataU64 vest oTotal total
  AccountView.writeDataU64 vest oTaken 0

/-- The network's clock. -/
@[noinline] def readNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let now ← loadU64 buf 32
  SolanaM.require (now <= maxDate) Err.invalidArgument
  return now

/-- What the owner has taken out after `amount` more, if the time passed gives that much. It gives
total · (now - start) / (end - start), and all of it from the end on. -/
@[inline] def mayTake (start stop total taken amount now : UInt64) : SolanaM UInt64 := do
  let t := if now < stop then now else stop
  let passed ← checkedSub64 t start
  let whole ← checkedSub64 stop start
  let free ← mulDiv64 total passed whole
  SolanaM.require (amount > 0) Err.invalidArgument
  let taken' ← checkedAdd64 taken amount
  SolanaM.require (taken' <= free) Err.insufficientFunds
  return taken'

@[noinline] def withdraw (vest : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireVest vest progId
  SolanaM.require (← AccountView.isWritable vest) Err.invalidAccountData
  let owner   ← AccountView.nextCursor vest
  let mint    ← AccountView.nextCursor owner
  let vault   ← AccountView.nextCursor mint
  let dest    ← AccountView.nextCursor vault
  let auth    ← AccountView.nextCursor dest
  let tokProg ← AccountView.nextCursor auth
  requireKept vest owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  requireKept vest mint oMint
  requireKept vest vault oVault
  AccountView.requireNonDup dest
  AccountView.requireNonDup auth
  AccountView.requireNonDup tokProg
  checkTokenProg tokProg
  requireTokenOwned mint
  requireTokenOwned vault
  let now ← readNow
  let start ← AccountView.readDataU64 vest oStart
  let stop ← AccountView.readDataU64 vest oEnd
  let total ← AccountView.readDataU64 vest oTotal
  let taken ← AccountView.readDataU64 vest oTaken
  let amount ← loadU64 ixPtr 1
  let taken' ← mayTake start stop total taken amount now
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
  let bump ← AccountView.readDataU8 vest 1
  tokenTransferCheckedSigned tokProg vault mint dest auth amount decimals tag (AccountView.keyPtr vest) bump
  AccountView.writeDataU64 vest oTaken taken'

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    create a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    withdraw a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Vest.Program
