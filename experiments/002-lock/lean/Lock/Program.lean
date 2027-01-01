/-
  A lock for tokens. Nobody can take the tokens out before the date, the person who locked them included.
  There is no admin and no instruction that brings the date closer.

  Instructions (first byte of the data):
    0 create(bump, date)   lock(signer, new) owner mint vault
    1 withdraw             lock owner(signer) mint vault to authority tokenProgram
    2 extend(date)         lock owner(signer)

  The lock account (112 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority
    [8] mint   [40] vault   [72] owner   [104] date, in seconds since 1970
-/
import LeanSVM

open LeanSVM LeanSVM.CPI

namespace Lock.Program

abbrev tag : UInt32 := 0x6b636f6c -- "lock"
abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oOwner : UInt64 := 72
abbrev oDate : UInt64 := 104
abbrev lockSize : UInt64 := 112
/-- The network's clock is a signed number. Nothing at or above this is a date. -/
abbrev maxDate : UInt64 := 0x7fffffffffffffff

@[inline] def requireTokenOwned (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.ownerPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                   w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) Err.illegalOwner

/-- The lock account is ours and in use. -/
@[noinline] def requireLock (lock : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup lock
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lock) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lock) == lockSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 lock 0) == 1) Err.uninitializedAccount

/-- `acc` is the account whose address the lock keeps at `off`. -/
@[noinline] def requireKept (lock acc : AccountView) (off : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr lock + off) (AccountView.keyPtr acc)) Err.invalidAccountData

@[noinline] def create (lock : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 10) Err.invalidInstructionData
  AccountView.requireNonDup lock
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr lock) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen lock) == lockSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 lock 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner lock) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable lock) Err.invalidAccountData
  let owner ← AccountView.nextCursor lock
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
  SolanaM.require ((← loadU32 v 129) == 0) Err.invalidAccountData
  let bump ← loadU8 ixPtr 1
  let date ← loadU64 ixPtr 2
  SolanaM.require (date <= maxDate) Err.invalidArgument
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU8  buf 4 bump
  storeU64 buf 8  buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr lock)
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  let rc ← createProgramAddress (buf + 8) 3 progId (buf + 56)
  SolanaM.require (rc == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (v + 32) (buf + 56)) Err.illegalOwner
  let l := AccountView.dataPtr lock
  AccountView.writeDataU8 lock 0 1
  AccountView.writeDataU8 lock 1 bump
  pubkeyCopy (l + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (l + oVault) (AccountView.keyPtr vault)
  pubkeyCopy (l + oOwner) (AccountView.keyPtr owner)
  AccountView.writeDataU64 lock oDate date

/-- The date has come. -/
@[noinline] def requireOpen (lock : AccountView) : SolanaM Unit := do
  let date ← AccountView.readDataU64 lock oDate
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let now ← loadU64 buf 32
  SolanaM.require (now >= date) Err.invalidArgument
  SolanaM.require (now <= maxDate) Err.invalidArgument

@[noinline] def withdraw (lock : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireLock lock progId
  requireOpen lock
  let owner   ← AccountView.nextCursor lock
  let mint    ← AccountView.nextCursor owner
  let vault   ← AccountView.nextCursor mint
  let dest    ← AccountView.nextCursor vault
  let auth    ← AccountView.nextCursor dest
  let tokProg ← AccountView.nextCursor auth
  requireKept lock owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  requireKept lock mint oMint
  requireKept lock vault oVault
  AccountView.requireNonDup dest
  AccountView.requireNonDup auth
  AccountView.requireNonDup tokProg
  checkTokenProg tokProg
  requireTokenOwned mint
  requireTokenOwned vault
  let amount ← loadU64 (AccountView.dataPtr vault) 64
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
  let bump ← AccountView.readDataU8 lock 1
  tokenTransferCheckedSigned tokProg vault mint dest auth amount decimals tag (AccountView.keyPtr lock) bump

@[noinline] def extend (lock : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireLock lock progId
  SolanaM.require (← AccountView.isWritable lock) Err.invalidAccountData
  let owner ← AccountView.nextCursor lock
  requireKept lock owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  let date ← loadU64 ixPtr 1
  let old ← AccountView.readDataU64 lock oDate
  SolanaM.require (date >= old) Err.invalidArgument
  SolanaM.require (date <= maxDate) Err.invalidArgument
  AccountView.writeDataU64 lock oDate date

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    create a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    withdraw a0 progId
  else if op == 2 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    extend a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Lock.Program
