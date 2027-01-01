/-
  A lock for tokens, for coins of both token programs: SPL Token and Token-2022. Nobody can take the tokens out before
  the date, the person who locked them included. There is no admin and no instruction that brings the date closer.

  Instructions (first byte of the data):
    0 create(bump, date)   lock(signer, new) owner mint vault
    1 withdraw             lock owner(signer) mint vault to authority tokenProgram
    2 extend(date)         lock owner(signer)

  The lock account (112 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority
    [8] mint   [40] vault   [72] owner   [104] date, in seconds since 1970

  A coin is refused if someone can freeze it, or if its mint has an extension that is not a name, a picture or a group
  (`allowed`): a transfer fee, a transfer hook, a permanent delegate, a pause and every other one, also one that
  Token-2022 gets later.
-/
import LeanSVM

open LeanSVM LeanSVM.CPI

namespace Lock15.Program

abbrev tag : UInt32 := 0x6b636f6c -- "lock"
abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oOwner : UInt64 := 72
abbrev oDate : UInt64 := 104
abbrev lockSize : UInt64 := 112
/-- The network's clock is a signed number. Nothing at or above this is a date. -/
abbrev maxDate : UInt64 := 0x7fffffffffffffff

/-- The address at `key` is one of the two token programs. -/
@[noinline] def requireTokenProgram (key : Ptr) : SolanaM Unit := do
  let w0 ← loadU64 key 0
  let w1 ← loadU64 key 8
  let w2 ← loadU64 key 16
  let w3 ← loadU64 key 24
  SolanaM.require ((w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 && w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) ||
    (w0 == TOKEN_2022_W0 && w1 == TOKEN_2022_W1 && w2 == TOKEN_2022_W2 && w3 == TOKEN_2022_W3)) Err.incorrectProgramId

/-- The extensions that a mint may have: the metadata pointer (18), the metadata (19) and the four for groups of coins
(20 to 23). None of them has a part in a transfer. -/
abbrev allowed (ty : UInt16) : Bool := 18 ≤ ty && ty ≤ 23

/-- Every extension in the `left` bytes at `p` is allowed. Each has a type (2 bytes), a length (2 bytes) and that many
bytes. The list ends at type 0 or where no type fits. -/
@[noinline] def requireAllowed (p left : UInt64) : SolanaM Unit := do
  if left < 2 then return
  let ty ← loadU16 p 0
  if ty == 0 then return
  SolanaM.require (allowed ty) Err.invalidAccountData
  if h : 4 ≤ left then
    let size := (← loadU16 p 2).toUInt64
    if h' : size ≤ left - 4 then requireAllowed (p + 4 + size) (left - 4 - size)
    else SolanaM.fail Err.invalidAccountData
  else SolanaM.fail Err.invalidAccountData
termination_by left.toNat
decreasing_by
  rw [UInt64.toNat_sub_of_le _ _ h', UInt64.toNat_sub_of_le _ _ h]
  have four : (4 : UInt64).toNat = 4 := rfl
  have := UInt64.le_iff_toNat_le.mp h
  omega

/-- A mint in use that nobody can freeze, with allowed extensions only. -/
@[noinline] def requireMint (mint : AccountView) : SolanaM Unit := do
  let len ← AccountView.dataLen mint
  let m := AccountView.dataPtr mint
  SolanaM.require (len == 82 || (166 ≤ len && len != 355)) Err.invalidAccountData
  SolanaM.require ((← loadU8 m 45) == 1) Err.uninitializedAccount
  SolanaM.require ((← loadU32 m 46) == 0) Err.invalidAccountData
  if len == 82 then return
  SolanaM.require ((← loadU8 m 165) == 1) Err.invalidAccountData
  requireAllowed (m + 166) (len - 166)

/-- The owner written in the vault is the address that this program derives from the lock and the bump. -/
@[noinline] def requireVaultOf (lock vault : AccountView) (progId : Ptr) (bump : UInt8) : SolanaM Unit := do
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
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + 32) (buf + 56)) Err.illegalOwner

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
  requireTokenProgram (AccountView.ownerPtr vault)
  SolanaM.require ((← AccountView.dataLen vault) == 165) Err.invalidAccountData
  let v := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq v (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.ownerPtr vault)) Err.illegalOwner
  requireMint mint
  SolanaM.require ((← loadU32 v 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 v 108) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 129) == 0) Err.invalidAccountData
  let bump ← loadU8 ixPtr 1
  let date ← loadU64 ixPtr 2
  SolanaM.require (date <= maxDate) Err.invalidArgument
  requireVaultOf lock vault progId bump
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
  -- the coin's own token program, for the mint and both accounts
  requireTokenProgram (AccountView.keyPtr tokProg)
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mint) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr dest) (AccountView.keyPtr tokProg)) Err.illegalOwner
  SolanaM.require (165 ≤ (← AccountView.dataLen dest)) Err.invalidAccountData
  let bump ← AccountView.readDataU8 lock 1
  requireVaultOf lock vault progId bump
  let amount ← loadU64 (AccountView.dataPtr vault) 64
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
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

end Lock15.Program
