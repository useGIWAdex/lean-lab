/-
  Daemok's vault. The owner puts SOL in and is the only one who can take it out. Daemok's key can only trade:
  move a limited amount to the till, once in a while, and swap what is in the till on one launchpad.
  The till and the coins belong to this program's own address. No instruction sends anything from them to an
  address that Daemok chooses.

  Instructions (first byte of the data):
    0 create(bump, max, gap)   vault(signer, new) owner trader till launchpad
    1 withdraw(lamports)       vault owner(signer)
    2 set(max, gap)            vault owner(signer) trader           (also a new trader)
    3 draw(lamports)           vault till trader(signer)            at most `max`, once in `gap` seconds
    4 bank(lamports)           vault till signer systemProgram      owner or trader: till → vault
    5 swap(kind, a, b)         vault trader(signer) till coins launchpad curve auth mint pool tokenProgram systemProgram
                               kind 1: buy(lamports, minCoins)   kind 2: sell(coins, minLamports)
    6 take(coins)              vault owner(signer) mint coins dest till tokenProgram

  The vault account (168 bytes, owned by this program; its SOL is the money):
    [0] 1 = in use   [1] bump of the till
    [8] owner   [40] trader   [72] till   [104] launchpad
    [136] max   [144] gap   [152] next: no draw before this time   [160] out: taken out by the owner so far
-/
import LeanSVM

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace Vault.Program

abbrev tag : UInt32 := 0x6c6c6974 -- "till"
abbrev oOwner : UInt64 := 8
abbrev oTrader : UInt64 := 40
abbrev oTill : UInt64 := 72
abbrev oPad : UInt64 := 104
abbrev oMax : UInt64 := 136
abbrev oGap : UInt64 := 144
abbrev oNext : UInt64 := 152
abbrev oOut : UInt64 := 160
abbrev vaultSize : UInt64 := 168
abbrev maxDate : UInt64 := 0x7fffffffffffffff

@[inline] def requireTokenOwned (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.ownerPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                   w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) Err.illegalOwner

/-- The vault account is ours and in use. -/
@[noinline] def requireVault (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup vault
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vaultSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 0) == 1) Err.uninitializedAccount

/-- `acc` is the account whose address the vault keeps at `off`. -/
@[noinline] def requireKept (vault acc : AccountView) (off : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr vault + off) (AccountView.keyPtr acc)) Err.invalidAccountData

/-- `acc` is not an account of this program: no vault is ever passed to another program from here. -/
@[noinline] def requireForeign (acc : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (!(← pubkeyEq (AccountView.ownerPtr acc) progId)) Err.illegalOwner

/-- Move lamports out of the vault and keep a number at `off`. -/
@[noinline] def pay (vault to : AccountView) (lamports off value : UInt64) : SolanaM Unit := do
  let a ← checkedSub64 (← AccountView.lamports vault) lamports Err.insufficientFunds
  let b ← checkedAdd64 (← AccountView.lamports to) lamports
  SolanaM.require (a > 0) Err.insufficientFunds
  AccountView.setLamports vault a
  AccountView.setLamports to b
  storeU64 (AccountView.dataPtr vault) off value

@[noinline] def create (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 18) Err.invalidInstructionData
  AccountView.requireNonDup vault
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen vault) == vaultSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 vault 0) == 0) Err.accountAlreadyInitialized
  SolanaM.require (← AccountView.isSigner vault) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let owner  ← AccountView.nextCursor vault
  let trader ← AccountView.nextCursor owner
  let till   ← AccountView.nextCursor trader
  let pad    ← AccountView.nextCursor till
  AccountView.requireNonDup owner
  AccountView.requireNonDup trader
  AccountView.requireNonDup till
  AccountView.requireNonDup pad
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr pad) progId)) Err.invalidArgument
  let bump ← loadU8 ixPtr 1
  let max ← loadU64 ixPtr 2
  let gap ← loadU64 ixPtr 10
  SolanaM.require (gap <= 0xffffffff) Err.invalidArgument
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU8  buf 4 bump
  storeU64 buf 8  buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr vault)
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  let rc ← createProgramAddress (buf + 8) 3 progId (buf + 56)
  SolanaM.require (rc == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (AccountView.keyPtr till) (buf + 56)) Err.illegalOwner
  let v := AccountView.dataPtr vault
  AccountView.writeDataU8 vault 0 1
  AccountView.writeDataU8 vault 1 bump
  pubkeyCopy (v + oOwner) (AccountView.keyPtr owner)
  pubkeyCopy (v + oTrader) (AccountView.keyPtr trader)
  pubkeyCopy (v + oTill) (AccountView.keyPtr till)
  pubkeyCopy (v + oPad) (AccountView.keyPtr pad)
  AccountView.writeDataU64 vault oMax max
  AccountView.writeDataU64 vault oGap gap
  AccountView.writeDataU64 vault oNext 0
  AccountView.writeDataU64 vault oOut 0

@[noinline] def withdraw (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireVault vault progId
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let owner ← AccountView.nextCursor vault
  requireKept vault owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  let lamports ← loadU64 ixPtr 1
  let out ← checkedAdd64 (← AccountView.readDataU64 vault oOut) lamports
  pay vault owner lamports oOut out

@[noinline] def set (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  requireVault vault progId
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let owner  ← AccountView.nextCursor vault
  let trader ← AccountView.nextCursor owner
  requireKept vault owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  AccountView.requireNonDup trader
  let max ← loadU64 ixPtr 1
  let gap ← loadU64 ixPtr 9
  SolanaM.require (gap <= 0xffffffff) Err.invalidArgument
  pubkeyCopy (AccountView.dataPtr vault + oTrader) (AccountView.keyPtr trader)
  AccountView.writeDataU64 vault oMax max
  AccountView.writeDataU64 vault oGap gap

@[noinline] def draw (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireVault vault progId
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  let till   ← AccountView.nextCursor vault
  let trader ← AccountView.nextCursor till
  requireKept vault till oTill
  SolanaM.require (← AccountView.isWritable till) Err.invalidAccountData
  requireKept vault trader oTrader
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  let lamports ← loadU64 ixPtr 1
  SolanaM.require (lamports <= (← AccountView.readDataU64 vault oMax)) Err.invalidArgument
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let now ← loadU64 buf 32
  SolanaM.require (now <= maxDate) Err.invalidArgument
  SolanaM.require (now >= (← AccountView.readDataU64 vault oNext)) Err.invalidArgument
  let next ← checkedAdd64 now (← AccountView.readDataU64 vault oGap)
  pay vault till lamports oNext next

/-- The till sends lamports to its vault. -/
@[noinline] def bankCall (vault till sys : AccountView) (lamports : UInt64) : SolanaM Unit := do
  let bump ← AccountView.readDataU8 vault 1
  let buf ← stackAlloc 272
  let signers ← writePdaSigner3 (buf + 200) tag (AccountView.keyPtr vault) bump
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 184
  storeU32 data 0 2
  storeU64 data 4 lamports
  writeMeta metas till 1 1
  writeMeta (metas + 16) vault 1 0
  writeAccountInfo infos till
  writeAccountInfo (infos + 56) vault
  writeInstruction buf (AccountView.keyPtr sys) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def bank (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireVault vault progId
  let till ← AccountView.nextCursor vault
  let who  ← AccountView.nextCursor till
  let sys  ← AccountView.nextCursor who
  requireKept vault till oTill
  requireForeign till progId
  AccountView.requireNonDup who
  SolanaM.require (← AccountView.isSigner who) Err.missingRequiredSignature
  let isOwner ← pubkeyEq (AccountView.dataPtr vault + oOwner) (AccountView.keyPtr who)
  let isTrader ← pubkeyEq (AccountView.dataPtr vault + oTrader) (AccountView.keyPtr who)
  SolanaM.require (isOwner || isTrader) Err.illegalOwner
  AccountView.requireNonDup sys
  checkSystemProg sys
  let lamports ← loadU64 ixPtr 1
  let before ← AccountView.lamports vault
  let sum ← checkedAdd64 before lamports
  bankCall vault till sys lamports
  let after ← AccountView.lamports vault
  SolanaM.require (after == sum) Err.invalidAccountData

/-- A coin account that only the till can move. -/
@[noinline] def requireCoins (vault coins : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup coins
  requireTokenOwned coins
  SolanaM.require ((← AccountView.dataLen coins) == 165) Err.invalidAccountData
  let c := AccountView.dataPtr coins
  SolanaM.require (← pubkeyEq (c + 32) (AccountView.dataPtr vault + oTill)) Err.illegalOwner
  SolanaM.require ((← loadU32 c 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU32 c 129) == 0) Err.invalidAccountData

@[noinline] def swapCall (pad accs : Ptr) (signers ixPtr : Ptr) : SolanaM Unit := do
  let till  ← loadU64 accs 0
  let coins ← loadU64 accs 8
  let curve ← loadU64 accs 16
  let auth  ← loadU64 accs 24
  let mint  ← loadU64 accs 32
  let pool  ← loadU64 accs 40
  let tok   ← loadU64 accs 48
  let sys   ← loadU64 accs 56
  let kind ← loadU8 ixPtr 1
  let buf ← stackAlloc 648
  let metas := buf + 40
  let infos := buf + 168
  let data  := buf + 616
  storeU8  data 0 kind
  storeU64 data 1 (← loadU64 ixPtr 2)
  storeU64 data 9 (← loadU64 ixPtr 10)
  writeMeta metas till 1 1
  writeMeta (metas + 16) curve 1 0
  writeAccountInfo infos till
  writeAccountInfo (infos + 56)  curve
  writeAccountInfo (infos + 112) mint
  writeAccountInfo (infos + 168) pool
  writeAccountInfo (infos + 224) coins
  writeAccountInfo (infos + 280) tok
  writeAccountInfo (infos + 336) auth
  writeAccountInfo (infos + 392) sys
  if kind == 1 then
    writeMeta (metas + 32) auth 0 0
    writeMeta (metas + 48) mint 0 0
    writeMeta (metas + 64) pool 1 0
    writeMeta (metas + 80) coins 1 0
    writeMeta (metas + 96) tok 0 0
    writeMeta (metas + 112) sys 0 0
    writeInstruction buf (AccountView.keyPtr pad) metas 8 data 17
  else
    writeMeta (metas + 32) mint 0 0
    writeMeta (metas + 48) pool 1 0
    writeMeta (metas + 64) coins 1 0
    writeMeta (metas + 80) tok 0 0
    writeInstruction buf (AccountView.keyPtr pad) metas 6 data 17
  let rc ← sysInvokeSignedC buf infos 8 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def swap (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 18) Err.invalidInstructionData
  requireVault vault progId
  let trader ← AccountView.nextCursor vault
  let till   ← AccountView.nextCursor trader
  let coins  ← AccountView.nextCursor till
  let pad    ← AccountView.nextCursor coins
  let curve  ← AccountView.nextCursor pad
  let auth   ← AccountView.nextCursor curve
  let mint   ← AccountView.nextCursor auth
  let pool   ← AccountView.nextCursor mint
  let tok    ← AccountView.nextCursor pool
  let sys    ← AccountView.nextCursor tok
  requireKept vault trader oTrader
  SolanaM.require (← AccountView.isSigner trader) Err.missingRequiredSignature
  requireKept vault till oTill
  requireKept vault pad oPad
  requireCoins vault coins
  requireForeign till progId
  requireForeign coins progId
  requireForeign curve progId
  requireForeign auth progId
  requireForeign mint progId
  requireForeign pool progId
  requireForeign tok progId
  requireForeign sys progId
  let kind ← loadU8 ixPtr 1
  SolanaM.require (kind == 1 || kind == 2) Err.invalidInstructionData
  let bump ← AccountView.readDataU8 vault 1
  let buf ← stackAlloc 136
  let signers ← writePdaSigner3 (buf + 64) tag (AccountView.keyPtr vault) bump
  storeU64 buf 0 till
  storeU64 buf 8 coins
  storeU64 buf 16 curve
  storeU64 buf 24 auth
  storeU64 buf 32 mint
  storeU64 buf 40 pool
  storeU64 buf 48 tok
  storeU64 buf 56 sys
  swapCall pad buf signers ixPtr

/-- The till sends coins (the token program's `TransferChecked`). -/
@[noinline] def takeCall (vault tok coins mint dest till : AccountView) (ixPtr : Ptr) : SolanaM Unit := do
  let amount ← loadU64 ixPtr 1
  let decimals ← loadU8 (AccountView.dataPtr mint) 44
  let bump ← AccountView.readDataU8 vault 1
  let buf ← stackAlloc 416
  let signers ← writePdaSigner3 (buf + 344) tag (AccountView.keyPtr vault) bump
  let metas := buf + 40
  let infos := buf + 104
  let data  := buf + 328
  storeU8  data 0 12
  storeU64 data 1 amount
  storeU8  data 9 decimals
  writeMeta metas coins 1 0
  writeMeta (metas + 16) mint 0 0
  writeMeta (metas + 32) dest 1 0
  writeMeta (metas + 48) till 0 1
  writeAccountInfo infos coins
  writeAccountInfo (infos + 56)  mint
  writeAccountInfo (infos + 112) dest
  writeAccountInfo (infos + 168) till
  writeInstruction buf (AccountView.keyPtr tok) metas 4 data 10
  let rc ← sysInvokeSignedC buf infos 4 signers 1
  SolanaM.require (rc == 0) rc

@[noinline] def take (vault : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  requireVault vault progId
  let owner ← AccountView.nextCursor vault
  let mint  ← AccountView.nextCursor owner
  let coins ← AccountView.nextCursor mint
  let dest  ← AccountView.nextCursor coins
  let till  ← AccountView.nextCursor dest
  let tok   ← AccountView.nextCursor till
  requireKept vault owner oOwner
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  requireKept vault till oTill
  requireForeign till progId
  requireForeign mint progId
  requireForeign coins progId
  requireForeign dest progId
  AccountView.requireNonDup tok
  checkTokenProg tok
  requireTokenOwned mint
  takeCall vault tok coins mint dest till ixPtr

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 5) Err.notEnoughAccountKeys
    create a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    withdraw a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    set a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    draw a0 progId ix.ptr ix.len
  else if op == 4 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    bank a0 progId ix.ptr ix.len
  else if op == 5 then
    SolanaM.require (n >= 11) Err.notEnoughAccountKeys
    swap a0 progId ix.ptr ix.len
  else if op == 6 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    take a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Vault.Program
