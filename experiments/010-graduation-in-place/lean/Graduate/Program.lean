/-
  The program: one coin that starts on a price curve and becomes a pool in the same account. No operator.
  What its numbers mean and what follows from them: `Graduate/Rules.lean`.

  Instructions (first byte of the data):
    0 launch(bump)                accounts: creator(signer) curve(signer, new) mint vault
    1 buy(lamports, minCoins)     buyer(signer) curve authority mint vault buyerCoins tokenProgram systemProgram
    2 sell(coins, minLamports)    seller(signer) curve mint vault sellerCoins tokenProgram
    3 claimCreator                curve creator          (anybody may send it)
    4 claimPad                    curve pad              (anybody may send it)
    5 graduate                    curve                  (anybody may send it, once, when the moment has come)

  The curve account (136 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority   [2] 1 = on the curve, 0 = graduated
    [8] mint   [40] vault   [72] creator
    [104] vSol   [112] vTok   [120] fees for the creator   [128] fees for the platform
-/
import LeanSVM
import Graduate.Rules

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace Graduate.Program

abbrev tag : UInt32 := 0x76727563 -- "curv"
abbrev supply : UInt64 := 1000000000000000
abbrev v0 : UInt64 := 30000000000
abbrev t0 : UInt64 := 1073000000000000
/-- `t0 - supply`: the coins of the curve's formula that don't exist. -/
abbrev gapCoins : UInt64 := 73000000000000
/-- The curve stops selling at this many coins in its formula, a little after the moment for graduation. -/
abbrev stopCoins : UInt64 := 279000000000000

abbrev oStage : UInt64 := 2
abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oCreator : UInt64 := 72
abbrev oVSol : UInt64 := 104
abbrev oVTok : UInt64 := 112
abbrev oCreatorFees : UInt64 := 120
abbrev oPadFees : UInt64 := 128
abbrev curveSize : UInt64 := 136

/-- The numbers of a trade: the curve after it, the coins or SOL of the other side, and the two fee shares. -/
structure Quote where
  vSol : UInt64
  vTok : UInt64
  out : UInt64
  creator : UInt64
  pad : UInt64

/-- `least` is `stopCoins` on the curve and 0 in the pool: a buy leaves at least that many coins in the formula. -/
@[inline] def quoteBuy (vSol vTok least lamports : UInt64) : SolanaM Quote := do
  let fee := lamports / 100
  let net := lamports - fee
  let vSol' ← checkedAdd64 vSol net
  let coins ← mulDiv64 net vTok vSol'
  let vTok' ← checkedSub64 vTok coins
  SolanaM.require (coins > 0) Err.invalidArgument
  SolanaM.require (vTok' >= least) Err.insufficientFunds
  return ⟨vSol', vTok', coins, fee - fee / 5, fee / 5⟩

/-- `gap` is `gapCoins` on the curve and 0 in the pool: the formula never has more than all coins and it. -/
@[inline] def quoteSell (vSol vTok gap coins : UInt64) : SolanaM Quote := do
  let vTok' ← checkedAdd64 vTok coins
  SolanaM.require (vTok' <= supply + gap) Err.insufficientFunds
  let gross ← mulDiv64 coins vSol vTok'
  let vSol' ← checkedSub64 vSol gross
  let fee := gross / 100
  return ⟨vSol', vTok', gross - fee, fee - fee / 5, fee / 5⟩

@[inline] def requireTokenOwned (acc : AccountView) : SolanaM Unit := do
  let k := AccountView.ownerPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == TOKEN_PROG_W0 && w1 == TOKEN_PROG_W1 &&
                   w2 == TOKEN_PROG_W2 && w3 == TOKEN_PROG_W3) Err.illegalOwner

/-- The curve account is ours, in use and writable. -/
@[noinline] def requireCurve (curve : AccountView) (progId : Ptr) : SolanaM Unit := do
  AccountView.requireNonDup curve
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == curveSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve 0) == 1) Err.uninitializedAccount

/-- `acc` is the account whose address the curve keeps at `off`. -/
@[noinline] def requireKept (curve acc : AccountView) (off : UInt64) : SolanaM Unit := do
  AccountView.requireNonDup acc
  SolanaM.require (← pubkeyEq (AccountView.dataPtr curve + off) (AccountView.keyPtr acc)) Err.invalidAccountData

@[noinline] def launch (creator : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 2) Err.invalidInstructionData
  let curve ← AccountView.nextCursor creator
  let mint  ← AccountView.nextCursor curve
  let vault ← AccountView.nextCursor mint
  AccountView.requireNonDup curve
  AccountView.requireNonDup mint
  AccountView.requireNonDup vault
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner curve) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable curve) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr curve) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen curve) == curveSize) Err.invalidAccountData
  SolanaM.require ((← AccountView.readDataU8 curve 0) == 0) Err.accountAlreadyInitialized
  -- the coin: all 1,000,000,000 exist, 6 decimals, and nobody can make more or freeze any
  requireTokenOwned mint
  SolanaM.require ((← AccountView.dataLen mint) == 82) Err.invalidAccountData
  let m := AccountView.dataPtr mint
  SolanaM.require ((← loadU32 m 0) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU64 m 36) == supply) Err.invalidAccountData
  SolanaM.require ((← loadU8 m 44) == 6) Err.invalidAccountData
  SolanaM.require ((← loadU8 m 45) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 m 46) == 0) Err.invalidAccountData
  -- the vault: holds all of them, and only this program can move them
  requireTokenOwned vault
  SolanaM.require ((← AccountView.dataLen vault) == 165) Err.invalidAccountData
  let v := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq v (AccountView.keyPtr mint)) Err.invalidAccountData
  SolanaM.require ((← loadU64 v 64) == supply) Err.insufficientFunds
  SolanaM.require ((← loadU32 v 72) == 0) Err.invalidAccountData
  SolanaM.require ((← loadU8 v 108) == 1) Err.invalidAccountData
  SolanaM.require ((← loadU32 v 129) == 0) Err.invalidAccountData
  let bump ← loadU8 ixPtr 1
  let buf ← stackAlloc 88
  storeU32 buf 0 tag
  storeU8  buf 4 bump
  storeU64 buf 8  buf
  storeU64 buf 16 4
  storeU64 buf 24 (AccountView.keyPtr curve)
  storeU64 buf 32 32
  storeU64 buf 40 (buf + 4)
  storeU64 buf 48 1
  let rc ← createProgramAddress (buf + 8) 3 progId (buf + 56)
  SolanaM.require (rc == 0) Err.invalidArgument
  SolanaM.require (← pubkeyEq (v + 32) (buf + 56)) Err.illegalOwner
  let c := AccountView.dataPtr curve
  AccountView.writeDataU8 curve 0 1
  AccountView.writeDataU8 curve 1 bump
  AccountView.writeDataU8 curve oStage 1
  pubkeyCopy (c + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (c + oVault) (AccountView.keyPtr vault)
  pubkeyCopy (c + oCreator) (AccountView.keyPtr creator)
  AccountView.writeDataU64 curve oVSol v0
  AccountView.writeDataU64 curve oVTok t0
  AccountView.writeDataU64 curve oCreatorFees 0
  AccountView.writeDataU64 curve oPadFees 0

/-- Write the curve after a trade. -/
@[inline] def keep (curve : AccountView) (q : Quote) : SolanaM Unit := do
  let cf ← AccountView.readDataU64 curve oCreatorFees
  let pf ← AccountView.readDataU64 curve oPadFees
  let cf' ← checkedAdd64 cf q.creator
  let pf' ← checkedAdd64 pf q.pad
  AccountView.writeDataU64 curve oVSol q.vSol
  AccountView.writeDataU64 curve oVTok q.vTok
  AccountView.writeDataU64 curve oCreatorFees cf'
  AccountView.writeDataU64 curve oPadFees pf'

@[noinline] def buy (buyer : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  let curve   ← AccountView.nextCursor buyer
  let auth    ← AccountView.nextCursor curve
  let mint    ← AccountView.nextCursor auth
  let vault   ← AccountView.nextCursor mint
  let coins   ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor coins
  let sysProg ← AccountView.nextCursor tokProg
  SolanaM.require (← AccountView.isSigner buyer) Err.missingRequiredSignature
  requireCurve curve progId
  requireKept curve mint oMint
  requireKept curve vault oVault
  AccountView.requireNonDup auth
  AccountView.requireNonDup coins
  AccountView.requireNonDup tokProg
  AccountView.requireNonDup sysProg
  checkTokenProg tokProg
  checkSystemProg sysProg
  let lamports ← loadU64 ixPtr 1
  let minCoins ← loadU64 ixPtr 9
  let stage ← AccountView.readDataU8 curve oStage
  let q ← quoteBuy (← AccountView.readDataU64 curve oVSol) (← AccountView.readDataU64 curve oVTok) (stage.toUInt64 * stopCoins) lamports
  SolanaM.require (q.out >= minCoins) Err.invalidArgument
  systemTransfer sysProg buyer curve lamports
  let bump ← AccountView.readDataU8 curve 1
  tokenTransferCheckedSigned tokProg vault mint coins auth q.out 6 tag (AccountView.keyPtr curve) bump
  keep curve q

/-- Graduate lamports out of the curve account. -/
@[inline] def payOut (curve to : AccountView) (lamports : UInt64) : SolanaM Unit := do
  let a ← checkedSub64 (← AccountView.lamports curve) lamports Err.insufficientFunds
  let b ← checkedAdd64 (← AccountView.lamports to) lamports
  AccountView.setLamports curve a
  AccountView.setLamports to b

@[noinline] def sell (seller : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  let curve   ← AccountView.nextCursor seller
  let mint    ← AccountView.nextCursor curve
  let vault   ← AccountView.nextCursor mint
  let coins   ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor coins
  SolanaM.require (← AccountView.isSigner seller) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable seller) Err.invalidAccountData
  requireCurve curve progId
  requireKept curve mint oMint
  requireKept curve vault oVault
  AccountView.requireNonDup coins
  AccountView.requireNonDup tokProg
  checkTokenProg tokProg
  let amount ← loadU64 ixPtr 1
  let minLamports ← loadU64 ixPtr 9
  SolanaM.require (amount > 0) Err.invalidArgument
  let stage ← AccountView.readDataU8 curve oStage
  let q ← quoteSell (← AccountView.readDataU64 curve oVSol) (← AccountView.readDataU64 curve oVTok) (stage.toUInt64 * gapCoins) amount
  SolanaM.require (q.out >= minLamports) Err.invalidArgument
  tokenTransferChecked tokProg coins mint vault seller amount 6
  payOut curve seller q.out
  keep curve q

/-- Pay the fees kept at `off` to `to` and set them to zero. -/
@[noinline] def claim (curve to : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable to) Err.invalidAccountData
  let fees ← loadU64 (AccountView.dataPtr curve) off
  payOut curve to fees
  storeU64 (AccountView.dataPtr curve) off 0

/-- The curve becomes the pool: the two numbers that were never money leave the formula. Nothing else changes, and no SOL
and no coin moves. `30 SOL / 73,000,000 coins` is `3 / 7300` in lamports and the coin's smallest unit, so the second
check is `30 SOL * vTok ≤ 73,000,000 coins * vSol`, written so that it can't overflow. -/
@[noinline] def graduate (curve : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU8 curve oStage) == 1) Err.invalidAccountData
  let vSol ← AccountView.readDataU64 curve oVSol
  let vTok ← AccountView.readDataU64 curve oVTok
  SolanaM.require (vSol >= (vTok * 3 + 7299) / 7300) Err.invalidArgument
  AccountView.writeDataU8 curve oStage 0
  AccountView.writeDataU64 curve oVSol (vSol - v0)
  AccountView.writeDataU64 curve oVTok (vTok - gapCoins)

@[inline] def requirePad (acc : AccountView) : SolanaM Unit := do
  AccountView.requireNonDup acc
  let k := AccountView.keyPtr acc
  let w0 ← loadU64 k 0
  let w1 ← loadU64 k 8
  let w2 ← loadU64 k 16
  let w3 ← loadU64 k 24
  SolanaM.require (w0 == 0x621f9cafe0b4eb7c && w1 == 0x2cd186b683bc2db3 && w2 == 0xd9d482e82e6ec593 && w3 == 0x3f50c370854e737d) Err.invalidAccountData

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then
    SolanaM.require (n >= 4) Err.notEnoughAccountKeys
    launch a0 progId ix.ptr ix.len
  else if op == 1 then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    buy a0 progId ix.ptr ix.len
  else if op == 2 then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    sell a0 progId ix.ptr ix.len
  else if op == 3 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    requireCurve a0 progId
    let creator ← AccountView.nextCursor a0
    requireKept a0 creator oCreator
    claim a0 creator oCreatorFees
  else if op == 4 then
    SolanaM.require (n >= 2) Err.notEnoughAccountKeys
    requireCurve a0 progId
    let pad ← AccountView.nextCursor a0
    requirePad pad
    claim a0 pad oPadFees
  else if op == 5 then
    SolanaM.require (n >= 1) Err.notEnoughAccountKeys
    requireCurve a0 progId
    graduate a0
  else
    SolanaM.fail Err.invalidInstructionData

end Graduate.Program
