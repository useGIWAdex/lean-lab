/-
  The program: one launchpad for coins with different promises. The creator picks them at the launch, they are written
  into the coin's account, and no instruction can change them. No operator.
  What its numbers mean and what follows from them: `Promises/Rules.lean`.

  Instructions (first byte of the data):
    0 launch(bump, graduates, feeBps, cliff, stop, v0, patient)
                                  accounts: creator(signer) curve(signer, new) mint vault
    1 buy(lamports, minCoins)     buyer(signer) curve authority mint vault buyerCoins tokenProgram systemProgram
    2 sell(coins, minLamports)    seller(signer) curve mint vault sellerCoins tokenProgram
    3 claimCreator                curve creator          (anybody may send it; a patient coin: only after a good day)
    4 claimPad                    curve pad              (anybody may send it)
    5 graduate                    curve                  (anybody may send it, once, when the moment has come)
    6 buyHeld(lamports, minCoins) creator(signer) curve systemProgram
    7 release(coins)              creator(signer) curve authority mint vault creatorCoins tokenProgram

  The curve account (216 bytes, owned by this program):
    [0] 1 = in use   [1] bump of the vault's authority   [2] 1 = at its start, 0 = graduated
    [3] how it grows: 0 = stays on the curve for good, 1 = from the curve to a pool, 2 = one price until the goal, then a pool
    [8] mint   [40] vault   [72] creator
    [104] vSol   [112] vTok   [120] fees for the creator   [128] fees for the platform
    [136] the fee in hundredths of a percent   [144] cliff   [152] stop, both in seconds since 1970
    [160] held: coins that the creator bought and left in the vault   [168] taken: how many of them are out
    [176] v0: the SOL of the curve's formula at the start, which is not money. With a goal: the goal
    [184] patient: 1 = the creator's fees wait until the pool has stood a day at or above the price before it opened
    [192] [200] that price, as SOL and coins: the highest one before the pool opened, or the one it opened with
    [208] since when the pool has been at or above it without a break, 0 = it isn't. All three stay 0 if not patient
-/
import LeanSVM
import LeanSVM.Verify.DslArithU128Core
import Promises.Rules

open LeanSVM LeanSVM.Math LeanSVM.CPI

namespace Promises.Program

abbrev tag : UInt32 := 0x76727563 -- "curv"
abbrev supply : UInt64 := 1000000000000000
abbrev t0 : UInt64 := 1073000000000000
/-- `t0 - supply`: the coins of the curve's formula that don't exist. A coin that never graduates sells down to them. -/
abbrev gapCoins : UInt64 := 73000000000000
/-- The curve of a coin that may graduate stops selling at 279,000,000 coins in its formula, a little after the moment for
graduation. This is how many more coins that leaves. -/
abbrev spareCoins : UInt64 := 206000000000000

abbrev oStage : UInt64 := 2
abbrev oGraduates : UInt64 := 3
abbrev oMint : UInt64 := 8
abbrev oVault : UInt64 := 40
abbrev oCreator : UInt64 := 72
abbrev oVSol : UInt64 := 104
abbrev oVTok : UInt64 := 112
abbrev oCreatorFees : UInt64 := 120
abbrev oPadFees : UInt64 := 128
abbrev oFeeBps : UInt64 := 136
abbrev oCliff : UInt64 := 144
abbrev oStop : UInt64 := 152
abbrev oHeld : UInt64 := 160
abbrev oTaken : UInt64 := 168
abbrev oV0 : UInt64 := 176
abbrev oPatient : UInt64 := 184
abbrev oTopSol : UInt64 := 192
abbrev oTopTok : UInt64 := 200
abbrev oSince : UInt64 := 208
abbrev curveSize : UInt64 := 216
/-- How long a patient creator waits, in seconds. -/
abbrev day : UInt64 := 86400

/-- What a creator may choose: a fee of 2 % at most, and a formula that starts with 0.01 to 100 SOL. -/
abbrev maxFeeBps : UInt64 := 200
abbrev minV0 : UInt64 := 10000000
abbrev maxV0 : UInt64 := 100000000000
/-- The network's clock is a signed number. Nothing above this is a date. -/
abbrev maxDate : UInt64 := 0x7fffffffffffffff

/-- Half of all coins: what a coin with a goal sells at one price. -/
abbrev half : UInt64 := 500000000000000

/-- The numbers of a trade: the curve after it, the coins or SOL of the other side, and the two fee shares. -/
structure Quote where
  vSol : UInt64
  vTok : UInt64
  out : UInt64
  creator : UInt64
  pad : UInt64

/-- `sol * bps / 10000`, written so that it can't overflow. -/
@[inline] def feeOf (sol bps : UInt64) : UInt64 := sol / 10000 * bps + sol % 10000 * bps / 10000

/-- A buy leaves at least this many coins in the formula: 279,000,000 on a curve that may graduate, 73,000,000 on one that
stays, and 0 in the pool. -/
@[inline] def leastOf (stage graduates : UInt8) : UInt64 := stage.toUInt64 * (gapCoins + graduates.toUInt64 * spareCoins)

@[inline] def quoteBuy (vSol vTok least bps lamports : UInt64) : SolanaM Quote := do
  let fee := feeOf lamports bps
  let net := lamports - fee
  let vSol' ← checkedAdd64 vSol net
  let coins ← mulDiv64 net vTok vSol'
  let vTok' ← checkedSub64 vTok coins
  SolanaM.require (coins > 0) Err.invalidArgument
  SolanaM.require (vTok' >= least) Err.insufficientFunds
  return ⟨vSol', vTok', coins, fee - fee / 5, fee / 5⟩

/-- `gap` is `gapCoins` on the curve and 0 in the pool: the formula never has more than all coins and it. -/
@[inline] def quoteSell (vSol vTok gap bps coins : UInt64) : SolanaM Quote := do
  let vTok' ← checkedAdd64 vTok coins
  SolanaM.require (vTok' <= supply + gap) Err.insufficientFunds
  let gross ← mulDiv64 coins vSol vTok'
  let vSol' ← checkedSub64 vSol gross
  let fee := feeOf gross bps
  return ⟨vSol', vTok', gross - fee, fee - fee / 5, fee / 5⟩

/-- Does the coin have a goal that isn't reached yet? -/
@[inline] def isEarly (stage graduates : UInt8) : Bool := graduates == 2 && stage == 1

/-- A buy before the goal is reached: `half / v0` coins for a lamport, whoever comes, and no fee. -/
@[inline] def goalBuy (vSol vTok v0 lamports : UInt64) : SolanaM Quote := do
  let coins ← mulDiv64 lamports half v0
  let vTok' ← checkedSub64 vTok coins
  SolanaM.require (coins > 0) Err.invalidArgument
  SolanaM.require (vTok' >= half) Err.insufficientFunds
  let vSol' ← checkedAdd64 vSol lamports
  return ⟨vSol', vTok', coins, 0, 0⟩

/-- The money back: what these coins cost. They have to be worth whole lamports. Otherwise one unit too much would leave
a number of coins that no buy brings to exactly half, and the goal could never be reached. -/
@[inline] def goalSell (vSol vTok v0 coins : UInt64) : SolanaM Quote := do
  let back ← mulDiv64 coins v0 half
  let same ← mulDiv64 back half v0
  SolanaM.require (same == coins) Err.invalidArgument
  let vTok' ← checkedAdd64 vTok coins
  SolanaM.require (vTok' <= supply) Err.insufficientFunds
  let vSol' ← checkedSub64 vSol back
  return ⟨vSol', vTok', back, 0, 0⟩

/-- A buy of a coin of any kind. -/
@[inline] def anyBuy (stage graduates : UInt8) (v0 bps vSol vTok lamports : UInt64) : SolanaM Quote :=
  if isEarly stage graduates then goalBuy vSol vTok v0 lamports
  else quoteBuy vSol vTok (leastOf stage graduates) bps lamports

/-- A sale of a coin of any kind. -/
@[inline] def anySell (stage graduates : UInt8) (v0 bps vSol vTok coins : UInt64) : SolanaM Quote :=
  if isEarly stage graduates then goalSell vSol vTok v0 coins
  else quoteSell vSol vTok (stage.toUInt64 * gapCoins) bps coins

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
  SolanaM.require (ixLen == 36) Err.invalidInstructionData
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
  let graduates ← loadU8 ixPtr 2
  let feeBps ← loadU64 ixPtr 3
  let cliff ← loadU64 ixPtr 11
  let stop ← loadU64 ixPtr 19
  let v0 ← loadU64 ixPtr 27
  let patient ← loadU8 ixPtr 35
  SolanaM.require (graduates <= 2) Err.invalidArgument
  SolanaM.require (feeBps <= maxFeeBps) Err.invalidArgument
  SolanaM.require (cliff <= stop) Err.invalidArgument
  SolanaM.require (stop <= maxDate) Err.invalidArgument
  SolanaM.require (v0 >= minV0) Err.invalidArgument
  SolanaM.require (v0 <= maxV0) Err.invalidArgument
  -- a coin that never gets a pool has no day to wait for
  SolanaM.require (patient == 0 || (patient == 1 && graduates != 0)) Err.invalidArgument
  -- with a goal: it divides half of the coins, and the formula starts with nothing but the coins that exist
  let rate ← mulDiv64 half 1 v0
  let exact ← mulDiv64 rate v0 1
  SolanaM.require (graduates != 2 || exact == half) Err.invalidArgument
  let vSol := if graduates == 2 then 0 else v0
  let vTok := if graduates == 2 then supply else t0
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
  AccountView.writeDataU8 curve oGraduates graduates
  pubkeyCopy (c + oMint) (AccountView.keyPtr mint)
  pubkeyCopy (c + oVault) (AccountView.keyPtr vault)
  pubkeyCopy (c + oCreator) (AccountView.keyPtr creator)
  AccountView.writeDataU64 curve oVSol vSol
  AccountView.writeDataU64 curve oVTok vTok
  AccountView.writeDataU64 curve oCreatorFees 0
  AccountView.writeDataU64 curve oPadFees 0
  AccountView.writeDataU64 curve oFeeBps feeBps
  AccountView.writeDataU64 curve oCliff cliff
  AccountView.writeDataU64 curve oStop stop
  AccountView.writeDataU64 curve oHeld 0
  AccountView.writeDataU64 curve oTaken 0
  AccountView.writeDataU64 curve oV0 v0
  AccountView.writeDataU64 curve oPatient patient.toUInt64
  AccountView.writeDataU64 curve oTopSol 0
  AccountView.writeDataU64 curve oTopTok 0
  AccountView.writeDataU64 curve oSince 0

/-- Is `a * b < c * d`? Exact, with all 128 bits: it can't overflow and can't fail, and a tie is a no. -/
@[inline] def less (a b c d : UInt64) : Bool :=
  let x := Verify.DslArithU128.mulHi64 a b
  let y := Verify.DslArithU128.mulHi64 c d
  x < y || (x == y && a * b < c * d)

/-- The network's clock for `watch`. If there were no usable time, this is 0, which means "not a good day". It never
refuses, so that no clock can stop a sale. -/
@[inline] def softNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  let now ← loadU64 buf 32
  return if rc == 0 && now <= maxDate then now else 0

/-- The last step of every trade and of the graduation. Only for a patient coin: note the highest price before the pool,
and from then on since when the pool has been at or above it. `opening` = the coin is becoming a pool right now. -/
@[noinline] def watch (curve : AccountView) (opening : Bool) : SolanaM Unit := do
  let patient ← AccountView.readDataU64 curve oPatient
  if patient == 0 then
    return ()
  else
  let stage ← AccountView.readDataU8 curve oStage
  let vSol ← AccountView.readDataU64 curve oVSol
  let vTok ← AccountView.readDataU64 curve oVTok
  let topSol ← AccountView.readDataU64 curve oTopSol
  let topTok ← AccountView.readDataU64 curve oTopTok
  let since ← AccountView.readDataU64 curve oSince
  let now ← softNow
  let high := !less vSol topTok topSol vTok
  let before := opening || stage == 1
  AccountView.writeDataU64 curve oTopSol (if before && high then vSol else topSol)
  AccountView.writeDataU64 curve oTopTok (if before && high then vTok else topTok)
  AccountView.writeDataU64 curve oSince (if stage == 0 && high then (if since == 0 then now else since) else 0)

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
  let graduates ← AccountView.readDataU8 curve oGraduates
  let bps ← AccountView.readDataU64 curve oFeeBps
  let v0 ← AccountView.readDataU64 curve oV0
  let q ← anyBuy stage graduates v0 bps (← AccountView.readDataU64 curve oVSol) (← AccountView.readDataU64 curve oVTok) lamports
  SolanaM.require (q.out >= minCoins) Err.invalidArgument
  systemTransfer sysProg buyer curve lamports
  let bump ← AccountView.readDataU8 curve 1
  tokenTransferCheckedSigned tokProg vault mint coins auth q.out 6 tag (AccountView.keyPtr curve) bump
  keep curve q
  watch curve false

/-- Move lamports out of the curve account. -/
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
  let graduates ← AccountView.readDataU8 curve oGraduates
  let bps ← AccountView.readDataU64 curve oFeeBps
  let v0 ← AccountView.readDataU64 curve oV0
  let q ← anySell stage graduates v0 bps (← AccountView.readDataU64 curve oVSol) (← AccountView.readDataU64 curve oVTok) amount
  SolanaM.require (q.out >= minLamports) Err.invalidArgument
  tokenTransferChecked tokProg coins mint vault seller amount 6
  payOut curve seller q.out
  keep curve q
  watch curve false

/-- Pay the fees kept at `off` to `to` and set them to zero. -/
@[noinline] def claim (curve to : AccountView) (off : UInt64) : SolanaM Unit := do
  SolanaM.require (← AccountView.isWritable to) Err.invalidAccountData
  let fees ← loadU64 (AccountView.dataPtr curve) off
  payOut curve to fees
  storeU64 (AccountView.dataPtr curve) off 0

/-- The coin gets its pool. No SOL and no coin moves. Anybody may ask for it.

With a goal: accepted exactly when half of the coins are sold, and nothing but the stage changes.

On a curve: the two numbers that were never money leave the formula. Nothing else changes. Only for a
coin whose creator chose it, and only when the pool's price would not be below the curve's:
`v0 * vTok < 73,000,000 coins * vSol`. -/
@[noinline] def graduate (curve : AccountView) : SolanaM Unit := do
  SolanaM.require ((← AccountView.readDataU8 curve oStage) == 1) Err.invalidAccountData
  let graduates ← AccountView.readDataU8 curve oGraduates
  if graduates == 2 then
    SolanaM.require ((← AccountView.readDataU64 curve oVTok) == half) Err.invalidArgument
    AccountView.writeDataU8 curve oStage 0
  else
  SolanaM.require (graduates == 1) Err.invalidAccountData
  let v0 ← AccountView.readDataU64 curve oV0
  let vSol ← AccountView.readDataU64 curve oVSol
  let vTok ← AccountView.readDataU64 curve oVTok
  let moment ← mulDiv64 v0 vTok gapCoins
  SolanaM.require (vSol > moment) Err.invalidArgument
  AccountView.writeDataU8 curve oStage 0
  AccountView.writeDataU64 curve oVSol (vSol - v0)
  AccountView.writeDataU64 curve oVTok (vTok - gapCoins)

/-- The network's clock, asked from the network itself: no account that somebody could replace. -/
@[noinline] def readNow : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  let rc ← sysGetClock buf
  SolanaM.require (rc == 0) Err.invalidArgument
  let now ← loadU64 buf 32
  SolanaM.require (now <= maxDate) Err.invalidArgument
  return now

/-- The creator of a patient coin is paid only now: in the pool, and after a day at or above the price before it. -/
@[noinline] def requireDay (curve : AccountView) : SolanaM Unit := do
  let patient ← AccountView.readDataU64 curve oPatient
  if patient == 0 then
    return ()
  else
  let stage ← AccountView.readDataU8 curve oStage
  let since ← AccountView.readDataU64 curve oSince
  SolanaM.require (stage == 0) Err.invalidArgument
  SolanaM.require (since != 0) Err.invalidArgument
  let now ← readNow
  SolanaM.require (now >= since) Err.invalidArgument
  SolanaM.require (now - since >= day) Err.invalidArgument

/-- The creator buys at the price and the fee of everybody else, before the cliff, and leaves the coins in the vault. -/
@[noinline] def buyHeld (creator : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 17) Err.invalidInstructionData
  let curve   ← AccountView.nextCursor creator
  let sysProg ← AccountView.nextCursor curve
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  requireCurve curve progId
  requireKept curve creator oCreator
  AccountView.requireNonDup sysProg
  checkSystemProg sysProg
  let now ← readNow
  SolanaM.require (now < (← AccountView.readDataU64 curve oCliff)) Err.invalidArgument
  let lamports ← loadU64 ixPtr 1
  let minCoins ← loadU64 ixPtr 9
  let stage ← AccountView.readDataU8 curve oStage
  let graduates ← AccountView.readDataU8 curve oGraduates
  let bps ← AccountView.readDataU64 curve oFeeBps
  let held ← AccountView.readDataU64 curve oHeld
  let v0 ← AccountView.readDataU64 curve oV0
  let q ← anyBuy stage graduates v0 bps (← AccountView.readDataU64 curve oVSol) (← AccountView.readDataU64 curve oVTok) lamports
  SolanaM.require (q.out >= minCoins) Err.invalidArgument
  let held' ← checkedAdd64 held q.out
  systemTransfer sysProg creator curve lamports
  keep curve q
  AccountView.writeDataU64 curve oHeld held'
  watch curve false

/-- What the creator has taken after `coins` more, if the time passed gives that much: nothing before the cliff, then
held · (now - cliff) / (stop - cliff), and all of it from `stop` on. -/
@[inline] def mayTake (cliff stop held taken coins now : UInt64) : SolanaM UInt64 := do
  SolanaM.require (now >= cliff) Err.invalidArgument
  let whole := if cliff < stop then stop - cliff else 1
  let passed := if now < stop then now - cliff else whole
  let free ← mulDiv64 held passed whole
  SolanaM.require (coins > 0) Err.invalidArgument
  let taken' ← checkedAdd64 taken coins
  SolanaM.require (taken' <= free) Err.insufficientFunds
  return taken'

@[noinline] def release (creator : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) : SolanaM Unit := do
  SolanaM.require (ixLen == 9) Err.invalidInstructionData
  let curve   ← AccountView.nextCursor creator
  let auth    ← AccountView.nextCursor curve
  let mint    ← AccountView.nextCursor auth
  let vault   ← AccountView.nextCursor mint
  let dest    ← AccountView.nextCursor vault
  let tokProg ← AccountView.nextCursor dest
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  requireCurve curve progId
  requireKept curve creator oCreator
  requireKept curve mint oMint
  requireKept curve vault oVault
  AccountView.requireNonDup auth
  AccountView.requireNonDup dest
  AccountView.requireNonDup tokProg
  checkTokenProg tokProg
  let now ← readNow
  let cliff ← AccountView.readDataU64 curve oCliff
  let stop ← AccountView.readDataU64 curve oStop
  let held ← AccountView.readDataU64 curve oHeld
  let taken ← AccountView.readDataU64 curve oTaken
  let coins ← loadU64 ixPtr 1
  let taken' ← mayTake cliff stop held taken coins now
  let bump ← AccountView.readDataU8 curve 1
  tokenTransferCheckedSigned tokProg vault mint dest auth coins 6 tag (AccountView.keyPtr curve) bump
  AccountView.writeDataU64 curve oTaken taken'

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
    requireDay a0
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
    watch a0 true
  else if op == 6 then
    SolanaM.require (n >= 3) Err.notEnoughAccountKeys
    buyHeld a0 progId ix.ptr ix.len
  else if op == 7 then
    SolanaM.require (n >= 7) Err.notEnoughAccountKeys
    release a0 progId ix.ptr ix.len
  else
    SolanaM.fail Err.invalidInstructionData

end Promises.Program
