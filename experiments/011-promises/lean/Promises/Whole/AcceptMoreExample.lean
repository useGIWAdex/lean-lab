/- Honest calls exist: three concrete chains on which every hypothesis of `held_accepted`, `release_accepted`,
`claimCreator_accepted` and `claimPad_accepted` holds. The creator buys coins that wait, half of them come out at half time, and
a patient creator is paid exactly one day after the good moment. -/
import Promises.Whole.AcceptHeld
import Promises.Whole.AcceptRelease
import Promises.Whole.AcceptClaim
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole.MoreExample
open Promises.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def program : Pubkey := key 77
/-- the address derived from "curv", the curve account 2 and the bump 255 -/
def authority : Pubkey := ⟨8363971405497777415, 17626254651587591977, 17349097265431166257, 10845060874768162863⟩

/-- a coin account of 165 bytes: mint, owner, amount, no delegate, state 1 -/
def coinData (owner : Pubkey) (amount : UInt64) : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56)
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)
/-- a curve account: in use, the bump, the stage, a coin that leaves its curve, coin 3, vault 4, creator 9, and the numbers -/
def curveData (stage : UInt8) (vSol vTok creatorFees padFees cliff stop held patient topSol topTok since : UInt64) : ByteArray :=
  bytes ([1, 255, stage, 1] ++ zeros 4 ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 9) ++ u64ToLeBytes vSol ++
    u64ToLeBytes vTok ++ u64ToLeBytes creatorFees ++ u64ToLeBytes padFees ++ u64ToLeBytes 100 ++ u64ToLeBytes cliff ++ u64ToLeBytes stop ++
    u64ToLeBytes held ++ u64ToLeBytes 0 ++ u64ToLeBytes 30000000000 ++ u64ToLeBytes patient ++ u64ToLeBytes topSol ++ u64ToLeBytes topTok ++ u64ToLeBytes since)

def creatorA : ChainAcct := ⟨key 9, key 0, 5000000000, bytes [], false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def coinsA : ChainAcct := ⟨key 5, splTokenProgId, 2039280, coinData (key 9) 0, false⟩
def vaultA (amount : UInt64) : ChainAcct := ⟨key 4, splTokenProgId, 2039280, coinData authority amount, false⟩

/-- A chain with the accounts of a list, at the time `now`. -/
def chainOf (now : UInt64) (l : List ChainAcct) : Chain where
  accts := fun k => l.find? fun a => a.key = k
  unixTimestamp := now
  keysConsistent := fun _ _ h => by simpa using List.find?_some h

theorem mem_of {now : UInt64} {l : List ChainAcct} {k : Pubkey} {a : ChainAcct} (h : (chainOf now l).accts k = some a) : a ∈ l :=
  List.mem_of_find?_eq_some h

/-! ## The creator buys coins that wait: 1 SOL, before the first date -/

def choices : Choices := ⟨100, .curve, 1800000000, 1900000000, 30000000000⟩

namespace Held
def chain : Chain := chainOf 1700000000
  [creatorA, ⟨key 2, program, 2394240, curveData 1 30000000000 1073000000000000 0 0 1800000000 1900000000 0 0 0 0 0, false⟩, mintA,
    vaultA 1000000000000000, coinsA]
def state : State := start choices

theorem good : Good state := good_start (by constructor <;> decide)

theorem shows_it : Shows chain program (key 2) 2394240 state :=
  ⟨by decide, fun a h => by cases h; constructor <;> decide, _, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    _, rfl, by decide, by decide⟩

def data : ByteArray := heldData 1000000000 34000000000000

theorem honest : HonestHeld chain (key 2) (key 9) [key 9] data 1000000000 34000000000000 state where
  sizes := by decide
  once := by decide
  live := fun k a h => (by decide : ∀ a ∈ _, ChainAcct.lamports a ≠ 0) a (mem_of h)
  itsCreator := by decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  limit := by decide
  date := by decide
  early := by decide
  untouched := rfl
  something := by decide
  left := by decide
  price := by decide
  wallet := ⟨rfl, by decide, rfl⟩
  funds := by decide
  curvePlain := rfl
  room := by decide

/-- So this purchase is accepted: the creator has 1 SOL less, and 34,277,831.558567 coins wait. -/
theorem accepted : ∃ c' t, executeChainTxn chain program Promises.Program.entrypoint (heldAccounts (key 9) (key 2)) [key 9] data = c' ∧ c' ≠ chain ∧
    Shows c' program (key 2) 2394240 t ∧ t.held = 34277831558567 ∧ (c'.acctOrEmpty (key 9)).lamports.toNat = 4000000000 := by
  obtain ⟨c', t, run, changed, _, held, _, _, sh, pay, _⟩ := held_accepted honest good shows_it
  have pay : _ + 1000000000 = 5000000000 := pay
  exact ⟨c', t, run, changed, sh, held.trans (by decide), by omega⟩
end Held

/-! ## Half of them come out at half time -/

namespace Release
def chain : Chain := chainOf 1850000000
  [creatorA, ⟨key 2, program, 1002394240, curveData 1 30990000000 1038722168441433 8000000 2000000 1800000000 1900000000 34277831558567 0 0 0 0, false⟩,
    mintA, vaultA 1000000000000000, coinsA]
def state : State := ⟨choices, false, 30990000000, 1038722168441433, 8000000, 2000000, 34277831558567, 0, 1000000000, 1000000000000000⟩

/-- This is the state that the purchase above leaves. -/
theorem follows : step Held.state (.buyHeld 1700000000 1000000000) = some state := rfl

theorem good : Good state := good_step Held.good follows

theorem shows_it : Shows chain program (key 2) 2394240 state :=
  ⟨by decide, fun a h => by cases h; constructor <;> decide, _, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    _, rfl, by decide, by decide⟩

theorem token {k : Pubkey} {a : ChainAcct} (h : chain.accts k = some a) (t : Holds (key 3) a) :
    (k = key 4 ∧ a = vaultA 1000000000000000) ∨ (k = key 5 ∧ a = coinsA) := by
  have e := chain.keysConsistent _ _ h
  have t := t.2.1
  have m := mem_of h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl
  · exact absurd t (by decide)
  · exact absurd t (by decide)
  · exact absurd t (by decide)
  · exact Or.inl ⟨e.symm, rfl⟩
  · exact Or.inr ⟨e.symm, rfl⟩

theorem coin : CoinFacts chain (key 3) := by
  constructor
  · intro k₁ k₂ a₁ a₂ ne h₁ h₂ t₁ t₂
    rcases token h₁ t₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases token h₂ t₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl ne
    · decide
    · decide
    · exact absurd rfl ne
  · intro k a h t
    rcases token h t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- the creator asks for every coin that the dates have set free: half of them -/
def data : ByteArray := releaseData 17138915779283

theorem honest : HonestRelease chain program (key 2) authority (key 3) (key 4) (key 9) (key 5) true [key 9] data 17138915779283 255 state where
  sizes := by decide
  once := by decide
  live := fun k a h => (by decide : ∀ a ∈ _, ChainAcct.lamports a ≠ 0) a (mem_of h)
  itsCreator := by decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  pos := by decide
  due := by decide
  date := by decide
  itsMint := by decide
  itsVault := by decide
  itsBump := by decide
  derived := by decide +kernel
  offCurve := by unfold ConcreteIsOffCurvePda; decide +kernel
  mintOwner := by decide
  mintSize := by decide
  mintInit := by decide
  mintDecimals := by decide
  vaultOk := ⟨vaultA 1000000000000000, ⟨rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩, by decide, by decide⟩
  coinsOk := ⟨coinsA, rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩

/-- So this release is accepted, and the creator has 17,138,915.779283 coins. One more of the smallest parts is not free yet. -/
theorem accepted : (∃ c', executeChainTxn chain program Promises.Program.entrypoint
      (releaseAccounts true (key 9) (key 2) authority (key 3) (key 4) (key 5)) [key 9] data = c' ∧ c' ≠ chain ∧
      (c'.acctOrEmpty (key 5)).splAmount.toNat = 17138915779283) ∧
    step state (.release 1850000000 17138915779284) = none := by
  obtain ⟨c', _, run, changed, _, _, _, _, more, _⟩ := release_accepted honest good shows_it coin
  exact ⟨⟨c', run, changed, more.trans (by decide)⟩, by decide⟩
end Release

/-! ## A patient creator is paid one day after the good moment, and the platform at any time -/

namespace Payout
/-- the platform's wallet, with 1 SOL -/
def padA : ChainAcct := ⟨padKey, key 0, 1000000000, bytes [], false⟩
/-- the pool holds 85.016377631 SOL and 206,873,185.568035 coins; the price has been high enough since 1850000000 -/
def chain : Chain := chainOf 1850086400
  [creatorA, ⟨key 2, program, 85028771871, curveData 0 85016377631 206873185568035 8000000 2000000 0 0 0 1 115016377631 279873185568035 1850000000, false⟩,
    vaultA 206873185568035, padA]
def state : State := ⟨⟨100, .curve, 0, 0, 30000000000⟩, true, 85016377631, 206873185568035, 8000000, 2000000, 0, 0, 85026377631, 206873185568035⟩
def note : Mark := ⟨true, 115016377631, 279873185568035, 1850000000⟩

theorem good : Good state := by
  constructor
  · constructor <;> decide
  all_goals decide

theorem shows_it : Shows chain program (key 2) 2394240 state :=
  ⟨by decide, fun a h => by cases h; constructor <;> decide, _, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    _, rfl, by decide, by decide⟩

theorem notes : Notes chain (key 2) note := fun a h => by cases h; constructor <;> decide

theorem lives (k : Pubkey) (a : ChainAcct) (h : chain.accts k = some a) : a.lamports ≠ 0 :=
  (by decide : ∀ a ∈ _, ChainAcct.lamports a ≠ 0) a (mem_of h)

/-- So the patient creator gets the 0.008 SOL that wait, without anybody's signature. One second earlier it was too early. -/
theorem accepted : (∃ c', executeChainTxn chain program Promises.Program.entrypoint (payoutAccounts (key 2) (key 9)) [] claimCreatorData = c' ∧
      c' ≠ chain ∧ (c'.acctOrEmpty (key 9)).lamports.toNat = 5008000000) ∧ ¬ note.Pays true 1850086399 := by
  obtain ⟨c', _, run, changed, _, _, _, _, _, paid, _⟩ := claimCreator_accepted (k := key 2) (to := key 9)
    ⟨by decide, by decide, lives, by decide⟩ [] good shows_it (by decide) notes (by decide)
  exact ⟨⟨c', run, changed (by decide), paid.trans (by decide)⟩, by decide⟩

/-- And the platform gets its 0.002 SOL. -/
theorem pad_accepted : ∃ c', executeChainTxn chain program Promises.Program.entrypoint (payoutAccounts (key 2) padKey) [] claimPadData = c' ∧
    c' ≠ chain ∧ (c'.acctOrEmpty padKey).lamports.toNat = 1002000000 := by
  obtain ⟨c', _, run, changed, _, _, _, _, _, paid, _⟩ := claimPad_accepted (k := key 2)
    ⟨by decide, by decide, lives, by decide⟩ [] good shows_it
  exact ⟨c', run, changed (by decide), paid.trans (by decide)⟩
end Payout
end Promises.Whole.MoreExample
