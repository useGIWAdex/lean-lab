/- An honest buy exists: one concrete chain on which every hypothesis of `buy_accepted` holds. It is the first buy of a new coin. -/
import Promises.Whole.AcceptBuy
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole.BuyExample
open Promises.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
/-- a coin account of 165 bytes: mint, owner, amount, no delegate, state 1 -/
def coinData (owner : Pubkey) (amount : UInt64) : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56)
/-- the address derived from "curv", the curve account 2 and the bump 255 -/
def authority : Pubkey := ⟨8363971405497777415, 17626254651587591977, 17349097265431166257, 10845060874768162863⟩
/-- the curve of a new coin that grows into a pool: in use, the bump, coin 3, vault 4, creator 9, the two numbers the price starts at,
and the choices: a fee of 1 %, no locked coins, 30 SOL to start with -/
def curveData : ByteArray :=
  bytes ([1, 255, 1, 1] ++ zeros 4 ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 9) ++ u64ToLeBytes 30000000000 ++
    u64ToLeBytes 1073000000000000 ++ zeros 16 ++ u64ToLeBytes 100 ++ zeros 32 ++ u64ToLeBytes 30000000000 ++ zeros 32)
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)

def program : Pubkey := key 77
def buyerA : ChainAcct := ⟨key 1, key 0, 5000000000, bytes [], false⟩
def curveA : ChainAcct := ⟨key 2, program, 2394240, curveData, false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, coinData authority 1000000000000000, false⟩
def coinsA : ChainAcct := ⟨key 5, splTokenProgId, 2039280, coinData (key 1) 0, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some buyerA else if k = key 2 then some curveA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else if k = key 5 then some coinsA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = buyerA) ∨ (k = key 2 ∧ a = curveA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = coinsA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

def choices : Choices := ⟨100, .curve, 0, 0, 30000000000⟩

def state : State := start choices

theorem good : Good state := good_start (by constructor <;> decide)

theorem shows_it : Shows chain program (key 2) 2394240 state :=
  ⟨by decide, fun a h => by cases h; constructor <;> decide, curveA, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, vaultA, by decide, by decide, by decide⟩

theorem token {k : Pubkey} {a : ChainAcct} (h : find k = some a) (t : Holds (key 3) a) :
    (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = coinsA) := by
  have t := t.2.1
  rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h | h
  · exact absurd t (by decide)
  · exact absurd t (by decide)
  · exact absurd t (by decide)
  · exact Or.inl h
  · exact Or.inr h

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

/-- the buyer pays 1 SOL for at least 34,000,000 coins -/
def data : ByteArray := buyData 1000000000 34000000000000

theorem honest : HonestBuy chain program (key 2) authority (key 3) (key 4) (key 1) (key 5) [key 1] data 1000000000 34000000000000 255 state where
  sizes := by decide
  once := by decide
  live := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  limit := by decide
  something := by decide
  left := by decide
  price := by decide
  wallet := ⟨rfl, by decide, rfl⟩
  funds := by decide
  curvePlain := rfl
  itsMint := by decide
  itsVault := by decide
  itsBump := by decide
  derived := by decide +kernel
  offCurve := by unfold ConcreteIsOffCurvePda; decide +kernel
  mintOwner := by decide
  mintSize := by decide
  mintInit := by decide
  mintDecimals := by decide
  vaultOk := ⟨vaultA, ⟨rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩, by decide, by decide⟩
  coinsOk := ⟨coinsA, rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩
  room := by decide

/-- So this buy is accepted: the buyer has 1 SOL less and 34,277,831.558567 coins more. -/
theorem accepted : ∃ c', executeChainTxn chain program Promises.Program.entrypoint
      (buyAccounts (key 1) (key 2) authority (key 3) (key 4) (key 5)) [key 1] data = c' ∧
    (c'.acctOrEmpty (key 1)).lamports.toNat = 4000000000 ∧ (c'.acctOrEmpty (key 5)).splAmount.toNat = 34277831558567 := by
  obtain ⟨c', _, run, _, _, _, _, _, pay, more, _⟩ := buy_accepted honest good shows_it coin
  have pay : _ + 1000000000 = 5000000000 := pay
  exact ⟨c', run, by omega, more.trans (by decide)⟩

/-- The smallest payment that buys anything on a new coin is 1 lamport: it buys 0.035766 coins. -/
theorem smallest : buyCoins state 1 = 35766 ∧ buyCoins state 0 = 0 := by decide

/-- A buy that asks for more coins than the curve still sells is refused as a whole, not filled in part. On a new coin 86.238731400
SOL is still accepted by the rules, and one lamport more is not. -/
theorem most : (step state (.buy 86238731400)).isSome = true ∧ step state (.buy 86238731401) = none := by decide

end Promises.Whole.BuyExample
