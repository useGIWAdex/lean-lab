/- An honest sale exists: one concrete chain on which every hypothesis of `sell_accepted` holds. -/
import Promises.Whole.Accept
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole.Example
open Promises.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
/-- a coin account of 165 bytes: mint, owner, amount, no delegate, state 1 -/
def coinData (owner : UInt64) (amount : UInt64) : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes (key owner) ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56)
/-- the curve after somebody bought: 31 SOL against 1,038,387,096.774194 coins -/
def curveData : ByteArray :=
  bytes ([1, 255, 1, 1] ++ zeros 4 ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 9) ++ u64ToLeBytes 31000000000 ++
    u64ToLeBytes 1038387096774194 ++ zeros 16 ++ u64ToLeBytes 100 ++ zeros 32 ++ u64ToLeBytes 30000000000 ++ zeros 32)
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)

def program : Pubkey := key 77
def sellerA : ChainAcct := ⟨key 1, key 0, 5000000000, bytes [], false⟩
def curveA : ChainAcct := ⟨key 2, program, 1001837440, curveData, false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, coinData 8 965387096774194, false⟩
def coinsA : ChainAcct := ⟨key 5, splTokenProgId, 2039280, coinData 1 34612903225806, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some sellerA else if k = key 2 then some curveA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else if k = key 5 then some coinsA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = sellerA) ∨ (k = key 2 ∧ a = curveA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = coinsA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- it pays 1 %, leaves its curve when the moment comes, and its creator holds nothing back -/
def picks : Choices := ⟨100, .curve, 0, 0, 30000000000⟩

def state : State := ⟨picks, false, 31000000000, 1038387096774194, 0, 0, 0, 0, 1000000000, 965387096774194⟩

theorem good : Good state := by
  constructor
  · constructor <;> decide
  all_goals decide

theorem shows_it : Shows chain program (key 2) 1837440 state :=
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

/-- the seller sells all 34,612,903.225806 coins for at least 0.98 SOL -/
def data : ByteArray := saleData 34612903225806 980000000

theorem honest : HonestSale chain (key 2) (key 3) (key 4) (key 1) (key 5) [key 1] data 34612903225806 980000000 state where
  sizes := by decide
  once := by decide
  live := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  limit := by decide
  pos := by decide
  whole := by decide
  price := by decide
  itsMint := by decide
  itsVault := by decide
  mintOwner := by decide
  mintSize := by decide
  mintInit := by decide
  mintDecimals := by decide
  vaultOk := ⟨vaultA, rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩
  coinsOk := ⟨coinsA, ⟨rfl, ⟨rfl, by decide, by decide⟩, by decide, rfl⟩, by decide, by decide, Or.inl (by decide)⟩
  room := by decide

/-- So this sale is accepted, and the seller gets 990,000,000 lamports more: 999,999,999 less the fee of 1 %. -/
theorem accepted : ∃ c', executeChainTxn chain program Promises.Program.entrypoint (saleAccounts (key 1) (key 2) (key 3) (key 4) (key 5)) [key 1] data = c' ∧
    (c'.acctOrEmpty (key 1)).lamports.toNat = 5000000000 + 990000000 := by
  obtain ⟨c', _, run, _, _, _, _, pay, _⟩ := sell_accepted honest good shows_it coin
  exact ⟨c', run, pay.trans (by decide)⟩

/-- A very small sale is accepted too, but it can round down to nothing: here 0.033496 coins pay 0 lamports
unless the seller asks for at least 1. -/
theorem dust : pays state 33496 = 0 ∧ 0 < pays state 33497 := by decide

end Promises.Whole.Example
