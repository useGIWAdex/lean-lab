/- An honest sale exists: one concrete chain on which every hypothesis of `sell_accepted` holds. -/
import Pool.Whole.Accept
open LeanSVM LeanSVM.Verify Pool.Rules
namespace Pool.Whole.Example
open Pool.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
/-- a coin account of 165 bytes: mint, owner, amount, no delegate, state 1 -/
def coinData (owner : UInt64) (amount : UInt64) : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes (key owner) ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56)
/-- the pool of `Bridge.everybody_at_once`, just opened: 85.016377631 SOL and 206,873,185.568035 coins -/
def poolData : ByteArray :=
  bytes ([1] ++ zeros 7 ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 9) ++ u64ToLeBytes 85016377631 ++
    u64ToLeBytes 206873185568035 ++ zeros 16)
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)

def program : Pubkey := key 77
def sellerA : ChainAcct := ⟨key 1, key 0, 5000000000, bytes [], false⟩
def poolA : ChainAcct := ⟨key 2, program, 85018215071, poolData, false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, coinData 8 206873185568035, false⟩
def coinsA : ChainAcct := ⟨key 5, splTokenProgId, 2039280, coinData 1 793126814431965, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some sellerA else if k = key 2 then some poolA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else if k = key 5 then some coinsA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = sellerA) ∨ (k = key 2 ∧ a = poolA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = coinsA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

def state : State := opened 85016377631 206873185568035

theorem good : Good state := by constructor <;> decide

theorem shows_it : Shows chain program (key 2) 1837440 state :=
  ⟨by decide, poolA, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, vaultA, by decide, by decide, by decide⟩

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

/-- the seller sells all 793,126,814.431965 coins that are in wallets, for at least 66.75 SOL -/
def data : ByteArray := saleData 793126814431965 66750000000

theorem honest : HonestSale chain (key 2) (key 3) (key 4) (key 1) (key 5) [key 1] data 793126814431965 66750000000 state where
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

/-- So this sale is accepted, and the seller gets 66.754481078 SOL: 67.428768765 less the fee of 1 %. -/
theorem accepted : ∃ c', executeChainTxn chain program Pool.Program.entrypoint (saleAccounts (key 1) (key 2) (key 3) (key 4) (key 5)) [key 1] data = c' ∧
    (c'.acctOrEmpty (key 1)).lamports.toNat = 5000000000 + 66754481078 := by
  obtain ⟨c', _, run, _, _, _, _, pay, _⟩ := sell_accepted honest good shows_it coin
  exact ⟨c', run, pay.trans (by decide)⟩

end Pool.Whole.Example
