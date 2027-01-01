/- A graduation that is accepted exists: one concrete chain, a hair after the right moment. -/
import Promises.Whole.AcceptGraduate
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole.GraduateExample
open Promises.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
/-- the vault: mint, owner, amount, no delegate, state 1 -/
def vaultData : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes (key 8) ++ u64ToLeBytes 206873185568035 ++ zeros 36 ++ [1] ++ zeros 56)
/-- the curve: 115.016377631 SOL against 279,873,185.568035 coins -/
def curveData : ByteArray :=
  bytes ([1, 255, 1, 1] ++ zeros 4 ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 9) ++ u64ToLeBytes 115016377631 ++
    u64ToLeBytes 279873185568035 ++ zeros 16 ++ u64ToLeBytes 100 ++ zeros 32 ++ u64ToLeBytes 30000000000 ++ zeros 32)

def program : Pubkey := key 77
def curveA : ChainAcct := ⟨key 2, program, 85018215071, curveData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, vaultData, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 2 then some curveA else if k = key 4 then some vaultA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) : (k = key 2 ∧ a = curveA) ∨ (k = key 4 ∧ a = vaultA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

def state : State := ⟨⟨100, .curve, 0, 0, 30000000000⟩, false, 115016377631, 279873185568035, 0, 0, 0, 0, 85016377631, 206873185568035⟩

theorem good : Good state := by
  constructor
  · constructor <;> decide
  all_goals decide

theorem shows_it : Shows chain program (key 2) 1837440 state :=
  ⟨by decide, fun a h => by cases h; constructor <;> decide, curveA, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    vaultA, by decide, by decide, by decide⟩

/-- So this coin graduates, without anybody's signature, and its account has every lamport that it had. -/
theorem accepted : ∃ c', executeChainTxn chain program Promises.Program.entrypoint (graduateAccounts (key 2)) [] graduateData = c' ∧ c' ≠ chain ∧
    (c'.acctOrEmpty (key 2)).lamports = 85018215071 := by
  obtain ⟨c', _, run, changed, _, _, _, _, same, _⟩ := graduate_accepted [] good shows_it (by decide)
    (fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  exact ⟨c', run, changed, same.trans rfl⟩

end Promises.Whole.GraduateExample
