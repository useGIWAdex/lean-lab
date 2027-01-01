/- An honest withdrawal exists: one concrete chain on which every hypothesis of `withdraw_accepted` holds. -/
import Vault.Accept
open LeanSVM LeanSVM.Verify
namespace Vault.Example
open Vault
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def program : Pubkey := key 77
/-- in use, owner 2, trader 3, till 4, launchpad 5, at most 1 SOL a draw, one draw an hour, 1 SOL taken out so far -/
def vaultData : ByteArray :=
  bytes ([1, 255, 0, 0, 0, 0, 0, 0] ++ pubkeyToBytes (key 2) ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 5) ++
    u64ToLeBytes 1000000000 ++ u64ToLeBytes 3600 ++ u64ToLeBytes 1798770000 ++ u64ToLeBytes 1000000000)
/-- 10 SOL and the deposit of the account -/
def vaultA : ChainAcct := ⟨key 1, program, 10002060160, vaultData, false⟩
def ownerA : ChainAcct := ⟨key 2, key 0, 5000000000, bytes [], false⟩

def find (k : Pubkey) : Option ChainAcct := if k = key 1 then some vaultA else if k = key 2 then some ownerA else none
theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) : (k = key 1 ∧ a = vaultA) ∨ (k = key 2 ∧ a = ownerA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)
def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- the owner takes all 10 SOL and leaves the deposit -/
def data : ByteArray := bytes ([1] ++ u64ToLeBytes 10000000000)

theorem vault : IsVault chain program (key 1) vaultA := ⟨rfl, rfl, by decide, by decide⟩
theorem honest : HonestWithdrawal chain (key 1) (key 2) [key 2] data 10000000000 vaultA where
  ownerSize := by decide
  apart := by decide
  live := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  itsOwner := by decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  left := by decide
  room := by decide
  count := by decide

/-- So it is accepted, and the owner has 15 SOL. -/
theorem accepted : ∃ c', executeChainTxn chain program Vault.Program.entrypoint (withdrawAccounts (key 1) (key 2)) [key 2] data = c' ∧
    (c'.acctOrEmpty (key 2)).lamports.toNat = 15000000000 := by
  obtain ⟨c', _, run, P, _⟩ := withdraw_accepted vault honest
  exact ⟨c', run, P.more.trans (by decide)⟩

end Vault.Example
