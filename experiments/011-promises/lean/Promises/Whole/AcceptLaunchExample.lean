/- An honest launch exists: one concrete chain on which every hypothesis of `launch_accepted` holds. -/
import Promises.Whole.AcceptLaunch
open LeanSVM LeanSVM.Verify Promises.Rules
namespace Promises.Whole.LaunchExample
open Promises.Whole
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def program : Pubkey := key 77
/-- the address derived from "curv", the curve account 2 and the bump 255 -/
def authority : Pubkey := ⟨8363971405497777415, 17626254651587591977, 17349097265431166257, 10845060874768162863⟩
/-- the coin: 1,000,000,000 coins with 6 decimals, nobody can make more or freeze -/
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)
/-- the vault: coin 3, the authority, all coins, no delegate, state 1 -/
def vaultData : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes authority ++ u64ToLeBytes 1000000000000000 ++ zeros 36 ++ [1] ++ zeros 56)

def creatorA : ChainAcct := ⟨key 1, key 0, 5000000000, bytes [], false⟩
def curveA : ChainAcct := ⟨key 2, program, 2394240, bytes (zeros 216), false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, vaultData, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some creatorA else if k = key 2 then some curveA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = creatorA) ∨ (k = key 2 ∧ a = curveA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- a coin that leaves its curve when the moment comes: a fee of 1 %, 30 SOL to start with, and a patient creator -/
def data : ByteArray := launchData 255 1 100 0 0 30000000000 1
def choices : Choices := ⟨100, .curve, 0, 0, 30000000000⟩
theorem choices_ok : picked data = choices := (launchData_ok ..).2.2.2.1

theorem honest : HonestLaunch chain program (key 2) authority (key 3) (key 4) (key 1) [key 1, key 2] data 255 where
  sizes := by decide
  once := by decide
  live := fun k a h => by
    rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  signed := by decide
  size := by decide
  opcode := by decide
  itsBump := by decide
  way := by decide
  fair := by rw [choices_ok]; constructor <;> decide
  dates := by rw [choices_ok]; decide
  patience := by decide
  curveNew := ⟨rfl, by decide, by decide⟩
  mintOwner := by decide
  mintSize := by decide
  noMore := by decide
  all := by decide
  mintDecimals := by decide
  mintInit := by decide
  noFreeze := by decide
  vaultHolds := ⟨rfl, by decide, by decide⟩
  vaultFull := by decide
  vaultOpen := by decide
  vaultAlone := by decide
  vaultOwner := by decide
  derived := by decide +kernel
  offCurve := by unfold ConcreteIsOffCurvePda; decide +kernel

/-- So this launch is accepted, and the curve starts at the rules' first state with its own 2,394,240 lamports as deposit. -/
theorem accepted : ∃ c', executeChainTxn chain program Promises.Program.entrypoint (launchAccounts (key 1) (key 2) (key 3) (key 4))
      [key 1, key 2] data = c' ∧ Shows c' program (key 2) 2394240 (start choices) := by
  obtain ⟨c', run, _, sh, _⟩ := launch_accepted honest
  rw [choices_ok] at sh
  exact ⟨c', run, sh⟩

end Promises.Whole.LaunchExample
