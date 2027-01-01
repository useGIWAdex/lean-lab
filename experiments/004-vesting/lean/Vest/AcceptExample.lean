/- An honest withdrawal exists: one concrete chain on which every hypothesis of `withdraw_accepted` holds. -/
import Vest.Accept
open LeanSVM LeanSVM.Verify
namespace Vest.Example
open Vest
set_option maxRecDepth 20000

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def program : Pubkey := key 77
/-- the address derived from "vest", the account 1 and the bump 248 -/
def authority : Pubkey := ⟨10159899430768931643, 2763189455156722542, 8826933042568235145, 13155699864187476462⟩
/-- in use, the bump, coin 3, vault 4, owner 2, from 1000 to 2000, 1,000 coins, none taken -/
def bookData : ByteArray :=
  bytes ([1, 248, 0, 0, 0, 0, 0, 0] ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 2) ++
    u64ToLeBytes 1000 ++ u64ToLeBytes 2000 ++ u64ToLeBytes 1000000000 ++ u64ToLeBytes 0)
/-- a coin account of 165 bytes: coin 3, owner, amount, no delegate, state 1 -/
def coinData (owner : Pubkey) (amount : UInt64) : ByteArray :=
  bytes (pubkeyToBytes (key 3) ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56)
/-- a coin with 6 decimals -/
def mintData : ByteArray := bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36)

def bookA : ChainAcct := ⟨key 1, program, 2000000, bookData, false⟩
def ownerA : ChainAcct := ⟨key 2, key 0, 5000000000, bytes [], false⟩
def mintA : ChainAcct := ⟨key 3, splTokenProgId, 1461600, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splTokenProgId, 2039280, coinData authority 1000000000, false⟩
def toA : ChainAcct := ⟨key 5, splTokenProgId, 2039280, coinData (key 2) 7, false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some bookA else if k = key 2 then some ownerA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else if k = key 5 then some toA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = bookA) ∨ (k = key 2 ∧ a = ownerA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = toA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

/-- The clock shows 1500: half of the time has passed. -/
def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unixTimestamp := 1500

def book : Book := ⟨1000, 2000, 1000000000, 0, key 2, key 4⟩
theorem vesting : Vesting chain program (key 1) book authority vaultA :=
  ⟨⟨bookA, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩, ⟨rfl, by decide⟩,
    ⟨by decide, by decide, by decide⟩, by decide⟩

/-- the owner takes everything that has come free: half -/
def data : ByteArray := bytes ([1] ++ u64ToLeBytes 500000000)

theorem honest : HonestWithdrawal chain program (key 1) (key 3) (key 5) authority book 248 [key 2] data 500000000 vaultA toA where
  sizes := by decide
  once := by decide
  live := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  signed := by decide
  size := by decide
  opcode := by decide
  amount := by decide
  pos := by decide
  real := by decide
  late := by decide
  clock := by decide
  free := by decide
  itsMint := by decide
  mintOwner := by decide
  mintSize := by decide
  mintInit := by decide
  vaultOk := ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl⟩
  toOk := ⟨rfl, rfl, by decide, by decide, by decide, by decide, rfl⟩
  room := by decide
  itsBump := by decide
  derived := by decide +kernel
  offCurve := by unfold ConcreteIsOffCurvePda; decide +kernel

/-- So it is accepted, and the receiver has the coins. -/
theorem accepted : ∃ c', executeChainTxn chain program Vest.Program.entrypoint
      (withdrawAccounts (key 1) (key 2) (key 3) (key 4) (key 5) authority) [key 2] data = c' ∧
    (c'.acctOrEmpty (key 5)).splAmount.toNat = 500000007 := by
  obtain ⟨c', _, _, run, _, _, _, more, _⟩ := withdraw_accepted vesting honest
  exact ⟨c', run, more.trans (by decide)⟩

end Vest.Example
