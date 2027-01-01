/- The hypotheses of `unlock_accepted` can all hold together: one concrete chain with a Token-2022 coin that keeps its name
in the mint, as pump.fun's do, a receiver at the usual address of a wallet, and a stand-in for the token program. -/
import Lock15.Accept
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.DslSplForward
namespace Lock15.Example
open Lock15 Lock15.Program
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- A stand-in for the token programs: it moves the coins and looks at nothing else. It is not the real program. It shows
that `HonestTransfersWork` asks nothing impossible. -/
def mover : VerifyCpiHandler := fun mem inv =>
  match inv.infos with
  | s :: _ :: d :: _ =>
    let amount := memReadU64 mem (inv.dataPtr + 1)
    (0, memWriteU64 (memWriteU64 mem (s.dataPtr + 64) (memReadU64 mem (s.dataPtr + 64) - amount)) (d.dataPtr + 64)
      (memReadU64 mem (d.dataPtr + 64) + amount))
  | _ => (1, mem)

theorem mover_works : HonestTransfersWork mover := by
  intro s tokenAt sourceAt mintAt destAt authAt token source mint dest auth S M R U amount decimals hc geom _ _ hS _ hR two H
  intro u buf signersPtr entries views sgCount L inv _ _ above _ _ _ _ _ _ hData _ hInfos _ _ hAmt _ _ _ _
  have hS' := geom.srcSpan
  have hR' := geom.dstSpan
  have grow : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have e1 : (AccountView.dataPtr sourceAt + 64).toNat = (AccountView.dataPtr sourceAt).toNat + 64 := SplTokenSpecs.ptr_add 64 64 (by omega)
  have e2 : (AccountView.dataPtr destAt + 64).toNat = (AccountView.dataPtr destAt).toNat + 64 := SplTokenSpecs.ptr_add 64 64 (by omega)
  have d1 : (AccountView.dataPtr sourceAt).toNat = sourceAt.toNat + 88 := SplTokenSpecs.ptr_add 88 88 (by have := geom.srcOk.2; omega)
  have d2 : (AccountView.dataPtr destAt).toNat = destAt.toNat + 88 := SplTokenSpecs.ptr_add 88 88 (by have := geom.dstOk.2; omega)
  have lo1 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr sourceAt).toNat := by have h : _ ≤ sourceAt.toNat := geom.srcOk.1; omega
  have lo2 : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr destAt).toNat := by have h : _ ≤ destAt.toNat := geom.dstOk.1; omega
  have word (p : UInt64) (lo : ACC_MEM_LO.toNat ≤ p.toNat) (fit : p.toNat + 8 ≤ 2 ^ 64) : memReadU64 u.mem p = s.readU64 p :=
    word_same (s := s) (t := u) fit fun x a _ => above x (by omega)
  have b1 := word (AccountView.dataPtr sourceAt + 64) (by omega) (by omega)
  have b2 := word (AccountView.dataPtr destAt + 64) (by omega) (by omega)
  have a1 : memReadU64 u.mem (inv.dataPtr + 1) = amount := by
    rw [hData, UInt64.add_assoc]; exact hAmt
  have run : s.cpiHandler u.mem inv = (0, memWriteU64 (memWriteU64 u.mem (AccountView.dataPtr sourceAt + 64)
      (splBalance s sourceAt - amount)) (AccountView.dataPtr destAt + 64) (splBalance s destAt + amount)) := by
    rw [hc]
    unfold mover
    rw [hInfos]
    simp only [views, expectedCpiInfosList, expectedCpiInfo, a1, b1, b2]
    rfl
  refine ⟨_, run, ?_, memReadU64_writeU64_same .., fun x n1 n2 => ?_⟩
  · rw [memReadU64_writeU64_disjoint _ (AccountView.dataPtr destAt + 64) (AccountView.dataPtr sourceAt + 64) _ (by omega) (by omega)
      (by unfold spansDisjoint; have e8 : (8 : UInt64).toNat = 8 := rfl; omega), memReadU64_writeU64_same]
  · have e8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpanNat at n1 n2
    rw [memWriteU64_outside _ (AccountView.dataPtr destAt + 64) x _ (by omega) (by unfold inSpan; omega),
      memWriteU64_outside _ (AccountView.dataPtr sourceAt + 64) x _ (by omega) (by unfold inSpan; omega)]

def key (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩
def zeros (n : Nat) : List UInt8 := List.replicate n 0
def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩
def program : Pubkey := key 77
/-- the address derived from "lock", the account 1 and the bump 253 -/
def authority : Pubkey := ⟨8199408181032043511, 4994785055188918497, 5780040929506109118, 9806487524523511103⟩
/-- lock: vault 4, coin 3, owner 2 -/
def terms : Terms := { vault := key 4, mint := key 3, owner := key 2, authority := authority, bump := 253 }
/-- in use, the bump, coin 3, vault 4, owner 2, opens at 2000 -/
def lockData : ByteArray :=
  bytes ([1, 253, 0, 0, 0, 0, 0, 0] ++ pubkeyToBytes (key 3) ++ pubkeyToBytes (key 4) ++ pubkeyToBytes (key 2) ++ u64ToLeBytes 2000)
/-- a coin account of 165 bytes: coin 3, owner, amount, no delegate, state 1 -/
def coinList (owner : Pubkey) (amount : UInt64) : List UInt8 :=
  pubkeyToBytes (key 3) ++ pubkeyToBytes owner ++ u64ToLeBytes amount ++ zeros 36 ++ [1] ++ zeros 56
/-- a coin with 6 decimals and no authorities, a metadata pointer (type 18) and a short metadata entry (type 19) -/
def mintData : ByteArray :=
  bytes (zeros 36 ++ u64ToLeBytes 1000000000000000 ++ [6, 1] ++ zeros 36 ++ zeros 83 ++ [1] ++ [18, 0, 64, 0] ++ zeros 64 ++ [19, 0, 8, 0] ++ zeros 8)

def lockA : ChainAcct := ⟨key 1, program, 2000000, lockData, false⟩
def ownerA : ChainAcct := ⟨key 2, key 0, 5000000000, bytes [], false⟩
def mintA : ChainAcct := ⟨key 3, splToken2022ProgId, 3000000, mintData, false⟩
def vaultA : ChainAcct := ⟨key 4, splToken2022ProgId, 2039280, bytes (coinList authority 1000000000), false⟩
/-- 170 bytes, with the mark that the owner can't change -/
def toA : ChainAcct := ⟨key 5, splToken2022ProgId, 2074080, bytes (coinList (key 2) 7 ++ [2, 7, 0, 0, 0]), false⟩

def find (k : Pubkey) : Option ChainAcct :=
  if k = key 1 then some lockA else if k = key 2 then some ownerA else if k = key 3 then some mintA
  else if k = key 4 then some vaultA else if k = key 5 then some toA else none

theorem find_cases {k : Pubkey} {a : ChainAcct} (h : find k = some a) :
    (k = key 1 ∧ a = lockA) ∨ (k = key 2 ∧ a = ownerA) ∨ (k = key 3 ∧ a = mintA) ∨ (k = key 4 ∧ a = vaultA) ∨ (k = key 5 ∧ a = toA) := by
  unfold find at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; simp_all)

/-- The clock shows 2000, the very second of the date. -/
def chain : Chain where
  accts := find
  keysConsistent := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  unixTimestamp := 2000

theorem locked : Locked chain program (key 1) terms 2000 vaultA where
  lock := ⟨lockA, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  vault := ⟨rfl, by decide⟩
  token := .inr rfl
  coin := by decide
  ours := by decide
  derived := by decide +kernel
  noDelegate := by decide
  inUse := by decide
  noCloser := by decide

def data : ByteArray := bytes [1]

theorem allowed : OnlyAllowed mintData 166 :=
  .next (by decide) (by decide) (by decide) (.next (by decide) (by decide) (by decide) (.short (by decide)))

theorem blank : ∀ o, o < 165 → 82 ≤ o → byteArrayRead mintData o = 0 := by decide

theorem honest : HonestUnlock chain program (key 1) (key 5) splToken2022ProgId terms 2000 [key 2] data vaultA mintA toA where
  sizes := by decide
  once := by decide
  live := fun k a h => by rcases find_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  signed := by decide
  size := by decide
  opcode := by decide
  due := by decide
  clock := by decide
  mintHere := rfl
  toHere := rfl
  honest := {
    program := Or.inr rfl
    source := ⟨rfl, by decide, by decide, by decide, by decide, .inl (by decide), .inl (by decide), rfl⟩
    sourceSize := by decide
    dest := ⟨rfl, .inr (by decide), by decide, by decide, by decide, .inl (by decide), .inl (by decide), rfl⟩
    mintOwner := rfl
    mint := ⟨.inl (by decide), ⟨by decide, by decide, .inr ⟨by decide, by decide, by decide, allowed⟩⟩, fun h => absurd h (by decide),
      fun o low high _ => blank o high low⟩
    decimals := rfl
    authority := by decide
    single := by decide
    noDelegate := by decide
    enough := Nat.le_refl _
    room := by decide }
  offCurve := by unfold ConcreteIsOffCurvePda; decide +kernel

/-- So it is accepted, and the receiver has all the coins. -/
theorem accepted : ∃ c' r', executeChainTxnWithCpi chain program entrypoint
      (unlockAccounts (key 1) (key 2) (key 3) (key 4) (key 5) authority splToken2022ProgId) [key 2] data mover = c' ∧
    c'.accts (key 5) = some r' ∧ r'.splAmount.toNat = 1000000007 := by
  obtain ⟨c', _, r', run, _, _, there, more, _⟩ := unlock_accepted mover_works locked honest
  exact ⟨c', r', run, there, more.trans (by decide)⟩

end Lock15.Example
