/- The whole bank, take, set and create instructions: who asked for them and what they can change. -/
import Vault.CallTake
import Vault.RunSwap
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI
namespace Vault
open Vault.Program
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem span_at {a x o : UInt64} {n T : Nat} (top : a.toNat + T < 2 ^ 64) (le : o.toNat + n ≤ T) (h : SymExec.WSpan (a + o) n x) :
    a.toNat + o.toNat ≤ x.toNat ∧ x.toNat < a.toNat + o.toNat + n := by
  have e : (a + o).toNat = a.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  omega

theorem or_zero {a b : UInt64} (h : a ||| b = 0) : a = 0 ∧ b = 0 := UInt64.or_eq_zero_iff.mp h

theorem key_zero {s : SvmState} {k : Ptr} (h : s.readU64 (k + 0) ||| s.readU64 (k + 8) ||| s.readU64 (k + 16) ||| s.readU64 (k + 24) = 0) :
    readPubkey s k = systemProgId := by
  obtain ⟨h, d⟩ := or_zero h
  obtain ⟨h, c⟩ := or_zero h
  obtain ⟨a, b⟩ := or_zero h
  rw [show k + 0 = k from UInt64.add_zero k] at a
  unfold readPubkey systemProgId Pubkey.zero
  rw [a, b, c, d]

/-- (as in the lock) -/
theorem create_sp {a b c d rc : UInt64} {s u : SvmState} (h : createProgramAddress a b c d s = .ok rc u) : u.stackSp = s.stackSp := by
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

theorem bank_run {v p ix n : Ptr} {s t : SvmState} (run : bank v p ix n s = .ok () t) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (link : s.linkedCalleeProgs = []) :
    ∃ till who sys : Ptr,
      (AccountView.nextCursor v s = .ok till s ∧ AccountView.nextCursor till s = .ok who s ∧ AccountView.nextCursor who s = .ok sys s) ∧
      readPubkey s (AccountView.dataPtr v + oTill) = readPubkey s (AccountView.keyPtr till) ∧
      readPubkey s (AccountView.ownerPtr till) ≠ readPubkey s p ∧
      s.readU8 (who + ABI.accIsSignerOffset) ≠ 0 ∧
      (readPubkey s (AccountView.dataPtr v + oOwner) = readPubkey s (AccountView.keyPtr who) ∨
        readPubkey s (AccountView.dataPtr v + oTrader) = readPubkey s (AccountView.keyPtr who)) ∧
      (s.readU64 (v + ABI.accLamportsOffset)).toNat + (s.readU64 (ix + 1)).toNat < 2 ^ 64 ∧
      t.readU64 (v + ABI.accLamportsOffset) = s.readU64 (v + ABI.accLamportsOffset) + s.readU64 (ix + 1) ∧
      (Fits s till → Fits s v → ACC_MEM_LO.toNat ≤ (AccountView.keyPtr sys).toNat ∧ (AccountView.keyPtr sys).toNat + 32 ≤ 2 ^ 64 →
        readPubkey s p ≠ systemProgId →
        ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ Near s till x → ¬ (v.toNat + 72 ≤ x.toNat ∧ x.toNat < v.toNat + 80) → t.mem x = s.mem x) := by
  unfold bank requireVault requireKept requireForeign checkSystemProg at run
  svm_symexec run
  obtain ⟨_, u, call, rest⟩ := (bind_ok_iff ..).mp run
  svm_symexec rest
  refine ⟨till, who, sys, ⟨hcursor, hcursor_1, hcursor_2⟩, hreq_4, hreq_5, hreq_6, hreq_7, hadd, by rw [show t = u by assumption]; assumption, ?_⟩
  intro f1 f2 at_ ns x hx n1 n2
  have e : t = u := by assumption
  rw [e]
  refine bankCall_far call (by omega) top link (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption) at_ ?_ x hx n1 n2
  refine Bool.eq_false_iff.mpr fun yes => ns ?_
  have e := (memEq32_iff_readPubkey s _ _).mp yes
  rw [← hreq_1, e]
  exact key_zero hreq_8

theorem take_run {v p ix n : Ptr} {s t : SvmState} (run : take v p ix n s = .ok () t) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ owner mint coins dest till tok : Ptr,
      (AccountView.nextCursor v s = .ok owner s ∧ AccountView.nextCursor owner s = .ok mint s ∧ AccountView.nextCursor mint s = .ok coins s ∧
        AccountView.nextCursor coins s = .ok dest s ∧ AccountView.nextCursor dest s = .ok till s ∧ AccountView.nextCursor till s = .ok tok s) ∧
      (readPubkey s (AccountView.dataPtr v + oOwner) = readPubkey s (AccountView.keyPtr owner) ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0) ∧
      (∀ a ∈ [coins, mint, dest, till], readPubkey s (AccountView.ownerPtr a) ≠ readPubkey s p) ∧
      ((∀ a ∈ [coins, mint, dest, till], Fits s a) → ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
        (∀ a ∈ [coins, mint, dest, till], ¬ Near s a x) → t.mem x = s.mem x) := by
  unfold take requireVault requireKept requireForeign requireTokenOwned checkTokenProg at run
  svm_symexec run
  refine ⟨owner, mint, coins, dest, till, tok, ⟨hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5⟩, ⟨hreq_4, hreq_5⟩, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h <;> subst h <;> assumption
  · exact fun fits => takeCall_far run (by omega) top fits

theorem set_run {v p ix n : Ptr} {s t : SvmState} (run : Program.set v p ix n s = .ok () t) :
    ∃ owner : Ptr, AccountView.nextCursor v s = .ok owner s ∧
      readPubkey s (AccountView.dataPtr v + oOwner) = readPubkey s (AccountView.keyPtr owner) ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU8 (v + ABI.accIsWritableOffset) ≠ 0 ∧
      (v.toNat + 256 < 2 ^ 64 → ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → ¬ (v.toNat + 128 ≤ x.toNat ∧ x.toNat < v.toNat + 160) →
        ¬ (v.toNat + 224 ≤ x.toNat ∧ x.toNat < v.toNat + 240) → t.mem x = s.mem x) := by
  unfold Program.set requireVault requireKept at run
  svm_symexec run
  refine ⟨owner, hcursor, hreq_5, hreq_6, hreq_4, ?_⟩
  intro fit x hx n1 n2
  refine hframe.mem x ?_
  have e88 : (AccountView.dataPtr v + oTrader) = v + 128 := UInt64.add_assoc ..
  rw [e88]
  rintro (h | (h | h) | h)
  · omega
  · have := span_at (T := 256) fit (by decide) h; exact n1 this
  · have := span_at (T := 256) fit (by decide) h
    have e : (ABI.accDataOffset + oMax).toNat = 224 := rfl
    omega
  · have := span_at (T := 256) fit (by decide) h
    have e : (ABI.accDataOffset + oGap).toNat = 232 := rfl
    omega

theorem create_run {v p ix n : Ptr} {s t : SvmState} (run : create v p ix n s = .ok () t) (room : 2048 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    s.readU8 (v + (ABI.accDataOffset + 0)) = 0 ∧ readPubkey s (AccountView.ownerPtr v) = readPubkey s p ∧
      (v.toNat + 256 < 2 ^ 64 → ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (v.toNat + 88 ≤ x.toNat ∧ x.toNat < v.toNat + 256) → t.mem x = s.mem x) := by
  unfold create at run
  svm_symexec run
  obtain ⟨rc, u, hc, tail⟩ := (bind_ok_iff ..).mp run
  svm_symexec tail
  rename_i fr0 _
  refine ⟨hreq_3, hreq_1, ?_⟩
  intro fit x hx out
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top' : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have n56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)
  have f1 : u.mem x = s₉.mem x := WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by
    unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have f0 : s₉.mem x = s.mem x := fr0.mem x (by
    intro h
    have P : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 88 → ¬ SymExec.WSpan (buf + o) n x := fun o n le h => by
      have := span_at (T := 88) (by omega) le h
      omega
    rcases h with h | ((((((h | h) | h) | h) | h) | h) | h) | h
    · omega
    all_goals exact P _ _ (by decide) h)
  have sl : (s₉.stackSp).toNat ≤ ACC_MEM_LO.toNat := by have := fr0.spLe; omega
  have su : u.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
    rw [create_sp hc]; exact sl
  have f2 : t.mem x = u.mem x := hframe.mem x (by
    intro h
    have P : ∀ (o : UInt64) (n : Nat), 88 ≤ o.toNat → o.toNat + n ≤ 256 → ¬ SymExec.WSpan (v + o) n x := fun o n g le h => by
      have := span_at (T := 256) fit le h
      omega
    have dp : ∀ o : UInt64, AccountView.dataPtr v + o = v + (88 + o) := fun o => UInt64.add_assoc ..
    simp only [dp] at h
    rcases h with h | ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
    · omega
    all_goals exact P _ _ (by decide) (by decide) h)
  rw [f2, f1, f0]
end Vault
