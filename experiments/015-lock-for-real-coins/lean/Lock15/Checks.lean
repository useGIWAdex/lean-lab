/- What the small checks of the program establish, from any state: the token program, the mint and its extensions, and
the vault's derived address. -/
import Lock15.Back
import LeanSVM.Verify.ConstructivePdaTransferAuto
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

/-- One of the two token programs. -/
def TokenProgram (p : Pubkey) : Prop := p = splTokenProgId ∨ p = splToken2022ProgId

/-- From byte `o` on, `d` has no other extensions than the six that the lock allows: the metadata pointer, the metadata
and the four for groups of coins. The list ends at type 0 or where no type fits. -/
inductive OnlyAllowed (d : ByteArray) : Nat → Prop
  | short {o : Nat} (h : d.size < o + 2) : OnlyAllowed d o
  | blank {o : Nat} (h : byteArrayReadU16 d o = 0) : OnlyAllowed d o
  | next {o : Nat} (low : 18 ≤ byteArrayReadU16 d o) (high : byteArrayReadU16 d o ≤ 23)
      (fits : o + 4 + (byteArrayReadU16 d (o + 2)).toNat ≤ d.size)
      (rest : OnlyAllowed d (o + 4 + (byteArrayReadU16 d (o + 2)).toNat)) : OnlyAllowed d o

theorem requireTokenProgram_run {p : Ptr} {s t : SvmState} (h : requireTokenProgram p s = .ok () t) :
    TokenProgram (readPubkey s p) ∧ t = s := by
  unfold requireTokenProgram at h
  svm_symexec h
  refine ⟨?_, by assumption⟩
  rcases hreq with ⟨⟨⟨a, b⟩, c⟩, d⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
  · left; unfold readPubkey; rw [UInt64.add_zero] at a; rw [a, b, c, d]; rfl
  · right; unfold readPubkey; rw [UInt64.add_zero] at a; rw [a, b, c, d]; rfl

theorem requireAllowed_run {d : ByteArray} {m : Ptr} {s : SvmState}
    (low : d.size + 2 ^ 20 < 2 ^ 64)
    (read : ∀ off : Nat, off + 2 ≤ d.size → s.readU16 (m + UInt64.ofNat off) = byteArrayReadU16 d off) :
    ∀ (k o : Nat), d.size - o ≤ k → o ≤ d.size → ∀ t, requireAllowed (m + UInt64.ofNat o) (UInt64.ofNat (d.size - o)) s = .ok () t →
      OnlyAllowed d o ∧ t = s := by
  intro k
  induction k with
  | zero =>
    intro o a b t h
    rw [show d.size - o = 0 by omega] at h
    unfold requireAllowed at h
    rw [ite_eq_left (by decide)] at h
    cases h
    exact ⟨.short (by omega), rfl⟩
  | succ k ih =>
    intro o a b t h
    have left : (UInt64.ofNat (d.size - o)).toNat = d.size - o := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e2 : (2 : UInt64).toNat = 2 := rfl
    have e4 : (4 : UInt64).toNat = 4 := rfl
    unfold requireAllowed at h
    split at h
    · next lt =>
      cases h
      rw [UInt64.lt_iff_toNat_lt, left, e2] at lt
      exact ⟨.short (by omega), rfl⟩
    · next ge =>
      rw [UInt64.lt_iff_toNat_lt, left, e2] at ge
      have r0 := read o (by omega)
      have l0 : loadU16 (m + UInt64.ofNat o) 0 s = .ok (byteArrayReadU16 d o) s := by
        rw [← r0]; unfold loadU16; rw [UInt64.add_zero]; rfl
      simp only [Bind.bind, SolanaM.bind, l0] at h
      split at h
      · next z =>
        cases h
        exact ⟨.blank (eq_of_beq z), rfl⟩
      · next nz =>
        replace h := (bind_ok_iff ..).mp h
        obtain ⟨_, s', r, h⟩ := h
        obtain ⟨good, same⟩ := (require_ok_iff _ _ _ _ _).mp r
        subst same
        · split at h
          · next four =>
            rw [UInt64.le_iff_toNat_le, left, e4] at four
            have l1 : loadU16 (m + UInt64.ofNat o) 2 s' = .ok (byteArrayReadU16 d (o + 2)) s' := by
              rw [← read (o + 2) (by omega), UInt64.ofNat_add, ← UInt64.add_assoc]; rfl
            replace h := (bind_ok_iff ..).mp h
            obtain ⟨_, s₂, r1, h⟩ := h
            obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (l1.symm.trans r1)
            have l4 : (UInt64.ofNat (d.size - o) - 4).toNat = d.size - o - 4 := by
              rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, left, e4]; exact four), left, e4]
            split at h
            · next fits =>
              have fits' := fits
              rw [UInt64.le_iff_toNat_le, l4, UInt16.toNat_toUInt64] at fits
              have next := ih (o + 4 + (byteArrayReadU16 d (o + 2)).toNat) (by omega) (by omega) t (by
                rw [← h]
                congr 1
                · rw [UInt64.ofNat_add, UInt64.ofNat_add, ← UInt64.add_assoc, ← UInt64.add_assoc]
                  congr 1
                  apply UInt64.toNat_inj.mp
                  rw [UInt64.toNat_ofNat', UInt16.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
                · apply UInt64.toNat_inj.mp
                  rw [UInt64.toNat_sub_of_le _ _ fits', l4, UInt16.toNat_toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                  omega)
              unfold allowed at good
              rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at good
              exact ⟨.next good.1 good.2 (by omega) next.1, next.2⟩
            · cases h
          · cases h

/-- What `requireMint` establishes about the bytes of the mint. -/
structure PlainMint (d : ByteArray) : Prop where
  inUse : byteArrayRead d 45 = 1
  noFreeze : byteArrayReadU32 d 46 = 0
  extensions : d.size = 82 ∨ (166 ≤ d.size ∧ d.size ≠ 355 ∧ byteArrayRead d 165 = 1 ∧ OnlyAllowed d 166)

theorem requireMint_run {d : ByteArray} {m : Ptr} {s t : SvmState} (low : d.size + 2 ^ 20 < 2 ^ 64)
    (len : s.readU64 (m + ABI.accDataLenOffset) = UInt64.ofNat d.size)
    (r8 : ∀ off : Nat, off < d.size → s.readU8 (AccountView.dataPtr m + UInt64.ofNat off) = byteArrayRead d off)
    (r16 : ∀ off : Nat, off + 2 ≤ d.size → s.readU16 (AccountView.dataPtr m + UInt64.ofNat off) = byteArrayReadU16 d off)
    (r32 : ∀ off : Nat, off + 4 ≤ d.size → s.readU32 (AccountView.dataPtr m + UInt64.ofNat off) = byteArrayReadU32 d off)
    (h : requireMint m s = .ok () t) : PlainMint d ∧ t = s := by
  unfold requireMint at h
  svm_symexec h
  have size : (UInt64.ofNat d.size).toNat = d.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have sz (n : Nat) (hn : n < 2 ^ 32) : UInt64.ofNat d.size = UInt64.ofNat n → d.size = n := fun e => by
    have := congrArg UInt64.toNat e
    rwa [size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
  rw [len] at hreq h
  have sizes : d.size = 82 ∨ (166 ≤ d.size ∧ d.size ≠ 355) := by
    rcases hreq with e | ⟨a, b⟩
    · exact .inl (sz 82 (by decide) e)
    · rw [UInt64.le_iff_toNat_le, size] at a
      exact .inr ⟨a, fun e => b (by rw [e]; rfl)⟩
  have big : 82 ≤ d.size := by omega
  have use := (r8 45 (by omega)).symm.trans hreq_1
  have frz := (r32 46 (by omega)).symm.trans hreq_2
  split at h
  · next e =>
    cases h
    exact ⟨⟨use, frz, .inl (sz 82 (by decide) (eq_of_beq e))⟩, rfl⟩
  · next ne =>
    have n82 : d.size ≠ 82 := fun e => ne (by rw [e]; rfl)
    have s2 := sizes.resolve_left n82
    have l1 : loadU8 (AccountView.dataPtr m) 165 s = .ok (byteArrayRead d 165) s := by
      rw [← r8 165 (by omega)]; rfl
    simp only [Bind.bind, SolanaM.bind, l1] at h
    replace h := (bind_ok_iff ..).mp h
    obtain ⟨_, s', r, h⟩ := h
    obtain ⟨good, same⟩ := (require_ok_iff _ _ _ _ _).mp r
    subst same
    · have next := requireAllowed_run low r16 _ 166 (Nat.le_refl _) s2.1 t (by
        rw [← h]
        refine congrArg (fun z => requireAllowed (AccountView.dataPtr m + 166) z s') ?_
        apply UInt64.toNat_inj.mp
        have e : (166 : UInt64).toNat = 166 := by decide
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, size]; exact s2.1), size, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), e])
      exact ⟨⟨use, frz, .inr ⟨s2.1, s2.2, eq_of_beq good, next.1⟩⟩, next.2⟩
end Lock15
