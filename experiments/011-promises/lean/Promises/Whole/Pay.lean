import LeanSVM.Verify
import Promises.Matches
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
set_option maxHeartbeats 1000000

theorem out (s : SvmState) (a x v : UInt64) (hNW : a.toNat + 8 ≤ 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  mem_writeU64_outside_span s a x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

/-- The memory after the payout, written back to the chain. -/
theorem pay_commit
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (h2 : 2 ≤ metas.length) (off : UInt64) (hoff : off.toNat + 8 ≤ 216)
    (w0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (w1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    {A : ChainAcct} (hA : c.accts (metas[0]'(by omega)).key = some A) (sz : A.data.size = 216)
    {fees : UInt64} {s₁ s₂ s₃ post : SvmState}
    (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true)
    (hsub : fees.toNat < A.lamports.toNat)
    (hadd : (c.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat + fees.toNat < 2 ^ 64)
    (e1 : s₁ = b.sPre.writeU64 (b.slotPtr 0 + ABI.accLamportsOffset) (A.lamports - fees))
    (e2 : s₂ = s₁.writeU64 (b.slotPtr 1 + ABI.accLamportsOffset)
      ((c.acctOrEmpty (metas[1]'(by omega)).key).lamports + fees))
    (e3 : s₃ = s₂.writeU64 (b.dataPtr 0 + off) 0)
    (far : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → post.mem x = s₃.mem x)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) :
    let c' := commitTx c metas signers post
    (∃ A', c'.accts (metas[0]'(by omega)).key = some A' ∧ A'.owner = A.owner ∧ A'.data.size = 216 ∧
      A'.lamports.toNat = A.lamports.toNat - fees.toNat ∧
      byteArrayReadU64 A'.data off.toNat = 0 ∧
      (∀ i, i < 216 → (i < off.toNat ∨ off.toNat + 8 ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i)) ∧
    (c'.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat =
      (c.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat + fees.toNat ∧
    (∀ k a, k ≠ (metas[0]'(by omega)).key → c.accts k = some a →
      ∃ a', c'.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧
        (k ≠ (metas[1]'(by omega)).key → a'.lamports = a.lamports)) := by
  intro c'
  have L0 : 0 < metas.length := by omega
  have L1 : 1 < metas.length := by omega
  let i0 : Fin metas.length := ⟨0, L0⟩
  let i1 : Fin metas.length := ⟨1, L1⟩
  have n0 := nd i0
  have n1 := nd i1
  have I0 := b.slot_info n0
  have I1 := b.slot_info n1
  have D := TxCommitFrame.slotDisjoint (b := b) (i := i0) (j := i1) (Fin.ne_of_val_ne (show (0:Nat) ≠ 1 by decide)) n0 n1
  have hA' : b.acct i0 = A := by
    change c.acctOrEmpty _ = A
    simp only [Chain.acctOrEmpty]; change (match c.accts (metas[0]'L0).key with | some a => a | none => _) = A
    rw [hA]
  dsimp only [TxCommitFrame.SlotDisjoint, i0, i1] at D
  rw [show b.acct ⟨0, L0⟩ = A from hA'] at D
  dsimp only [i0, i1] at I0 I1
  rw [show b.acct ⟨0, L0⟩ = A from hA'] at I0
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have N0 := I0.2.1
  have N1 := I1.2.1
  have lo : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := I0.1
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have p0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have p1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have d0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have q0 : (b.dataPtr 0 + off).toNat = (b.slotPtr 0).toNat + 88 + off.toNat := by rw [u64_add_toNat_noWrap (by omega), d0]
  have word : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → post.readU64 p = s₃.readU64 p := fun p lo hi =>
    readU64_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; exact far x (by omega)
  have l1 : ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat := I1.1
  have mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 80) →
      ¬ ((b.slotPtr 1).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 80) →
      ¬ ((b.slotPtr 0).toNat + 88 + off.toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 96 + off.toNat) →
      post.mem x = b.sPre.mem x := by
    intro x lo' h0 h1 h3
    rw [far x lo', e3, out _ _ _ _ (by omega) (by omega), e2, out _ _ _ _ (by omega) (by omega),
      e1, out _ _ _ _ (by omega) (by omega)]
  have lam0 : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports - fees := by
    rw [word _ (by omega) (by omega), e3, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; have : (8:UInt64).toNat = 8 := rfl; omega),
      e2, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; have : (8:UInt64).toNat = 8 := rfl; omega),
      e1, readU64_writeU64_same']
  have lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) =
      (c.acctOrEmpty (metas[1]'(by omega)).key).lamports + fees := by
    rw [word _ (by omega) (by omega), e3, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; have : (8:UInt64).toNat = 8 := rfl; omega),
      e2, readU64_writeU64_same']
  have zero : post.readU64 (b.dataPtr 0 + off) = 0 := by rw [word _ (by omega) (by omega), e3, readU64_writeU64_same']
  have l0 : (A.lamports - fees).toNat = A.lamports.toNat - fees.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have lamNe : ∀ (j : Nat) (hj : j < metas.length), j ≠ 0 → j ≠ 1 →
      post.readU64 (b.slotPtr j + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[j]'hj).key).lamports := by
    intro j hj j0 j1
    have nj := nd ⟨j, hj⟩
    have Ij := b.slot_info nj
    have Dj0 := TxCommitFrame.slotDisjoint (b := b) (i := i0) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (Ne.symm j0)) n0 nj
    have Dj1 := TxCommitFrame.slotDisjoint (b := b) (i := i1) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (Ne.symm j1)) n1 nj
    dsimp only [TxCommitFrame.SlotDisjoint, i0, i1] at Dj0 Dj1 Ij
    rw [show b.acct ⟨0, L0⟩ = A from hA'] at Dj0
    have Nj := Ij.2.1
    have pj : (b.slotPtr j + ABI.accLamportsOffset).toNat = (b.slotPtr j).toNat + 72 := u64_add_toNat_noWrap (by omega)
    have e8 : (8:UInt64).toNat = 8 := rfl
    have lj := Ij.1
    rw [word _ (by omega) (by omega), e3, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      e2, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      e1, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)]
    exact Ij.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a', h, o, z, _, by8, _, _, u64, _⟩ := commitTx_writable_slot_read c metas signers ix progId post _ A bounds hA 0 L0 rfl
      (b.hNonDup i0 n0) w0 (by
        change post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) ≠ 0
        rw [lam0]; intro h; have := congrArg UInt64.toNat h; rw [l0] at this; change _ = 0 at this; omega)
      (by
        intro x hx
        change inSpanNat (b.slotPtr 0 + 40) 32 x at hx
        have : (b.slotPtr 0 + 40).toNat = (b.slotPtr 0).toNat + 40 := u64_add_toNat_noWrap (by have : (40:UInt64).toNat = 40 := rfl; omega)
        unfold inSpanNat at hx
        exact mem x (by omega) (by omega) (by omega) (by omega))
      (by
        intro x hx
        change inSpanNat (b.slotPtr 0 + 80) 8 x at hx
        have : (b.slotPtr 0 + 80).toNat = (b.slotPtr 0).toNat + 80 := u64_add_toNat_noWrap (by have : (80:UInt64).toNat = 80 := rfl; omega)
        unfold inSpanNat at hx
        exact mem x (by omega) (by omega) (by omega) (by omega))
    refine ⟨a', h, o, by omega, ?_, ?_, ?_⟩
    · have := commitTx_acctOrEmpty_writable_lamports c metas signers post w0 L0 rfl (b.hNonDup i0 n0)
      have q : c'.acctOrEmpty (metas[0]'L0).key = a' := acctOrEmpty_eq h
      change (c'.acctOrEmpty (metas[0]'L0).key).lamports = post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) at this
      rw [q] at this
      rw [this, lam0, l0]
    · have := u64 off.toNat (by omega)
      rw [this, UInt64.ofNat_toNat]; exact zero
    · intro i hi ho
      rw [by8 i (by omega)]
      have t : (b.dataPtr 0 + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
        have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), d0, this]
      change post.mem (b.dataPtr 0 + UInt64.ofNat i) = _
      rw [mem _ (by omega) (by omega) (by omega) (by omega)]
      exact I0.2.2.2.2.2.2.2.2.2 i (by omega)
  · have := commitTx_acctOrEmpty_writable_lamports c metas signers post w1 L1 rfl (b.hNonDup i1 n1)
    change (c'.acctOrEmpty (metas[1]'L1).key).lamports = post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) at this
    rw [this, lam1, u64_add_toNat_noWrap hadd]
  · intro k a hk ha
    have post1 : metaIsWritable metas k = true → ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k →
        post.readU64 (b.slotPtr j + ABI.accLamportsOffset) ≠ 0 ∧
          (j ≠ 1 → post.readU64 (b.slotPtr j + ABI.accLamportsOffset) = a.lamports) := by
      intro wk j hj hkj
      have j0 : j ≠ 0 := by rintro rfl; exact hk hkj.symm
      have old : c.acctOrEmpty (metas[j]'hj).key = a := by rw [hkj]; exact acctOrEmpty_eq ha
      by_cases j1 : j = 1
      · subst j1
        refine ⟨?_, fun h => absurd rfl h⟩
        rw [lam1, old]
        rw [old] at hadd
        intro h
        have h' := congrArg UInt64.toNat h
        rw [u64_add_toNat_noWrap hadd] at h'
        apply live k wk a ha
        apply UInt64.toNat_inj.mp
        change _ = 0 at h'
        change _ = 0
        omega
      · rw [lamNe j hj j0 j1, old]
        exact ⟨live k wk a ha, fun _ => rfl⟩
    obtain ⟨a', h, o, d, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix progId post k a bounds ha
      (fun j hj hkj _ wk => (post1 wk j hj hkj).1) (by
        intro j hj hkj _
        change (∀ x : UInt64, inSpanNat (b.slotPtr j + 40) 32 x → post.mem x = b.sPre.mem x) ∧
          (∀ x : UInt64, inSpanNat (b.slotPtr j + 80) 8 x → post.mem x = b.sPre.mem x) ∧
          (∀ x : UInt64, inSpanNat (AccountView.dataPtr (b.slotPtr j)) a.data.size x → post.mem x = b.sPre.mem x)
        have j0 : j ≠ 0 := by rintro rfl; exact hk hkj.symm
        have old : b.acct ⟨j, hj⟩ = a := by
          change c.acctOrEmpty (metas[j]'hj).key = a
          rw [hkj]; exact acctOrEmpty_eq ha
        have nj := nd ⟨j, hj⟩
        have Nj := (b.slot_info nj).2.1
        have lj := (b.slot_info nj).1
        have Dj0 := TxCommitFrame.slotDisjoint (b := b) (i := i0) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (Ne.symm j0)) n0 nj
        have Dj1 : j ≠ 1 → _ := fun j1 => TxCommitFrame.slotDisjoint (b := b) (i := i1) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (Ne.symm j1)) n1 nj
        dsimp only [TxCommitFrame.SlotDisjoint, i0, i1] at Dj0 Dj1 Nj lj
        rw [show b.acct ⟨0, L0⟩ = A from hA'] at Dj0
        rw [old] at Dj0 Dj1 Nj
        have t40 : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by have : (40:UInt64).toNat = 40 := rfl; omega)
        have t80 : (b.slotPtr j + 80).toNat = (b.slotPtr j).toNat + 80 := u64_add_toNat_noWrap (by have : (80:UInt64).toNat = 80 := rfl; omega)
        have t88 : (AccountView.dataPtr (b.slotPtr j)).toNat = (b.slotPtr j).toNat + 88 := dataPtr_toNat_of_lt (by omega)
        unfold inSpanNat
        by_cases j1 : j = 1
        · subst j1
          refine ⟨fun x hx => mem x ?_ ?_ ?_ ?_, fun x hx => mem x ?_ ?_ ?_ ?_, fun x hx => mem x ?_ ?_ ?_ ?_⟩ <;> omega
        · have := Dj1 j1
          refine ⟨fun x hx => mem x ?_ ?_ ?_ ?_, fun x hx => mem x ?_ ?_ ?_ ?_, fun x hx => mem x ?_ ?_ ?_ ?_⟩ <;> omega)
    refine ⟨a', h, o, d, fun hk1 => ?_⟩
    cases wk : metaIsWritable metas k with
    | false =>
      have e := commitTx_readOnly_eq c metas signers post wk
      have : some a' = some a := h.symm.trans (e.trans ha)
      rw [Option.some.inj this]
    | true =>
      obtain ⟨j, hj, hkj, hnj, _⟩ := commitTx_writable_slot c metas signers post wk
      have := commitTx_acctOrEmpty_writable_lamports c metas signers post wk hj hkj hnj
      rw [show (commitTx c metas signers post).acctOrEmpty k = a' from acctOrEmpty_eq h] at this
      exact this.trans ((post1 wk j hj hkj).2 (by rintro rfl; exact hk1 hkj.symm))
end Promises.Whole
