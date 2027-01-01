/- The instructions that take SOL out of the vault: the owner's withdrawal and the trader's draw to the till. -/
import Vault.Pay
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem span_nat {a x : UInt64} {n : Nat} (nw : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  omega

theorem cursor_later (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {s t : SvmState} {i : Nat}
    (hi : i < metas.length) {q : Ptr} (same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = b.sPre.mem x)
    (h : AccountView.nextCursor (b.slotPtr i) s = .ok q t) : q = b.slotPtr (i + 1) := by
  have S := slot_at b nd hi
  have lo := S.lo
  have top := S.hi
  have h0 := b.nextCursor_at hi
  have e80 : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := u64_add_toNat_noWrap (by
    have : ABI.accDataLenOffset.toNat = 80 := rfl
    omega)
  have r8 : s.readU8 (b.slotPtr i) = b.sPre.readU8 (b.slotPtr i) := same _ lo
  have r64 : s.readU64 (b.slotPtr i + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) :=
    word_same (by omega) fun x a _ => same x (by omega)
  unfold AccountView.nextCursor at h h0
  obtain ⟨d, _, hd, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨d0, _, hd0, h0⟩ := (bind_ok_iff ..).mp h0
  cases hd; cases hd0
  rw [r8] at h
  split at h <;> rename_i cond
  · rw [ite_eq_left cond] at h0
    obtain ⟨l, _, hl, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨l0, _, hl0, h0⟩ := (bind_ok_iff ..).mp h0
    cases hl; cases hl0
    rw [r64] at h
    exact (SvmStep.ok.inj h).1.symm.trans (SvmStep.ok.inj h0).1
  · rw [ite_eq_right cond] at h0
    exact (SvmStep.ok.inj h).1.symm.trans (SvmStep.ok.inj h0).1

/-- The account at `k` is a vault of this program. -/
structure IsVault (c : Chain) (progId k : Pubkey) (A : ChainAcct) : Prop where
  here : c.accts k = some A
  ours : A.owner = progId
  size : A.data.size = 168
  used : byteArrayRead A.data 0 = 1

abbrev ownerOf (A : ChainAcct) : Pubkey := byteArrayReadPubkey A.data 8
abbrev traderOf (A : ChainAcct) : Pubkey := byteArrayReadPubkey A.data 40
abbrev tillOf (A : ChainAcct) : Pubkey := byteArrayReadPubkey A.data 72
abbrev maxOf (A : ChainAcct) : UInt64 := byteArrayReadU64 A.data 136
abbrev gapOf (A : ChainAcct) : UInt64 := byteArrayReadU64 A.data 144
abbrev nextOf (A : ChainAcct) : UInt64 := byteArrayReadU64 A.data 152
abbrev outOf (A : ChainAcct) : UInt64 := byteArrayReadU64 A.data 160

/-- From `c` to `c'` exactly `amt` lamports went from the vault `k` to `to`. In the vault only the number at `off`
changed, and no other account changed its owner, its data or its lamports. -/
structure Paid (c c' : Chain) (k to : Pubkey) (A A' : ChainAcct) (amt off : Nat) : Prop where
  after : c'.accts k = some A' ∧ A'.owner = A.owner ∧ A'.data.size = 168
  less : A'.lamports.toNat + amt = A.lamports.toNat
  more : (c'.acctOrEmpty to).lamports.toNat = (c.acctOrEmpty to).lamports.toNat + amt
  apart : to ≠ k
  same : ∀ i, i < 168 → (i < off ∨ off + 8 ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i
  others : ∀ q a, q ≠ k → c.accts q = some a → ∃ a', c'.accts q = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data ∧
    (q ≠ to → a'.lamports = a.lamports)

theorem signed (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {i : Nat} (hi : i < metas.length)
    (h : b.sPre.readU8 (b.slotPtr i + ABI.accIsSignerOffset) ≠ 0) : (metas[i]'hi).key ∈ signers :=
  (b.slot_info (nd ⟨i, hi⟩)).2.2.2.2.2.2.2.1.mp h

section
variable (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
  (nd : ∀ j, b.nonDup j = true) (once : (metas.map TxAccMeta.key).Nodup)
  (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
include bounds nd once live

theorem differ {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (ne : i ≠ j) : (metas[i]'hi).key ≠ (metas[j]'hj).key := by
  have P := List.pairwise_iff_getElem.mp once
  intro h
  rcases Nat.lt_or_gt_of_ne ne with l | l
  · exact P i j (by simpa using hi) (by simpa using hj) l (by simpa using h)
  · exact P j i (by simpa using hj) (by simpa using hi) l (by simpa using h.symm)

theorem withdraw_core (L2 : 2 ≤ metas.length) {post : SvmState} {ptr len : UInt64} (com : c' = commitTx c metas signers post)
    {A : ChainAcct} (V : IsVault c progId (metas[0]'(by omega)).key A)
    (run : withdraw (b.slotPtr 0) b.progIdPtr ptr len b.sPre = .ok () post) :
    ∃ A', ownerOf A ∈ signers ∧ Paid c c' (metas[0]'(by omega)).key (ownerOf A) A A' (b.sPre.readU64 (ptr + 1)).toNat 160 ∧
      (outOf A').toNat = (outOf A).toNat + (b.sPre.readU64 (ptr + 1)).toNat := by
  have L0 : 0 < metas.length := by omega
  have L1 : 1 < metas.length := by omega
  unfold withdraw requireVault requireKept pay at run
  svm_symexec run
  have q1 := cursor_later b nd (by omega) (fun _ _ => rfl) hcursor
  subst q1
  have S0 := slot_at b nd L0
  have S1 := slot_at b nd L1
  have at0 : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq V.here
  rw [at0] at S0
  have zA := V.size
  have lam0 := S0.lam
  have lam1 : b.sPre.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[1]'L1).key).lamports := S1.lam
  have who : ownerOf A = (metas[1]'L1).key := (S0.address (o := 8) (by omega)).symm.trans (hreq_5.trans S1.key)
  have outW : b.sPre.readU64 (b.slotPtr 0 + (ABI.accDataOffset + oOut)) = outOf A := by
    have := S0.word (o := 160) (by omega)
    exact (congrArg b.sPre.readU64 (UInt64.add_assoc ..).symm).trans this
  simp only [Nat.reduceAdd] at *
  rw [lam0] at hsub hs₁ hreq_8
  rw [lam1] at hadd_1 hs₂
  have w0 := S0.w.mp hreq_4
  have w1 := S1.w.mp hreq_7
  have pos : (b.sPre.readU64 (ptr + 1)).toNat < A.lamports.toNat := by
    have h := UInt64.lt_iff_toNat_lt.mp hreq_8
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)] at h
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨⟨A', h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := pay_commit bounds L2 oOut (by decide) w0 w1 V.here zA b nd
    pos hadd_1 (fun _ _ => rfl) hs₁ hs₂ hs₃ live
  rw [← com] at h1 h7 h8
  refine ⟨A', who ▸ signed b nd L1 hreq_6, ⟨⟨h1, h2, h3⟩, by omega, by rw [who]; exact h7, ?_, h6, by rw [who]; exact h8⟩, ?_⟩
  · rw [who]; exact differ bounds b nd once live L1 L0 (by decide)
  · have h5' : outOf A' = _ := h5
    rw [outW] at hadd
    rw [h5', outW, u64_add_toNat_noWrap hadd]

theorem draw_core (L3 : 3 ≤ metas.length) {post : SvmState} {ptr len : UInt64} (com : c' = commitTx c metas signers post)
    {A : ChainAcct} (V : IsVault c progId (metas[0]'(by omega)).key A)
    (run : draw (b.slotPtr 0) b.progIdPtr ptr len b.sPre = .ok () post) :
    ∃ A', traderOf A ∈ signers ∧ Paid c c' (metas[0]'(by omega)).key (tillOf A) A A' (b.sPre.readU64 (ptr + 1)).toNat 152 ∧
      b.sPre.readU64 (ptr + 1) ≤ maxOf A ∧ nextOf A ≤ c.unixTimestamp ∧
      (nextOf A').toNat = c.unixTimestamp.toNat + (gapOf A).toNat := by
  have L0 : 0 < metas.length := by omega
  have L1 : 1 < metas.length := by omega
  have L2 : 2 < metas.length := by omega
  have room : b.sPre.stackSp = STACK_MEM_HI := rfl
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  unfold draw requireVault requireKept pay at run
  svm_symexec run
  case side => rw [room]; decide
  have q1 := cursor_later b nd (by omega) (fun _ _ => rfl) hcursor
  subst q1
  have q2 := cursor_later b nd (by omega) (fun _ _ => rfl) hcursor_1
  subst q2
  simp only [Nat.reduceAdd] at *
  have same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = b.sPre.mem x := fun x hx => by
    have h := hF₂.mem x (by
      have sp : s₁.stackSp = buf := by rw [hs₁]; rfl
      rw [sp]
      rw [room] at halloc
      rintro (h | h)
      · omega
      · have e40 : (40 : UInt64).toNat = 40 := rfl
        have := span_nat (by omega) h
        omega)
    rw [h, hs₁]; rfl
  have S0 := slot_at b nd L0
  have S1 := slot_at b nd L1
  have S2 := slot_at b nd L2
  have at0 : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq V.here
  rw [at0] at S0
  have zA := V.size
  have lo0 := S0.lo
  have hi0 := S0.hi
  have lo1 := S1.lo
  have hi1 := S1.hi
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have p0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have p1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have lam0 : s₂.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports :=
    (word_same (by omega) fun x a _ => same x (by omega)).trans S0.lam
  have lam1 : s₂.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[1]'L1).key).lamports :=
    (word_same (by omega) fun x a _ => same x (by omega)).trans S1.lam
  have word : ∀ o : UInt64, o.toNat + 8 ≤ 168 → s₂.readU64 (b.slotPtr 0 + (ABI.accDataOffset + o)) = byteArrayReadU64 A.data o.toNat := fun o ho => by
    have dp := S0.dp
    have e : b.slotPtr 0 + (ABI.accDataOffset + o) = AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat o.toNat := by
      rw [UInt64.ofNat_toNat]; exact (UInt64.add_assoc ..).symm
    have t : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat o.toNat).toNat = (b.slotPtr 0).toNat + 88 + o.toNat := by
      rw [UInt64.ofNat_toNat, u64_add_toNat_noWrap (by omega), dp]
    rw [e, word_same (by omega) fun x a _ => same x (by omega)]
    exact S0.word (by omega)
  have to : tillOf A = (metas[1]'L1).key := (S0.address (o := 72) (by omega)).symm.trans (hreq_5.trans S1.key)
  have who : traderOf A = (metas[2]'L2).key := (S0.address (o := 40) (by omega)).symm.trans (hreq_7.trans S2.key)
  have mx : b.sPre.readU64 (b.slotPtr 0 + (ABI.accDataOffset + oMax)) = maxOf A := by
    have := S0.word (o := 136) (by omega)
    exact (congrArg b.sPre.readU64 (UInt64.add_assoc ..).symm).trans this
  have time : s₂.readU64 (buf + 32) = c.unixTimestamp := by
    rcases hclock_1 with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, _, now⟩
    · rw [h] at hreq_10; exact absurd hreq_10 (by decide)
    · rw [now, hs₁]; rfl
  rw [time] at hreq_12 hadd hs₅
  rw [word oNext (by decide)] at hreq_12
  rw [word oGap (by decide)] at hadd hs₅
  rw [lam0] at hsub hs₃ hreq_13
  rw [lam1] at hadd_1 hs₄
  have pos : (b.sPre.readU64 (ptr + 1)).toNat < A.lamports.toNat := by
    have h := UInt64.lt_iff_toNat_lt.mp hreq_13
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)] at h
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  obtain ⟨⟨A', h1, h2, h3, h4, h5, h6⟩, h7, h8⟩ := pay_commit bounds (by omega) oNext (by decide) (S0.w.mp hreq_4) (S1.w.mp hreq_6) V.here zA b nd
    pos hadd_1 same hs₃ hs₄ hs₅ live
  rw [← com] at h1 h7 h8
  refine ⟨A', who ▸ signed b nd L2 hreq_8, ⟨⟨h1, h2, h3⟩, by omega, by rw [to]; exact h7, ?_, h6, by rw [to]; exact h8⟩, mx ▸ hreq_9, hreq_12, ?_⟩
  · rw [to]; exact differ bounds b nd once live L1 L0 (by decide)
  · have h5' : nextOf A' = _ := h5
    rw [h5', u64_add_toNat_noWrap hadd]; rfl
end
end Vault
