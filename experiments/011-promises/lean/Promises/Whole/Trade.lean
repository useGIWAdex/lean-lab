/- After a trade: the program's memory, written back to the chain. The trader is account 0, the curve account 1,
the coin's vault account `iv` and the trader's own coin account `ic`. In the curve's data only the bytes from `f` to `e`
may be different, and the note for a patient creator at its end (bytes 192 to 215). -/
import Promises.Whole.Back
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Promises.Whole
set_option maxHeartbeats 2000000

theorem trade_back
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    {f e : Nat} (hf : 72 ≤ f) (hfe : f ≤ e) (he : e ≤ 192)
    {iv ic : Nat} (h1 : 1 < iv) (h2 : iv < ic) (h3 : ic < metas.length) {post : SvmState}
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (w1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (wv : metaIsWritable metas (metas[iv]'(by omega)).key = true) (wc : metaIsWritable metas (metas[ic]'h3).key = true)
    {A v C : ChainAcct} (hA : c.accts (metas[1]'(by omega)).key = some A) (zA : A.data.size = 216) (bA : byteArrayRead A.data 0 = 1)
    (keyV : byteArrayReadPubkey A.data 40 = (metas[iv]'(by omega)).key)
    (hv : c.accts (metas[iv]'(by omega)).key = some v) (zv : v.data.size = 165)
    (hC : c.accts (metas[ic]'h3).key = some C) (zC : C.data.size = 165)
    (mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((b.slotPtr 0).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 80) →
      ¬ ((b.slotPtr 1).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 80) →
      ¬ ((b.slotPtr 1).toNat + 88 + f ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 88 + e) →
      ¬ ((b.slotPtr 1).toNat + 280 ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 304) →
      ¬ ((b.slotPtr iv).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr iv).toNat + 80) →
      ¬ ((b.slotPtr ic).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr ic).toNat + 80) →
      ¬ ((b.slotPtr iv).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr iv).toNat + 217) →
      ¬ ((b.slotPtr ic).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr ic).toNat + 217) →
      post.mem x = b.sPre.mem x)
    (lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ≠ 0)
    (lamv : post.readU64 (b.slotPtr iv + ABI.accLamportsOffset) = b.sPre.readU64 (b.slotPtr iv + ABI.accLamportsOffset))
    (lamc : post.readU64 (b.slotPtr ic + ABI.accLamportsOffset) = b.sPre.readU64 (b.slotPtr ic + ABI.accLamportsOffset)) :
    let c' := commitTx c metas signers post
    (∃ A', c'.accts (metas[1]'(by omega)).key = some A' ∧ A'.owner = A.owner ∧ A'.data.size = 216 ∧ byteArrayRead A'.data 0 = 1 ∧
      A'.lamports = post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) ∧
      (∀ o, o + 8 ≤ 216 → byteArrayReadU64 A'.data o = post.readU64 (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat o)) ∧
      (∀ i, i < 192 → (i < f ∨ e ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i) ∧
      ∃ v', c'.accts (byteArrayReadPubkey A'.data 40) = some v' ∧ v'.data.size = 165 ∧
        v'.splAmount = post.readU64 (AccountView.dataPtr (b.slotPtr iv) + 64)) ∧
    (metaIsWritable metas (metas[0]'(by omega)).key = true → (c'.acctOrEmpty (metas[0]'(by omega)).key).lamports = post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)) ∧
    (c'.acctOrEmpty (metas[ic]'h3).key).splAmount = post.readU64 (AccountView.dataPtr (b.slotPtr ic) + 64) ∧
    (∀ k a, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key → k ≠ (metas[iv]'(by omega)).key →
      k ≠ (metas[ic]'h3).key → c.accts k = some a → c'.accts k = some a) := by
  intro c'
  have L0 : 0 < metas.length := by omega
  have L1 : 1 < metas.length := by omega
  have Lv : iv < metas.length := by omega
  have a0 := slot_at b nd L0
  have a1 := slot_at b nd L1
  have av := slot_at b nd Lv
  have ac := slot_at b nd h3
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) L1
  have o1v := slot_order bounds b nd h1 Lv
  have ovc := slot_order bounds b nd h2 h3
  rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at a1 o1v
  rw [show b.acct ⟨iv, _⟩ = v from acctOrEmpty_eq hv] at av ovc
  rw [show b.acct ⟨ic, _⟩ = C from acctOrEmpty_eq hC] at ac
  have l0 := a0.lo; have l1 := a1.lo; have lv := av.lo; have lc := ac.lo
  have h0' := a0.hi; have h1' := a1.hi; have hv' := av.hi; have hc' := ac.hi
  have n1 : post.mem = post.mem := rfl
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd L1 hA w1 (post := post)
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) lam1
  obtain ⟨v', hv'', ov', zv', lv', _, wordsv⟩ := slot_back bounds b nd Lv hv wv (post := post)
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (by rw [lamv, av.lam]; exact live _ wv _ hv)
  obtain ⟨C', hC', oC', zC', lC', _, wordsc⟩ := slot_back bounds b nd h3 hC wc (post := post)
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x _ _ => mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (by rw [lamc, ac.lam]; exact live _ wc _ hC)
  have low : ∀ i, i < 192 → (i < f ∨ e ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i := by
    intro i hi out_
    rw [← bytes i (by omega), ← a1.bytes i (by omega)]
    have t : (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat i).toNat = (b.slotPtr 1).toNat + 88 + i := by
      have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by have := a1.dp; omega), a1.dp, this]
    exact mem _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨A', hA', oA', by omega, (low 0 (by omega) (by omega)).trans bA, lA', fun o ho => words o (by omega), low, v', ?_, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [show byteArrayReadPubkey A'.data 40 = byteArrayReadPubkey A.data 40 from pubkey_same fun i _ _ => low i (by omega) (by omega), keyV]
    exact hv''
  · exact wordsv 64 (by omega)
  · intro w0; exact commitTx_acctOrEmpty_writable_lamports c metas signers post w0 L0 rfl (b.hNonDup ⟨0, L0⟩ (nd _))
  · rw [show c'.acctOrEmpty (metas[ic]'h3).key = C' from acctOrEmpty_eq hC']
    exact wordsc 64 (by omega)
  · intro k a k0 k1 kv kc ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j0 : j ≠ 0 := by rintro rfl; exact k0 hkj.symm
    have j1 : j ≠ 1 := by rintro rfl; exact k1 hkj.symm
    have jv : j ≠ iv := by rintro rfl; exact kv hkj.symm
    have jc : j ≠ ic := by rintro rfl; exact kc hkj.symm
    have aj := (slot_at b nd hj).lo
    have acj : b.acct ⟨j, hj⟩ = a := by change c.acctOrEmpty (metas[j]'hj).key = a; rw [hkj]; exact acctOrEmpty_eq ha
    have apart : ∀ i (hi : i < metas.length), j ≠ i →
        (b.slotPtr j).toNat + 88 + a.data.size ≤ (b.slotPtr i).toNat ∨
        (b.slotPtr i).toNat + 88 + (b.acct ⟨i, hi⟩).data.size + 10240 ≤ (b.slotPtr j).toNat := by
      intro i hi ne
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · have := slot_order bounds b nd lt hi
        rw [show b.acct ⟨j, _⟩ = a from acj] at this
        left; omega
      · right; exact slot_order bounds b nd gt hj
    have s0 := apart 0 L0 j0
    have s1 := apart 1 L1 j1
    have sv := apart iv Lv jv
    have sc := apart ic h3 jc
    exact mem x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end Promises.Whole
