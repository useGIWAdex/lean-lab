/- Instruction 1, a purchase, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Whole.Sell
import Promises.Whole.Pass
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

theorem address_same {s t : SvmState} {p : UInt64} (fit : p.toNat + 32 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 32 → t.mem x = s.mem x) : readPubkey t p = readPubkey s p := by
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have a8 : (p + 8).toNat = p.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have a16 : (p + 16).toNat = p.toNat + 16 := u64_add_toNat_noWrap (by omega)
  have a24 : (p + 24).toNat = p.toNat + 24 := u64_add_toNat_noWrap (by omega)
  unfold readPubkey
  rw [word_same (s := s) (t := t) (p := p) (by omega) fun x _ _ => h x (by omega) (by omega),
    word_same (s := s) (t := t) (p := p + 8) (by omega) fun x _ _ => h x (by omega) (by omega),
    word_same (s := s) (t := t) (p := p + 16) (by omega) fun x _ _ => h x (by omega) (by omega),
    word_same (s := s) (t := t) (p := p + 24) (by omega) fun x _ _ => h x (by omega) (by omega)]

theorem word32_same {s t : SvmState} {p : UInt64} (fit : p.toNat + 4 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 4 → t.mem x = s.mem x) : t.readU32 p = s.readU32 p := by
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have a1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
  have a2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have a3 : (p + 3).toNat = p.toNat + 3 := u64_add_toNat_noWrap (by omega)
  unfold SvmState.readU32
  rw [h p (by omega) (by omega), h (p+1) (by omega) (by omega), h (p+2) (by omega) (by omega), h (p+3) (by omega) (by omega)]

theorem buy_core
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (h8 : 8 ≤ metas.length) {post u w : SvmState} (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (wr1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (_ : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oMint) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)))
    (hvault : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oVault) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 4)))
    (tok : accKey b.sPre (b.slotPtr 6) = splTokenProgId) (sys : accKey b.sPre (b.slotPtr 7) = systemProgId)
    {l : UInt64} {q : Quote} {bump : UInt8}
    (hq : anyBuy (b.sPre.readU8 (b.slotPtr 1 + (ABI.accDataOffset + oStage))) (b.sPre.readU8 (b.slotPtr 1 + (ABI.accDataOffset + oGraduates)))
      (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oV0))) (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oFeeBps)))
      (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oVSol))) (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oVTok))) l b.sPre = .ok q b.sPre)
    (hp : CPI.systemTransfer (b.slotPtr 7) (b.slotPtr 0) (b.slotPtr 1) l b.sPre = .ok () u)
    (hu : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5) (b.slotPtr 2) q.out 6 tag (AccountView.keyPtr (b.slotPtr 1)) bump u = .ok () w)
    (tail : (do keep (b.slotPtr 1) q; watch (b.slotPtr 1) false) w = .ok () post)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId (metas[1]'(by omega)).key rent s)
    (facts : CoinFacts c (metas[3]'(by omega)).key) :
    ∃ t, step s (.buy l.toNat) = some t ∧ Shows c' progId (metas[1]'(by omega)).key rent t ∧
      (c'.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat + l.toNat = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat ∧
      (c'.acctOrEmpty (metas[5]'(by omega)).key).splAmount.toNat = (c.acctOrEmpty (metas[5]'(by omega)).key).splAmount.toNat + buyCoins s l.toNat ∧
      (∀ k a, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key → k ≠ (metas[4]'(by omega)).key →
        k ≠ (metas[5]'(by omega)).key → c.accts k = some a → c'.accts k = some a) ∧
      (∀ μ, Notes c (metas[1]'(by omega)).key μ →
        Notes c' (metas[1]'(by omega)).key (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have a4 := slot_at b nd (i := 4) (by omega)
  have a5 := slot_at b nd (i := 5) (by omega)
  have a6 := slot_at b nd (i := 6) (by omega)
  have a7 := slot_at b nd (i := 7) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have o34 := slot_order bounds b nd (i := 3) (j := 4) (by omega) (by omega)
  have o45 := slot_order bounds b nd (i := 4) (j := 5) (by omega) (by omega)
  have o56 := slot_order bounds b nd (i := 5) (j := 6) (by omega) (by omega)
  have o67 := slot_order bounds b nd (i := 6) (j := 7) (by omega) (by omega)
  rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at o12
  have keyV : byteArrayReadPubkey A.data 40 = (metas[4]'(by omega)).key := by
    rw [← a1.address (o := 40) (by omega), ← a4.key]; exact hvault
  rw [keyV] at hv
  have acV : b.acct ⟨4, by omega⟩ = v := acctOrEmpty_eq hv
  have ne01 : (metas[0]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (0:Nat) ≠ 1 by decide)) (nd _) (nd _)
  have ne45 : (metas[4]'(by omega)).key ≠ (metas[5]'(by omega)).key :=
    b.key_ne (i := ⟨4, by omega⟩) (j := ⟨5, by omega⟩) (Fin.ne_of_val_ne (show (4:Nat) ≠ 5 by decide)) (nd _) (nd _)
  rw [acV] at a4
  have l0 := a0.lo
  have P0 := paid rfl (room0 b (n := 200) (by decide)) a7.lo (by have := a7.hi; omega) sys l0 (by have := a0.hi; omega) a1.lo (by have := a1.hi; omega) (by omega)
    (by unfold accKey; rw [a0.key, a1.key]; exact ne01) (OwnRecord.of_bundle b (i := ⟨0, by omega⟩) (nd _)) (OwnRecord.of_bundle b (i := ⟨1, by omega⟩) (nd _)) hp
  have far : ∀ x : UInt64, (b.slotPtr 1).toNat + 80 ≤ x.toNat → u.mem x = b.sPre.mem x :=
    fun x hx => P0.mem x (by omega) (by omega) (by omega)
  have h4 := a4.hi
  have h5 := a5.hi
  have hs6 := a6.hi
  have c80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have c8 : ABI.accKeyOffset.toNat = 8 := rfl
  have c40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have kfar : ∀ i, (b.slotPtr 1).toNat + 80 ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → accKey u (b.slotPtr i) = accKey b.sPre (b.slotPtr i) := by
    intro i h1 h2
    have : (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact address_same (by omega) fun x _ _ => far x (by omega)
  have lfar : ∀ i, (b.slotPtr 1).toNat + 80 ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      u.readU64 (b.slotPtr i + ABI.accDataLenOffset) = b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) := by
    intro i h1 h2
    have : (b.slotPtr i + ABI.accDataLenOffset).toNat = (b.slotPtr i).toNat + 80 := u64_add_toNat_noWrap (by omega)
    exact word_same (by omega) fun x _ _ => far x (by omega)
  have ownfar : ∀ i (hi : i < metas.length), (b.slotPtr 1).toNat + 80 ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → OwnRecord u (b.slotPtr i) :=
    fun i hi h1 h2 => OwnRecord.of_header (OwnRecord.of_bundle b (i := ⟨i, hi⟩) (nd _)) P0.slots (by omega) fun x _ _ _ => far x (by omega)
  have ctx : AgaveAuto.TransferContext u (b.slotPtr 6) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5) (b.slotPtr 2) := by
    have l4 : (UInt64.ofNat v.data.size).toNat = v.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have l5 : (UInt64.ofNat (b.acct ⟨5, by omega⟩).data.size).toNat = (b.acct ⟨5, by omega⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e253 : (253 : UInt64).toNat = 253 := rfl
    refine ⟨a6.lo, by omega, (kfar 6 (by omega) (by omega)).trans tok, a4.lo, ?_, a5.lo, ?_, a3.lo, by omega, a2.lo, by omega, ?_, ?_,
      ownfar 4 (by omega) (by omega) (by omega), ownfar 5 (by omega) (by omega) (by omega), ownfar 2 (by omega) (by omega) (by omega)⟩
    · unfold Harness.readAccDataLen; rw [lfar 4 (by omega) (by omega), a4.len, l4]; omega
    · unfold Harness.readAccDataLen; rw [lfar 5 (by omega) (by omega), a5.len, l5]; omega
    · rw [kfar 4 (by omega) (by omega), kfar 5 (by omega) (by omega)]; unfold accKey; rw [a4.key, a5.key]; exact ne45
    · unfold spansDisjoint; omega
  have r1 := a1.lo
  have kp1 : (AccountView.keyPtr (b.slotPtr 1)).toNat = (b.slotPtr 1).toNat + 8 := u64_add_toNat_noWrap (by omega)
  have room2 : MathSpecs.StackRoom u 449 := by
    have hi : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    have e200 : (200 : UInt64).toNat = 200 := rfl
    have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
    have t : u.stackSp.toNat = 0x20003FFF8 - 200 := by
      rw [P0.sp, hEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hi, e200]
    exact ⟨by omega, by omega⟩
  have M := moved_signed P0.hand room2 ctx (by omega) (by omega) hu
  obtain ⟨_, m, tail', last⟩ := (bind_ok_iff ..).mp tail
  replace tail : keep (b.slotPtr 1) q w = .ok () m := tail'
  clear tail'
  unfold keep at tail
  svm_symexec tail
  simp only [dataW] at hq hadd hadd_1 hw₁ hw₂ hw₃ hw₄
  have wdS : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + oStage) = stageByte s.pool :=
    (a1.bytes 2 (by omega)).trans (sh.more _ hA).stage
  have wdG : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + oGraduates) = gradByte s.cfg.graduates :=
    (a1.bytes 3 (by omega)).trans (sh.more _ hA).graduates
  have wdF : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oFeeBps)).toNat = s.cfg.feeBps :=
    (congrArg UInt64.toNat (a1.word (o := 136) (by omega))).trans (sh.more _ hA).fee
  have wd104 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVSol) = byteArrayReadU64 A.data 104 := a1.word (o := 104) (by omega)
  have wd112 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVTok) = byteArrayReadU64 A.data 112 := a1.word (o := 112) (by omega)
  have wd120 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCreatorFees) = byteArrayReadU64 A.data 120 := a1.word (o := 120) (by omega)
  have wd128 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oPadFees) = byteArrayReadU64 A.data 128 := a1.word (o := 128) (by omega)
  have wdV : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oV0)).toNat = s.cfg.v0 :=
    (congrArg UInt64.toNat (a1.word (o := 176) (by omega))).trans (sh.more _ hA).v0
  rw [wdS, wdG, wd104, wd112] at hq
  obtain ⟨_, rule⟩ := anyBuy_is_the_rule g (room0 b (n := 8) (by decide)).1 wdV wdF vS vT hq
  obtain ⟨r1', r2, r3, r4, r5, r6, r7, r8⟩ := rule
  have z5 : (b.acct ⟨5, by omega⟩).data.size = 165 := by
    have := size_of_len (a5.len) (by omega)
    rw [this, ← lfar 5 (by omega) (by omega), M.dstLen]; rfl
  have hC := exists_of_size (c := c) (k := (metas[5]'(by omega)).key) (by rw [show (c.acctOrEmpty (metas[5]'(by omega)).key).data.size = 165 from z5]; decide)
  have h0' := a0.hi; have h1' := a1.hi
  have l1 := a1.lo; have l4 := a4.lo; have l5 := a5.lo
  have d1 := a1.dp; have d4 := a4.dp; have d5 := a5.dp
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q4 : (b.slotPtr 4 + ABI.accLamportsOffset).toNat = (b.slotPtr 4).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q5 : (b.slotPtr 5 + ABI.accLamportsOffset).toNat = (b.slotPtr 5).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e109 : (109 : UInt64).toNat = 109 := rfl
  have t4 : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d4, e64]
  have t5 : (AccountView.dataPtr (b.slotPtr 5) + 64).toNat = (b.slotPtr 5).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d5, e64]
  have n4 : (AccountView.dataPtr (b.slotPtr 4) + 109).toNat = (b.slotPtr 4).toNat + 197 := by rw [u64_add_toNat_noWrap (by omega), d4, e109]
  have wu : ∀ p : UInt64, (b.slotPtr 0).toNat ≤ p.toNat → p.toNat + 8 ≤ (b.slotPtr 1).toNat + 88 + 136 → w.readU64 p = u.readU64 p :=
    fun p h1 h2 => word_same (by omega) fun x _ _ => M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)
  have us : ∀ p : UInt64, (b.slotPtr 1).toNat + 80 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → u.readU64 p = b.sPre.readU64 p :=
    fun p h1 h2 => word_same h2 fun x _ _ => far x (by omega)
  have o4 : (AccountView.ownerPtr (b.slotPtr 4)).toNat = (b.slotPtr 4).toNat + 40 := u64_add_toNat_noWrap (by omega)
  have kp3 : (AccountView.keyPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 8 := u64_add_toNat_noWrap (by omega)
  -- the coins of the vault
  have mint4 : byteArrayReadPubkey v.data 0 = (metas[3]'(by omega)).key := by
    rw [← a4.address (o := 0) (by omega), ← a3.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      ← address_same (s := b.sPre) (t := u) (p := AccountView.keyPtr (b.slotPtr 3)) (by omega) fun x _ _ => far x (by omega), ← M.srcMint]
    exact (address_same (by omega) fun x _ _ => (M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (far x (by omega))).symm
  have H4 : Holds (metas[3]'(by omega)).key v :=
    ⟨a4.owner.symm.trans ((address_same (by omega) fun x _ _ => far x (by omega)).symm.trans M.srcOwner), zv, mint4⟩
  have plain4 : u.readU32 (AccountView.dataPtr (b.slotPtr 4) + 109) = 0 :=
    (word32_same (by omega) fun x _ _ => far x (by omega)).trans ((a4.word32 (o := 109) (by omega)).trans (facts.plain _ _ hv H4))
  have bal4 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64) = v.splAmount := a4.word (o := 64) (by omega)
  have bal5 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 5) + 64) = (c.acctOrEmpty (metas[5]'(by omega)).key).splAmount := a5.word (o := 64) (by omega)
  have Md := M.debit; have Ms := M.src; have Mt := M.dst
  rw [us _ (by omega) (by omega), bal4] at Md Ms
  rw [us _ (by omega) (by omega), bal5] at Mt
  -- what the program wrote itself
  have P : (AccountView.dataPtr (b.slotPtr 1)).toNat + 136 < 2 ^ 64 := by omega
  have same2 : ∀ o : UInt64, 104 ≤ o.toNat → o.toNat + 8 ≤ 136 →
      w.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) := by
    intro o o1 o2
    have : (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := by rw [u64_add_toNat_noWrap (by omega), d1]
    exact (wu _ (by omega) (by omega)).trans (us _ (by omega) (by omega))
  rw [same2 oCreatorFees (by decide) (by decide), wd120] at hadd hw₃
  rw [same2 oPadFees (by decide) (by decide), wd128] at hadd_1 hw₄
  obtain ⟨m104, m112, m120, m128, mmem⟩ := four_words (s := w) (t := m) P (by rw [hw₄, hw₃, hw₂, hw₁])
  have mw : ∀ p : UInt64, p.toNat + 8 ≤ (b.slotPtr 1).toNat + 192 ∨ (b.slotPtr 1).toNat + 224 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → m.readU64 p = w.readU64 p :=
    fun p p1 p2 => word_same p2 fun x _ _ => mmem x (by omega)
  have mlam1 : m.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = A.lamports + l := by
    rw [mw _ (by omega) (by omega), wu _ (by omega) (by omega), P0.dst, a1.lam]
  have mlam0 : m.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports - l := by
    rw [mw _ (by omega) (by omega), wu _ (by omega) (by omega), P0.src, a0.lam]; rfl
  have hi2 : STACK_MEM_HI.toNat < 2 ^ 40 := by decide
  have msp : m.stackSp = w.stackSp ∧ m.unixTimestamp = c.unixTimestamp := by
    rw [hw₄, hw₃, hw₂, hw₁]; exact ⟨rfl, M.clock.trans P0.clock⟩
  have usp : 40 < m.stackSp.toNat ∧ m.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h := M.sp
    have h' : u.stackSp.toNat = 0x20003FFF8 - 200 := by
      rw [P0.sp, show b.sPre.stackSp = STACK_MEM_HI from rfl]; decide
    have : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    rw [msp.1]; omega
  have away := (watch_ok last usp.1 usp.2 (by omega)).1
  have up : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → (p.toNat + 8 ≤ (b.slotPtr 1).toNat + 280 ∨ (b.slotPtr 1).toNat + 304 ≤ p.toNat) →
      post.readU64 p = m.readU64 p := fun p p0 p1 p2 => word_same p1 fun x _ _ => away x (by omega) (by omega)
  have at1 : ∀ o : UInt64, o.toNat ≤ 216 → (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d1]
  have c104 : (104 : UInt64).toNat = 104 := rfl
  have c112 : (112 : UInt64).toNat = 112 := rfl
  have c120 : (120 : UInt64).toNat = 120 := rfl
  have c128 : (128 : UInt64).toNat = 128 := rfl
  have g104 := at1 104 (by decide); have g112 := at1 112 (by decide); have g120 := at1 120 (by decide); have g128 := at1 128 (by decide)
  have p104 := (up _ (by omega) (by omega) (by omega)).trans m104
  have p112 := (up _ (by omega) (by omega) (by omega)).trans m112
  have p120 := (up _ (by omega) (by omega) (by omega)).trans m120
  have p128 := (up _ (by omega) (by omega) (by omega)).trans m128
  have pw : ∀ p : UInt64, (b.slotPtr 1).toNat + 304 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → post.readU64 p = w.readU64 p :=
    fun p p1 p2 => (up p (by omega) p2 (by omega)).trans (mw p (by omega) p2)
  have lam1 := (up (b.slotPtr 1 + ABI.accLamportsOffset) (by omega) (by omega) (by omega)).trans mlam1
  have lam0 := (up (b.slotPtr 0 + ABI.accLamportsOffset) (by omega) (by omega) (by omega)).trans mlam0
  have enough := P0.enough
  have fits := P0.fits
  rw [a0.lam, show (b.acct ⟨0, by omega⟩).lamports = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports from rfl] at enough
  rw [a1.lam] at fits
  have rp := sh.rentPos
  have lamN : (A.lamports + l).toNat = A.lamports.toNat + l.toNat := u64_add_toNat_noWrap fits
  have coins : buyCoins s l.toNat = q.out.toNat := r3.symm
  have rightsOf : ∀ i (hi : i < metas.length), SplTokenSpecs.accCallerWritable u (b.slotPtr i) = true → metaIsWritable metas (metas[i]'hi).key = true :=
    fun i hi h => (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := u) (P0.rights.trans rfl) hi (b.hNonDup ⟨i, hi⟩ (nd _))).mp h
  have w0 := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := b.sPre) rfl (j := 0) (by omega) (b.hNonDup ⟨0, by omega⟩ (nd _))).mp P0.fromW
  obtain ⟨⟨A', hA', oA', zA', b0, lA', words, low, v', hv', zv', av'⟩, pay, coinsIn, rest⟩ :=
    trade_back bounds b nd (f := 104) (e := 136) (by decide) (by decide) (by decide) (iv := 4) (ic := 5) (by omega) (by omega) (by omega) (post := post) live (a1.w.mp wr1)
      (rightsOf 4 (by omega) M.srcW) (rightsOf 5 (by omega) M.dstW)
      hA zA bA keyV hv zv hC z5
      (fun x x0 x1 x2 x3 xn x4 x5 x6 x7 => (away x x0 (by omega)).trans <| (mmem x (by omega)).trans
        ((M.mem x x0 (by omega) (by omega) (by omega) (by omega)).trans (P0.mem x x0 (by omega) (by omega))))
      (by rw [lam1]; intro h; have := congrArg UInt64.toNat h; rw [lamN] at this; change _ = 0 at this; omega)
      (by rw [pw _ (by omega) (by omega), M.srcLam plain4]; exact us _ (by omega) (by omega))
      (by rw [pw _ (by omega) (by omega), M.dstLam plain4]; exact us _ (by omega) (by omega))
  have pay := pay w0
  rw [← com] at hA' hv' pay coinsIn rest
  have notes : ∀ μ, Notes c (metas[1]'(by omega)).key μ → Notes c' (metas[1]'(by omega)).key
      (μ.next (!s.pool) s.pool (s.vSol + net (bpsNow s) l.toNat) (s.vTok - buyCoins s l.toNat) (seen c.unixTimestamp)) := by
    intro μ n a ha
    rw [hA'] at ha; cases ha
    refine marks_next last usp.1 usp.2 (by omega) (d := A.data) ?_ (fun i _ h => words i h) (u64_same fun i _ _ => low i (by omega) (by omega)) ?_
      (by rw [m104]; exact r1') (by rw [m112]; exact r2) (by rw [msp.2]) (n _ hA)
    · intro i i1 i2
      have e : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have q := at1 (UInt64.ofNat i) (by omega)
      rw [← a1.word (by omega)]
      exact word_same (by omega) fun x _ _ => (mmem x (by omega)).trans
        ((M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)).trans (far x (by omega)))
    · have q := at1 oStage (by decide)
      have e : oStage.toNat = 2 := rfl
      exact ((mmem _ (by omega)).trans
        ((M.mem _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (far _ (by omega)))).trans wdS
  have cond : 0 < buyCoins s l.toNat ∧ minTok s.cfg.graduates s.pool ≤ s.vTok - buyCoins s l.toNat :=
    ⟨r4, by exact r6⟩
  refine ⟨_, by unfold step; exact ite_eq_left cond, ⟨rp, fun a ha => by rw [hA'] at ha; cases ha; exact (sh.more _ hA).same fun i h h' => low i (by omega) h', A', hA', oA'.trans oA, zA', b0, ?_, ?_, ?_, ?_, ?_, v', hv', zv', ?_⟩, ?_, ?_, rest, notes⟩
  · rw [words 104 (by omega), show UInt64.ofNat 104 = 104 from rfl, p104]; exact r1'
  · rw [words 112 (by omega), show UInt64.ofNat 112 = 112 from rfl, p112]; exact r2
  · rw [words 120 (by omega), show UInt64.ofNat 120 = 120 from rfl, p120, u64_add_toNat_noWrap hadd, cF, r7]
  · rw [words 128 (by omega), show UInt64.ofNat 128 = 128 from rfl, p128, u64_add_toNat_noWrap hadd_1, pF, r8]
  · rw [lA', lam1, lamN]; dsimp only; omega
  · rw [av', pw _ (by omega) (by omega), Ms]; dsimp only; rw [coins]; omega
  · rw [pay, lam0, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough)]; omega
  · rw [coinsIn, pw _ (by omega) (by omega), Mt, coins]

/-- Instruction 1, whole. If the network accepts a purchase and something changed, then the change is exactly the
purchase of the rules, for the lamports written in the instruction: the curve shows the new state, the buyer paid
exactly those lamports, the buyer's coin account has the coins of the rules more, and no other account on the chain
is different.

Hypotheses: the transaction fits the network's limits (`bounds`) and lists each account once (`nodup`); its writable
accounts hold some lamports (`live`); the account in place 1 is a curve that shows a good state `s` (`hk`, `sh`, `g`);
and the token program keeps its own facts about the coin (`coin`). The token program and the system program are the
framework's models. -/
theorem buy_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 1)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) :
    ∃ t buyer vault coins, step s (.buy (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      (metas[0]?).map TxAccMeta.key = some buyer ∧ (metas[4]?).map TxAccMeta.key = some vault ∧ (metas[5]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty buyer).lamports.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty buyer).lamports.toNat ∧
      (c'.acctOrEmpty coins).splAmount.toNat = (c.acctOrEmpty coins).splAmount.toNat + buyCoins s (byteArrayReadU64 ix 1).toNat ∧
      (∀ k' a, k' ≠ buyer → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [show ((1 : UInt8) == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 8) (body := fun a0 pid p l => buy a0 pid p l) hBranch
  unfold buy requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h8 : 8 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 41
  obtain ⟨q, sq, hq, tail⟩ := (bind_ok_iff ..).mp hBranch
  have same := anyBuy_state hq
  subst same
  obtain ⟨_, tail⟩ := SymExec.step_require tail
  obtain ⟨⟨⟩, u, hp, tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨bump, _, hb, tail⟩ := (bind_ok_iff ..).mp tail
  cases hb
  obtain ⟨⟨⟩, w, hu, tail⟩ := (bind_ok_iff ..).mp tail
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 17 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a1 := slot_at b (fun _ => rfl) (i := 1) (by omega)
  have a3 := slot_at b (fun _ => rfl) (i := 3) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have mk : byteArrayReadPubkey A.data 8 = (metas[3]'(by omega)).key := by
    rw [← a1.address (o := 8) (by omega), ← a3.key]; exact hreq_4
  unfold Coin at coin
  rw [acctOrEmpty_eq hA, mk] at coin
  obtain ⟨t, st, sh', pay, more, rest⟩ := buy_core bounds b (fun _ => rfl) h8 com live hreq hreq_4 hreq_5 htokProg hsysProg hq hp hu tail g sh coin
  simp only [am] at st pay more
  exact ⟨t, _, _, _, st, sh', at_key (by omega), at_key (by omega), at_key (by omega), pay, more, rest⟩
end Promises.Whole
