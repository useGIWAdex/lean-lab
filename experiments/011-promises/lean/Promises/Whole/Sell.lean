/- Instruction 2, a sale, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Whole.Claim
import Promises.Whole.Trade
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

theorem dataW (a : AccountView) (o : UInt64) : a + (ABI.accDataOffset + o) = AccountView.dataPtr a + o := (UInt64.add_assoc ..).symm

theorem size_of_len {n : Nat} {w : UInt64} (h : w = UInt64.ofNat n) (small : n < 2 ^ 64) : n = w.toNat := by
  rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem room0 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (b : TxSlotBundle c metas signers ix progId metas.length) {n : Nat} (h : n ≤ 8589934584) : MathSpecs.StackRoom b.sPre n := by
  have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hHi : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  exact ⟨by rw [hEq, hHi]; omega, by rw [hEq]; exact Nat.le_refl _⟩

theorem sell_core
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (h6 : 6 ≤ metas.length) {post u : SvmState} (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (wr0 : b.sPre.readU8 (b.slotPtr 0 + ABI.accIsWritableOffset) ≠ 0)
    (wr1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (_ : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oMint) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)))
    (hvault : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oVault) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 3)))
    (tok : accKey b.sPre (b.slotPtr 5) = splTokenProgId)
    {amt : UInt64} {q : Quote} (pos : amt > 0)
    (hq : anySell (b.sPre.readU8 (b.slotPtr 1 + (ABI.accDataOffset + oStage))) (b.sPre.readU8 (b.slotPtr 1 + (ABI.accDataOffset + oGraduates)))
      (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oV0))) (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oFeeBps)))
      (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oVSol))) (b.sPre.readU64 (b.slotPtr 1 + (ABI.accDataOffset + oVTok))) amt b.sPre = .ok q b.sPre)
    (hu : CPI.tokenTransferChecked (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 0) amt 6 b.sPre = .ok () u)
    (tail : (do payOut (b.slotPtr 1) (b.slotPtr 0) q.out; keep (b.slotPtr 1) q; watch (b.slotPtr 1) false) u = .ok () post)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId (metas[1]'(by omega)).key rent s)
    (facts : CoinFacts c (metas[2]'(by omega)).key) :
    ∃ t, step s (.sell amt.toNat) = some t ∧ Shows c' progId (metas[1]'(by omega)).key rent t ∧
      (c'.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat + t.sol =
        (c.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat + s.sol ∧
      (c'.acctOrEmpty (metas[4]'(by omega)).key).splAmount.toNat + amt.toNat = (c.acctOrEmpty (metas[4]'(by omega)).key).splAmount.toNat ∧
      (∀ k a, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key → k ≠ (metas[3]'(by omega)).key →
        k ≠ (metas[4]'(by omega)).key → c.accts k = some a → c'.accts k = some a) ∧
      (∀ μ, Notes c (metas[1]'(by omega)).key μ →
        Notes c' (metas[1]'(by omega)).key (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have a4 := slot_at b nd (i := 4) (by omega)
  have a5 := slot_at b nd (i := 5) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have o34 := slot_order bounds b nd (i := 3) (j := 4) (by omega) (by omega)
  have o45 := slot_order bounds b nd (i := 4) (j := 5) (by omega) (by omega)
  rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at o12
  have keyV : byteArrayReadPubkey A.data 40 = (metas[3]'(by omega)).key := by
    rw [← a1.address (o := 40) (by omega), ← a3.key]; exact hvault
  rw [keyV] at hv
  have acV : b.acct ⟨3, by omega⟩ = v := acctOrEmpty_eq hv
  have ne34 : (metas[3]'(by omega)).key ≠ (metas[4]'(by omega)).key :=
    b.key_ne (i := ⟨3, by omega⟩) (j := ⟨4, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 4 by decide)) (nd _) (nd _)
  rw [acV] at a3
  have lo2 := a2.lo
  have ctx : AgaveAuto.TransferContext b.sPre (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 2) (b.slotPtr 3) (b.slotPtr 0) := by
    have h4 := a4.hi
    have h5 := a5.hi
    have l3 : (UInt64.ofNat v.data.size).toNat = v.data.size := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have l4 : (UInt64.ofNat (b.acct ⟨4, by omega⟩).data.size).toNat = (b.acct ⟨4, by omega⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have e253 : (253 : UInt64).toNat = 253 := rfl
    refine ⟨a5.lo, by omega, tok, a4.lo, ?_, a3.lo, ?_, a2.lo, by omega, a0.lo, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Harness.readAccDataLen; rw [a4.len, l4]; omega
    · unfold Harness.readAccDataLen; rw [a3.len, l3]; omega
    · unfold accKey; rw [a4.key, a3.key]; exact ne34.symm
    · unfold spansDisjoint; omega
    · exact OwnRecord.of_bundle b (i := ⟨4, by omega⟩) (nd _)
    · exact OwnRecord.of_bundle b (i := ⟨3, by omega⟩) (nd _)
    · exact OwnRecord.of_bundle b (i := ⟨0, by omega⟩) (nd _)
  have M := moved rfl (room0 b (by decide)) ctx hu
  obtain ⟨_, u₀, tail₁, tail₂⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨_, m, tail₂, last⟩ := (bind_ok_iff ..).mp tail₂
  clear tail
  have tail : (do payOut (b.slotPtr 1) (b.slotPtr 0) q.out; keep (b.slotPtr 1) q) u = .ok () m := (bind_ok_iff ..).mpr ⟨_, _, tail₁, tail₂⟩
  clear tail₁ tail₂
  unfold payOut keep at tail
  svm_symexec tail
  simp only [dataW] at hq hadd_1 hadd_2 hu₃ hu₄ hu₅ hu₆
  have wdS : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + oStage) = stageByte s.pool :=
    (a1.bytes 2 (by omega)).trans (sh.more _ hA).stage
  have wdF : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oFeeBps)).toNat = s.cfg.feeBps :=
    (congrArg UInt64.toNat (a1.word (o := 136) (by omega))).trans (sh.more _ hA).fee
  have wd104 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVSol) = byteArrayReadU64 A.data 104 := a1.word (o := 104) (by omega)
  have wd112 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVTok) = byteArrayReadU64 A.data 112 := a1.word (o := 112) (by omega)
  have wd120 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCreatorFees) = byteArrayReadU64 A.data 120 := a1.word (o := 120) (by omega)
  have wd128 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oPadFees) = byteArrayReadU64 A.data 128 := a1.word (o := 128) (by omega)
  have wdG : b.sPre.readU8 (AccountView.dataPtr (b.slotPtr 1) + oGraduates) = gradByte s.cfg.graduates :=
    (a1.bytes 3 (by omega)).trans (sh.more _ hA).graduates
  have wdV : (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + oV0)).toNat = s.cfg.v0 :=
    (congrArg UInt64.toNat (a1.word (o := 176) (by omega))).trans (sh.more _ hA).v0
  rw [wdS, wdG, wd104, wd112] at hq
  obtain ⟨_, rule⟩ := anySell_is_the_rule g (room0 b (n := 8) (by decide)).1 wdV wdF vS vT hq
  obtain ⟨rw_, r1, r2, r3, r4, r5, r6, r7⟩ := rule
  -- the two coin accounts
  have z4 : (b.acct ⟨4, by omega⟩).data.size = 165 := by
    have := size_of_len (a4.len) (by have := a4.hi; omega)
    rw [this, M.srcLen]; rfl
  have hC := exists_of_size (c := c) (k := (metas[4]'(by omega)).key) (by rw [show (c.acctOrEmpty (metas[4]'(by omega)).key).data.size = 165 from z4]; decide)
  have l0 := a0.lo; have l1 := a1.lo; have l3 := a3.lo; have l4 := a4.lo
  have h0' := a0.hi; have h1' := a1.hi; have h3' := a3.hi; have h4' := a4.hi
  have d1 := a1.dp; have d3 := a3.dp; have d4 := a4.dp
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q3 : (b.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.slotPtr 3).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q4 : (b.slotPtr 4 + ABI.accLamportsOffset).toNat = (b.slotPtr 4).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have t3 : (AccountView.dataPtr (b.slotPtr 3) + 64).toNat = (b.slotPtr 3).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d3, e64]
  have t4 : (AccountView.dataPtr (b.slotPtr 4) + 64).toNat = (b.slotPtr 4).toNat + 152 := by rw [u64_add_toNat_noWrap (by omega), d4, e64]
  have uw : ∀ p : UInt64, (b.slotPtr 0).toNat ≤ p.toNat → p.toNat + 8 ≤ (b.slotPtr 1).toNat + 88 + 136 → u.readU64 p = b.sPre.readU64 p :=
    fun p h1 h2 => word_same (by omega) fun x _ _ => M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)
  have mintOf : ∀ (i : Nat) (hi : i < metas.length) (B : ChainAcct), SlotAt b i (metas[i]'hi).key B → B.data.size = 165 →
      (i = 3 ∨ i = 4) → readPubkey u (AccountView.dataPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 2)) →
      byteArrayReadPubkey B.data 0 = (metas[2]'(by omega)).key := by
    intro i hi B at_ z who same
    rw [← at_.address (o := 0) (by omega), ← a2.key, ← same]
    have d := at_.dp
    have dh := at_.hi
    have e8 : (8 : UInt64).toNat = 8 := rfl
    have e16 : (16 : UInt64).toNat = 16 := rfl
    have e24 : (24 : UInt64).toNat = 24 := rfl
    have w : ∀ p : UInt64, (b.slotPtr i).toNat + 88 ≤ p.toNat → p.toNat + 8 ≤ (b.slotPtr i).toNat + 120 → b.sPre.readU64 p = u.readU64 p := by
      intro p p1 p2
      refine (word_same (by omega) fun x _ _ => ?_).symm
      rcases who with rfl | rfl <;> exact M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    unfold readPubkey
    rw [w _ (by omega) (by omega), w _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega),
      w _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega),
      w _ (by rw [u64_add_toNat_noWrap (by omega)]; omega) (by rw [u64_add_toNat_noWrap (by omega)]; omega)]
  have H3 : Holds (metas[2]'(by omega)).key v := ⟨a3.owner.symm.trans M.dstOwner, zv, mintOf 3 (by omega) v a3 zv (Or.inl rfl) M.dstMint⟩
  have H4 : Holds (metas[2]'(by omega)).key (b.acct ⟨4, by omega⟩) :=
    ⟨a4.owner.symm.trans M.srcOwner, z4, mintOf 4 (by omega) _ a4 z4 (Or.inr rfl) M.srcMint⟩
  have cap := facts.cap _ _ _ _ ne34 hv hC H3 H4
  have plain4 : b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 4) + 109) = 0 :=
    (a4.word32 (o := 109) (by omega)).trans (facts.plain _ _ hC H4)
  have bal3 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) = v.splAmount := a3.word (o := 64) (by omega)
  have bal4 : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64) = (b.acct ⟨4, by omega⟩).splAmount := a4.word (o := 64) (by omega)
  have Md := M.debit; have Ms := M.src; have Mt := M.dst
  rw [bal4, show (b.acct ⟨4, by omega⟩).splAmount = (c.acctOrEmpty (metas[4]'(by omega)).key).splAmount from rfl] at Md Ms
  rw [bal3] at Mt
  -- what the program wrote itself
  have P : (AccountView.dataPtr (b.slotPtr 1)).toNat + 136 < 2 ^ 64 := by omega
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have same2 : ∀ o : UInt64, 104 ≤ o.toNat → o.toNat + 8 ≤ 136 →
      u₂.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) = b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) := by
    intro o o1 o2
    have : (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := by rw [u64_add_toNat_noWrap (by omega), d1]
    rw [hu₂, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      hu₁, readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)]
    exact uw _ (by omega) (by omega)
  rw [same2 oCreatorFees (by decide) (by decide), wd120] at hadd_1 hu₅
  rw [same2 oPadFees (by decide) (by decide), wd128] at hadd_2 hu₆
  obtain ⟨m104, m112, m120, m128, mmem⟩ := four_words (s := u₂) (t := m) P (by rw [hu₆, hu₅, hu₄, hu₃])
  have umem : ∀ x : UInt64, ¬ ((b.slotPtr 0).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 80) →
      ¬ ((b.slotPtr 1).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 1).toNat + 80) → u₂.mem x = u.mem x := by
    intro x x0 x1
    rw [hu₂, out _ _ _ _ (by omega) (by omega), hu₁, out _ _ _ _ (by omega) (by omega)]
  have mu : ∀ p : UInt64, (b.slotPtr 1).toNat + 224 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → m.readU64 p = u.readU64 p :=
    fun p p1 p2 => word_same p2 fun x _ _ => (mmem x (by omega)).trans (umem x (by omega) (by omega))
  have mlam1 : m.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = A.lamports - q.out := by
    rw [word_same (s := u₂) (by omega) fun x _ _ => mmem x (by omega), hu₂,
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), hu₁, readU64_writeU64_same',
      uw _ (by omega) (by omega), a1.lam]
  have mlam0 : m.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (b.acct ⟨0, by omega⟩).lamports + q.out := by
    rw [word_same (s := u₂) (by omega) fun x _ _ => mmem x (by omega), hu₂, readU64_writeU64_same', uw _ (by omega) (by omega), a0.lam]
  have hi2 : STACK_MEM_HI.toNat < 2 ^ 40 := by decide
  have msp : m.stackSp = u.stackSp ∧ m.unixTimestamp = c.unixTimestamp := by
    rw [hu₆, hu₅, hu₄, hu₃, hu₂, hu₁]; exact ⟨rfl, M.clock⟩
  have usp : 40 < m.stackSp.toNat ∧ m.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h := M.sp
    rw [show b.sPre.stackSp = STACK_MEM_HI from rfl] at h
    have : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
    rw [msp.1]; omega
  have far := (watch_ok last usp.1 usp.2 (by omega)).1
  have up : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → (p.toNat + 8 ≤ (b.slotPtr 1).toNat + 280 ∨ (b.slotPtr 1).toNat + 304 ≤ p.toNat) →
      post.readU64 p = m.readU64 p := fun p p0 p1 p2 => word_same p1 fun x _ _ => far x (by omega) (by omega)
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
  have pu : ∀ p : UInt64, (b.slotPtr 1).toNat + 304 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → post.readU64 p = u.readU64 p :=
    fun p p1 p2 => (up p (by omega) p2 (by omega)).trans (mu p (by omega) p2)
  have lam1 := (up (b.slotPtr 1 + ABI.accLamportsOffset) (by omega) (by omega) (by omega)).trans mlam1
  have lam0 := (up (b.slotPtr 0 + ABI.accLamportsOffset) (by omega) (by omega) (by omega)).trans mlam0
  rw [uw _ (by omega) (by omega), a0.lam] at hadd
  rw [uw _ (by omega) (by omega), a1.lam] at hsub
  -- the rules
  have leaves := (sell_leaves g r4).1
  have cov := g.covered
  have rp := sh.rentPos
  have netLe : pays s amt.toNat ≤ worth s amt.toNat := Nat.sub_le _ _
  have enough : pays s amt.toNat ≤ s.sol := by omega
  change q.vSol.toNat = s.vSol - worth s amt.toNat at r1
  change q.out.toNat = pays s amt.toNat at r5
  have lamN : (A.lamports - q.out).toNat = A.lamports.toNat - q.out.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hsub)
  have pos' : 0 < amt.toNat := UInt64.lt_iff_toNat_lt.mp pos
  have out' : amt.toNat ≤ s.out := by unfold State.out; omega
  have wv := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := b.sPre) rfl (j := 3) (by omega) (b.hNonDup ⟨3, by omega⟩ (nd _))).mp M.dstW
  have wc := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := b.sPre) rfl (j := 4) (by omega) (b.hNonDup ⟨4, by omega⟩ (nd _))).mp M.srcW
  obtain ⟨⟨A', hA', oA', zA', b0, lA', words, low, v', hv', zv', av'⟩, pay, coinsOut, rest⟩ :=
    trade_back bounds b nd (f := 104) (e := 136) (by decide) (by decide) (by decide) (iv := 3) (ic := 4) (by omega) (by omega) (by omega) (post := post) live (a1.w.mp wr1) wv wc
      hA zA bA keyV hv zv hC z4
      (fun x x0 x1 x2 x3 xn x4 x5 x6 x7 => (far x x0 (by omega)).trans <| (mmem x (by omega)).trans ((umem x (by omega) (by omega)).trans
        (M.mem x x0 (by omega) (by omega) (by omega) (by omega))))
      (by rw [lam1]; intro h; have := congrArg UInt64.toNat h; rw [lamN] at this; change _ = 0 at this; omega)
      (by rw [pu _ (by omega) (by omega)]; exact M.dstLam plain4)
      (by rw [pu _ (by omega) (by omega)]; exact M.srcLam plain4)
  have pay := pay (a0.w.mp wr0)
  rw [← com] at hA' hv' pay coinsOut rest
  have notes : ∀ μ, Notes c (metas[1]'(by omega)).key μ → Notes c' (metas[1]'(by omega)).key
      (μ.next (!s.pool) s.pool (s.vSol - worth s amt.toNat) (s.vTok + amt.toNat) (seen c.unixTimestamp)) := by
    intro μ n a ha
    rw [hA'] at ha; cases ha
    refine marks_next last usp.1 usp.2 (by omega) (d := A.data) ?_ (fun i _ h => words i h) (u64_same fun i _ _ => low i (by omega) (by omega)) ?_
      (by rw [m104]; exact r1) (by rw [m112]; exact r3) (by rw [msp.2]) (n _ hA)
    · intro i i1 i2
      have e : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have q := at1 (UInt64.ofNat i) (by omega)
      rw [← a1.word (by omega)]
      exact word_same (by omega) fun x _ _ => (mmem x (by omega)).trans ((umem x (by omega) (by omega)).trans
        (M.mem x (by omega) (by omega) (by omega) (by omega) (by omega)))
    · have q := at1 oStage (by decide)
      have e : oStage.toNat = 2 := rfl
      exact ((mmem _ (by omega)).trans ((umem _ (by omega) (by omega)).trans
        (M.mem _ (by omega) (by omega) (by omega) (by omega) (by omega)))).trans wdS
  refine ⟨_, by unfold step; exact ite_eq_left ⟨pos', rw_, out', r4, enough⟩, ⟨rp, fun a ha => by rw [hA'] at ha; cases ha; exact (sh.more _ hA).same fun i h h' => low i (by omega) h', A', hA', oA'.trans oA, zA', b0, ?_, ?_, ?_, ?_, ?_, v', hv', zv', ?_⟩, ?_, ?_, rest, notes⟩
  · rw [words 104 (by omega), show UInt64.ofNat 104 = 104 from rfl, p104]; exact r1
  · rw [words 112 (by omega), show UInt64.ofNat 112 = 112 from rfl, p112]; exact r3
  · rw [words 120 (by omega), show UInt64.ofNat 120 = 120 from rfl, p120, u64_add_toNat_noWrap hadd_1, cF, r6]
  · rw [words 128 (by omega), show UInt64.ofNat 128 = 128 from rfl, p128, u64_add_toNat_noWrap hadd_2, pF, r7]
  · rw [lA', lam1, lamN]; dsimp only; omega
  · rw [av', pu _ (by omega) (by omega), Mt]; dsimp only; omega
  · rw [pay, lam0, u64_add_toNat_noWrap hadd]; dsimp only
    rw [show (b.acct ⟨0, by omega⟩).lamports = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports from rfl]
    omega
  · rw [coinsOut, pu _ (by omega) (by omega), Ms]
    omega

/-- Instruction 2, whole. If the network accepts a sale and something changed, then the change is exactly the sale
of the rules, for the amount written in the instruction: the curve shows the new state, the seller has the SOL that
left it, the seller's coin account has that many coins less, and no other account on the chain is different.

Hypotheses: the transaction fits the network's limits (`bounds`) and lists each account once (`nodup`); its writable
accounts hold some lamports (`live`); the account in place 1 is a curve that shows a good state `s` (`hk`, `sh`, `g`);
and the token program keeps its own facts about the coin (`coin`). The token program itself is the framework's model. -/
theorem sell_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 2)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s)
    (coin : Coin c k) :
    ∃ t seller vault coins, step s (.sell (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      (metas[0]?).map TxAccMeta.key = some seller ∧ (metas[3]?).map TxAccMeta.key = some vault ∧ (metas[4]?).map TxAccMeta.key = some coins ∧
      (c'.acctOrEmpty seller).lamports.toNat + t.sol = (c.acctOrEmpty seller).lamports.toNat + s.sol ∧
      (c'.acctOrEmpty coins).splAmount.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty coins).splAmount.toNat ∧
      (∀ k' a, k' ≠ seller → k' ≠ k → k' ≠ vault → k' ≠ coins → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [show ((2 : UInt8) == 0) = false from rfl, show ((2 : UInt8) == 1) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 6) (body := fun a0 pid p l => sell a0 pid p l) hBranch
  unfold sell requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h6 : 6 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch 39
  obtain ⟨q, sq, hq, tail⟩ := (bind_ok_iff ..).mp hBranch
  have same := anySell_state hq
  subst same
  obtain ⟨_, tail⟩ := SymExec.step_require tail
  obtain ⟨⟨⟩, u, hu, tail⟩ := (bind_ok_iff ..).mp tail
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 17 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a1 := slot_at b (fun _ => rfl) (i := 1) (by omega)
  have a2 := slot_at b (fun _ => rfl) (i := 2) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have mk : byteArrayReadPubkey A.data 8 = (metas[2]'(by omega)).key := by
    rw [← a1.address (o := 8) (by omega), ← a2.key]; exact hreq_4
  unfold Coin at coin
  rw [acctOrEmpty_eq hA, mk] at coin
  obtain ⟨t, st, sh', pay, less, rest⟩ := sell_core bounds b (fun _ => rfl) h6 com live h_wr_0 hreq hreq_4 hreq_5 htokProg hreq_6 hq hu tail g sh coin
  have am' := am
  first
    | rw [am] at st less
    | (simp only [am] at st less)
  exact ⟨t, _, _, _, st, sh', at_key (by omega), at_key (by omega), at_key (by omega), pay, less, rest⟩
end Promises.Whole
