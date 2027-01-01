/- Instruction 6, the creator's purchase that stays in the vault, from the bytes of the transaction to the accounts on the
chain. No coin moves: SOL comes in, and the curve account writes down how many coins are held. -/
import Promises.Whole.Buy
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000

theorem ix_ptr (bounds : AgaveTxBounds c metas signers ix) :
    ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat ∧
    (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size + 32 < 2 ^ 64 := by
  have hNoWrap := bounds.2.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  omega

/-- What a held purchase did, from the state in which the program knows the time. -/
theorem held_core
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix)
    (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (h3 : 3 ≤ metas.length) {post s₁ u : SvmState} (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (wr1 : b.sPre.readU8 (b.slotPtr 1 + ABI.accIsWritableOffset) ≠ 0)
    (who : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 1) + oCreator) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr 0)))
    (sys : accKey b.sPre (b.slotPtr 2) = systemProgId)
    {now l held' : UInt64} {q : Quote} (hn : readNow b.sPre = .ok now s₁)
    (early : now < s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCliff))
    (hq : anyBuy (s₁.readU8 (AccountView.dataPtr (b.slotPtr 1) + oStage)) (s₁.readU8 (AccountView.dataPtr (b.slotPtr 1) + oGraduates))
      (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oV0)) (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oFeeBps))
      (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVSol)) (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oVTok)) l s₁ = .ok q s₁)
    (hh : held'.toNat = (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oHeld)).toNat + q.out.toNat)
    (hp : CPI.systemTransfer (b.slotPtr 2) (b.slotPtr 0) (b.slotPtr 1) l s₁ = .ok () u)
    (tail : (do keep (b.slotPtr 1) q; AccountView.writeDataU64 (b.slotPtr 1) oHeld held'; watch (b.slotPtr 1) false) u = .ok () post)
    {rent : Nat} {s : State} (g : Good s) (sh : Shows c progId (metas[1]'(by omega)).key rent s) :
    ∃ t, step s (.buyHeld c.unixTimestamp.toNat l.toNat) = some t ∧ Shows c' progId (metas[1]'(by omega)).key rent t ∧
      (c'.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat + l.toNat = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat ∧
      (∀ k a, k ≠ (metas[0]'(by omega)).key → k ≠ (metas[1]'(by omega)).key → c.accts k = some a → c'.accts k = some a) ∧
      (∀ μ, Notes c (metas[1]'(by omega)).key μ →
        Notes c' (metas[1]'(by omega)).key (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  have hEq : b.sPre.stackSp = STACK_MEM_HI := rfl
  have hHi : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have hLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  obtain ⟨nowIs, _, _, sm⟩ := readNow_is hn (by rw [hEq]; decide) (by rw [hEq]; exact Nat.le_refl _)
  have asked := readNow_asks hn (by rw [hEq]; decide)
  have sp1 := asked.sp
  rw [hEq, hHi] at sp1
  obtain ⟨A, hA, oA, zA, bA, vS, vT, cF, pF, lA, v, hv, zv, av⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at o12
  have ne01 : (metas[0]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (0:Nat) ≠ 1 by decide)) (nd _) (nd _)
  have l0 := a0.lo; have l1 := a1.lo; have l2 := a2.lo
  have h0 := a0.hi; have h1 := a1.hi; have h2 := a2.hi
  have d1 := a1.dp
  have kp : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → accKey s₁ (b.slotPtr i) = accKey b.sPre (b.slotPtr i) := by
    intro i i1 i2
    have c8 : ABI.accKeyOffset.toNat = 8 := rfl
    have : (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := u64_add_toNat_noWrap (by omega)
    exact address_same (by omega) fun x _ _ => sm x (by omega)
  have own : ∀ i (hi : i < metas.length), ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 → OwnRecord s₁ (b.slotPtr i) :=
    fun i hi i1 i2 => OwnRecord.of_header (OwnRecord.of_bundle b (i := ⟨i, hi⟩) (nd _)) asked.slots (by omega) fun x _ _ _ => sm x (by omega)
  have s64 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s₁.readU64 p = b.sPre.readU64 p := fun p p1 p2 =>
    word_same p2 fun x _ _ => sm x (by omega)
  have P0 := paid (asked.hand.trans rfl) ⟨by omega, by omega⟩ l2 (by omega) ((kp 2 l2 (by omega)).trans sys) l0 (by omega) l1 (by omega) (by omega)
    (by rw [kp 0 l0 (by omega), kp 1 l1 (by omega)]; unfold accKey; rw [a0.key, a1.key]; exact ne01) (own 0 (by omega) l0 (by omega)) (own 1 (by omega) l1 (by omega)) hp
  have at1 : ∀ o : UInt64, o.toNat ≤ 216 → (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d1]
  have of_ : ∀ i, i < 217 → (UInt64.ofNat i).toNat = i := fun i h => by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have rd : ∀ i, i + 8 ≤ 216 → s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat i) = byteArrayReadU64 A.data i := fun i h => by
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    rw [s64 _ (by omega) (by rw [this, of_ i (by omega)]; omega)]
    exact a1.word (by omega)
  have rb : ∀ i, i < 216 → s₁.mem (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat i) = byteArrayRead A.data i := fun i h => by
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    exact (sm _ (by omega)).trans (a1.bytes i (by omega))
  have M := sh.more _ hA
  rw [show s₁.readU8 (AccountView.dataPtr (b.slotPtr 1) + oStage) = stageByte s.pool from (rb 2 (by omega)).trans M.stage,
    show s₁.readU8 (AccountView.dataPtr (b.slotPtr 1) + oGraduates) = gradByte s.cfg.graduates from (rb 3 (by omega)).trans M.graduates] at hq
  obtain ⟨_, r1, r2, r3, r4, r5, r6, r7, r8⟩ := anyBuy_is_the_rule g (by omega) ((congrArg UInt64.toNat (rd 176 (by omega))).trans M.v0)
    ((congrArg UInt64.toNat (rd 136 (by omega))).trans M.fee) ((congrArg UInt64.toNat (rd 104 (by omega))).trans vS)
    ((congrArg UInt64.toNat (rd 112 (by omega))).trans vT) hq
  rw [show (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oHeld)).toNat = s.held from (congrArg UInt64.toNat (rd 160 (by omega))).trans M.held] at hh
  have early : c.unixTimestamp.toNat < s.cfg.cliff := by
    have := UInt64.lt_iff_toNat_lt.mp early
    rw [show (s₁.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCliff)).toNat = s.cfg.cliff from (congrArg UInt64.toNat (rd 144 (by omega))).trans M.cliff, nowIs] at this
    exact this
  obtain ⟨_, w, kept', tail⟩ := (bind_ok_iff ..).mp tail
  obtain ⟨_, m, wrote', last⟩ := (bind_ok_iff ..).mp tail
  clear tail
  have kept : keep (b.slotPtr 1) q u = .ok () w := kept'
  have wrote : AccountView.writeDataU64 (b.slotPtr 1) oHeld held' w = .ok () m := wrote'
  clear kept' wrote'
  unfold keep at kept
  svm_symexec kept
  svm_symexec wrote
  simp only [dataW] at *
  have c72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := u64_add_toNat_noWrap (by omega)
  have um : ∀ x : UInt64, (b.slotPtr 1).toNat + 80 ≤ x.toNat → u.mem x = s₁.mem x := fun x hx => P0.mem x (by omega) (by omega) (by omega)
  have ur : ∀ i, i + 8 ≤ 216 → u.readU64 (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat i) = byteArrayReadU64 A.data i := fun i h => by
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    rw [← rd i h]
    exact word_same (by rw [this, of_ i (by omega)]; omega) fun x _ _ => um x (by omega)
  rw [show u.readU64 (AccountView.dataPtr (b.slotPtr 1) + oCreatorFees) = byteArrayReadU64 A.data 120 from ur 120 (by omega)] at hadd hu₃
  rw [show u.readU64 (AccountView.dataPtr (b.slotPtr 1) + oPadFees) = byteArrayReadU64 A.data 128 from ur 128 (by omega)] at hadd_1 hu₄
  obtain ⟨m104, m112, m120, m128, mmem⟩ := four_words (s := u) (t := w) (P := AccountView.dataPtr (b.slotPtr 1)) (by omega) (by rw [hu₄, hu₃, hu₂, hu₁])
  have a160 := at1 oHeld (by decide)
  have c160 : oHeld.toNat = 160 := rfl
  have wm : ∀ x : UInt64, (x.toNat < (b.slotPtr 1).toNat + 248 ∨ (b.slotPtr 1).toNat + 256 ≤ x.toNat) → m.mem x = w.mem x := fun x hx => by
    rw [hw₁]; exact out _ _ _ _ (by omega) (by omega)
  have usp : 40 < m.stackSp.toNat ∧ m.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [show m.stackSp = u.stackSp by rw [hw₁, hu₄, hu₃, hu₂, hu₁]; rfl, P0.sp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by have : (200:UInt64).toNat = 200 := rfl; omega))]
    have : (200:UInt64).toNat = 200 := rfl
    omega
  have clock : m.unixTimestamp = c.unixTimestamp := by
    rw [hw₁, hu₄, hu₃, hu₂, hu₁]; exact P0.clock.trans (asked.clock.trans rfl)
  have away := (watch_ok last usp.1 usp.2 (by omega)).1
  have mw : ∀ x : UInt64, (x.toNat < (b.slotPtr 1).toNat + 192 ∨ (b.slotPtr 1).toNat + 224 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 1).toNat + 248 ∨ (b.slotPtr 1).toNat + 256 ≤ x.toNat) → m.mem x = u.mem x := fun x h h' =>
    (wm x h').trans (mmem x (by omega))
  have all : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < (b.slotPtr 0).toNat + 72 ∨ (b.slotPtr 0).toNat + 80 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 1).toNat + 72 ∨ (b.slotPtr 1).toNat + 80 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 1).toNat + 192 ∨ (b.slotPtr 1).toNat + 224 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 1).toNat + 248 ∨ (b.slotPtr 1).toNat + 256 ≤ x.toNat) →
      (x.toNat < (b.slotPtr 1).toNat + 280 ∨ (b.slotPtr 1).toNat + 304 ≤ x.toNat) → post.mem x = b.sPre.mem x := fun x h1 h2 h3 h4 h5 h6 =>
    (away x h1 h6).trans ((mw x h4 h5).trans ((P0.mem x h1 (by omega) (by omega)).trans (sm x h1)))
  have up : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ (b.slotPtr 1).toNat + 280 → post.readU64 p = m.readU64 p := fun p p0 p1 =>
    word_same (by omega) fun x _ _ => away x (by omega) (by omega)
  have mu : ∀ p : UInt64, p.toNat + 8 ≤ (b.slotPtr 1).toNat + 192 → m.readU64 p = u.readU64 p := fun p p1 =>
    word_same (by omega) fun x _ _ => mw x (by omega) (by omega)
  have mk : ∀ p : UInt64, p.toNat + 8 ≤ (b.slotPtr 1).toNat + 248 → m.readU64 p = w.readU64 p := fun p p1 =>
    word_same (by omega) fun x _ _ => wm x (by omega)
  have fits := P0.fits; have enough := P0.enough
  rw [s64 _ (by omega) (by omega), a1.lam] at fits
  rw [s64 _ (by omega) (by omega), a0.lam] at enough
  have lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = A.lamports + l := by
    rw [up _ (by omega) (by omega), mu _ (by omega), P0.dst, s64 _ (by omega) (by omega), a1.lam]
  have lam0 : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports - l := by
    rw [up _ (by omega) (by omega), mu _ (by omega), P0.src, s64 _ (by omega) (by omega), a0.lam]; rfl
  have lamN : (A.lamports + l).toNat = A.lamports.toNat + l.toNat := u64_add_toNat_noWrap fits
  have rp := sh.rentPos
  have wr := a1.w.mp wr1
  have w0 := (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := s₁) (asked.rights.trans rfl) (j := 0) (by omega) (b.hNonDup ⟨0, by omega⟩ (nd _))).mp P0.fromW
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd (i := 1) (by omega) hA wr (post := post)
    (fun x _ _ => all x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x _ _ => all x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (by rw [lam1]; intro h; have := congrArg UInt64.toNat h; rw [lamN] at this; change _ = 0 at this; omega)
  have pay := commitTx_acctOrEmpty_writable_lamports c metas signers post w0 (by omega) rfl (b.hNonDup ⟨0, by omega⟩ (nd _))
  change ((commitTx c metas signers post).acctOrEmpty (metas[0]'(by omega)).key).lamports = post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) at pay
  rw [lam0] at pay
  have other : ∀ k' a, k' ≠ (metas[0]'(by omega)).key → k' ≠ (metas[1]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a := by
    intro k' a ne ne' ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact ne hkj.symm)
    have j1 : 1 < j := Nat.lt_of_le_of_ne j0 (by rintro rfl; exact ne' hkj.symm)
    have := slot_order bounds b nd j1 hj
    rw [show b.acct ⟨1, _⟩ = A from acctOrEmpty_eq hA] at this
    exact all x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have byte : ∀ i, i < 192 → (i < 104 ∨ 136 ≤ i) → (i < 160 ∨ 168 ≤ i) → byteArrayRead A'.data i = byteArrayRead A.data i := by
    intro i hi i2 i3
    have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
    rw [of_ i (by omega)] at this
    rw [← bytes i (by omega), ← a1.bytes i (by omega)]
    exact all _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have vk : byteArrayReadPubkey A'.data 40 = byteArrayReadPubkey A.data 40 :=
    pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega)
  have vne : byteArrayReadPubkey A.data 40 ≠ (metas[1]'(by omega)).key := by
    intro h; rw [h, hA] at hv; cases hv; omega
  have ne40 : byteArrayReadPubkey A.data 40 ≠ (metas[0]'(by omega)).key := by
    rw [← a0.key, ← who, show oCreator = UInt64.ofNat 72 from rfl, a1.address (by omega)]; exact M.apart
  have hv' := other _ _ ne40 vne hv
  rw [← com] at hA' hv' other pay
  have g104 := at1 104 (by decide); have g112 := at1 112 (by decide); have g120 := at1 120 (by decide); have g128 := at1 128 (by decide)
  have c104 : (104 : UInt64).toNat = 104 := rfl
  have c112 : (112 : UInt64).toNat = 112 := rfl
  have c120 : (120 : UInt64).toNat = 120 := rfl
  have c128 : (128 : UInt64).toNat = 128 := rfl
  have k104 := (mk _ (by omega)).trans m104
  have k112 := (mk _ (by omega)).trans m112
  have p104 := (up _ (by omega) (by omega)).trans k104
  have p112 := (up _ (by omega) (by omega)).trans k112
  have p120 := (up _ (by omega) (by omega)).trans ((mk _ (by omega)).trans m120)
  have p128 := (up _ (by omega) (by omega)).trans ((mk _ (by omega)).trans m128)
  have p160 : post.readU64 (AccountView.dataPtr (b.slotPtr 1) + oHeld) = held' := by
    rw [up _ (by omega) (by omega), hw₁]; exact readU64_writeU64_same' _ _ _
  have notes : ∀ μ, Notes c (metas[1]'(by omega)).key μ → Notes c' (metas[1]'(by omega)).key
      (μ.next (!s.pool) s.pool (s.vSol + net (bpsNow s) l.toNat) (s.vTok - buyCoins s l.toNat) (seen c.unixTimestamp)) := by
    intro μ n a ha
    rw [hA'] at ha; cases ha
    refine marks_next last usp.1 usp.2 (by omega) (d := A.data) (fun i i1 i2 => ?_) (fun i _ h => words i (by omega)) (u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)) ?_
      (by rw [k104]; exact r1) (by rw [k112]; exact r2) (by rw [clock]) (n _ hA)
    · have := at1 (UInt64.ofNat i) (by rw [of_ i (by omega)]; omega)
      rw [of_ i (by omega)] at this
      rw [← ur i (by omega)]
      exact word_same (by omega) fun x _ _ => mw x (by omega) (by omega)
    · have q := at1 oStage (by decide)
      have e : oStage.toNat = 2 := rfl
      exact ((mw _ (by omega) (by omega)).trans (um _ (by omega))).trans ((rb 2 (by omega)).trans M.stage)
  refine ⟨{ s with vSol := s.vSol + net (bpsNow s) l.toNat, vTok := s.vTok - buyCoins s l.toNat,
                   creatorFees := s.creatorFees + creatorPart (fee (bpsNow s) l.toNat), padFees := s.padFees + padPart (fee (bpsNow s) l.toNat),
                   held := s.held + buyCoins s l.toNat, sol := s.sol + l.toNat }, by unfold step; exact ite_eq_left ⟨early, r4, r6⟩, ⟨rp, ?_, A', hA', oA'.trans oA, by omega,
    (byte 0 (by omega) (by omega) (by omega)).trans bA, ?_, ?_, ?_, ?_, ?_, v, by rw [vk]; exact hv', zv, av⟩, ?_, other, notes⟩
  · intro a ha
    rw [hA'] at ha; cases ha
    exact ⟨(byte 2 (by omega) (by omega) (by omega)).trans M.stage, (byte 3 (by omega) (by omega) (by omega)).trans M.graduates,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.fee,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.cliff,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.stop,
      by rw [words 160 (by omega)]; exact (congrArg UInt64.toNat p160).trans (by rw [hh, r3]),
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.taken,
      by rw [u64_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.v0,
      by rw [pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega), pubkey_same fun i _ _ => byte i (by omega) (by omega) (by omega)]; exact M.apart⟩
  · rw [words 104 (by omega), show UInt64.ofNat 104 = 104 from rfl, p104]; exact r1
  · rw [words 112 (by omega), show UInt64.ofNat 112 = 112 from rfl, p112]; exact r2
  · rw [words 120 (by omega), show UInt64.ofNat 120 = 120 from rfl, p120, u64_add_toNat_noWrap hadd, cF, r7]
  · rw [words 128 (by omega), show UInt64.ofNat 128 = 128 from rfl, p128, u64_add_toNat_noWrap hadd_1, pF, r8]
  · rw [lA', lam1, lamN]; dsimp only; omega
  · change l.toNat ≤ (c.acctOrEmpty (metas[0]'(by omega)).key).lamports.toNat at enough
    rw [pay, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr enough)]
    omega

/-- `held_whole`, said of a run of the program instead of a changed chain. -/
theorem held_of_run
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 6)
    {post : SvmState} (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (com : c' = commitTx c metas signers post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t creator, step s (.buyHeld c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      creator = byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∧ creator ∈ signers ∧
      (c'.acctOrEmpty creator).lamports.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty creator).lamports.toNat ∧
      (∀ k' a, k' ≠ creator → k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  revert run
  generalize hb : TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup = b
  intro run
  have nd : ∀ j, b.nonDup j = true := by subst hb; exact fun _ => rfl
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [show ((6 : UInt8) == 0) = false from rfl, show ((6 : UInt8) == 1) = false from rfl, show ((6 : UInt8) == 2) = false from rfl,
    show ((6 : UInt8) == 3) = false from rfl, show ((6 : UInt8) == 4) = false from rfl, show ((6 : UInt8) == 5) = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 3) (body := fun a0 pid p l => buyHeld a0 pid p l) hBranch
  unfold buyHeld requireCurve requireKept at hBranch
  svm_peel_prefix hBranch with b
  have h3 : 3 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  svm_symexec hBranch
  rw [show accPtr ACC_MEM_LO b.specs 0 = b.slotPtr 0 from rfl, show accPtr ACC_MEM_LO b.specs 1 = b.slotPtr 1 from rfl,
    show accPtr ACC_MEM_LO b.specs 2 = b.slotPtr 2 from rfl] at *
  obtain ⟨now, s₁, hn, rest⟩ := (bind_ok_iff ..).mp hBranch
  clear hBranch
  svm_symexec rest 11
  obtain ⟨q, sq, hq, rest⟩ := (bind_ok_iff ..).mp rest
  have same := anyBuy_state hq
  subst same
  obtain ⟨_, rest⟩ := SymExec.step_require rest
  obtain ⟨hh, rest⟩ := SymExec.step_checkedAdd64 rest
  obtain ⟨_, u, hp, tail⟩ := (bind_ok_iff ..).mp rest
  clear rest
  have k1 := key_at (by omega) hk
  subst k1
  have sz : ix.size = 17 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  obtain ⟨_, _, _, sm⟩ := readNow_is hn (by rw [show b.sPre.stackSp = STACK_MEM_HI from rfl]; decide) (Nat.le_refl _)
  have P : ACC_MEM_LO.toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat ∧ (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + ix.size + 32 < 2 ^ 64 := ix_ptr bounds
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have am : sq.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 := by
    have p1 : (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1).toNat = (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat + 1 := u64_add_toNat_noWrap (by omega)
    rw [← ix_word bounds b (o := 1) (by omega)]
    exact word_same (by omega) fun x _ _ => sm x (by omega)
  obtain ⟨A, hA, _, zA, _⟩ := sh.curve
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  rw [show b.acct ⟨1, by omega⟩ = A from acctOrEmpty_eq hA] at a1
  have ck : byteArrayReadPubkey A.data 72 = (metas[0]'(by omega)).key := by
    rw [← a1.address (o := 72) (by omega), ← a0.key]; exact hreq_4
  simp only [dataW] at hq hreq_5 hh tail
  have hh' := u64_add_toNat_noWrap hh
  obtain ⟨t, st, sh', pay, rest, notes⟩ := held_core bounds b nd h3 com live hreq hreq_4 hsysProg hn hreq_5 hq hh' hp tail g sh
  simp only [am] at st pay
  exact ⟨t, _, st, sh', by rw [acctOrEmpty_eq hA]; exact ck.symm, a0.signed.mp h_sig_0, pay, rest, notes⟩

/-- Instruction 6, whole. If the network accepts a purchase to hold and something changed, then the change is exactly the
held purchase of the rules, at the time of the chain's clock: it was before the cliff, the creator that the account names
paid, and no account other than the creator's and the coin's is different: not one coin moved. -/
theorem held_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 6)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {rent : Nat} {s : State} (g : Good s) {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) (sh : Shows c progId k rent s) :
    ∃ t creator, step s (.buyHeld c.unixTimestamp.toNat (byteArrayReadU64 ix 1).toNat) = some t ∧ Shows c' progId k rent t ∧
      creator = byteArrayReadPubkey (c.acctOrEmpty k).data 72 ∧ creator ∈ signers ∧
      (c'.acctOrEmpty creator).lamports.toNat + (byteArrayReadU64 ix 1).toNat = (c.acctOrEmpty creator).lamports.toNat ∧
      (∀ k' a, k' ≠ creator → k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
      (∀ μ, Notes c k μ → Notes c' k (μ.next (!s.pool) t.pool t.vSol t.vTok (seen c.unixTimestamp))) := by
  obtain ⟨_, run, com⟩ := (ChainWireEnv.of_execute (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup) exec changed).unpack
  exact held_of_run bounds nodup room opcode run com live g hk sh

end Promises.Whole
