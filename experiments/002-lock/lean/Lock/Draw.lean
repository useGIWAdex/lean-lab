import Lock.Others
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock
open Lock.Program
set_option maxHeartbeats 2000000
section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
theorem clock_meta {a rc : UInt64} {s t : SvmState} (h : sysGetClock a s = .ok rc t) :
    t.callerSlots = s.callerSlots ∧ t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.stackSp = s.stackSp := by
  unfold sysGetClock at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩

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

/-- What a withdrawal from the lock in place 0 did. Places: 2 mint, 3 vault, 4 receiver, 5 authority. -/
theorem withdraw_facts (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) (L7 : 7 ≤ metas.length)
    (nd : ∀ j, b.nonDup j = true) {post : SvmState}
    (run : withdraw (b.slotPtr 0) b.progIdPtr b.sPre = .ok () post) :
    b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 ∧
    b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
    b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 165 ∧
    (∃ amt : UInt64, (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64)).toNat + amt.toNat =
      (post.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64)).toNat) ∧
    (b.sPre.readU64 (b.slotPtr 4 + ABI.accLamportsOffset)).toNat ≤ (post.readU64 (b.slotPtr 4 + ABI.accLamportsOffset)).toNat ∧
    metaIsWritable metas (metas[4]'(by omega)).key = true ∧
    (readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3) + 32) = (metas[5]'(by omega)).key ∨
      b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) = 1) ∧
    ((metas[5]'(by omega)).key ∉ signers → ∃ bump, pdaDerive (pda3SeedsBytes tag (metas[0]'(by omega)).key bump) b.sPre.callerProgramId =
      pubkeyToBytes (metas[5]'(by omega)).key) ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((b.slotPtr 3).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 253) →
      ¬ ((b.slotPtr 4).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 80) →
      ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) →
      post.mem x = b.sPre.mem x := by
  have room : b.sPre.stackSp = STACK_MEM_HI := rfl
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  unfold withdraw requireLock requireOpen requireKept requireTokenOwned CPI.checkTokenProg at run
  svm_symexec run 82
  case side => rw [room]; decide
  have same' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s₂.mem x = b.sPre.mem x := fun x hx => hframe.mem x (by
    rw [room] at halloc ⊢
    rintro (h | h)
    · omega
    · have := span_nat (by omega) h
      omega)
  have same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₂.mem x = b.sPre.mem x := fun x hx => same' x (Nat.le_trans low hx)
  have q1 := cursor_later b nd (by omega) same hcursor; subst q1
  have q2 := cursor_later b nd (by omega) same hcursor_1; subst q2
  have q3 := cursor_later b nd (by omega) same hcursor_2; subst q3
  have q4 := cursor_later b nd (by omega) same hcursor_3; subst q4
  have q5 := cursor_later b nd (by omega) same hcursor_4; subst q5
  have q6 := cursor_later b nd (by omega) same hcursor_5; subst q6
  simp only [Nat.reduceAdd] at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := clock_meta hclock
  rw [hs₁] at m1 m2 m3 m4 m5
  have S0 := slot_at b nd (i := 0) (by omega)
  have S2 := slot_at b nd (i := 2) (by omega)
  have S3 := slot_at b nd (i := 3) (by omega)
  have S4 := slot_at b nd (i := 4) (by omega)
  have S5 := slot_at b nd (i := 5) (by omega)
  have S6 := slot_at b nd (i := 6) (by omega)
  have w64 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s₂.readU64 p = b.sPre.readU64 p := fun p lo hi =>
    word_same hi fun x a _ => same x (by omega)
  have w32 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → s₂.readU32 p = b.sPre.readU32 p := fun p lo hi =>
    readU32_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact same x (by omega)
  have wkey : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s₂ p = readPubkey b.sPre p := fun p lo hi =>
    readPubkey_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact same x (by omega)
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := fun i h =>
    u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
  have h0 := S0.hi; have h2 := S2.hi; have h3 := S3.hi; have h4 := S4.hi; have h5 := S5.hi; have h6 := S6.hi
  have l0 := S0.lo; have l2 := S2.lo; have l3 := S3.lo; have l4 := S4.lo; have l5 := S5.lo; have l6 := S6.lo
  have tok : (metas[6]'(by omega)).key = splTokenProgId := by
    rw [← S6.key, ← wkey _ (by rw [kp 6 (by omega)]; omega) (by rw [kp 6 (by omega)]; omega)]
    obtain ⟨⟨⟨t0, t1⟩, t2⟩, t3⟩ := hreq_10
    rw [UInt64.add_zero] at t0
    unfold readPubkey splTokenProgId; rw [t0, t1, t2, t3]
  have ctx := AgaveAuto.TransferContext.of_bundle (b := b) (s := s₂) (dirty := [])
    { token := ⟨6, by omega⟩, source := ⟨3, by omega⟩, mint := ⟨2, by omega⟩, destination := ⟨4, by omega⟩, authority := ⟨5, by omega⟩,
      token_nonDup := nd _, source_nonDup := nd _, mint_nonDup := nd _, destination_nonDup := nd _, authority_nonDup := nd _,
      source_ne_destination := Fin.ne_of_val_ne (show (3:Nat) ≠ 4 by decide), token_key := tok }
    (fun x hx => same' x (Nat.le_of_not_lt fun h => hx (Or.inl h))) m1
  have sp : s₂.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [room] at halloc; rw [m5]; change a.toNat = _; omega
  have M : Moved s₂ post (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 2) (s₂.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64)) := moved_signed (m2.trans rfl) ⟨by rw [sp]; decide, by rw [sp]; omega⟩ ctx (by rw [kp 0 (by omega)]; omega) (by rw [kp 0 (by omega)]; omega) run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, who, _, _, _, _, _, _, _, _, _,
    _, dstWrite, signer, _, _, _, _, _, _, _, _, lam⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) (m2.trans rfl)
      (by rw [sp]; decide) (by rw [sp]; omega) ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd (by rw [kp 0 (by omega)]; omega) (by rw [kp 0 (by omega)]; omega) ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run
  have keyAt : ∀ (i : Nat) (h : i < metas.length), accKey s₂ (b.slotPtr i) = (metas[i]'h).key := fun i h => by
    have T := slot_at b nd h
    have := T.hi; have := T.lo
    exact (wkey _ (by rw [kp i (by omega)]; omega) (by rw [kp i (by omega)]; omega)).trans T.key
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have e64 : (64 : UInt64).toNat = 64 := rfl
  have e72 : (72 : UInt64).toNat = 72 := rfl
  have eL : ABI.accDataLenOffset.toNat = 80 := rfl
  have eM : ABI.accLamportsOffset.toNat = 72 := rfl
  have d3 := S3.dp; have d4 := S4.dp
  have at3 : ∀ o : UInt64, o.toNat ≤ 200 → (AccountView.dataPtr (b.slotPtr 3) + o).toNat = (b.slotPtr 3).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d3]
  have at4 : ∀ o : UInt64, o.toNat ≤ 200 → (AccountView.dataPtr (b.slotPtr 4) + o).toNat = (b.slotPtr 4).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d4]
  have h3' : ∀ o : UInt64, o.toNat ≤ 88 → (b.slotPtr 3 + o).toNat = (b.slotPtr 3).toNat + o.toNat := fun o h => u64_add_toNat_noWrap (by omega)
  have h4' : ∀ o : UInt64, o.toNat ≤ 88 → (b.slotPtr 4 + o).toNat = (b.slotPtr 4).toNat + o.toNat := fun o h => u64_add_toNat_noWrap (by omega)
  have len3 : b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 := by
    rw [← w64 _ (by rw [h3' _ (by omega)]; omega) (by rw [h3' _ (by omega)]; omega)]; exact M.srcLen
  have len4 : b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 165 := by
    rw [← w64 _ (by rw [h4' _ (by omega)]; omega) (by rw [h4' _ (by omega)]; omega)]; exact M.dstLen
  refine ⟨hreq_1, len3, len4, ⟨s₂.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w64 _ (by rw [at4 _ (by omega)]; omega) (by rw [at4 _ (by omega)]; omega)]
    exact M.dst.symm
  · have := lam.2
    rw [w64 (b.slotPtr 4 + ABI.accLamportsOffset) (by rw [h4' _ (by omega)]; omega) (by rw [h4' _ (by omega)]; omega)] at this
    rw [this]; exact Nat.le_add_right _ _
  · exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := s₂) (m4.trans rfl) (j := 4) (by omega)
      (b.hNonDup ⟨4, by omega⟩ (nd _))).mp dstWrite
  · rw [keyAt 5 (by omega)] at who
    rw [← wkey _ (by rw [at3 _ (by omega)]; omega) (by rw [at3 _ (by omega)]; omega),
      ← w32 _ (by rw [at3 _ (by omega)]; omega) (by rw [at3 _ (by omega)]; omega)]
    exact who
  · intro out
    have no : ∀ (i : Nat) (h : i < metas.length), accKey s₂ (b.slotPtr i) = accKey s₂ (b.slotPtr 5) →
        SplTokenSpecs.accCallerSigner s₂ (b.slotPtr i) = false := fun i h e => by
      rw [keyAt i h, keyAt 5 (by omega)] at e
      refine Bool.eq_false_iff.mpr fun yes => out ?_
      rw [← e]
      exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix progId bounds (sMid := s₂) (m4.trans rfl) (j := i) h
        (b.hNonDup ⟨i, h⟩ (nd _))).mp yes
    have D := (signer (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h <;> subst h
      · exact no 3 (by omega)
      · exact no 2 (by omega)
      · exact no 4 (by omega)
      · exact no 5 (by omega))).1
    rw [keyAt 5 (by omega), show readPubkey s₂ (AccountView.keyPtr (b.slotPtr 0)) = (metas[0]'(by omega)).key from keyAt 0 (by omega), m3] at D
    exact ⟨_, D⟩
  · intro x hx n3 n4 n5
    exact (M.mem x hx (fun h => n3 ⟨by omega, by omega⟩) n5 (fun h => n3 ⟨by omega, by omega⟩) n4).trans (same x hx)
end
end Lock
