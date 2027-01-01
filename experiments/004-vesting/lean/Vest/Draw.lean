import Vest.Others
import Vest.Matches
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vest
open Vest.Program
set_option maxHeartbeats 1000000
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

/-- What a withdrawal from the vesting account in place 0 did. Places: 1 owner, 2 mint, 3 vault, 4 receiver, 5 authority.
`amt` is the number in the instruction, `q` what the owner has taken out after it. -/
theorem withdraw_facts (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) (L7 : 7 ≤ metas.length)
    (nd : ∀ j, b.nonDup j = true) {post : SvmState} {ptr len : UInt64} (pl : ACC_MEM_LO.toNat ≤ (ptr + 1).toNat) (ph : (ptr + 1).toNat + 8 ≤ 2 ^ 64)
    (run : withdraw (b.slotPtr 0) b.progIdPtr ptr len b.sPre = .ok () post) :
    let amt := b.sPre.readU64 (ptr + 1)
    let word := fun o : UInt64 => b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + o)
    len = 9 ∧ b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 136 ∧
    b.sPre.readU64 (b.slotPtr 3 + ABI.accDataLenOffset) = 165 ∧
    b.sPre.readU64 (b.slotPtr 4 + ABI.accDataLenOffset) = 165 ∧
    -- the accounts are the ones written down, and the owner signed
    readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + oOwner) = (metas[1]'(by omega)).key ∧
    readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 0) + oVault) = (metas[3]'(by omega)).key ∧
    (metas[1]'(by omega)).key ∈ signers ∧
    metaIsWritable metas (metas[0]'(by omega)).key = true ∧ metaIsWritable metas (metas[3]'(by omega)).key = true ∧
    metaIsWritable metas (metas[4]'(by omega)).key = true ∧
    -- the rule
    (∃ q : UInt64, 0 < amt.toNat ∧ (word oStart).toNat ≤ c.unixTimestamp.toNat ∧
      q.toNat = (word oTaken).toNat + amt.toNat ∧
      q.toNat ≤ Rules.unlocked (word oStart).toNat (word oEnd).toNat (word oTotal).toNat c.unixTimestamp.toNat ∧
      post.readU64 (AccountView.dataPtr (b.slotPtr 0) + oTaken) = q) ∧
    -- the coins
    (post.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64)).toNat + amt.toNat = (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64)).toNat ∧
    (b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64)).toNat + amt.toNat = (post.readU64 (AccountView.dataPtr (b.slotPtr 4) + 64)).toNat ∧
    (b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) = 0 → post.readU64 (b.slotPtr 3 + ABI.accLamportsOffset) = b.sPre.readU64 (b.slotPtr 3 + ABI.accLamportsOffset)) ∧
    (b.sPre.readU64 (b.slotPtr 4 + ABI.accLamportsOffset)).toNat ≤ (post.readU64 (b.slotPtr 4 + ABI.accLamportsOffset)).toNat ∧
    (b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) = 0 → post.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) = 0) ∧ post.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) = b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 109) ∧
    -- who can move a vault
    (readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3) + 32) = (metas[5]'(by omega)).key ∨ b.sPre.readU32 (AccountView.dataPtr (b.slotPtr 3) + 72) = 1) ∧
    ((metas[5]'(by omega)).key ∉ signers → ∃ bump, pdaDerive (pda3SeedsBytes tag (metas[0]'(by omega)).key bump) b.sPre.callerProgramId =
      pubkeyToBytes (metas[5]'(by omega)).key) ∧
    -- nothing else
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((b.slotPtr 0).toNat + 216 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 224) →
      ¬ ((b.slotPtr 3).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 80) →
      ¬ ((b.slotPtr 3).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 3).toNat + 217) →
      ¬ ((b.slotPtr 4).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 80) →
      ¬ ((b.slotPtr 4).toNat + 152 ≤ x.toNat ∧ x.toNat < (b.slotPtr 4).toNat + 160) →
      post.mem x = b.sPre.mem x := by
  intro amt word
  have room : b.sPre.stackSp = STACK_MEM_HI := rfl
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  unfold withdraw requireVest readNow requireKept requireTokenOwned CPI.checkTokenProg at run
  svm_symexec run
  case side => rw [room]; decide
  obtain ⟨q, s₃, hm, rest⟩ := (bind_ok_iff ..).mp run
  clear run
  obtain ⟨e₃, pos, late, real, sum, free⟩ := mayTake_is_the_rule hm
  subst e₃
  replace rest := SymExec.step_loadU8 rest
  unfold AccountView.readDataU8 at rest
  replace rest := SymExec.step_loadU8 rest
  obtain ⟨_, u, run, tail⟩ := (bind_ok_iff ..).mp rest
  clear rest hm
  have same' : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s₃.mem x = b.sPre.mem x := fun x hx => hframe.mem x (by
    rw [room] at halloc ⊢
    rintro (h | h)
    · omega
    · have := span_nat (by omega) h
      omega)
  have same : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s₃.mem x = b.sPre.mem x := fun x hx => same' x (Nat.le_trans low hx)
  have q1 := cursor_later b nd (i := 0) (by omega) (fun _ _ => rfl) hcursor; subst q1
  have q2 := cursor_later b nd (i := 1) (by omega) (fun _ _ => rfl) hcursor_1; subst q2
  have q3 := cursor_later b nd (i := 2) (by omega) (fun _ _ => rfl) hcursor_2; subst q3
  have q4 := cursor_later b nd (i := 3) (by omega) (fun _ _ => rfl) hcursor_3; subst q4
  have q5 := cursor_later b nd (i := 4) (by omega) (fun _ _ => rfl) hcursor_4; subst q5
  have q6 := cursor_later b nd (i := 5) (by omega) (fun _ _ => rfl) hcursor_5; subst q6
  simp only [Nat.reduceAdd] at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := clock_meta hclock
  rw [hs₁] at m1 m2 m3 m4 m5
  have S0 := slot_at b nd (i := 0) (by omega)
  have S2 := slot_at b nd (i := 2) (by omega)
  have S3 := slot_at b nd (i := 3) (by omega)
  have S4 := slot_at b nd (i := 4) (by omega)
  have S5 := slot_at b nd (i := 5) (by omega)
  have S6 := slot_at b nd (i := 6) (by omega)
  have w64 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → s₃.readU64 p = b.sPre.readU64 p := fun p lo hi =>
    word_same hi fun x a _ => same x (by omega)
  have w32 : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → s₃.readU32 p = b.sPre.readU32 p := fun p lo hi =>
    readU32_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact same x (by omega)
  have wkey : ∀ p : UInt64, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 → readPubkey s₃ p = readPubkey b.sPre p := fun p lo hi =>
    readPubkey_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (32 : UInt64).toNat = 32 := rfl; exact same x (by omega)
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 := fun i h =>
    u64_add_toNat_noWrap (by have : ABI.accKeyOffset.toNat = 8 := rfl; omega)
  have S1 := slot_at b nd (i := 1) (by omega)
  have h1 := S1.hi; have l1 := S1.lo
  have h0 := S0.hi; have h2 := S2.hi; have h3 := S3.hi; have h4 := S4.hi; have h5 := S5.hi; have h6 := S6.hi
  have l0 := S0.lo; have l2 := S2.lo; have l3 := S3.lo; have l4 := S4.lo; have l5 := S5.lo; have l6 := S6.lo
  have tok : (metas[6]'(by omega)).key = splTokenProgId := by
    rw [← S6.key]
    obtain ⟨⟨⟨t0, t1⟩, t2⟩, t3⟩ := hreq_9
    rw [UInt64.add_zero] at t0
    unfold readPubkey splTokenProgId; rw [t0, t1, t2, t3]
  have ctx := AgaveAuto.TransferContext.of_bundle (b := b) (s := s₃) (dirty := [])
    { token := ⟨6, by omega⟩, source := ⟨3, by omega⟩, mint := ⟨2, by omega⟩, destination := ⟨4, by omega⟩, authority := ⟨5, by omega⟩,
      token_nonDup := nd _, source_nonDup := nd _, mint_nonDup := nd _, destination_nonDup := nd _, authority_nonDup := nd _,
      source_ne_destination := Fin.ne_of_val_ne (show (3:Nat) ≠ 4 by decide), token_key := tok }
    (fun x hx => same' x (Nat.le_of_not_lt fun h => hx (Or.inl h))) m1
  have sp : s₃.stackSp.toNat = STACK_MEM_HI.toNat - 40 := by
    rw [room] at halloc; rw [m5]; change a.toNat = _; omega
  have M : Moved s₃ u (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 2) (s₃.readU64 (ptr + 1)) := moved_signed (m2.trans rfl) ⟨by rw [sp]; decide, by rw [sp]; omega⟩ ctx (by rw [kp 0 (by omega)]; omega) (by rw [kp 0 (by omega)]; omega) run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, who, _, _, _, _, _, _, _, _, _,
    _, dstWrite, signer, _, _, _, _, _, _, _, _, lam⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) (m2.trans rfl)
      (by rw [sp]; decide) (by rw [sp]; omega) ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd (by rw [kp 0 (by omega)]; omega) (by rw [kp 0 (by omega)]; omega) ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run
  have keyAt : ∀ (i : Nat) (h : i < metas.length), accKey s₃ (b.slotPtr i) = (metas[i]'h).key := fun i h => by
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
  have o03 := slot_order bounds b nd (i := 0) (j := 3) (by omega) (by omega)
  have o34 := slot_order bounds b nd (i := 3) (j := 4) (by omega) (by omega)
  have z0 : (b.acct ⟨0, by omega⟩).data.size = 136 := by
    have e := S0.len
    rw [hreq_2] at e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  have z3 : (b.acct ⟨3, by omega⟩).data.size = 165 := by
    have e := S3.len
    rw [len3] at e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  rw [z0] at o03; rw [z3] at o34
  have d0 := S0.dp
  have at0 : ∀ o : UInt64, o.toNat ≤ 200 → (AccountView.dataPtr (b.slotPtr 0) + o).toNat = (b.slotPtr 0).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d0]
  have taken0 := at0 oTaken (by decide)
  have e128 : oTaken.toNat = 128 := rfl
  have hpost : post = u.writeU64 (AccountView.dataPtr (b.slotPtr 0) + oTaken) q := by
    svm_symexec tail
    rw [show AccountView.dataPtr (b.slotPtr 0) + oTaken = b.slotPtr 0 + (ABI.accDataOffset + oTaken) from UInt64.add_assoc ..]
    exact hu₁
  have pm : ∀ x : UInt64, ¬ ((b.slotPtr 0).toNat + 216 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 224) → post.mem x = u.mem x := fun x hx => by
    rw [hpost]
    exact mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have p64 : ∀ p : UInt64, (b.slotPtr 0).toNat + 224 ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 → post.readU64 p = u.readU64 p := fun p lo hi =>
    word_same hi fun x a _ => pm x (by omega)
  have p32 : ∀ p : UInt64, (b.slotPtr 0).toNat + 224 ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 → post.readU32 p = u.readU32 p := fun p lo hi =>
    readU32_eq_of_memEqRange hi fun x hx => by
      unfold inSpan at hx; have : (4 : UInt64).toNat = 4 := rfl; exact pm x (by omega)
  have now : s₃.readU64 (a + 32) = c.unixTimestamp := by
    rcases hclock_1 with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, _, now⟩
    · rw [h] at hreq_12; exact absurd hreq_12 (by decide)
    · rw [now, hs₁]; rfl
  have back : ∀ o : UInt64, o.toNat + 8 ≤ 136 → s₃.readU64 (b.slotPtr 0 + (ABI.accDataOffset + o)) = word o := fun o ho => by
    rw [show b.slotPtr 0 + (ABI.accDataOffset + o) = AccountView.dataPtr (b.slotPtr 0) + o from (UInt64.add_assoc ..).symm]
    exact w64 _ (by rw [at0 _ (by omega)]; omega) (by rw [at0 _ (by omega)]; omega)
  rw [now, back oStart (by decide)] at late
  rw [back oTaken (by decide), w64 _ pl ph] at sum
  rw [now, back oStart (by decide), back oEnd (by decide), back oTotal (by decide)] at free
  rw [w64 _ pl ph] at pos
  have M3 := at3 64 (by omega)
  have M4 := at4 64 (by omega)
  have e109 : (109 : UInt64).toNat = 109 := rfl
  have t72 := at3 72 (by omega)
  have t109 := at3 109 (by omega)
  have q3 := h3' ABI.accLamportsOffset (by omega)
  have q4 := h4' ABI.accLamportsOffset (by omega)
  have msrc := M.src; have mdst := M.dst; have mdeb := M.debit
  rw [w64 _ pl ph, w64 _ (by omega) (by omega)] at msrc mdst mdeb
  refine ⟨hreq, hreq_2, len3, len4, hreq_5.trans S1.key, hreq_8.trans S3.key, S1.signed.mp hreq_6, S0.w.mp hreq_4, ?_, ?_,
    ⟨q, pos, late, sum, free, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := s₃) (m4.trans rfl) (j := 3) (by omega)
      (b.hNonDup ⟨3, by omega⟩ (nd _))).mp M.srcW
  · exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers ix progId bounds (sMid := s₃) (m4.trans rfl) (j := 4) (by omega)
      (b.hNonDup ⟨4, by omega⟩ (nd _))).mp M.dstW
  · rw [hpost]; exact readU64_writeU64_same' _ _ _
  · rw [p64 _ (by omega) (by omega), msrc]; exact Nat.sub_add_cancel mdeb
  · rw [p64 _ (by omega) (by omega)]; exact mdst.symm
  · intro h
    rw [p64 _ (by omega) (by omega), M.srcLam ((w32 _ (by omega) (by omega)).trans h), w64 _ (by omega) (by omega)]
  · have := lam.2
    rw [w64 (b.slotPtr 4 + ABI.accLamportsOffset) (by omega) (by omega)] at this
    rw [p64 _ (by omega) (by omega), this]; exact Nat.le_add_right _ _
  · intro h
    rw [p32 _ (by omega) (by omega)]
    exact M.spend ((w32 _ (by omega) (by omega)).trans h)
  · rw [p32 _ (by omega) (by omega), M.plain, w32 _ (by omega) (by omega)]
  · rw [keyAt 5 (by omega)] at who
    rw [← wkey _ (by rw [at3 _ (by omega)]; omega) (by rw [at3 _ (by omega)]; omega),
      ← w32 _ (by rw [at3 _ (by omega)]; omega) (by rw [at3 _ (by omega)]; omega)]
    exact who
  · intro out
    have no : ∀ (i : Nat) (h : i < metas.length), accKey s₃ (b.slotPtr i) = accKey s₃ (b.slotPtr 5) →
        SplTokenSpecs.accCallerSigner s₃ (b.slotPtr i) = false := fun i h e => by
      rw [keyAt i h, keyAt 5 (by omega)] at e
      refine Bool.eq_false_iff.mpr fun yes => out ?_
      rw [← e]
      exact (SplTokenSpecs.accCallerSigner_iff_mem_signers c metas signers ix progId bounds (sMid := s₃) (m4.trans rfl) (j := i) h
        (b.hNonDup ⟨i, h⟩ (nd _))).mp yes
    have D := (signer (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h <;> subst h
      · exact no 3 (by omega)
      · exact no 2 (by omega)
      · exact no 4 (by omega)
      · exact no 5 (by omega))).1
    rw [keyAt 5 (by omega), show readPubkey s₃ (AccountView.keyPtr (b.slotPtr 0)) = (metas[0]'(by omega)).key from keyAt 0 (by omega), m3] at D
    exact ⟨_, D⟩
  · intro x hx n0 v1 v2 r1 r2
    exact (pm x n0).trans ((M.mem x hx v2 r2 v1 r1).trans (same x hx))
end
end Vest
