/- Instruction 0, a launch, from the bytes of the transaction to the accounts on the chain. -/
import Promises.Whole.Buy
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Promises.Whole
open Promises.Program Promises.Rules
set_option maxHeartbeats 2000000
theorem in_span {a x : UInt64} {n : Nat} (fit : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  have := a.toNat_lt
  omega

theorem out8 (s : SvmState) (p x : UInt64) (v : UInt8) (h : x ≠ p) : (s.writeU8 p v).mem x = s.mem x := by
  unfold SvmState.writeU8
  simp [h]

/-- The ways to grow, as the byte of the instruction names them. -/
def wayOf (b : UInt8) : Grows := if b = 0 then .never else if b = 1 then .curve else .goal
/-- What the instruction data of a launch picks. -/
def picked (ix : ByteArray) : Choices where
  feeBps := (byteArrayReadU64 ix 3).toNat
  graduates := wayOf (byteArrayRead ix 2)
  cliff := (byteArrayReadU64 ix 11).toNat
  stop := (byteArrayReadU64 ix 19).toNat
  v0 := (byteArrayReadU64 ix 27).toNat

/-- And whether the creator is patient. -/
def pickedPatient (ix : ByteArray) : Bool := byteArrayRead ix 35 == 1

/-- What the program writes into a new curve account: `P` is its first byte, `K₁ K₂ K₃` the addresses copied into it. -/
theorem fresh {s s₁ s₂ s₂' s₂'' s₃ s₄ s₅ t : SvmState} {P K₁ K₂ K₃ vs vt v0 fb cl st : UInt64} {bump gr : UInt8}
    (fit : P.toNat + 184 < 2 ^ 64)
    (k₁ : K₁.toNat + 32 ≤ P.toNat ∨ P.toNat + 184 ≤ K₁.toNat) (k₂ : K₂.toNat + 32 ≤ P.toNat ∨ P.toNat + 184 ≤ K₂.toNat)
    (k₃ : K₃.toNat + 32 ≤ P.toNat ∨ P.toNat + 184 ≤ K₃.toNat) (f₁ : K₁.toNat + 32 ≤ 2 ^ 64) (f₂ : K₂.toNat + 32 ≤ 2 ^ 64) (f₃ : K₃.toNat + 32 ≤ 2 ^ 64)
    (h₁ : s₁ = s.writeU8 (P + 0) 1) (h₂ : s₂' = s₁.writeU8 (P + 1) bump) (h₂'' : s₂'' = s₂'.writeU8 (P + oStage) 1)
    (h₂' : s₂ = s₂''.writeU8 (P + oGraduates) gr)
    (h₃ : pubkeyCopy (P + oMint) K₁ s₂ = .ok () s₃) (h₄ : pubkeyCopy (P + oVault) K₂ s₃ = .ok () s₄)
    (h₅ : pubkeyCopy (P + oCreator) K₃ s₄ = .ok () s₅)
    (h₆ : t = (((((((((s₅.writeU64 (P + 104) vs).writeU64 (P + 112) vt).writeU64 (P + 120) 0).writeU64 (P + 128) 0).writeU64 (P + 136) fb).writeU64
      (P + 144) cl).writeU64 (P + 152) st).writeU64 (P + 160) 0).writeU64 (P + 168) 0).writeU64 (P + 176) v0) :
    (t.mem P = 1 ∧ t.mem (P + 1) = bump) ∧ (t.mem (P + oStage) = 1 ∧ t.mem (P + oGraduates) = gr ∧ t.readU64 (P + 136) = fb ∧ t.readU64 (P + 144) = cl ∧
      t.readU64 (P + 152) = st ∧ t.readU64 (P + 160) = 0 ∧ t.readU64 (P + 168) = 0 ∧ t.readU64 (P + 176) = v0) ∧ readPubkey t (P + oMint) = readPubkey s K₁ ∧ readPubkey t (P + oVault) = readPubkey s K₂ ∧
    readPubkey t (P + oCreator) = readPubkey s K₃ ∧
    t.readU64 (P + 104) = vs ∧ t.readU64 (P + 112) = vt ∧ t.readU64 (P + 120) = 0 ∧ t.readU64 (P + 128) = 0 ∧
    ∀ x : UInt64, x.toNat < P.toNat ∨ P.toNat + 184 ≤ x.toNat → t.mem x = s.mem x := by
  have e0 : P + 0 = P := UInt64.add_zero P
  have a1 : (P + 1).toNat = P.toNat + 1 := SplTokenSpecs.ptr_add 1 1 (by omega)
  have a2 : (P + oStage).toNat = P.toNat + 2 := SplTokenSpecs.ptr_add 2 2 (by omega)
  have a3 : (P + oGraduates).toNat = P.toNat + 3 := SplTokenSpecs.ptr_add 3 3 (by omega)
  have a8 : (P + oMint).toNat = P.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (P + oVault).toNat = P.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (P + oCreator).toNat = P.toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have away : ∀ (x p : UInt64), x.toNat ≠ p.toNat → x ≠ p := fun x p h e => h (congrArg UInt64.toNat e)
  obtain ⟨x1, x2, x3, x4, x5, x6, xm⟩ := six_words fit h₆
  obtain ⟨w1, w2, w3, w4, wm'⟩ := four_words (s := s₅) (P := P) (a := vs) (b := vt) (c := 0) (d := 0) (by omega) rfl
  have h104 : (P + 104).toNat = P.toNat + 104 := SplTokenSpecs.ptr_add 104 104 (by omega)
  have h112 : (P + 112).toNat = P.toNat + 112 := SplTokenSpecs.ptr_add 112 112 (by omega)
  have h120 : (P + 120).toNat = P.toNat + 120 := SplTokenSpecs.ptr_add 120 120 (by omega)
  have h128 : (P + 128).toNat = P.toNat + 128 := SplTokenSpecs.ptr_add 128 128 (by omega)
  have w1 := (word_same (by omega) fun x _ _ => xm x (by omega)).trans w1
  have w2 := (word_same (by omega) fun x _ _ => xm x (by omega)).trans w2
  have w3 := (word_same (by omega) fun x _ _ => xm x (by omega)).trans w3
  have w4 := (word_same (by omega) fun x _ _ => xm x (by omega)).trans w4
  have wm : ∀ x : UInt64, x.toNat < P.toNat + 104 ∨ P.toNat + 184 ≤ x.toNat → t.mem x = s₅.mem x :=
    fun x h => (xm x (by omega)).trans (wm' x (by omega))
  rw [e0] at h₁
  have m₂ : ∀ x : UInt64, x.toNat ≠ P.toNat → x.toNat ≠ P.toNat + 1 → x.toNat ≠ P.toNat + 2 → x.toNat ≠ P.toNat + 3 → s₂.mem x = s.mem x := by
    intro x x0 x1 x2 x3
    rw [h₂', out8 _ _ _ _ (away _ _ (by omega)), h₂'', out8 _ _ _ _ (away _ _ (by omega)), h₂, out8 _ _ _ _ (away _ _ (by omega)), h₁, out8 _ _ _ _ (away _ _ x0)]
  have cp : ∀ {a b : SvmState} {D S : UInt64}, pubkeyCopy D S a = .ok () b → D.toNat + 32 ≤ 2 ^ 64 → S.toNat + 32 ≤ 2 ^ 64 →
      (S.toNat + 32 ≤ D.toNat ∨ D.toNat + 32 ≤ S.toNat) →
      readPubkey b D = readPubkey a S ∧ ∀ x : UInt64, x.toNat < D.toNat ∨ D.toNat + 32 ≤ x.toNat → b.mem x = a.mem x := by
    intro a b D S run d1 d2 dis
    have e := (pubkeyCopy_ok_iff D S a b (by unfold spansDisjoint; omega) d1 d2).mp run
    refine ⟨by rw [e]; exact readPubkey_writePubkey_same a D _ d1, fun x hx => ?_⟩
    exact WritesWithin.pubkeyCopy D S d1 _ _ _ run x (by unfold inSpan; omega)
  obtain ⟨r₃, m₃⟩ := cp h₃ (by omega) f₁ (by omega)
  obtain ⟨r₄, m₄⟩ := cp h₄ (by omega) f₂ (by omega)
  obtain ⟨r₅, m₅⟩ := cp h₅ (by omega) f₃ (by omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, x1, x2, x3, x4, x5, x6⟩, ?_, ?_, ?_, w1, w2, w3, w4, ?_⟩
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂', out8 _ _ _ _ (away _ _ (by omega)), h₂'',
      out8 _ _ _ _ (away _ _ (by omega)), h₂, out8 _ _ _ _ (away _ _ (by omega)), h₁]
    unfold SvmState.writeU8; simp
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂', out8 _ _ _ _ (away _ _ (by omega)), h₂'',
      out8 _ _ _ _ (away _ _ (by omega)), h₂]
    unfold SvmState.writeU8; simp
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂', out8 _ _ _ _ (away _ _ (by omega)), h₂'']
    unfold SvmState.writeU8; simp
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂']
    unfold SvmState.writeU8; simp
  · rw [address_same (s := s₃) (by omega) fun x _ _ => (wm x (by omega)).trans ((m₅ x (by omega)).trans (m₄ x (by omega))), r₃]
    exact address_same (by omega) fun x _ _ => m₂ x (by omega) (by omega) (by omega) (by omega)
  · rw [address_same (s := s₄) (by omega) fun x _ _ => (wm x (by omega)).trans (m₅ x (by omega)), r₄]
    exact address_same (by omega) fun x _ _ => (m₃ x (by omega)).trans (m₂ x (by omega) (by omega) (by omega) (by omega))
  · rw [address_same (s := s₅) (by omega) fun x _ _ => wm x (by omega), r₅]
    exact address_same (by omega) fun x _ _ => (m₄ x (by omega)).trans ((m₃ x (by omega)).trans (m₂ x (by omega) (by omega) (by omega) (by omega)))
  · intro x hx
    rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), m₂ _ (by omega) (by omega) (by omega) (by omega)]

/-- And the last four words: the note for a patient creator. -/
theorem fresh_note {s t : SvmState} {P pa : UInt64} (fit : P.toNat + 216 < 2 ^ 64)
    (h : t = (((s.writeU64 (P + 184) pa).writeU64 (P + 192) 0).writeU64 (P + 200) 0).writeU64 (P + 208) 0) :
    t.readU64 (P + 184) = pa ∧ t.readU64 (P + 192) = 0 ∧ t.readU64 (P + 200) = 0 ∧ t.readU64 (P + 208) = 0 ∧
    ∀ x : UInt64, x.toNat < P.toNat + 184 ∨ P.toNat + 216 ≤ x.toNat → t.mem x = s.mem x := by
  have e : ∀ a b : UInt64, P + a + b = P + (a + b) := fun a b => UInt64.add_assoc P a b
  have h80 : (P + 80).toNat = P.toNat + 80 := SplTokenSpecs.ptr_add 80 80 (by omega)
  have w := four_words (s := s) (t := t) (P := P + 80) (a := pa) (b := 0) (c := 0) (d := 0) (by omega) (by rw [e, e, e, e]; exact h)
  rw [e, e, e, e] at w
  obtain ⟨a1, a2, a3, a4, m⟩ := w
  exact ⟨a1, a2, a3, a4, fun x hx => m x (by omega)⟩

/-- The same about a run of the program that ended well, whether something changed or not. The bump of the instruction is also
in its place. -/
theorem launch_of_run
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0) {post : SvmState}
    (run : entrypoint ACC_MEM_LO (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup).sPre = .ok () post)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k)
    {c' : Chain} (com : c' = commitTx c metas signers post) :
    byteArrayRead (c'.acctOrEmpty k).data 1 = byteArrayRead ix 1 ∧
    byteArrayRead (c.acctOrEmpty k).data 0 = 0 ∧
    (picked ix).Ok ∧
    Shows c' progId k (c.acctOrEmpty k).lamports.toNat (start (picked ix)) ∧
    (∃ creator mint vault m v,
      (metas[0]?).map TxAccMeta.key = some creator ∧ (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧
      c'.accts mint = some m ∧ m.owner = splTokenProgId ∧ (byteArrayReadU64 m.data 36).toNat = SUPPLY ∧
      byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 ∧
      c'.accts vault = some v ∧ Holds mint v ∧ v.splAmount.toNat = SUPPLY ∧
      byteArrayReadU32 v.data 72 = 0 ∧ byteArrayReadU32 v.data 129 = 0 ∧ creator ∈ signers) ∧
    k ∈ signers ∧
    (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
    Notes c' k ⟨pickedPatient ix, 0, 0, 0⟩ ∧ (pickedPatient ix = true → (picked ix).graduates ≠ .never) := by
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
  simp only [beq_self_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 4) (body := fun a0 pid p l => launch a0 pid p l) hBranch
  unfold launch requireTokenOwned at hBranch
  svm_peel_prefix hBranch with b
  have h4 : 4 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  have sp : 104 ≤ b.sPre.stackSp.toNat := (room0 b (n := 104) (by decide)).1
  svm_symexec hBranch 77
  have sp2 : s₂.stackSp = b.sPre.stackSp := by
    rw [((Math.mulDiv64_ok_iff ..).mp hmulDiv_3).2.2, ((Math.mulDiv64_ok_iff ..).mp hmulDiv).2.2]
  rw [sp2] at halloc
  obtain ⟨rc, s10, hc, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  clear hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hs₁₀ hs₁₁
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hv : STACK_MEM_HI.toNat = 0x20003FFF8 := rfl
  have spE : b.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have b56 : (buf + 56).toNat = buf.toNat + 56 := SplTokenSpecs.ptr_add 56 56 (by omega)
  have keep1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s10.mem x = b.sPre.mem x := by
    intro x hx
    have e32 : (32 : UInt64).toNat = 32 := rfl
    rw [WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by unfold inSpan; omega)]
    refine hframe.1 x fun h => ?_
    rcases h with h | h
    · omega
    · have a0 : (buf + 0).toNat = buf.toNat + 0 := SplTokenSpecs.ptr_add 0 0 (by omega)
      have a4 : (buf + 4).toNat = buf.toNat + 4 := SplTokenSpecs.ptr_add 4 4 (by omega)
      have a8 : (buf + 8).toNat = buf.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
      have a16 : (buf + 16).toNat = buf.toNat + 16 := SplTokenSpecs.ptr_add 16 16 (by omega)
      have a24 : (buf + 24).toNat = buf.toNat + 24 := SplTokenSpecs.ptr_add 24 24 (by omega)
      have a32 : (buf + 32).toNat = buf.toNat + 32 := SplTokenSpecs.ptr_add 32 32 (by omega)
      have a40 : (buf + 40).toNat = buf.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
      have a48 : (buf + 48).toNat = buf.toNat + 48 := SplTokenSpecs.ptr_add 48 48 (by omega)
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> have := in_span (by omega) h <;> omega
  clear hframe hstack hF₁ hF₂
  svm_symexec hBranch
  clear hframe hstack hF₅ hF₆ hF₇
  simp only [dataW] at hs10₁ hs10₂ hs10₃ hs10₄ hs10₈ hs10₉ hs10₁₀ hs10₁₁ hs10₁₂ hs10₁₃ hs10₁₄ hs10₁₅ hs10₁₆ hs10₁₇ hs10₁₈ hs10₁₉ hs10₂₀ hs10₂₁
  have k1 := key_at (by omega) hk
  subst k1
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have z1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 216 :=
    (size_of_len a1.len (by have := a1.hi; omega)).trans (congrArg UInt64.toNat h_len_1)
  have z2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size = 82 :=
    (size_of_len a2.len (by have := a2.hi; omega)).trans (congrArg UInt64.toNat hreq_2)
  have z3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 :=
    (size_of_len a3.len (by have := a3.hi; omega)).trans (congrArg UInt64.toNat hreq_9)
  have hA := exists_of_size (c := c) (k := (metas[1]'(by omega)).key) (by omega)
  have hm := exists_of_size (c := c) (k := (metas[2]'(by omega)).key) (by omega)
  have hv := exists_of_size (c := c) (k := (metas[3]'(by omega)).key) (by omega)
  have ne21 : (metas[2]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨2, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (2:Nat) ≠ 1 by decide)) (nd _) (nd _)
  have ne31 : (metas[3]'(by omega)).key ≠ (metas[1]'(by omega)).key :=
    b.key_ne (i := ⟨3, by omega⟩) (j := ⟨1, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 1 by decide)) (nd _) (nd _)
  change SlotAt b 1 _ (c.acctOrEmpty (metas[1]'(by omega)).key) at a1
  change SlotAt b 2 _ (c.acctOrEmpty (metas[2]'(by omega)).key) at a2
  change SlotAt b 3 _ (c.acctOrEmpty (metas[3]'(by omega)).key) at a3
  change _ + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 ≤ _ at o12
  have l0 := a0.lo; have l1 := a1.lo; have l2 := a2.lo; have l3 := a3.lo
  have h1 := a1.hi; have h2 := a2.hi; have h3 := a3.hi; have d1 := a1.dp
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 :=
    fun i h => SplTokenSpecs.ptr_add 8 8 (by omega)
  have p0 := kp 0 (by omega)
  have p2 := kp 2 (by omega)
  have p3 := kp 3 (by omega)
  obtain ⟨⟨fb, fbump⟩, mo, fm, fv, fc, w1, w2, w3, w4, fmem⟩ := fresh (P := AccountView.dataPtr (b.slotPtr 1)) (t := s10₁₇)
    (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 0))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs10₁ hs10₂ hs10₃ hs10₄ hcopy hcopy_1 hcopy_2
    (by rw [hs10₁₇, hs10₁₆, hs10₁₅, hs10₁₄, hs10₁₃, hs10₁₂, hs10₁₁, hs10₁₀, hs10₉, hs10₈]; rfl)
  obtain ⟨n1, n2, n3, n4, nmem⟩ := fresh_note (s := s10₁₇) (t := post) (P := AccountView.dataPtr (b.slotPtr 1)) (by omega)
    (by rw [hs10₂₁, hs10₂₀, hs10₁₉, hs10₁₈]; rfl)
  have m0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < (b.slotPtr 1).toNat + 88 ∨ (b.slotPtr 1).toNat + 304 ≤ x.toNat) → post.mem x = b.sPre.mem x :=
    fun x hx h => (nmem x (by omega)).trans ((fmem x (by omega)).trans (keep1 x hx))
  have at1 : ∀ o : UInt64, o.toNat ≤ 184 → (AccountView.dataPtr (b.slotPtr 1) + o).toNat = (b.slotPtr 1).toNat + 88 + o.toNat := fun o h => by
    rw [u64_add_toNat_noWrap (by omega), d1]
  have n64 : ∀ o : UInt64, o.toNat + 8 ≤ 184 → post.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) = s10₁₇.readU64 (AccountView.dataPtr (b.slotPtr 1) + o) := fun o h =>
    word_same (by rw [at1 o (by omega)]; omega) fun x x1 x2 => nmem x (by rw [at1 o (by omega)] at x2; omega)
  have n8 : ∀ o : UInt64, o.toNat < 184 → post.mem (AccountView.dataPtr (b.slotPtr 1) + o) = s10₁₇.mem (AccountView.dataPtr (b.slotPtr 1) + o) := fun o h =>
    nmem _ (by rw [at1 o (by omega)]; omega)
  have nk : ∀ o : UInt64, o.toNat + 32 ≤ 184 → readPubkey post (AccountView.dataPtr (b.slotPtr 1) + o) = readPubkey s10₁₇ (AccountView.dataPtr (b.slotPtr 1) + o) := fun o h =>
    address_same (by rw [at1 o (by omega)]; omega) fun x x1 x2 => nmem x (by rw [at1 o (by omega)] at x2; omega)
  have fb := (nmem (AccountView.dataPtr (b.slotPtr 1)) (by omega)).trans fb
  have fm := (nk oMint (by decide)).trans fm
  have fv := (nk oVault (by decide)).trans fv
  have fc := (nk oCreator (by decide)).trans fc
  have w1 := (n64 104 (by decide)).trans w1
  have w2 := (n64 112 (by decide)).trans w2
  have w3 := (n64 120 (by decide)).trans w3
  have w4 := (n64 128 (by decide)).trans w4
  have key' : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      readPubkey s10 (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    intro i hl h
    have := kp i h
    exact address_same (by omega) fun x _ _ => keep1 x (by omega)
  have q1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam1 : post.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[1]'(by omega)).key).lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => m0 x (by omega) (by omega), a1.lam]
  have wr := a1.w.mp h_wr_1
  have alive := live _ wr _ hA
  obtain ⟨A', hA', oA', zA', lA', bytes, words⟩ := slot_back bounds b nd (i := 1) (by omega) hA wr (post := post)
    (fun x _ _ => m0 x (by omega) (by omega)) (fun x _ _ => m0 x (by omega) (by omega)) (by rw [lam1]; exact alive)
  have other : ∀ k' a, k' ≠ (metas[1]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a := by
    intro k' a ne ha
    refine same_back bounds b nd ha live fun j hj hkj x x1 x2 => ?_
    have j1 : j ≠ 1 := by rintro rfl; exact ne hkj.symm
    have aj := (slot_at b nd hj).lo
    have acj : b.acct ⟨j, hj⟩ = a := by change c.acctOrEmpty (metas[j]'hj).key = a; rw [hkj]; exact acctOrEmpty_eq ha
    refine m0 x (by omega) ?_
    rcases Nat.lt_or_gt_of_ne j1 with lt | gt
    · have := slot_order bounds b nd lt (show 1 < metas.length by omega)
      rw [show b.acct ⟨j, _⟩ = a from acj] at this
      left; omega
    · have := slot_order bounds b nd gt hj
      change _ + 88 + (c.acctOrEmpty (metas[1]'(by omega)).key).data.size + 10240 ≤ _ at this
      right; omega
  have addr : ∀ o, o + 32 ≤ 216 → readPubkey post (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat o) = byteArrayReadPubkey A'.data o :=
    fun o ho => address_of_bytes (by omega) (by omega) fun i h => bytes i (by omega)
  have c8 : byteArrayReadPubkey A'.data 8 = (metas[2]'(by omega)).key := by rw [← addr 8 (by omega), ← a2.key, ← key' 2 (by omega) (by omega)]; exact fm
  have c40 : byteArrayReadPubkey A'.data 40 = (metas[3]'(by omega)).key := by rw [← addr 40 (by omega), ← a3.key, ← key' 3 (by omega) (by omega)]; exact fv
  have c72 : byteArrayReadPubkey A'.data 72 = (metas[0]'(by omega)).key := by rw [← addr 72 (by omega), ← a0.key, ← key' 0 (by omega) (by omega)]; exact fc
  have b0 : byteArrayRead A'.data 0 = 1 := by
    rw [← bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact fb
  have iz : ix.size = 36 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have i1 : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayRead ix 1 :=
    ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 1 (by omega)
  have i2 : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 2) = byteArrayRead ix 2 :=
    ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 2 (by omega)
  have i3 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 3) = byteArrayReadU64 ix 3 := ix_word bounds b (o := 3) (by omega)
  have i11 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 11) = byteArrayReadU64 ix 11 := ix_word bounds b (o := 11) (by omega)
  have i19 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 19) = byteArrayReadU64 ix 19 := ix_word bounds b (o := 19) (by omega)
  have i27 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 27) = byteArrayReadU64 ix 27 := ix_word bounds b (o := 27) (by omega)
  have i35 : b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 35) = byteArrayRead ix 35 :=
    ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 35 (by omega)
  have le : ∀ {x y : UInt64}, x ≤ y → x.toNat ≤ y.toNat := fun h => UInt64.le_iff_toNat_le.mp h
  rw [i2] at hreq_15; rw [i3] at hreq_16; rw [i11, i19] at hreq_17; rw [i19] at hreq_18; rw [i27] at hreq_19 hreq_20
  rw [i35, i2] at hreq_21; rw [i2] at hreq_22; rw [i27] at hmulDiv_2 hmulDiv_2_1
  have hh : half.toNat = HALF := by decide
  have small : ∀ x : UInt8, x ≤ 2 → x = gradByte (wayOf x) := by decide
  have goal2 : ∀ x : UInt8, x ≤ 2 → (wayOf x = .goal ↔ x = 2) := by decide
  have v10 : 10000000 ≤ (picked ix).v0 := le hreq_19
  have ok : (picked ix).Ok := by
    refine ⟨le hreq_16, le hreq_17, v10, le hreq_20, fun w => ?_⟩
    have two := (goal2 _ hreq_15).mp w
    rcases hreq_22 with h | h
    · exact absurd two h
    · rw [h, hh, hmulDiv_2, hh, Nat.mul_one, Nat.div_one] at hmulDiv_2_1
      change HALF = HALF / (picked ix).v0 * (picked ix).v0 at hmulDiv_2_1
      have := Nat.div_add_mod HALF (picked ix).v0
      rw [Nat.mul_comm] at this
      omega
  rw [i2, i27] at w1
  rw [i2] at w2
  have start1 : (post.readU64 (AccountView.dataPtr (b.slotPtr 1) + 104)).toNat = (start (picked ix)).vSol := by
    rw [w1]
    change _ = gapSol (picked ix) false
    unfold gapSol
    by_cases t : byteArrayRead ix 2 = 2
    · rw [(show (picked ix).graduates = .goal from (goal2 _ hreq_15).mpr t), t]; rfl
    · have n : (picked ix).graduates ≠ .goal := fun h => t ((goal2 _ hreq_15).mp h)
      rw [ite_eq_right (by simpa using t)]
      cases h : (picked ix).graduates
      · rfl
      · rfl
      · exact absurd h n
  have start2 : (post.readU64 (AccountView.dataPtr (b.slotPtr 1) + 112)).toNat = (start (picked ix)).vTok := by
    rw [w2]
    change _ = SUPPLY + gapTok (picked ix).graduates false
    by_cases t : byteArrayRead ix 2 = 2
    · rw [(show (picked ix).graduates = .goal from (goal2 _ hreq_15).mpr t), t]; decide
    · have n : (picked ix).graduates ≠ .goal := fun h => t ((goal2 _ hreq_15).mp h)
      rw [ite_eq_right (by simpa using t)]
      cases h : (picked ix).graduates
      · decide
      · decide
      · exact absurd h n
  have may : pickedPatient ix = true → (picked ix).graduates ≠ .never := by
    intro y w
    have y := eq_of_beq y
    rcases hreq_21 with h | ⟨_, h⟩
    · rw [h] at y; exact absurd y (by decide)
    · exact (show ∀ x : UInt8, x ≤ 2 → x ≠ 0 → wayOf x ≠ .never by decide) _ hreq_15 h w
  have notes : Marks A'.data ⟨pickedPatient ix, 0, 0, 0⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [words 184 (by omega)]
      refine (congrArg UInt64.toNat (n1.trans (congrArg UInt8.toUInt64 i35))).trans ?_
      unfold pickedPatient
      rcases hreq_21 with h | ⟨h, _⟩ <;> rw [h] <;> rfl
    · rw [words 192 (by omega)]; exact congrArg UInt64.toNat n2
    · rw [words 200 (by omega)]; exact congrArg UInt64.toNat n3
    · rw [words 208 (by omega)]; exact congrArg UInt64.toNat n4
  have more : More A'.data false (picked ix) 0 0 := by
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := mo
    have y1 := (n8 oStage (by decide)).trans y1
    have y2 := (n8 oGraduates (by decide)).trans y2
    have y3 := (n64 136 (by decide)).trans y3
    have y4 := (n64 144 (by decide)).trans y4
    have y5 := (n64 152 (by decide)).trans y5
    have y6 := (n64 160 (by decide)).trans y6
    have y7 := (n64 168 (by decide)).trans y7
    have y8 := (n64 176 (by decide)).trans y8
    refine ⟨by rw [← bytes 2 (by omega)]; exact y1, by rw [← bytes 3 (by omega)]; exact (y2.trans i2).trans (small _ hreq_15), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [words 136 (by omega)]; exact congrArg UInt64.toNat (y3.trans i3)
    · rw [words 144 (by omega)]; exact congrArg UInt64.toNat (y4.trans i11)
    · rw [words 152 (by omega)]; exact congrArg UInt64.toNat (y5.trans i19)
    · rw [words 160 (by omega)]; exact congrArg UInt64.toNat y6
    · rw [words 168 (by omega)]; exact congrArg UInt64.toNat y7
    · rw [words 176 (by omega)]; exact congrArg UInt64.toNat (y8.trans i27)
    · rw [c40, c72]
      exact b.key_ne (i := ⟨3, by omega⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 0 by decide)) (nd _) (nd _)
  have hm' := other _ _ ne21 hm
  have hv' := other _ _ ne31 hv
  have prog : ∀ i (B : ChainAcct) κ, SlotAt b i κ B →
      (((b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 0) = CPI.TOKEN_PROG_W0 ∧ b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 8) = CPI.TOKEN_PROG_W1) ∧
        b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 16) = CPI.TOKEN_PROG_W2) ∧ b.sPre.readU64 (AccountView.ownerPtr (b.slotPtr i) + 24) = CPI.TOKEN_PROG_W3) →
      B.owner = splTokenProgId := by
    intro i B κ at_ h
    obtain ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ := h
    rw [UInt64.add_zero] at x0
    rw [← at_.owner]; unfold readPubkey splTokenProgId; rw [x0, x1, x2, x3]
  have amt : (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount = supply := (a3.word (o := 64) (by omega)).symm.trans hreq_11
  have sup : supply.toNat = SUPPLY := by decide
  rw [← com] at hA' hm' hv' other
  refine ⟨?_, ?_, ok, ⟨?_, fun a ha => by rw [hA'] at ha; cases ha; exact more, A', hA', ?_, by omega, b0, ?_, ?_, ?_, ?_, ?_, _, by rw [c40]; exact hv', z3, by rw [amt]; exact sup⟩,
    ⟨_, _, _, _, _, at_key (by omega), at_key (by omega), at_key (by omega), ?_, ?_, ?_, hm', prog 2 _ _ a2 hreq_1, ?_, ?_, ?_, hv',
      ⟨prog 3 _ _ a3 hreq_8, z3, ?_⟩, by rw [amt]; exact sup, ?_, ?_, ?_⟩, ?_, other, fun a ha => by rw [hA'] at ha; cases ha; exact notes, may⟩
  · rw [acctOrEmpty_eq hA', ← bytes 1 (by omega)]; exact ((n8 1 (by decide)).trans fbump).trans i1
  · rw [← a1.bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rw [dataW, UInt64.add_zero] at hreq
    exact hreq
  · exact Nat.pos_of_ne_zero fun h => alive (UInt64.toNat_inj.mp h)
  · rw [oA', ← a1.owner]; exact h_own_1.trans (serializeTx_progId_eq c metas signers ix progId bounds)
  · rw [words 104 (by omega)]; exact start1
  · rw [words 112 (by omega)]; exact start2
  · rw [words 120 (by omega)]; exact congrArg UInt64.toNat w3
  · rw [words 128 (by omega)]; exact congrArg UInt64.toNat w4
  · rw [lA', lam1]; rfl
  · rw [acctOrEmpty_eq hA']; exact c8
  · rw [acctOrEmpty_eq hA']; exact c40
  · rw [acctOrEmpty_eq hA']; exact c72
  · rw [← a2.word (o := 36) (by omega)]; exact (congrArg UInt64.toNat hreq_4).trans sup
  · rw [← a2.word32 (o := 0) (by omega)]; exact hreq_3
  · rw [← a2.word32 (o := 46) (by omega)]; exact hreq_7
  · rw [← a3.address (o := 0) (by omega), ← a2.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hreq_10
  · rw [← a3.word32 (o := 72) (by omega)]; exact hreq_12
  · rw [← a3.word32 (o := 129) (by omega)]; exact hreq_14
  · exact ((b.slot_info (nd ⟨0, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)
  · exact ((b.slot_info (nd ⟨1, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)
/-- Instruction 0, whole. If the network accepts a launch and something changed, then the curve account was not
in use before (its first byte was 0) and now shows exactly
the starting state of the rules for the choices written in the instruction (`picked`). Those are within the limits of the
rules: a fee of 2 % at most, dates in order, and 0.01 to 100 SOL to start with. The deposit is what it already held. The curve names the mint in place 2, the vault
in place 3 and the signer in place 0 as the creator. The mint belongs to the token program, has the full supply and
nobody can make or freeze coins; the vault holds all of them, with no delegate and nobody who may close it. No other
account on the chain is different.

Hypotheses: the transaction fits the network's limits (`bounds`) and lists each account once (`nodup`), and its writable
accounts hold some lamports (`live`). That the vault's authority is the program's own address is checked by the program
(`createProgramAddress`), but this theorem does not restate it. -/
theorem launch_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) :
    byteArrayRead (c.acctOrEmpty k).data 0 = 0 ∧
    (picked ix).Ok ∧
    Shows c' progId k (c.acctOrEmpty k).lamports.toNat (start (picked ix)) ∧
    (∃ creator mint vault m v,
      (metas[0]?).map TxAccMeta.key = some creator ∧ (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧
      c'.accts mint = some m ∧ m.owner = splTokenProgId ∧ (byteArrayReadU64 m.data 36).toNat = SUPPLY ∧
      byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 ∧
      c'.accts vault = some v ∧ Holds mint v ∧ v.splAmount.toNat = SUPPLY ∧
      byteArrayReadU32 v.data 72 = 0 ∧ byteArrayReadU32 v.data 129 = 0 ∧ creator ∈ signers) ∧
    k ∈ signers ∧
    (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) ∧
    Notes c' k ⟨pickedPatient ix, 0, 0, 0⟩ ∧ (pickedPatient ix = true → (picked ix).graduates ≠ .never) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  exact (launch_of_run bounds nodup room opcode run live hk com).2
end Promises.Whole
