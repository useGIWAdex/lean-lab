/- Instruction 0: what an accepted `create` leaves on the chain. -/
import Vest.Whole
import Vest.Derive
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vest
open Vest.Program
set_option maxHeartbeats 1000000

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

theorem size_of_len {n : Nat} {w : UInt64} (h : w = UInt64.ofNat n) (small : n < 2 ^ 64) : n = w.toNat := by
  rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

theorem dataW (a : AccountView) (o : UInt64) : a + (ABI.accDataOffset + o) = AccountView.dataPtr a + o := (UInt64.add_assoc ..).symm

theorem in_span {a x : UInt64} {n : Nat} (fit : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  have := a.toNat_lt
  omega

theorem out8 (s : SvmState) (p x : UInt64) (v : UInt8) (h : x ≠ p) : (s.writeU8 p v).mem x = s.mem x := by
  unfold SvmState.writeU8
  simp [h]

/-- What the program writes into a new vesting account: `P` is its first byte, `K₁ K₂ K₃` the addresses copied into it. -/
theorem fresh {s s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ t : SvmState} {P K₁ K₂ K₃ : UInt64} {bump : UInt8} {start stop total : UInt64}
    (fit : P.toNat + 136 < 2 ^ 64)
    (k₁ : K₁.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₁.toNat) (k₂ : K₂.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₂.toNat)
    (k₃ : K₃.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₃.toNat) (f₁ : K₁.toNat + 32 ≤ 2 ^ 64) (f₂ : K₂.toNat + 32 ≤ 2 ^ 64) (f₃ : K₃.toNat + 32 ≤ 2 ^ 64)
    (h₁ : s₁ = s.writeU8 (P + 0) 1) (h₂ : s₂ = s₁.writeU8 (P + 1) bump)
    (h₃ : pubkeyCopy (P + oMint) K₁ s₂ = .ok () s₃) (h₄ : pubkeyCopy (P + oVault) K₂ s₃ = .ok () s₄)
    (h₅ : pubkeyCopy (P + oOwner) K₃ s₄ = .ok () s₅)
    (h₆ : s₆ = s₅.writeU64 (P + oStart) start) (h₇ : s₇ = s₆.writeU64 (P + oEnd) stop) (h₈ : s₈ = s₇.writeU64 (P + oTotal) total)
    (h₉ : t = s₈.writeU64 (P + oTaken) 0) :
    t.mem P = 1 ∧ readPubkey t (P + oMint) = readPubkey s K₁ ∧ readPubkey t (P + oVault) = readPubkey s K₂ ∧
    readPubkey t (P + oOwner) = readPubkey s K₃ ∧
    t.readU64 (P + oStart) = start ∧ t.readU64 (P + oEnd) = stop ∧ t.readU64 (P + oTotal) = total ∧ t.readU64 (P + oTaken) = 0 ∧
    ∀ x : UInt64, x.toNat < P.toNat ∨ P.toNat + 136 ≤ x.toNat → t.mem x = s.mem x := by
  have e0 : P + 0 = P := UInt64.add_zero P
  have a1 : (P + 1).toNat = P.toNat + 1 := SplTokenSpecs.ptr_add 1 1 (by omega)
  have a8 : (P + oMint).toNat = P.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (P + oVault).toNat = P.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (P + oOwner).toNat = P.toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have away : ∀ (x p : UInt64), x.toNat ≠ p.toNat → x ≠ p := fun x p h e => h (congrArg UInt64.toNat e)
  have a104 : (P + oStart).toNat = P.toNat + 104 := SplTokenSpecs.ptr_add 104 104 (by omega)
  have a112 : (P + oEnd).toNat = P.toNat + 112 := SplTokenSpecs.ptr_add 112 112 (by omega)
  have a120 : (P + oTotal).toNat = P.toNat + 120 := SplTokenSpecs.ptr_add 120 120 (by omega)
  have a128 : (P + oTaken).toNat = P.toNat + 128 := SplTokenSpecs.ptr_add 128 128 (by omega)
  have out : ∀ (u : SvmState) (p w x : UInt64), p.toNat + 8 ≤ 2 ^ 64 → (x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) → (u.writeU64 p w).mem x = u.mem x :=
    fun u p w x f hx => mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have m₉ : ∀ x : UInt64, x.toNat < P.toNat + 128 ∨ P.toNat + 136 ≤ x.toNat → t.mem x = s₈.mem x := fun x hx => by rw [h₉]; exact out _ _ _ _ (by omega) (by omega)
  have m₈ : ∀ x : UInt64, x.toNat < P.toNat + 120 ∨ P.toNat + 128 ≤ x.toNat → s₈.mem x = s₇.mem x := fun x hx => by rw [h₈]; exact out _ _ _ _ (by omega) (by omega)
  have m₇ : ∀ x : UInt64, x.toNat < P.toNat + 112 ∨ P.toNat + 120 ≤ x.toNat → s₇.mem x = s₆.mem x := fun x hx => by rw [h₇]; exact out _ _ _ _ (by omega) (by omega)
  have m₆ : ∀ x : UInt64, x.toNat < P.toNat + 104 ∨ P.toNat + 112 ≤ x.toNat → s₆.mem x = s₅.mem x := fun x hx => by rw [h₆]; exact out _ _ _ _ (by omega) (by omega)
  have r₉ : t.readU64 (P + oTaken) = 0 := by rw [h₉]; exact readU64_writeU64_same' _ _ _
  have r₈ : t.readU64 (P + oTotal) = total := by
    rw [word_same (s := s₈) (by omega) fun x _ _ => m₉ x (by omega), h₈]; exact readU64_writeU64_same' _ _ _
  have r₇ : t.readU64 (P + oEnd) = stop := by
    rw [word_same (s := s₇) (by omega) fun x _ _ => (m₉ x (by omega)).trans (m₈ x (by omega)), h₇]; exact readU64_writeU64_same' _ _ _
  have r₆ : t.readU64 (P + oStart) = start := by
    rw [word_same (s := s₆) (by omega) fun x _ _ => (m₉ x (by omega)).trans ((m₈ x (by omega)).trans (m₇ x (by omega))), h₆]; exact readU64_writeU64_same' _ _ _
  have wm : ∀ x : UInt64, x.toNat < P.toNat + 104 ∨ P.toNat + 136 ≤ x.toNat → t.mem x = s₅.mem x := fun x hx =>
    (m₉ x (by omega)).trans ((m₈ x (by omega)).trans ((m₇ x (by omega)).trans (m₆ x (by omega))))
  rw [e0] at h₁
  have m₂ : ∀ x : UInt64, x.toNat ≠ P.toNat → x.toNat ≠ P.toNat + 1 → s₂.mem x = s.mem x := by
    intro x x0 x1
    rw [h₂, out8 _ _ _ _ (away _ _ (by omega)), h₁, out8 _ _ _ _ (away _ _ x0)]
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
  refine ⟨?_, ?_, ?_, ?_, r₆, r₇, r₈, r₉, ?_⟩
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂, out8 _ _ _ _ (away _ _ (by omega)), h₁]
    unfold SvmState.writeU8; simp
  · rw [address_same (s := s₃) (by omega) fun x _ _ => (wm x (by omega)).trans ((m₅ x (by omega)).trans (m₄ x (by omega))), r₃]
    exact address_same (by omega) fun x _ _ => m₂ x (by omega) (by omega)
  · rw [address_same (s := s₄) (by omega) fun x _ _ => (wm x (by omega)).trans (m₅ x (by omega)), r₄]
    exact address_same (by omega) fun x _ _ => (m₃ x (by omega)).trans (m₂ x (by omega) (by omega))
  · rw [address_same (s := s₅) (by omega) fun x _ _ => wm x (by omega), r₅]
    exact address_same (by omega) fun x _ _ => (m₄ x (by omega)).trans ((m₃ x (by omega)).trans (m₂ x (by omega) (by omega)))
  · intro x hx
    rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), m₂ _ (by omega) (by omega)]

/-- Instruction 0, whole. If the network accepts a `create` and something changed, then the account in place 0 was not
in use before. Now it is a vesting account in the sense of `Vesting`, with the two dates that the instruction names, the
first before the second. The total is what the vault in place 3 holds, which is not zero, and nothing is taken. The
vault belongs to an address derived from the vesting account, so this program alone can sign for it. Nothing else on
the chain changed. -/
theorem create_starts
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} (hk : (metas[0]?).map TxAccMeta.key = some k) :
    byteArrayRead (c.acctOrEmpty k).data 0 = 0 ∧
    ∃ owner mint vault v,
      (metas[1]?).map TxAccMeta.key = some owner ∧ (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      c.accts vault = some v ∧ v.owner = splTokenProgId ∧ byteArrayReadPubkey v.data 0 = mint ∧
      byteArrayReadU32 v.data 129 = 0 ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧
      (∃ bump, pdaDerive (pda3SeedsBytes tag k bump) (pubkeyToBytes progId) = pubkeyToBytes (byteArrayReadPubkey v.data 32)) ∧
      (byteArrayReadU64 ix 2).toNat < (byteArrayReadU64 ix 10).toNat ∧ 0 < v.splAmount.toNat ∧
      Vesting c' progId k ⟨byteArrayReadU64 ix 2, byteArrayReadU64 ix 10, v.splAmount, 0, owner, vault⟩ (byteArrayReadPubkey v.data 32) v ∧
      (∀ k' a, k' ≠ k → c.accts k' = some a → c'.accts k' = some a) := by
  let b := TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds nodup
  obtain ⟨post, run, com⟩ := (ChainWireEnv.of_execute b exec changed).unpack
  svm_peel_prefix run with b
  have hOp := byte0 bounds b room opcode
  have hBranch := SymExec.step_loadU8 run
  dsimp only at hBranch
  clear run
  rw [hOp] at hBranch
  simp only [beq_self_eq_true, ↓reduceIte] at hBranch
  replace hBranch := wrapPrefix b (k := 4) (body := create) hBranch
  have hCopy := hBranch
  svm_peel_prefix hCopy with b
  have h4 : 4 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  have only := (create_writes b (by omega) (fun _ => rfl) hCopy).2
  clear hCopy h_count
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have spE : b.sPre.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have tp : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  unfold create requireTokenOwned at hBranch
  svm_peel_prefix hBranch with b
  have sp : 88 ≤ b.sPre.stackSp.toNat := by rw [spE]; decide
  svm_symexec hBranch
  obtain ⟨rc, s10, hc, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  have b56 : (buf + 56).toNat = buf.toNat + 56 := SplTokenSpecs.ptr_add 56 56 (by omega)
  have keep1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s10.mem x = b.sPre.mem x := by
    intro x hx
    have e32 : (32 : UInt64).toNat = 32 := rfl
    rw [WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by unfold inSpan; omega)]
    refine hframe.1 x fun h => ?_
    rcases h with h | h
    · omega
    · have P : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 88 → ¬ SymExec.WSpan (buf + o) n x := fun o n le h => by
        have e : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
        have := span_nat (by omega) h
        omega
      rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h <;> exact P _ _ (by decide) h
  have P := ix_ptr bounds
  have pp : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + UInt64.ofNat ix.size).toNat =
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat + ix.size := u64_add_ofNat_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) P.2)
  have big : 88 < STACK_MEM_HI.toNat := by decide
  have kLo := (slot_at b (fun _ => rfl) (i := 0) (by omega)).lo
  have kHi := (slot_at b (fun _ => rfl) (i := 0) (by omega)).hi
  have kp0 : (AccountView.keyPtr (b.slotPtr 0)).toNat = (b.slotPtr 0).toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have der := derives (s := s₁) (key := AccountView.keyPtr (accPtr ACC_MEM_LO b.specs 0)) (prog := afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size)
    (by omega) (by omega) (Nat.le_trans (Nat.le_trans kLo (Nat.le_add_right _ 8)) (Nat.le_of_eq kp0.symm)) (by refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (· + 32) kp0)) ?_; change (b.slotPtr 0).toNat + 8 + 32 < 2 ^ 64; omega)
    (Nat.le_trans (Nat.le_trans P.1 (Nat.le_add_right _ ix.size)) (Nat.le_of_eq pp.symm)) (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (· + 32) pp)) P.2)
    hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hc
  have s1e := hs₁
  clear hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉ hframe hstack
  svm_symexec hBranch
  clear hframe hstack hF₃ hF₄ hF₅
  have nd : ∀ j, b.nonDup j = true := fun _ => rfl
  have q1 := cursor_later b nd (i := 0) (by omega) (fun _ _ => rfl) hcursor; subst q1
  have q2 := cursor_later b nd (by omega) (fun _ _ => rfl) hcursor_1; subst q2
  have q3 := cursor_later b nd (by omega) (fun _ _ => rfl) hcursor_2; subst q3
  simp only [Nat.reduceAdd] at *
  simp only [dataW] at hs10₁ hs10₂ hs10₆ hs10₇ hs10₈ hs10₉
  have k1 := key_at (by omega) hk
  subst k1
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have z0 : (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = 136 :=
    (size_of_len a0.len (by have := a0.hi; omega)).trans (show _ = 136 from congrArg UInt64.toNat h_len_0)
  have z3 : (c.acctOrEmpty (metas[3]'(by omega)).key).data.size = 165 :=
    (size_of_len a3.len (by have := a3.hi; omega)).trans (congrArg UInt64.toNat hreq_4)
  have hA := exists_of_size (c := c) (k := (metas[0]'(by omega)).key) (by omega)
  have hv := exists_of_size (c := c) (k := (metas[3]'(by omega)).key) (by omega)
  have ne30 : (metas[3]'(by omega)).key ≠ (metas[0]'(by omega)).key :=
    b.key_ne (i := ⟨3, by omega⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 0 by decide)) (nd _) (nd _)
  change SlotAt b 0 _ (c.acctOrEmpty (metas[0]'(by omega)).key) at a0
  change SlotAt b 3 _ (c.acctOrEmpty (metas[3]'(by omega)).key) at a3
  change _ + 88 + (c.acctOrEmpty (metas[0]'(by omega)).key).data.size + 10240 ≤ _ at o01
  have l0 := a0.lo; have l1 := a1.lo; have l2 := a2.lo; have l3 := a3.lo
  have h0 := a0.hi; have h1 := a1.hi; have h2 := a2.hi; have h3 := a3.hi; have d0 := a0.dp
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 :=
    fun i h => SplTokenSpecs.ptr_add 8 8 (by omega)
  have p1 := kp 1 (by omega)
  have p2 := kp 2 (by omega)
  have p3 := kp 3 (by omega)
  obtain ⟨fb, fm, fv, fo, f1, f2, f3, f4, fmem⟩ := fresh (P := AccountView.dataPtr (b.slotPtr 0)) (t := post)
    (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs10₁ hs10₂ hcopy hcopy_1 hcopy_2 hs10₆ hs10₇ hs10₈ hs10₉
  have key' : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      readPubkey s10 (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    intro i hl h
    have := kp i h
    exact address_same (by omega) fun x _ _ => keep1 x (by omega)
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam0 : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => only x (by omega) (by omega), a0.lam]
  have wr := a0.w.mp hreq_2
  have alive := live _ wr _ hA
  obtain ⟨A', hA', oA', zA', _, bytes, words⟩ := slot_back bounds b nd (i := 0) (by omega) hA wr (post := post)
    (fun x _ _ => only x (by omega) (by omega)) (fun x _ _ => only x (by omega) (by omega)) (by rw [lam0]; exact alive)
  have other : ∀ k' a, k' ≠ (metas[0]'(by omega)).key → c.accts k' = some a → (commitTx c metas signers post).accts k' = some a :=
    fun k' a ne ha => others_same bounds b nd (by omega) only live ne ha
  have addr : ∀ o, o + 32 ≤ 112 → readPubkey post (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat o) = byteArrayReadPubkey A'.data o :=
    fun o ho => address_of_bytes (by omega) (by omega) fun i h => bytes i (by omega)
  have c8 : byteArrayReadPubkey A'.data 8 = (metas[2]'(by omega)).key := by rw [← addr 8 (by omega), ← a2.key, ← key' 2 (by omega) (by omega)]; exact fm
  have c40 : byteArrayReadPubkey A'.data 40 = (metas[3]'(by omega)).key := by rw [← addr 40 (by omega), ← a3.key, ← key' 3 (by omega) (by omega)]; exact fv
  have c72 : byteArrayReadPubkey A'.data 72 = (metas[1]'(by omega)).key := by rw [← addr 72 (by omega), ← a1.key, ← key' 1 (by omega) (by omega)]; exact fo
  have b0 : byteArrayRead A'.data 0 = 1 := by
    rw [← bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact fb
  have sz : ix.size = 18 := (size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)).trans (show _ = 18 from congrArg UInt64.toNat h_guard_1)
  have i2 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 2) = byteArrayReadU64 ix 2 := ix_word bounds b (o := 2) (by omega)
  have i10 : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 10) = byteArrayReadU64 ix 10 := ix_word bounds b (o := 10) (by omega)
  have amt : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) = (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount := a3.word (o := 64) (by omega)
  have w104 : byteArrayReadU64 A'.data 104 = byteArrayReadU64 ix 2 := by rw [words 104 (by omega), ← i2]; exact f1
  have w112 : byteArrayReadU64 A'.data 112 = byteArrayReadU64 ix 10 := by rw [words 112 (by omega), ← i10]; exact f2
  have w120 : byteArrayReadU64 A'.data 120 = (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount := by rw [words 120 (by omega), ← amt]; exact f3
  have w128 : byteArrayReadU64 A'.data 128 = 0 := by rw [words 128 (by omega)]; exact f4
  have hv' := other _ _ ne30 hv
  have mine : ∃ bump, pdaDerive (pda3SeedsBytes tag (metas[0]'(by omega)).key bump) (pubkeyToBytes progId) =
      pubkeyToBytes (byteArrayReadPubkey (c.acctOrEmpty (metas[3]'(by omega)).key).data 32) := by
    have d := der hreq_13
    have v32 : (AccountView.dataPtr (b.slotPtr 3) + 32).toNat = (b.slotPtr 3).toNat + 120 := by
      rw [u64_add_toNat_noWrap (by rw [a3.dp]; have : (32 : UInt64).toNat = 32 := rfl; omega), a3.dp]; rfl
    have same1 : ∀ p : UInt64, readPubkey s₁ p = readPubkey b.sPre p := fun p => by rw [s1e]; rfl
    have pid : readPubkey b.sPre (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat ix.size) = progId := serializeTx_progId_eq c metas signers ix progId bounds
    have kk : readPubkey b.sPre (AccountView.keyPtr (accPtr ACC_MEM_LO b.specs 0)) = (metas[0]'(by omega)).key := a0.key
    have vv : readPubkey b.sPre (AccountView.dataPtr (b.slotPtr 3) + 32) = byteArrayReadPubkey (c.acctOrEmpty (metas[3]'(by omega)).key).data 32 := a3.address (o := 32) (by omega)
    rw [same1, same1, pid, kk, ← hreq_14, address_same (s := b.sPre) (by omega) fun x _ _ => keep1 x (by omega), vv] at d
    exact ⟨_, d⟩
  rw [← com] at hA' hv' other
  refine ⟨?_, _, _, _, _, at_key (by omega), at_key (by omega), at_key (by omega), hv, ?_, ?_, ?_, ?_, mine, ?_, ?_,
    ⟨⟨A', hA', ?_, by omega, b0, c40, c72, w104, w112, w120, w128⟩, ⟨hv', z3⟩, ⟨rfl, ?_, ?_⟩, Nat.le_add_right _ _⟩, other⟩
  · rw [← a0.bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rw [dataW, UInt64.add_zero] at hreq
    exact hreq
  · obtain ⟨⟨⟨x0, x1⟩, x2⟩, x3⟩ := hreq_3
    rw [UInt64.add_zero] at x0
    rw [← a3.owner]; unfold readPubkey splTokenProgId; rw [x0, x1, x2, x3]
  · rw [← a3.address (o := 0) (by omega), ← a2.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hreq_5
  · rw [← a3.word32 (o := 129) (by omega)]; exact hreq_9
  · rw [acctOrEmpty_eq hA']; exact c8
  · rw [← i2, ← i10]; exact UInt64.lt_iff_toNat_lt.mp hreq_11
  · rw [← amt]; exact UInt64.lt_iff_toNat_lt.mp hreq_10
  · rw [oA', ← a0.owner]; exact h_own_0.trans (serializeTx_progId_eq c metas signers ix progId bounds)
  · rw [← a3.word32 (o := 72) (by omega)]; exact hreq_6
  · rw [← a3.word32 (o := 109) (by omega)]; exact hreq_8
end Vest
