/- Instruction 0: what an accepted `create` leaves on the chain. -/
import Lock15.Extend
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 2000000

/-- What the program writes into a new lock: `P` is its first byte, `K₁ K₂ K₃` the addresses copied into it. -/
theorem fresh {s s₁ s₂ s₃ s₄ s₅ t : SvmState} {P K₁ K₂ K₃ : UInt64} {bump : UInt8} {date : UInt64}
    (fit : P.toNat + 112 < 2 ^ 64)
    (k₁ : K₁.toNat + 32 ≤ P.toNat ∨ P.toNat + 112 ≤ K₁.toNat) (k₂ : K₂.toNat + 32 ≤ P.toNat ∨ P.toNat + 112 ≤ K₂.toNat)
    (k₃ : K₃.toNat + 32 ≤ P.toNat ∨ P.toNat + 112 ≤ K₃.toNat) (f₁ : K₁.toNat + 32 ≤ 2 ^ 64) (f₂ : K₂.toNat + 32 ≤ 2 ^ 64) (f₃ : K₃.toNat + 32 ≤ 2 ^ 64)
    (h₁ : s₁ = s.writeU8 (P + 0) 1) (h₂ : s₂ = s₁.writeU8 (P + 1) bump)
    (h₃ : pubkeyCopy (P + oMint) K₁ s₂ = .ok () s₃) (h₄ : pubkeyCopy (P + oVault) K₂ s₃ = .ok () s₄)
    (h₅ : pubkeyCopy (P + oOwner) K₃ s₄ = .ok () s₅)
    (h₆ : t = s₅.writeU64 (P + 104) date) :
    t.mem P = 1 ∧ t.mem (P + 1) = bump ∧ readPubkey t (P + oMint) = readPubkey s K₁ ∧ readPubkey t (P + oVault) = readPubkey s K₂ ∧
    readPubkey t (P + oOwner) = readPubkey s K₃ ∧
    t.readU64 (P + 104) = date ∧
    ∀ x : UInt64, x.toNat < P.toNat ∨ P.toNat + 112 ≤ x.toNat → t.mem x = s.mem x := by
  have e0 : P + 0 = P := UInt64.add_zero P
  have a1 : (P + 1).toNat = P.toNat + 1 := SplTokenSpecs.ptr_add 1 1 (by omega)
  have a8 : (P + oMint).toNat = P.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (P + oVault).toNat = P.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (P + oOwner).toNat = P.toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have away : ∀ (x p : UInt64), x.toNat ≠ p.toNat → x ≠ p := fun x p h e => h (congrArg UInt64.toNat e)
  have a104 : (P + 104).toNat = P.toNat + 104 := SplTokenSpecs.ptr_add 104 104 (by omega)
  have w1 : t.readU64 (P + 104) = date := by rw [h₆]; exact readU64_writeU64_same' _ _ _
  have wm : ∀ x : UInt64, x.toNat < P.toNat + 104 ∨ P.toNat + 112 ≤ x.toNat → t.mem x = s₅.mem x := fun x hx => by
    rw [h₆]
    exact mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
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
  refine ⟨?_, ?_, ?_, ?_, ?_, w1, ?_⟩
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂, out8 _ _ _ _ (away _ _ (by omega)), h₁]
    unfold SvmState.writeU8; simp
  · rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), h₂]
    unfold SvmState.writeU8; simp
  · rw [address_same (s := s₃) (by omega) fun x _ _ => (wm x (by omega)).trans ((m₅ x (by omega)).trans (m₄ x (by omega))), r₃]
    exact address_same (by omega) fun x _ _ => m₂ x (by omega) (by omega)
  · rw [address_same (s := s₄) (by omega) fun x _ _ => (wm x (by omega)).trans (m₅ x (by omega)), r₄]
    exact address_same (by omega) fun x _ _ => (m₃ x (by omega)).trans (m₂ x (by omega) (by omega))
  · rw [address_same (s := s₅) (by omega) fun x _ _ => wm x (by omega), r₅]
    exact address_same (by omega) fun x _ _ => (m₄ x (by omega)).trans ((m₃ x (by omega)).trans (m₂ x (by omega) (by omega)))
  · intro x hx
    rw [wm _ (by omega), m₅ _ (by omega), m₄ _ (by omega), m₃ _ (by omega), m₂ _ (by omega) (by omega)]

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}

/-- The mint in place `i`, as `requireMint` checked it. -/
theorem mint_at (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {i : Nat}
    (hi : i < metas.length) {t : SvmState} (run : requireMint (b.slotPtr i) (b.sPreCpi cpi) = .ok () t) :
    PlainMint (c.acctOrEmpty (metas[i]'hi).key).data := by
  have S := slot_at b nd hi
  have h := S.hi
  have lo := S.lo
  have top : ACC_MEM_LO.toNat = 17179869184 := by decide
  have dp := S.dp
  exact (requireMint_run (s := b.sPreCpi cpi) (d := (b.acct ⟨i, hi⟩).data) (by omega) S.len (fun o ho => S.bytes o ho) (fun o ho => by
    exact serializeTx_slot_readU16 c metas signers ix progId b.hB hi (b.hNonDup ⟨i, hi⟩ (nd _)) o ho) (fun o ho => S.word32 ho) run).1

/-- Where the program's own address lies. -/
theorem own_address (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (L0 : 0 < metas.length) :
    readPubkey (b.sPreCpi cpi) b.progIdPtr = progId ∧ ACC_MEM_LO.toNat ≤ b.progIdPtr.toNat ∧ b.progIdPtr.toNat + 32 < 2 ^ 64 := by
  have D := b.disj_progId (nd ⟨0, L0⟩)
  have D1 : (b.slotPtr 0).toNat + 88 + _ + _ ≤ _ := D.1
  have lo := (slot_at b nd L0).lo
  exact ⟨b.lift_progId, Nat.le_trans lo (by omega), D.2⟩

theorem stack_at (b : TxSlotBundle c metas signers ix progId metas.length) : (b.sPreCpi cpi).stackSp = STACK_MEM_HI := rfl

/-- What an accepted `create` in place 0 leaves on the chain. -/
theorem create_here (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (L4 : 4 ≤ metas.length) {post : SvmState} (live : LiveChain c)
    (run : create (b.slotPtr 0) b.progIdPtr (ixAt b) (UInt64.ofNat ix.size) (b.sPreCpi cpi) = .ok () post) :
    b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 ∧ OnlyFirst b post ∧
    byteArrayRead (c.acctOrEmpty (metas[0]'(by omega)).key).data 0 = 0 ∧
    ∃ v m authority, c.accts (metas[3]'(by omega)).key = some v ∧ c.accts (metas[2]'(by omega)).key = some m ∧ m.owner = v.owner ∧ PlainMint m.data ∧
      Locked (commitTx c metas signers post) progId (metas[0]'(by omega)).key
        ⟨(metas[3]'(by omega)).key, (metas[2]'(by omega)).key, (metas[1]'(by omega)).key, authority, byteArrayRead ix 1⟩ (byteArrayReadU64 ix 2) v := by
  obtain ⟨o, m, v, C⟩ := create_run run
  have pre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (b.sPreCpi cpi).mem x = b.sPre.mem x := fun _ _ => rfl
  obtain rfl := next_slot b nd (i := 0) (by omega) pre C.cur1
  obtain rfl := next_slot b nd (i := 1) (by omega) pre C.cur2
  obtain rfl := next_slot b nd (i := 2) (by omega) pre C.cur3
  simp only [Nat.reduceAdd] at C
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have z0 := size_at b nd (i := 0) (by omega) C.size
  have z3 := size_at b nd (i := 3) (by omega) C.vaultSize
  have e0 : (112 : UInt64).toNat = 112 := rfl
  have e3 : (165 : UInt64).toNat = 165 := rfl
  rw [e0] at z0
  rw [e3] at z3
  have plain := mint_at b nd (i := 2) (by omega) C.mint
  have z2 : (c.acctOrEmpty (metas[2]'(by omega)).key).data.size ≠ 0 := by
    rcases plain.extensions with h | h
    · omega
    · omega
  have hA := exists_of_size (c := c) (k := (metas[0]'(by omega)).key) (by omega)
  have hm := exists_of_size (c := c) (k := (metas[2]'(by omega)).key) z2
  have hv := exists_of_size (c := c) (k := (metas[3]'(by omega)).key) (by omega)
  have ne30 : (metas[3]'(by omega)).key ≠ (metas[0]'(by omega)).key :=
    b.key_ne (i := ⟨3, by omega⟩) (j := ⟨0, by omega⟩) (Fin.ne_of_val_ne (show (3:Nat) ≠ 0 by decide)) (nd _) (nd _)
  change SlotAt b 0 _ (c.acctOrEmpty (metas[0]'(by omega)).key) at a0
  change SlotAt b 2 _ (c.acctOrEmpty (metas[2]'(by omega)).key) at a2
  change SlotAt b 3 _ (c.acctOrEmpty (metas[3]'(by omega)).key) at a3
  change _ + 88 + (c.acctOrEmpty (metas[0]'(by omega)).key).data.size + 10240 ≤ _ at o01
  have l0 := a0.lo; have l1 := a1.lo; have l2 := a2.lo; have l3 := a3.lo
  have h0 := a0.hi; have h1 := a1.hi; have h2 := a2.hi; have h3 := a3.hi; have d0 := a0.dp; have d3 := a3.dp
  have kp : ∀ i, (b.slotPtr i).toNat + 88 < 2 ^ 64 → (AccountView.keyPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 8 :=
    fun i h => SplTokenSpecs.ptr_add 8 8 (by omega)
  have p0 := kp 0 (by omega)
  have p1 := kp 1 (by omega)
  have p2 := kp 2 (by omega)
  have p3 := kp 3 (by omega)
  obtain ⟨pid, pl, ph⟩ := own_address (cpi := cpi) b nd (by omega)
  have v32 : (AccountView.dataPtr (b.slotPtr 3) + 32).toNat = (b.slotPtr 3).toNat + 120 := by
    rw [SplTokenSpecs.ptr_add 32 32 (by omega), d3]
  have sp : (b.sPreCpi cpi).stackSp.toNat = STACK_MEM_HI.toNat := rfl
  obtain ⟨u, ru, u₁, u₂, u₃, u₄, u₅, w1, w2, w3, w4, w5, w6⟩ := C.vaultOf
  obtain ⟨der, on⟩ := requireVaultOf_run (by rw [sp]; decide) (by rw [sp]; exact Nat.le_refl _) (by omega) (by omega) pl ph (by omega) (by omega) ru
  simp only [dataW] at w1 w2 w6
  have keep1 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = b.sPre.mem x := fun x hx => on.mem x (by omega)
  obtain ⟨fb, fc, fm, fv, fo, fd, fmem⟩ := fresh (P := AccountView.dataPtr (b.slotPtr 0)) (t := post)
    (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w1 w2 w3 w4 w5 w6
  have key' : ∀ i, ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat → (b.slotPtr i).toNat + 88 < 2 ^ 64 →
      readPubkey u (AccountView.keyPtr (b.slotPtr i)) = readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) := by
    intro i hl h
    have := kp i h
    exact address_same (by omega) fun x _ _ => keep1 x (by omega)
  have only : OnlyFirst b post := fun x hx h => (fmem x (by omega)).trans (keep1 x hx)
  have q0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam0 : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = (c.acctOrEmpty (metas[0]'(by omega)).key).lamports := by
    rw [word_same (s := b.sPre) (by omega) fun x _ _ => only x (by omega) (by omega), a0.lam]
  obtain ⟨A', hA', oA', zA', _, bytes, words⟩ := slot_back bounds b nd (i := 0) (by omega) hA (a0.w.mp C.writable) (post := post)
    (fun x _ _ => only x (by omega) (by omega)) (fun x _ _ => only x (by omega) (by omega)) (by rw [lam0]; exact live _ _ hA)
  have addr : ∀ o, o + 32 ≤ 112 → readPubkey post (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat o) = byteArrayReadPubkey A'.data o :=
    fun o ho => address_of_bytes (by omega) (by omega) fun i h => bytes i (by omega)
  have c8 : byteArrayReadPubkey A'.data 8 = (metas[2]'(by omega)).key := by rw [← addr 8 (by omega), ← a2.key, ← key' 2 (by omega) (by omega)]; exact fm
  have c40 : byteArrayReadPubkey A'.data 40 = (metas[3]'(by omega)).key := by rw [← addr 40 (by omega), ← a3.key, ← key' 3 (by omega) (by omega)]; exact fv
  have c72 : byteArrayReadPubkey A'.data 72 = (metas[1]'(by omega)).key := by rw [← addr 72 (by omega), ← a1.key, ← key' 1 (by omega) (by omega)]; exact fo
  have b0 : byteArrayRead A'.data 0 = 1 := by
    rw [← bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact fb
  have sz : ix.size = 10 := size_of_len C.len.symm (by have := bounds.2.2; omega)
  have bump : (b.sPreCpi cpi).readU8 (ixAt b + 1) = byteArrayRead ix 1 :=
    ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds 1 (by omega)
  have b1 : byteArrayRead A'.data 1 = byteArrayRead ix 1 := by
    rw [← bytes 1 (by omega)]; exact fc.trans bump
  have date : byteArrayReadU64 A'.data 104 = byteArrayReadU64 ix 2 := by
    rw [words 104 (by omega)]; exact fd.trans (ix_word bounds b (o := 2) (by omega))
  have same := C.same
  have ours := C.ours
  have token := C.token
  have coin := C.coin
  have noDelegate := C.noDelegate
  have noCloser := C.noCloser
  rw [pid, bump] at der
  rw [pid] at ours
  simp only [b.sPreCpi_readPubkey, b.sPreCpi_readU32] at same ours token coin noDelegate noCloser der
  rw [a0.key] at der
  have keepV := others_same bounds b nd (by omega) only live ne30 hv
  refine ⟨C.size, only, ?_, c.acctOrEmpty (metas[3]'(by omega)).key, c.acctOrEmpty (metas[2]'(by omega)).key,
    byteArrayReadPubkey (c.acctOrEmpty (metas[3]'(by omega)).key).data 32, hv, hm, ?_, plain,
    { lock := ⟨A', hA', ?_, zA'.trans z0, b0, b1, c8, c40, c72, date⟩, vault := ⟨keepV, z3⟩, token := ?_, coin := ?_, ours := rfl,
      derived := ?_, noDelegate := ?_, inUse := ?_, noCloser := ?_ }⟩
  · have f := C.free
    rw [dataW] at f
    exact (a0.bytes 0 (by omega)).symm.trans f
  · rw [← a2.owner, ← a3.owner]; exact same
  · rw [oA', ← a0.owner]; exact ours
  · rw [← a3.owner]; exact token
  · rw [← a3.address (o := 0) (by omega), ← a2.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact coin
  · rw [← a3.address (o := 32) (by omega)]; exact der
  · rw [← a3.word32 (o := 72) (by omega)]; exact noDelegate
  · exact (a3.bytes 108 (by omega)).symm.trans C.inUse
  · rw [← a3.word32 (o := 129) (by omega)]; exact noCloser
end
end Lock15
