/- Instruction 0, a pool opens, from the bytes of the transaction to the accounts on the chain. -/
import Pool.Whole.Buy
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Pool.Whole
open Pool.Program Pool.Rules
set_option maxHeartbeats 2000000
theorem in_span {a x : UInt64} {n : Nat} (fit : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  have := a.toNat_lt
  omega

theorem out8 (s : SvmState) (p x : UInt64) (v : UInt8) (h : x ≠ p) : (s.writeU8 p v).mem x = s.mem x := by
  unfold SvmState.writeU8
  simp [h]

/-- What the program writes into a new pool account: `P` is its first byte, `K₁ K₂ K₃` the addresses copied into it. -/
theorem fresh {s s₁ s₂ s₃ s₄ s₅ t : SvmState} {P K₁ K₂ K₃ : UInt64} {bump : UInt8} {l n : UInt64}
    (fit : P.toNat + 136 < 2 ^ 64)
    (k₁ : K₁.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₁.toNat) (k₂ : K₂.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₂.toNat)
    (k₃ : K₃.toNat + 32 ≤ P.toNat ∨ P.toNat + 136 ≤ K₃.toNat) (f₁ : K₁.toNat + 32 ≤ 2 ^ 64) (f₂ : K₂.toNat + 32 ≤ 2 ^ 64) (f₃ : K₃.toNat + 32 ≤ 2 ^ 64)
    (h₁ : s₁ = s.writeU8 (P + 0) 1) (h₂ : s₂ = s₁.writeU8 (P + 1) bump)
    (h₃ : pubkeyCopy (P + oMint) K₁ s₂ = .ok () s₃) (h₄ : pubkeyCopy (P + oVault) K₂ s₃ = .ok () s₄)
    (h₅ : pubkeyCopy (P + oCreator) K₃ s₄ = .ok () s₅)
    (h₆ : t = (((s₅.writeU64 (P + 104) l).writeU64 (P + 112) n).writeU64 (P + 120) 0).writeU64 (P + 128) 0) :
    t.mem P = 1 ∧ readPubkey t (P + oMint) = readPubkey s K₁ ∧ readPubkey t (P + oVault) = readPubkey s K₂ ∧
    readPubkey t (P + oCreator) = readPubkey s K₃ ∧
    t.readU64 (P + 104) = l ∧ t.readU64 (P + 112) = n ∧ t.readU64 (P + 120) = 0 ∧ t.readU64 (P + 128) = 0 ∧
    ∀ x : UInt64, x.toNat < P.toNat ∨ P.toNat + 136 ≤ x.toNat → t.mem x = s.mem x := by
  have e0 : P + 0 = P := UInt64.add_zero P
  have a1 : (P + 1).toNat = P.toNat + 1 := SplTokenSpecs.ptr_add 1 1 (by omega)
  have a8 : (P + oMint).toNat = P.toNat + 8 := SplTokenSpecs.ptr_add 8 8 (by omega)
  have a40 : (P + oVault).toNat = P.toNat + 40 := SplTokenSpecs.ptr_add 40 40 (by omega)
  have a72 : (P + oCreator).toNat = P.toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have e32 : (32 : UInt64).toNat = 32 := rfl
  have away : ∀ (x p : UInt64), x.toNat ≠ p.toNat → x ≠ p := fun x p h e => h (congrArg UInt64.toNat e)
  obtain ⟨w1, w2, w3, w4, wm⟩ := four_words fit h₆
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
  refine ⟨?_, ?_, ?_, ?_, w1, w2, w3, w4, ?_⟩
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

/-- Instruction 0, whole. If the network accepts an `open` and something changed, then the pool account was not in use
before (its first byte was 0) and now shows a new pool of the rules: with the lamports written in the instruction, which
it already held on top of its deposit, and with every coin that is in the vault. Both are more than 0. The pool names
the mint in place 2, the vault in place 3 and the signer in place 0 as the creator. The mint belongs to the token
program, has the full supply and nobody can make or freeze coins; the vault has no delegate and nobody who may close
it. No other account on the chain is different.

Hypotheses: the transaction fits the network's limits (`bounds`) and lists each account once (`nodup`), and its writable
accounts hold some lamports (`live`). That the vault's authority is the program's own address is checked by the program
(`createProgramAddress`), but this theorem does not restate it. -/
theorem open_whole
    {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (bounds : AgaveTxBounds c metas signers ix) (nodup : (metas.map TxAccMeta.key).Nodup)
    (room : 1 ≤ ix.size) (opcode : byteArrayRead ix 0 = 0)
    (exec : executeChainTxn c progId entrypoint metas signers ix = c') (changed : c' ≠ c)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} (hk : (metas[1]?).map TxAccMeta.key = some k) :
    byteArrayRead (c.acctOrEmpty k).data 0 = 0 ∧
    (byteArrayReadU64 ix 2).toNat < (c.acctOrEmpty k).lamports.toNat ∧
    (∃ creator mint vault m v,
      Start (byteArrayReadU64 ix 2).toNat v.splAmount.toNat ∧
      Shows c' progId k ((c.acctOrEmpty k).lamports.toNat - (byteArrayReadU64 ix 2).toNat) (opened (byteArrayReadU64 ix 2).toNat v.splAmount.toNat) ∧
      (metas[0]?).map TxAccMeta.key = some creator ∧ (metas[2]?).map TxAccMeta.key = some mint ∧ (metas[3]?).map TxAccMeta.key = some vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 8 = mint ∧ byteArrayReadPubkey (c'.acctOrEmpty k).data 40 = vault ∧
      byteArrayReadPubkey (c'.acctOrEmpty k).data 72 = creator ∧
      c'.accts mint = some m ∧ m.owner = splTokenProgId ∧ (byteArrayReadU64 m.data 36).toNat = SUPPLY ∧
      byteArrayReadU32 m.data 0 = 0 ∧ byteArrayReadU32 m.data 46 = 0 ∧
      c'.accts vault = some v ∧ Holds mint v ∧
      byteArrayReadU32 v.data 72 = 0 ∧ byteArrayReadU32 v.data 129 = 0 ∧ creator ∈ signers) ∧
    k ∈ signers ∧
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
  replace hBranch := wrapPrefix b (k := 4) (body := fun a0 pid p l => openPool a0 pid p l) hBranch
  unfold openPool requireTokenOwned at hBranch
  svm_peel_prefix hBranch with b
  have h4 : 4 ≤ metas.length := by simpa only [TxSlotBundle.specs, txAccSpecs_length] using h_count
  have sp : 88 ≤ b.sPre.stackSp.toNat := (room0 b (n := 88) (by decide)).1
  svm_symexec hBranch 60
  obtain ⟨rc, s10, hc, hBranch⟩ := (bind_ok_iff ..).mp hBranch
  clear hs₁ hs₂ hs₃ hs₄ hs₅ hs₆ hs₇ hs₈ hs₉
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
  clear hframe hstack
  svm_symexec hBranch
  clear hframe hstack hF₃ hF₄ hF₅
  simp only [dataW] at hs10₁ hs10₂ hs10₆ hs10₇ hs10₈ hs10₉
  have k1 := key_at (by omega) hk
  subst k1
  have nd : ∀ j, b.nonDup j = true := fun _ => rfl
  have a0 := slot_at b nd (i := 0) (by omega)
  have a1 := slot_at b nd (i := 1) (by omega)
  have a2 := slot_at b nd (i := 2) (by omega)
  have a3 := slot_at b nd (i := 3) (by omega)
  have o01 := slot_order bounds b nd (i := 0) (j := 1) (by omega) (by omega)
  have o12 := slot_order bounds b nd (i := 1) (j := 2) (by omega) (by omega)
  have o23 := slot_order bounds b nd (i := 2) (j := 3) (by omega) (by omega)
  have z1 : (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = 136 :=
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
  obtain ⟨fb, fm, fv, fc, w1, w2, w3, w4, fmem⟩ := fresh (P := AccountView.dataPtr (b.slotPtr 1)) (t := post)
    (K₁ := AccountView.keyPtr (b.slotPtr 2)) (K₂ := AccountView.keyPtr (b.slotPtr 3)) (K₃ := AccountView.keyPtr (b.slotPtr 0))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hs10₁ hs10₂ hcopy hcopy_1 hcopy_2
    (by rw [hs10₉, hs10₈, hs10₇, hs10₆]; rfl)
  have m0 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → (x.toNat < (b.slotPtr 1).toNat + 88 ∨ (b.slotPtr 1).toNat + 224 ≤ x.toNat) → post.mem x = b.sPre.mem x :=
    fun x hx h => (fmem x (by omega)).trans (keep1 x hx)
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
  have addr : ∀ o, o + 32 ≤ 136 → readPubkey post (AccountView.dataPtr (b.slotPtr 1) + UInt64.ofNat o) = byteArrayReadPubkey A'.data o :=
    fun o ho => address_of_bytes (by omega) (by omega) fun i h => bytes i (by omega)
  have c8 : byteArrayReadPubkey A'.data 8 = (metas[2]'(by omega)).key := by rw [← addr 8 (by omega), ← a2.key, ← key' 2 (by omega) (by omega)]; exact fm
  have c40 : byteArrayReadPubkey A'.data 40 = (metas[3]'(by omega)).key := by rw [← addr 40 (by omega), ← a3.key, ← key' 3 (by omega) (by omega)]; exact fv
  have c72 : byteArrayReadPubkey A'.data 72 = (metas[0]'(by omega)).key := by rw [← addr 72 (by omega), ← a0.key, ← key' 0 (by omega) (by omega)]; exact fc
  have b0 : byteArrayRead A'.data 0 = 1 := by
    rw [← bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact fb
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
  have amt : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) = (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount := a3.word (o := 64) (by omega)
  have sup : supply.toNat = SUPPLY := by decide
  have sz : ix.size = 10 := by
    have hh := size_of_len (n := ix.size) rfl (by have := bounds.2.2; omega)
    rw [hh]; exact congrArg UInt64.toNat h_guard_1
  have am : b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 2) = byteArrayReadU64 ix 2 := ix_word bounds b (o := 2) (by omega)
  change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) > 0 at hreq_11
  change b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 3) + 64) ≤ supply at hreq_12
  change b.sPre.readU64 (b.slotPtr 1 + ABI.accLamportsOffset) > _ at hreq_17
  rw [amt] at hreq_11 hreq_12
  rw [am] at hreq_16 hreq_17
  rw [a1.lam] at hreq_17
  have some1 : 0 < (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount.toNat := UInt64.lt_iff_toNat_lt.mp hreq_11
  have most := UInt64.le_iff_toNat_le.mp hreq_12
  rw [sup] at most
  have some2 : 0 < (byteArrayReadU64 ix 2).toNat := UInt64.lt_iff_toNat_lt.mp hreq_16
  have less : (byteArrayReadU64 ix 2).toNat < (c.acctOrEmpty (metas[1]'(by omega)).key).lamports.toNat := UInt64.lt_iff_toNat_lt.mp hreq_17
  have w1' : post.readU64 (AccountView.dataPtr (b.slotPtr 1) + 104) = byteArrayReadU64 ix 2 := w1.trans am
  have w2' : post.readU64 (AccountView.dataPtr (b.slotPtr 1) + 112) = (c.acctOrEmpty (metas[3]'(by omega)).key).splAmount := w2.trans amt
  rw [← com] at hA' hm' hv' other
  refine ⟨?_, less, ⟨_, _, _, _, _, ⟨some2, some1, most⟩,
    ⟨Nat.sub_pos_of_lt less, A', hA', ?_, by omega, b0, ?_, ?_, ?_, ?_, ?_, _, by rw [c40]; exact hv', z3, rfl⟩,
    at_key (by omega), at_key (by omega), at_key (by omega), ?_, ?_, ?_, hm', prog 2 _ _ a2 hreq_1, ?_, ?_, ?_, hv',
      ⟨prog 3 _ _ a3 hreq_8, z3, ?_⟩, ?_, ?_, ?_⟩, ?_, other⟩
  · rw [← a1.bytes 0 (by omega), show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rw [dataW, UInt64.add_zero] at hreq
    exact hreq
  · rw [oA', ← a1.owner]; exact h_own_1.trans (serializeTx_progId_eq c metas signers ix progId bounds)
  · rw [words 104 (by omega)]; exact congrArg UInt64.toNat w1'
  · rw [words 112 (by omega)]; exact congrArg UInt64.toNat w2'
  · rw [words 120 (by omega)]; exact congrArg UInt64.toNat w3
  · rw [words 128 (by omega)]; exact congrArg UInt64.toNat w4
  · rw [lA', lam1]; unfold opened; dsimp only; omega
  · rw [acctOrEmpty_eq hA']; exact c8
  · rw [acctOrEmpty_eq hA']; exact c40
  · rw [acctOrEmpty_eq hA']; exact c72
  · rw [← a2.word (o := 36) (by omega)]; exact (congrArg UInt64.toNat hreq_4).trans sup
  · rw [← a2.word32 (o := 0) (by omega)]; exact hreq_3
  · rw [← a2.word32 (o := 46) (by omega)]; exact hreq_7
  · rw [← a3.address (o := 0) (by omega), ← a2.key, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; exact hreq_10
  · rw [← a3.word32 (o := 72) (by omega)]; exact hreq_13
  · rw [← a3.word32 (o := 129) (by omega)]; exact hreq_15
  · exact ((b.slot_info (nd ⟨0, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)
  · exact ((b.slot_info (nd ⟨1, by omega⟩)).2.2.2.2.2.2.2.1).mp (by assumption)
end Pool.Whole
