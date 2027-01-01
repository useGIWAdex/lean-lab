/- General tools: what one account looks like on the chain after a transaction. -/
import LeanSVM.Verify.AgaveAuto
import Lock15.Bytes
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Lock15
set_option maxHeartbeats 1000000

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- A writable account that kept its owner and its size, read back from the chain. -/
theorem slot_back (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) {i : Nat} (hi : i < metas.length) {A : ChainAcct} (hA : c.accts (metas[i]'hi).key = some A)
    (w : metaIsWritable metas (metas[i]'hi).key = true) {post : SvmState}
    (own : ∀ x : UInt64, (b.slotPtr i).toNat + 40 ≤ x.toNat → x.toNat < (b.slotPtr i).toNat + 72 → post.mem x = b.sPre.mem x)
    (len : ∀ x : UInt64, (b.slotPtr i).toNat + 80 ≤ x.toNat → x.toNat < (b.slotPtr i).toNat + 88 → post.mem x = b.sPre.mem x)
    (lv : post.readU64 (b.slotPtr i + ABI.accLamportsOffset) ≠ 0) :
    ∃ A', (commitTx c metas signers post).accts (metas[i]'hi).key = some A' ∧ A'.owner = A.owner ∧ A'.data.size = A.data.size ∧
      A'.lamports = post.readU64 (b.slotPtr i + ABI.accLamportsOffset) ∧
      (∀ o, o < A.data.size → post.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayRead A'.data o) ∧
      (∀ o, o + 8 ≤ A.data.size → byteArrayReadU64 A'.data o = post.readU64 (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o)) := by
  have I := b.slot_info (nd ⟨i, hi⟩)
  dsimp only at I
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e80 : (80 : UInt64).toNat = 80 := rfl
  have N := I.2.1
  obtain ⟨A', h, o, z, _, by8, _, _, u64, _⟩ := commitTx_writable_slot_read c metas signers ix progId post _ A bounds hA i hi rfl
    (b.hNonDup ⟨i, hi⟩ (nd _)) w lv
    (by
      intro x hx
      change inSpanNat (b.slotPtr i + 40) 32 x at hx
      have : (b.slotPtr i + 40).toNat = (b.slotPtr i).toNat + 40 := u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx; exact own x (by omega) (by omega))
    (by
      intro x hx
      change inSpanNat (b.slotPtr i + 80) 8 x at hx
      have : (b.slotPtr i + 80).toNat = (b.slotPtr i).toNat + 80 := u64_add_toNat_noWrap (by omega)
      unfold inSpanNat at hx; exact len x (by omega) (by omega))
  refine ⟨A', h, o, z, ?_, fun o ho => (by8 o ho).symm, u64⟩
  have := commitTx_acctOrEmpty_writable_lamports c metas signers post w hi rfl (b.hNonDup ⟨i, hi⟩ (nd _))
  rwa [show (commitTx c metas signers post).acctOrEmpty (metas[i]'hi).key = A' from acctOrEmpty_eq h] at this

/-- An account none of whose bytes the program changed is the same account on the chain. -/
theorem same_back (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) {post : SvmState} {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    (same : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = k → ∀ x : UInt64,
      (b.slotPtr j).toNat + 40 ≤ x.toNat → x.toNat < (b.slotPtr j).toNat + 88 + a.data.size → post.mem x = b.sPre.mem x) :
    (commitTx c metas signers post).accts k = some a := by
  refine commitTx_acct_unchanged_of_mem_agree c metas signers ix progId post k a bounds ha (fun w => live k w a ha) ?_
  intro j hj hkj _
  have I := (b.slot_info (nd ⟨j, hj⟩)).2.1
  dsimp only at I
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have t : (b.slotPtr j + 40).toNat = (b.slotPtr j).toNat + 40 := u64_add_toNat_noWrap (by omega)
  intro p x hx
  change inSpanNat (b.slotPtr j + 40) (48 + a.data.size) x at hx
  unfold inSpanNat at hx
  exact same j hj hkj x (by omega) (by omega)
/-- The accounts of a transaction lie in memory in their order, each with room to grow. -/
theorem slot_order (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) {i j : Nat} (h : i < j) (hj : j < metas.length) :
    (b.slotPtr i).toNat + 88 + (b.acct ⟨i, by omega⟩).data.size + 10240 ≤ (b.slotPtr j).toNat := by
  have hi : i < metas.length := by omega
  have D := TxCommitFrame.slotDisjoint (b := b) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Fin.ne_of_val_ne (show i ≠ j by omega)) (nd _) (nd _)
  have hv := serializeTx_valid_input_of_bounds c metas signers ix progId bounds
  have li : i < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hi
  have lj : j < (txAccSpecs c metas signers).length := by rw [txAccSpecs_length]; exact hj
  have pi : (b.slotPtr i).toNat = _ := hv.accPtr_toNat (Nat.le_of_lt li)
  have pj : (b.slotPtr j).toNat = _ := hv.accPtr_toNat (Nat.le_of_lt lj)
  have le := accOffsetNat_mono (accs := txAccSpecs c metas signers) (Nat.le_of_lt h) (Nat.le_of_lt lj)
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  dsimp only [TxCommitFrame.SlotDisjoint] at D
  rcases D with D | D <;> omega

/-- What the program's memory says about the account in place `i`. -/
structure SlotAt (b : TxSlotBundle c metas signers ix progId metas.length) (i : Nat) (k : Pubkey) (A : ChainAcct) : Prop where
  lo : ACC_MEM_LO.toNat ≤ (b.slotPtr i).toNat
  hi : (b.slotPtr i).toNat + 88 + A.data.size + 10240 < 2 ^ 64
  key : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i)) = k
  owner : readPubkey b.sPre (AccountView.ownerPtr (b.slotPtr i)) = A.owner
  lam : b.sPre.readU64 (b.slotPtr i + ABI.accLamportsOffset) = A.lamports
  len : b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) = UInt64.ofNat A.data.size
  w : b.sPre.mem (b.slotPtr i + ABI.accIsWritableOffset) ≠ 0 ↔ metaIsWritable metas k = true
  bytes : ∀ o, o < A.data.size → b.sPre.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayRead A.data o
  dp : (AccountView.dataPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 88

theorem slot_at (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) {i : Nat} (hi : i < metas.length) :
    SlotAt b i (metas[i]'hi).key (b.acct ⟨i, hi⟩) := by
  have I := b.slot_info (nd ⟨i, hi⟩)
  dsimp only at I
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h := I.2.1
  exact ⟨I.1, by omega, I.2.2.2.1, I.2.2.2.2.1, I.2.2.2.2.2.1, I.2.2.2.2.2.2.1, I.2.2.2.2.2.2.2.2.1, I.2.2.2.2.2.2.2.2.2,
    dataPtr_toNat_of_lt (by omega)⟩

theorem SlotAt.word {b : TxSlotBundle c metas signers ix progId metas.length} {i : Nat} {k : Pubkey} {A : ChainAcct}
    (h : SlotAt b i k A) {o : Nat} (fit : o + 8 ≤ A.data.size) :
    b.sPre.readU64 (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayReadU64 A.data o :=
  word_of_bytes fit (by have := h.dp; have := h.hi; omega) h.bytes

theorem SlotAt.address {b : TxSlotBundle c metas signers ix progId metas.length} {i : Nat} {k : Pubkey} {A : ChainAcct}
    (h : SlotAt b i k A) {o : Nat} (fit : o + 32 ≤ A.data.size) :
    readPubkey b.sPre (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayReadPubkey A.data o :=
  address_of_bytes fit (by have := h.dp; have := h.hi; omega) h.bytes

theorem SlotAt.word32 {b : TxSlotBundle c metas signers ix progId metas.length} {i : Nat} {k : Pubkey} {A : ChainAcct}
    (h : SlotAt b i k A) {o : Nat} (fit : o + 4 ≤ A.data.size) :
    b.sPre.readU32 (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayReadU32 A.data o := by
  rw [← byteArrayReadU32_readByteArray b.sPre _ A.data.size o fit (by have := h.dp; have := h.hi; omega)]
  apply u32_same
  intro j _ _
  rw [byteArrayRead_readByteArray _ _ _ _ (by omega)]
  exact h.bytes j (by omega)

/-- An account with data exists on the chain. -/
theorem exists_of_size {k : Pubkey} (h : (c.acctOrEmpty k).data.size ≠ 0) : c.accts k = some (c.acctOrEmpty k) := by
  cases e : c.accts k with
  | some a => simp only [Chain.acctOrEmpty, e]
  | none =>
    exfalso; apply h
    simp only [Chain.acctOrEmpty, e]; rfl
end

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
/-- Equal bytes, equal word. -/
theorem word_same {s t : SvmState} {p : UInt64} (fit : p.toNat + 8 ≤ 2 ^ 64)
    (h : ∀ x : UInt64, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → t.mem x = s.mem x) : t.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange fit fun x hx => by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hx
    exact h x (by omega) (by omega)

/-- A number in the instruction data, as the program reads it. -/
theorem ix_word (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length) {o : Nat} (fit : o + 8 ≤ ix.size) :
    b.sPre.readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + UInt64.ofNat o) = byteArrayReadU64 ix o :=
  serializeTx_ix_readU64 bounds (AccMemUnchanged.refl _ _ _) fit

end

theorem key_at {metas : List TxAccMeta} {i : Nat} {k : Pubkey} (hi : i < metas.length) (h : (metas[i]?).map TxAccMeta.key = some k) : (metas[i]'hi).key = k := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h

theorem at_key {metas : List TxAccMeta} {i : Nat} (hi : i < metas.length) : (metas[i]?).map TxAccMeta.key = some (metas[i]'hi).key := by
  rw [List.getElem?_eq_getElem hi]; rfl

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

end Lock15
