/- General tools: what one account looks like on the chain after a transaction, and what the token
program's `TransferChecked` does to the program's memory (the compiler's model of that program). -/
import LeanSVM.Verify.AgaveAuto
import Promises.Whole.View
import Promises.Whole.Clock
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame
namespace Promises.Whole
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
  signed : b.sPre.mem (b.slotPtr i + ABI.accIsSignerOffset) ≠ 0 ↔ k ∈ signers
  bytes : ∀ o, o < A.data.size → b.sPre.mem (AccountView.dataPtr (b.slotPtr i) + UInt64.ofNat o) = byteArrayRead A.data o
  dp : (AccountView.dataPtr (b.slotPtr i)).toNat = (b.slotPtr i).toNat + 88

theorem slot_at (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) {i : Nat} (hi : i < metas.length) :
    SlotAt b i (metas[i]'hi).key (b.acct ⟨i, hi⟩) := by
  have I := b.slot_info (nd ⟨i, hi⟩)
  dsimp only at I
  have mx : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have h := I.2.1
  exact ⟨I.1, by omega, I.2.2.2.1, I.2.2.2.2.1, I.2.2.2.2.2.1, I.2.2.2.2.2.2.1, I.2.2.2.2.2.2.2.2.1, I.2.2.2.2.2.2.2.1, I.2.2.2.2.2.2.2.2.2,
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

theorem sp_after {a n : UInt64} (h : n.toNat ≤ a.toNat) (l : n.toNat ≤ 449) : (a - n).toNat ≤ a.toNat ∧ a.toNat ≤ (a - n).toNat + 449 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)]; omega

/-- What a `TransferChecked` of `amt` from `S` to `D` did to memory. -/
structure Moved (s u : SvmState) (S D M : AccountView) (amt : UInt64) : Prop where
  clock : u.unixTimestamp = s.unixTimestamp
  sp : u.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ u.stackSp.toNat + 449
  debit : amt.toNat ≤ (s.readU64 (AccountView.dataPtr S + 64)).toNat
  credit : (s.readU64 (AccountView.dataPtr D + 64)).toNat + amt.toNat < 2 ^ 64
  src : (u.readU64 (AccountView.dataPtr S + 64)).toNat = (s.readU64 (AccountView.dataPtr S + 64)).toNat - amt.toNat
  dst : (u.readU64 (AccountView.dataPtr D + 64)).toNat = (s.readU64 (AccountView.dataPtr D + 64)).toNat + amt.toNat
  srcMint : readPubkey u (AccountView.dataPtr S) = readPubkey s (AccountView.keyPtr M)
  dstMint : readPubkey u (AccountView.dataPtr D) = readPubkey s (AccountView.keyPtr M)
  srcOwner : readPubkey s (AccountView.ownerPtr S) = splTokenProgId
  dstOwner : readPubkey s (AccountView.ownerPtr D) = splTokenProgId
  srcLen : s.readU64 (S + ABI.accDataLenOffset) = 165
  dstLen : s.readU64 (D + ABI.accDataLenOffset) = 165
  srcW : SplTokenSpecs.accCallerWritable s S = true
  dstW : SplTokenSpecs.accCallerWritable s D = true
  srcLam : s.readU32 (AccountView.dataPtr S + 109) = 0 → u.readU64 (S + ABI.accLamportsOffset) = s.readU64 (S + ABI.accLamportsOffset)
  dstLam : s.readU32 (AccountView.dataPtr S + 109) = 0 → u.readU64 (D + ABI.accLamportsOffset) = s.readU64 (D + ABI.accLamportsOffset)
  mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (S.toNat + 152 ≤ x.toNat ∧ x.toNat < S.toNat + 217) → ¬ (D.toNat + 152 ≤ x.toNat ∧ x.toNat < D.toNat + 160) →
    ¬ (S.toNat + 72 ≤ x.toNat ∧ x.toNat < S.toNat + 80) → ¬ (D.toNat + 72 ≤ x.toNat ∧ x.toNat < D.toNat + 80) →
    u.mem x = s.mem x

theorem foot {S D : AccountView} {x : UInt64} (hS : S.toNat + 253 < 2 ^ 64) (hD : D.toNat + 253 < 2 ^ 64)
    (h : SplTokenSpecs.SplTransferFootprintGen S D x) :
    (S.toNat + 152 ≤ x.toNat ∧ x.toNat < S.toNat + 217) ∨ (D.toNat + 152 ≤ x.toNat ∧ x.toNat < D.toNat + 160) ∨
    (S.toNat + 72 ≤ x.toNat ∧ x.toNat < S.toNat + 80) ∨ (D.toNat + 72 ≤ x.toNat ∧ x.toNat < D.toNat + 80) := by
  have a := SplTokenSpecs.ptr_add (b := S) ABI.accLamportsOffset 72 (by omega)
  have a' := SplTokenSpecs.ptr_add (b := D) ABI.accLamportsOffset 72 (by omega)
  have d := dataPtr_toNat_of_lt (a := S) (by omega)
  have d' := dataPtr_toNat_of_lt (a := D) (by omega)
  have e := SplTokenSpecs.ptr_add (b := AccountView.dataPtr S) 64 64 (by omega)
  have e' := SplTokenSpecs.ptr_add (b := AccountView.dataPtr D) 64 64 (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e65 : (65 : UInt64).toNat = 65 := rfl
  unfold SplTokenSpecs.SplTransferFootprintGen inSpan at h
  rcases h with h | h | h | h <;> omega

theorem moved {s u : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8}
    (hH : s.cpiHandler = defaultCpiHandler) (room : MathSpecs.StackRoom s 376)
    (ctx : AgaveAuto.TransferContext s token S M D auth)
    (run : CPI.tokenTransferChecked token S M D auth amt dec s = .ok () u) : Moved s u S D M amt := by
  obtain ⟨sp, _, _, _, debit, credit, source, dest, _, _, _, _, m1, m2, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _, o1, o2, l1, l2, _, _, lam⟩ :=
    SplTokenSpecs.tokenTransferChecked_general_ok (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) hH room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run
  have e165 : (165 : UInt64).toNat = 165 := rfl
  have sE := ctx.srcEnd
  have dE := ctx.dstEnd
  have l1' : Harness.readAccDataLen s S = 165 := l1
  have l2' : Harness.readAccDataLen s D = 165 := l2
  rw [l1'] at sE
  rw [l2'] at dE
  unfold splMint SPL_TOKEN_MINT_OFF at m1 m2
  rw [UInt64.add_zero] at m1 m2
  refine ⟨(keeps_transfer _ _ _ _ _ _ _ _ _ _ run).2, by rw [sp]; exact sp_after room.1 (by decide), debit, credit, ?_, ?_, m1, m2, o1, o2, l1, l2, srcWrite, dstWrite, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toNat source).trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr debit))
  · exact (congrArg UInt64.toNat dest).trans (u64_add_toNat_noWrap credit)
  · intro h
    have := lam.1
    rw [h] at this
    exact UInt64.toNat_inj.mp this
  · intro h
    have := lam.2
    rw [h] at this
    exact UInt64.toNat_inj.mp this
  · intro x hx a b c d
    exact mem x hx fun h => by rcases foot (by omega) (by omega) h with h | h | h | h <;> contradiction

theorem moved_signed {s u : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (hH : s.cpiHandler = defaultCpiHandler) (room : MathSpecs.StackRoom s 449)
    (ctx : AgaveAuto.TransferContext s token S M D auth) (sLo : ACC_MEM_LO.toNat ≤ seed.toNat) (sEnd : seed.toNat + 32 < 2 ^ 64)
    (run : CPI.tokenTransferCheckedSigned token S M D auth amt dec tag seed bump s = .ok () u) : Moved s u S D M amt := by
  obtain ⟨sp, _, _, _, debit, credit, source, dest, _, _, _, _, m1, m2, _, _, _, _, _, _, _, _, _, _,
    srcWrite, dstWrite, signer, mem, _, o1, o2, l1, l2, _, _, lam⟩ :=
    SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) hH room.1 room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd sLo sEnd ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run
  have e165 : (165 : UInt64).toNat = 165 := rfl
  have sE := ctx.srcEnd
  have dE := ctx.dstEnd
  have l1' : Harness.readAccDataLen s S = 165 := l1
  have l2' : Harness.readAccDataLen s D = 165 := l2
  rw [l1'] at sE
  rw [l2'] at dE
  unfold splMint SPL_TOKEN_MINT_OFF at m1 m2
  rw [UInt64.add_zero] at m1 m2
  refine ⟨(keeps_transferSigned _ _ _ _ _ _ _ _ _ _ _ _ _ run).2, by rw [sp]; exact sp_after (Nat.le_of_succ_le room.1) (by decide), debit, credit, ?_, ?_, m1, m2, o1, o2, l1, l2, srcWrite, dstWrite, ?_, ?_, ?_⟩
  · exact (congrArg UInt64.toNat source).trans (UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr debit))
  · exact (congrArg UInt64.toNat dest).trans (u64_add_toNat_noWrap credit)
  · intro h
    have := lam.1
    rw [h] at this
    exact UInt64.toNat_inj.mp this
  · intro h
    have := lam.2
    rw [h] at this
    exact UInt64.toNat_inj.mp this
  · intro x hx a b c d
    exact mem x hx fun h => by rcases foot (by omega) (by omega) h with h | h | h | h <;> contradiction

/-- The four numbers of the curve, written one after the other. -/
theorem four_words {s t : SvmState} {P a b c d : UInt64} (fit : P.toNat + 136 < 2 ^ 64)
    (e : t = (((s.writeU64 (P + 104) a).writeU64 (P + 112) b).writeU64 (P + 120) c).writeU64 (P + 128) d) :
    t.readU64 (P + 104) = a ∧ t.readU64 (P + 112) = b ∧ t.readU64 (P + 120) = c ∧ t.readU64 (P + 128) = d ∧
    ∀ x : UInt64, x.toNat < P.toNat + 104 ∨ P.toNat + 136 ≤ x.toNat → t.mem x = s.mem x := by
  have h1 : (P + 104).toNat = P.toNat + 104 := SplTokenSpecs.ptr_add 104 104 (by omega)
  have h2 : (P + 112).toNat = P.toNat + 112 := SplTokenSpecs.ptr_add 112 112 (by omega)
  have h3 : (P + 120).toNat = P.toNat + 120 := SplTokenSpecs.ptr_add 120 120 (by omega)
  have h4 : (P + 128).toNat = P.toNat + 128 := SplTokenSpecs.ptr_add 128 128 (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  subst e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), readU64_writeU64_same']
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega),
      readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), readU64_writeU64_same']
  · rw [readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega), readU64_writeU64_same']
  · rw [readU64_writeU64_same']
  · intro x hx
    rw [out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega)]

/-- The choices and the held coins of a new curve, written one after the other. -/
theorem six_words {s t : SvmState} {P a b c d e' f : UInt64} (fit : P.toNat + 184 < 2 ^ 64)
    (e : t = (((((s.writeU64 (P + 136) a).writeU64 (P + 144) b).writeU64 (P + 152) c).writeU64 (P + 160) d).writeU64 (P + 168) e').writeU64 (P + 176) f) :
    t.readU64 (P + 136) = a ∧ t.readU64 (P + 144) = b ∧ t.readU64 (P + 152) = c ∧ t.readU64 (P + 160) = d ∧
    t.readU64 (P + 168) = e' ∧ t.readU64 (P + 176) = f ∧
    ∀ x : UInt64, x.toNat < P.toNat + 136 ∨ P.toNat + 184 ≤ x.toNat → t.mem x = s.mem x := by
  have h1 : (P + 136).toNat = P.toNat + 136 := SplTokenSpecs.ptr_add 136 136 (by omega)
  have h2 : (P + 144).toNat = P.toNat + 144 := SplTokenSpecs.ptr_add 144 144 (by omega)
  have h3 : (P + 152).toNat = P.toNat + 152 := SplTokenSpecs.ptr_add 152 152 (by omega)
  have h4 : (P + 160).toNat = P.toNat + 160 := SplTokenSpecs.ptr_add 160 160 (by omega)
  have h5 : (P + 168).toNat = P.toNat + 168 := SplTokenSpecs.ptr_add 168 168 (by omega)
  have h6 : (P + 176).toNat = P.toNat + 176 := SplTokenSpecs.ptr_add 176 176 (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have far : ∀ (s : SvmState) (p q v : UInt64), p.toNat + 8 ≤ 2 ^ 64 → q.toNat + 8 ≤ 2 ^ 64 → (p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) →
      (s.writeU64 p v).readU64 q = s.readU64 q := fun s p q v h h' h'' =>
    readU64_writeU64_disjoint_span _ _ _ _ (by omega) (by omega) (by unfold spansDisjoint; omega)
  subst e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega),
      far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega),
      far _ _ _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [far _ _ _ _ (by omega) (by omega) (by omega), far _ _ _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [far _ _ _ _ (by omega) (by omega) (by omega), readU64_writeU64_same']
  · rw [readU64_writeU64_same']
  · intro x hx
    rw [out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega),
      out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega), out _ _ _ _ (by omega) (by omega)]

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

theorem key_at {metas : List TxAccMeta} {i : Nat} {k : Pubkey} (hi : i < metas.length) (h : (metas[i]?).map TxAccMeta.key = some k) : (metas[i]'hi).key = k := by
  rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h

theorem at_key {metas : List TxAccMeta} {i : Nat} (hi : i < metas.length) : (metas[i]?).map TxAccMeta.key = some (metas[i]'hi).key := by
  rw [List.getElem?_eq_getElem hi]; rfl
end Promises.Whole
