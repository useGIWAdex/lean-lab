/- Instructions 0 and 2 change only the lock in place 0. What `extend` does to it. -/
import Lock15.Lock
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}

/-- Only the 112 bytes of data of the first account may differ. -/
def OnlyFirst (b : TxSlotBundle c metas signers ix progId metas.length) (post : SvmState) : Prop :=
  ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 200) →
    post.mem x = b.sPre.mem x

/-- If only the data of the first account changed, every other account is the same on the chain. -/
theorem others_same (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (L0 : 0 < metas.length) {post : SvmState} (mem : OnlyFirst b post) (live : LiveChain c)
    {k : Pubkey} {a : ChainAcct} (ne : k ≠ (metas[0]'L0).key) (ha : c.accts k = some a) :
    (commitTx c metas signers post).accts k = some a := by
  refine same_back bounds b nd ha (fun k _ => live k) ?_
  intro j hj hkj x h1 h2
  have j0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact absurd hkj.symm ne
    · exact h
  have := slot_order bounds b nd j0 hj
  have := (slot_at b nd hj).lo
  exact mem x (by omega) (by omega)

theorem size_at (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true) {i : Nat}
    (hi : i < metas.length) {n : UInt64} (h : b.sPre.readU64 (b.slotPtr i + ABI.accDataLenOffset) = n) :
    (c.acctOrEmpty (metas[i]'hi).key).data.size = n.toNat := by
  have S := slot_at b nd hi
  have hi' : (b.slotPtr i).toNat + 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240 < 2 ^ 64 := S.hi
  exact (size_of_len (S.len.symm.trans h).symm (by omega))

/-- A lock in another place than the first is not touched by an instruction that changes only the first account. -/
theorem carry_others (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (L0 : 0 < metas.length) {post : SvmState} (mem : OnlyFirst b post) (live : LiveChain c)
    (size : b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112)
    {k : Pubkey} {t : Terms} {date : UInt64} {v : ChainAcct} (L : Locked c progId k t date v) (ne : k ≠ (metas[0]'L0).key) :
    Locked (commitTx c metas signers post) progId k t date v := by
  have z := size_at b nd L0 size
  have nv : t.vault ≠ (metas[0]'L0).key := fun e => by
    have h := L.vault
    rw [e] at h
    rw [acctOrEmpty_eq h.1, h.2] at z
    exact absurd z (by decide)
  exact L.carry (fun a ha => ⟨a, others_same bounds b nd L0 mem live ne ha, rfl, rfl, fun _ _ => rfl, id⟩)
    (others_same bounds b nd L0 mem live nv L.vault.1) (Received.refl v)

theorem extend_only (b : TxSlotBundle c metas signers ix progId metas.length) (nd : ∀ j, b.nonDup j = true)
    (L0 : 0 < metas.length) {post : SvmState} {p q n o : Ptr} (E : Extended (b.sPreCpi cpi) post (b.slotPtr 0) p q n o) :
    OnlyFirst b post ∧ post.readU64 (AccountView.dataPtr (b.slotPtr 0) + 104) = (b.sPreCpi cpi).readU64 (q + 1) ∧
    ∀ x : UInt64, (b.slotPtr 0).toNat ≤ x.toNat → x.toNat < (b.slotPtr 0).toNat + 192 → post.mem x = b.sPre.mem x := by
  have S := slot_at b nd L0
  have hi := S.hi
  have z := size_at b nd L0 E.lock.size
  have z' : (b.acct ⟨0, L0⟩).data.size = 112 := z
  have dp := S.dp
  have e : (AccountView.dataPtr (b.slotPtr 0) + oDate).toNat = (b.slotPtr 0).toNat + 192 := by
    rw [SplTokenSpecs.ptr_add oDate 104 (by omega), dp]
  have after := E.after
  rw [dataW] at after
  have out : ∀ x : UInt64, (x.toNat < (b.slotPtr 0).toNat + 192 ∨ (b.slotPtr 0).toNat + 200 ≤ x.toNat) → post.mem x = b.sPre.mem x := fun x h => by
    rw [after]
    exact mem_writeU64_outside_span _ _ _ _ (by omega) (by unfold inSpan; have : (8 : UInt64).toNat = 8 := rfl; omega)
  refine ⟨fun x _ h => out x (by omega), ?_, fun x h1 h2 => out x (by omega)⟩
  rw [after]
  exact readU64_writeU64_same' _ _ _

/-- An accepted `extend` of this lock: the date is the one that the instruction names, and not earlier than before. -/
theorem extend_here (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (L0 : 0 < metas.length) {post : SvmState} {p o : Ptr} (live : LiveChain c)
    (E : Extended (b.sPreCpi cpi) post (b.slotPtr 0) p (ixAt b) (UInt64.ofNat ix.size) o)
    {t : Terms} {date : UInt64} {v : ChainAcct} (L : Locked c progId (metas[0]'L0).key t date v) :
    date ≤ byteArrayReadU64 ix 1 ∧ Locked (commitTx c metas signers post) progId (metas[0]'L0).key t (byteArrayReadU64 ix 1) v := by
  obtain ⟨only, new, low⟩ := extend_only b nd L0 E
  obtain ⟨A, hA, oA, zA, -, -, -, -, -, dA⟩ := L.lock
  have S := slot_at b nd L0
  have at0 : b.acct ⟨0, L0⟩ = A := acctOrEmpty_eq hA
  rw [at0] at S
  have hi := S.hi
  have sz : ix.size = 9 := size_of_len E.len.symm (by have := bounds.2.2; omega)
  have word : (b.sPreCpi cpi).readU64 (ixAt b + 1) = byteArrayReadU64 ix 1 := ix_word bounds b (o := 1) (by omega)
  have old : b.sPre.readU64 (AccountView.dataPtr (b.slotPtr 0) + 104) = date := (S.word (o := 104) (by omega)).trans dA
  have later := E.later
  rw [word, dataW] at later
  have l0 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := SplTokenSpecs.ptr_add 72 72 (by omega)
  have lam : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports :=
    (word_same (s := b.sPre) (by omega) fun x _ _ => low x (by omega) (by omega)).trans S.lam
  obtain ⟨A', hA', oA', zA', -, bytes, words⟩ := slot_back bounds b nd L0 hA (S.w.mp E.writable) (post := post)
    (fun x _ _ => low x (by omega) (by omega)) (fun x _ _ => low x (by omega) (by omega)) (by rw [lam]; exact live _ _ hA)
  have nv : t.vault ≠ (metas[0]'L0).key := fun e => by
    have h := L.vault
    rw [e, hA] at h
    have := h.2
    rw [← Option.some.inj h.1] at this
    omega
  refine ⟨old ▸ later, L.carry (fun a ha => ?_) (others_same bounds b nd L0 only live nv L.vault.1) (Received.refl v)⟩
  obtain rfl : A = a := Option.some.inj (hA.symm.trans ha)
  refine ⟨A', hA', oA', zA', fun i h => ?_, fun _ => (words 104 (by omega)).trans (new.trans word)⟩
  have e : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
    rw [SplTokenSpecs.ptr_add _ i (by have := S.dp; omega) (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]), S.dp]
  rw [← bytes i (by omega), ← S.bytes i (by omega)]
  exact low _ (by omega) (by omega)
end
end Lock15
