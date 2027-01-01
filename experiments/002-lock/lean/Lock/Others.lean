/- An instruction about another lock, or about a new one, leaves this lock and its coins alone. -/
import Lock.Stays
import Lock.Back
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Lock
open Lock.Program
set_option maxHeartbeats 2000000

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem span_nat {a x : UInt64} {n : Nat} (nw : a.toNat + n ≤ 2 ^ 64) (h : SymExec.WSpan a n x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
  unfold SymExec.WSpan at h
  have := x.toNat_lt
  omega

theorem create_sp {a b c d rc : UInt64} {s u : SvmState} (h : createProgramAddress a b c d s = .ok rc u) : u.stackSp = s.stackSp := by
  unfold LeanSVM.createProgramAddress sysCreateProgramAddress at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

/-- If only the data of the first account changed, every other account is the same on the chain. -/
theorem others_same (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
    (nd : ∀ j, b.nonDup j = true) (L0 : 0 < metas.length) {post : SvmState}
    (mem : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 200) →
      post.mem x = b.sPre.mem x)
    (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0)
    {k : Pubkey} {a : ChainAcct} (ne : k ≠ (metas[0]'L0).key) (ha : c.accts k = some a) :
    (commitTx c metas signers post).accts k = some a := by
  refine same_back bounds b nd ha live ?_
  intro j hj hkj x h1 h2
  have j0 : 0 < j := by rcases Nat.eq_zero_or_pos j with h | h; · subst h; exact absurd hkj.symm ne
                        · exact h
  have := slot_order bounds b nd j0 hj
  have := (slot_at b nd hj).lo
  exact mem x (by omega) (by omega)

theorem create_writes (b : TxSlotBundle c metas signers ix progId metas.length) (L0 : 0 < metas.length)
    (nd : ∀ j, b.nonDup j = true) {post : SvmState} {ptr len : UInt64}
    (run : create (b.slotPtr 0) b.progIdPtr ptr len b.sPre = .ok () post) :
    b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 200) →
      post.mem x = b.sPre.mem x := by
  have room : b.sPre.stackSp = STACK_MEM_HI := rfl
  have S0 := slot_at b nd L0
  have hi0 := S0.hi
  have dp0 := S0.dp
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold create requireTokenOwned at run
  svm_symexec run
  case side => rw [room]; decide
  obtain ⟨rc, u, hc, tail⟩ := (bind_ok_iff ..).mp run
  svm_symexec tail
  rename_i fr0 _
  refine ⟨by assumption, ?_⟩
  intro x hx out
  rw [room] at halloc
  have top : ACC_MEM_LO.toNat < 2 ^ 40 := by decide
  have n56 : (buf + 56).toNat = buf.toNat + 56 := u64_add_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl; omega)
  have f1 : u.mem x = s₉.mem x := WritesWithin.createProgramAddress _ _ _ _ (by omega) _ _ _ hc x (by
    unfold inSpan; have : (32 : UInt64).toNat = 32 := rfl; omega)
  have f0 : s₉.mem x = b.sPre.mem x := fr0.mem x (by
    rw [room]
    intro h
    have P : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 88 → ¬ SymExec.WSpan (buf + o) n x := fun o n le h => by
      have e : (buf + o).toNat = buf.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      have := span_nat (by omega) h
      omega
    rcases h with h | ((((((h | h) | h) | h) | h) | h) | h) | h
    · omega
    all_goals exact P _ _ (by decide) h)
  have sl : (s₉.stackSp).toNat ≤ ACC_MEM_LO.toNat := by have := fr0.spLe; rw [room] at this; omega
  have su : u.stackSp.toNat ≤ ACC_MEM_LO.toNat := by
    rw [create_sp hc]; exact sl
  have f2 : post.mem x = u.mem x := hframe.mem x (by
    intro h
    have P : ∀ (o : UInt64) (n : Nat), 88 ≤ o.toNat → o.toNat + n ≤ 200 → ¬ SymExec.WSpan (b.slotPtr 0 + o) n x := fun o n g le h => by
      have e : (b.slotPtr 0 + o).toNat = (b.slotPtr 0).toNat + o.toNat := u64_add_toNat_noWrap (by omega)
      have := span_nat (by omega) h
      omega
    have Q : ∀ (o : UInt64) (n : Nat), o.toNat + n ≤ 112 → ¬ SymExec.WSpan (AccountView.dataPtr (b.slotPtr 0) + o) n x := fun o n le h => by
      have e : (AccountView.dataPtr (b.slotPtr 0) + o).toNat = (b.slotPtr 0).toNat + 88 + o.toNat := by
        rw [u64_add_toNat_noWrap (by omega), dp0]
      have := span_nat (by omega) h
      omega
    rcases h with h | ((((h | h) | h) | h) | h) | h
    · omega
    · exact P _ _ (by decide) (by decide) h
    · exact P _ _ (by decide) (by decide) h
    · exact Q _ _ (by decide) h
    · exact Q _ _ (by decide) h
    · exact Q _ _ (by decide) h
    · exact P _ _ (by decide) (by decide) h)
  rw [f2, f1, f0]
end
section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
theorem extend_writes (b : TxSlotBundle c metas signers ix progId metas.length) (L0 : 0 < metas.length)
    (nd : ∀ j, b.nonDup j = true) {post : SvmState} {ptr len : UInt64}
    (run : extend (b.slotPtr 0) b.progIdPtr ptr len b.sPre = .ok () post) :
    b.sPre.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) = 112 ∧
    ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ((b.slotPtr 0).toNat + 88 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 200) →
      post.mem x = b.sPre.mem x := by
  have S0 := slot_at b nd L0
  have hi0 := S0.hi
  have room : b.sPre.stackSp = STACK_MEM_HI := rfl
  have low : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold extend requireLock requireKept at run
  svm_symexec run
  refine ⟨by assumption, fun x hx out => hframe.mem x ?_⟩
  rw [room]
  rintro (h | h)
  · omega
  · have v : (ABI.accDataOffset + oDate).toNat = 192 := by decide
    have e : (b.slotPtr 0 + (ABI.accDataOffset + oDate)).toNat = (b.slotPtr 0).toNat + 192 := by
      rw [u64_add_toNat_noWrap (by omega), v]
    have := span_nat (by omega) h
    omega

end
end Lock
