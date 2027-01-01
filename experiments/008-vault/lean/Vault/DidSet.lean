/- What an accepted `set` can do to a vault. -/
import Vault.Base
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LinkedCpiAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

section
variable (bounds : AgaveTxBounds c metas signers ix) (b : TxSlotBundle c metas signers ix progId metas.length)
  (nd : ∀ j, b.nonDup j = true) (once : (metas.map TxAccMeta.key).Nodup)
  (live : ∀ k, metaIsWritable metas k = true → ∀ a, c.accts k = some a → a.lamports ≠ 0) (ns : progId ≠ systemProgId)
include bounds nd once live ns

theorem did_set {h : VerifyCpiHandler} {post : SvmState} {ptr len : UInt64} (L0 : 0 < metas.length) (L : 3 ≤ metas.length)
    (run : Program.set (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) (exec : commitTx c metas signers post = c')
    {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) : ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  have same : c'.accts k = some A → ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := fun e =>
    ⟨A, V.stays e rfl rfl, .kept rfl (Nat.le_refl _)⟩
  have cur : ∀ {i : Nat} {q : Ptr}, i < metas.length → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi h) = .ok q (b.sPreCpi h) → q = b.slotPtr (i + 1) :=
    fun hi e => (SvmStep.ok.inj (e.symm.trans (b.nextCursor_at_cpi h hi))).1
  have S0 := slot_at b nd L0
  have H0 := S0.hi
  have e8 : (256 : Nat) < 10240 := by decide
  have at0 : (metas[0]'L0).key = k → b.acct ⟨0, L0⟩ = A := fun e => by subst e; exact acctOrEmpty_eq V.here
  obtain ⟨owner, c1, kept, sg, wr, mem⟩ := set_run run
  have low : (b.sPreCpi h).stackSp.toNat ≤ ACC_MEM_LO.toNat := by change STACK_MEM_HI.toNat ≤ _; decide
  generalize (b.sPreCpi h).stackSp.toNat = sp at mem low
  simp only [near_cpi, fits_cpi, TxSlotBundle.sPreCpi_mem, TxSlotBundle.sPreCpi_readPubkey, TxSlotBundle.sPreCpi_readU64, TxSlotBundle.sPreCpi_readU8] at kept sg wr mem
  have mem := mem (by omega)
  by_cases e : k = (metas[0]'L0).key
  · subst e
    have q := cur L0 c1
    subst q
    rw [at0 rfl] at S0 H0
    have L1 : 1 < metas.length := by omega
    have lo := S0.lo
    have dp := S0.dp
    have z := V.size
    have e72 : (b.slotPtr 0 + ABI.accLamportsOffset).toNat = (b.slotPtr 0).toNat + 72 := u64_add_toNat_noWrap (by
      have : ABI.accLamportsOffset.toNat = 72 := rfl
      omega)
    have lam : post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports :=
      (word_same (by omega) fun x x1 x2 => mem x (by omega) (by omega) (by omega)).trans S0.lam
    have w := S0.w.mp wr
    obtain ⟨A', h1, h2, h3, h4, h5, _⟩ := slot_back bounds b nd L0 V.here w (post := post)
      (fun x x1 x2 => mem x (by omega) (by omega) (by omega)) (fun x x1 x2 => mem x (by omega) (by omega) (by omega))
      (by rw [lam]; exact live _ w A V.here)
    rw [exec] at h1
    have bytes : ∀ i, i < 168 → ¬ (40 ≤ i ∧ i < 72) → ¬ (136 ≤ i ∧ i < 152) → byteArrayRead A'.data i = byteArrayRead A.data i := fun i i1 i2 i3 => by
      have e : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
        have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        rw [u64_add_toNat_noWrap (by omega), this, dp]
      rw [← h5 i (by omega), ← S0.bytes i (by omega)]
      exact mem _ (by omega) (by omega) (by omega)
    have who : ownerOf A = (metas[1]'L1).key := (S0.address (o := 8) (by omega)).symm.trans (kept.trans (slot_at b nd L1).key)
    exact ⟨A', ⟨h1, h2.trans V.ours, h3.trans z, (bytes 0 (by decide) (by decide) (by decide)).trans V.used⟩,
      .limits (who ▸ signed b nd L1 sg) (h4.trans lam) bytes⟩
  · refine same (exec ▸ others_same bounds b nd L0 (fun x x1 x2 => mem x ?_ ?_ ?_) live e V.here)
    · omega
    · omega
    · omega

end
end Vault
