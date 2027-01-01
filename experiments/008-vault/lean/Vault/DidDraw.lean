/- What an accepted `draw` can do to a vault. -/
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

theorem did_draw {h : VerifyCpiHandler} {post : SvmState} {ptr len : UInt64} (L0 : 0 < metas.length) (L : 3 ≤ metas.length)
    (run : draw (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) (exec : commitTx c metas signers post = c')
    {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) : ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  have elsewhere : ∀ {to A0 A0' amt off}, Paid c c' (metas[0]'L0).key to A0 A0' amt off → k ≠ (metas[0]'L0).key →
      ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := fun P ne => by
    obtain ⟨A', h1, h2, h3, h4⟩ := P.other ne V.here
    exact ⟨A', V.stays h1 h2 h3, .kept h3 h4⟩
  have whole : ∀ {to A' amt off}, Paid c c' k to A A' amt off → 1 ≤ off → IsVault c' progId k A' := fun P o =>
    ⟨P.after.1, P.after.2.1.trans V.ours, P.after.2.2, (P.same 0 (by decide) (Or.inl (by omega))).trans V.used⟩

  have run' := (free_draw _ _ _ _).ok defaultCpiHandler [] run
  have com : c' = commitTx c metas signers (swapCpi defaultCpiHandler [] post) := by rw [commit_swap]; exact exec.symm
  obtain ⟨A0, V0⟩ := here b nd L0 (by unfold draw at run'; exact opens run')
  obtain ⟨A0', sg, P, small, due, next⟩ := draw_core bounds b nd once live L com V0 run'
  by_cases e : k = (metas[0]'L0).key
  · subst e
    obtain rfl : A = A0 := Option.some.inj (V.here.symm.trans V0.here)
    exact ⟨A0', whole P (by decide), .drawn _ sg P (UInt64.le_iff_toNat_le.mp small) due next⟩
  · exact elsewhere P e

end
end Vault
