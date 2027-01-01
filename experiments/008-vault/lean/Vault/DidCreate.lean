/- What an accepted `create` can do to a vault. -/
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

theorem did_create {h : VerifyCpiHandler} {post : SvmState} {ptr len : UInt64} (L0 : 0 < metas.length) (L : 5 ≤ metas.length)
    (run : create (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) (exec : commitTx c metas signers post = c')
    {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) : ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  have same : c'.accts k = some A → ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := fun e =>
    ⟨A, V.stays e rfl rfl, .kept rfl (Nat.le_refl _)⟩
  have room : 2048 ≤ (b.sPreCpi h).stackSp.toNat := by change 2048 ≤ STACK_MEM_HI.toNat; decide
  have top : (b.sPreCpi h).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have S0 := slot_at b nd L0
  have H0 := S0.hi
  have e8 : (256 : Nat) < 10240 := by decide
  obtain ⟨zero, _, mem⟩ := create_run run room top
  by_cases e : k = (metas[0]'L0).key
  · subst e
    exact absurd (zero.symm.trans (here_used nd V)) (by decide)
  · exact same (exec ▸ others_same bounds b nd L0 (mem (by omega)) live e V.here)

end
end Vault
