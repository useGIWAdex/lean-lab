/- The whole program, whatever the programs it calls do: what an accepted instruction can do to a vault. -/
import Vault.DidCreate
import Vault.DidWithdraw
import Vault.DidSet
import Vault.DidDraw
import Vault.DidBank
import Vault.DidSwap
import Vault.DidTake
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LinkedCpiAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- The whole program: whatever the network accepts, whoever signs it, whichever vault it names, and whatever the
programs it calls do, a vault stays a vault and only the four things in `Did` can have happened to it. -/
theorem vault_safe (tx : Tx c c' progId metas signers ix) {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) :
    ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  obtain ⟨bounds, once, live, ns, L0, h, exec⟩ := tx
  obtain ⟨b, nd⟩ : ∃ b : TxSlotBundle c metas signers ix progId metas.length, ∀ j, b.nonDup j = true :=
    ⟨TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds once, fun _ => rfl⟩
  have code : executeChainTxnWithCpi c progId entrypoint metas signers ix h =
      match entrypoint ACC_MEM_LO (b.sPreCpi h) with
      | .ok () post => commitTx c metas signers post
      | .err _ _ => c := rfl
  rw [code] at exec
  split at exec
  case h_2 => subst exec; exact ⟨A, V, .kept rfl (Nat.le_refl _)⟩
  rename_i post run
  obtain ⟨ptr, len, D⟩ := dispatch bounds b (h := h) run
  rcases D with ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, -, run⟩ | ⟨L, -, run⟩
  · exact did_create bounds b nd once live ns L0 L run exec V
  · exact did_withdraw bounds b nd once live ns L0 L run exec V
  · exact did_set bounds b nd once live ns L0 L run exec V
  · exact did_draw bounds b nd once live ns L0 L run exec V
  · exact did_bank bounds b nd once live ns L0 L run exec V
  · exact did_swap bounds b nd once live ns L0 L run exec V
  · exact did_take bounds b nd once live ns L0 L run exec V
end Vault
