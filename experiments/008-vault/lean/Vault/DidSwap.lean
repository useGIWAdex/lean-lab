/- What an accepted `swap` can do to a vault. -/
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

theorem did_swap {h : VerifyCpiHandler} {post : SvmState} {ptr len : UInt64} (L0 : 0 < metas.length) (L : 11 ≤ metas.length)
    (run : swap (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) (exec : commitTx c metas signers post = c')
    {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) : ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  have same : c'.accts k = some A → ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := fun e =>
    ⟨A, V.stays e rfl rfl, .kept rfl (Nat.le_refl _)⟩
  have cur : ∀ {i : Nat} {q : Ptr}, i < metas.length → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi h) = .ok q (b.sPreCpi h) → q = b.slotPtr (i + 1) :=
    fun hi e => (SvmStep.ok.inj (e.symm.trans (b.nextCursor_at_cpi h hi))).1
  have room : 2048 ≤ (b.sPreCpi h).stackSp.toNat := by change 2048 ≤ STACK_MEM_HI.toNat; decide
  have top : (b.sPreCpi h).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have pid : readPubkey b.sPre b.progIdPtr = progId := b.lift_progId
  obtain ⟨trader, till, coins, pad, curve, auth, mint, pool, tok, sys, ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, _, _, _, foreign, F⟩ := swap_run run room top
  obtain rfl := cur L0 c1
  obtain rfl := cur (by omega) c2
  obtain rfl := cur (by omega) c3
  obtain rfl := cur (by omega) c4
  obtain rfl := cur (by omega) c5
  obtain rfl := cur (by omega) c6
  obtain rfl := cur (by omega) c7
  obtain rfl := cur (by omega) c8
  obtain rfl := cur (by omega) c9
  obtain rfl := cur (by omega) c10
  simp only [near_cpi, fits_cpi, TxSlotBundle.sPreCpi_mem, TxSlotBundle.sPreCpi_readPubkey, TxSlotBundle.sPreCpi_readU64, TxSlotBundle.sPreCpi_readU8, pid] at foreign F
  refine same (exec ▸ call_same bounds b nd (fun a ha => ?_) foreign F live V.here V.ours)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with h | h | h | h | h | h | h | h <;> exact ⟨_, by omega, h⟩

end
end Vault
