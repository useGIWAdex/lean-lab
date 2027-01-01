/- What an accepted `bank` can do to a vault. -/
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

theorem did_bank {h : VerifyCpiHandler} {post : SvmState} {ptr len : UInt64} (L0 : 0 < metas.length) (L : 4 ≤ metas.length)
    (run : bank (b.slotPtr 0) b.progIdPtr ptr len (b.sPreCpi h) = .ok () post) (exec : commitTx c metas signers post = c')
    {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) : ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := by
  have same : c'.accts k = some A → ∃ A', IsVault c' progId k A' ∧ Did c c' signers k A A' := fun e =>
    ⟨A, V.stays e rfl rfl, .kept rfl (Nat.le_refl _)⟩
  have cur : ∀ {i : Nat} {q : Ptr}, i < metas.length → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi h) = .ok q (b.sPreCpi h) → q = b.slotPtr (i + 1) :=
    fun hi e => (SvmStep.ok.inj (e.symm.trans (b.nextCursor_at_cpi h hi))).1
  have room : 2048 ≤ (b.sPreCpi h).stackSp.toNat := by change 2048 ≤ STACK_MEM_HI.toNat; decide
  have top : (b.sPreCpi h).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have pid : readPubkey b.sPre b.progIdPtr = progId := b.lift_progId
  have S0 := slot_at b nd L0
  have H0 := S0.hi
  have e8 : (256 : Nat) < 10240 := by decide
  have at0 : (metas[0]'L0).key = k → b.acct ⟨0, L0⟩ = A := fun e => by subst e; exact acctOrEmpty_eq V.here
  obtain ⟨till, who, sys, ⟨c1, c2, c3⟩, _, foreign, _, _, fit, sum, F⟩ := bank_run run room top rfl
  simp only [near_cpi, fits_cpi, TxSlotBundle.sPreCpi_mem, TxSlotBundle.sPreCpi_readPubkey, TxSlotBundle.sPreCpi_readU64, TxSlotBundle.sPreCpi_readU8, pid] at foreign fit sum F
  obtain rfl := cur L0 c1
  obtain rfl := cur (by omega) c2
  obtain rfl := cur (by omega) c3
  have S3 := slot_at b nd (i := 3) (by omega)
  have H3 := S3.hi
  have k3 : (AccountView.keyPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 8 := by
    have e : ABI.accKeyOffset.toNat = 8 := rfl
    have : (b.slotPtr 3).toNat + ABI.accKeyOffset.toNat < 2 ^ 64 := by rw [e]; omega
    exact (u64_add_toNat_noWrap this).trans (by rw [e])
  have l3 := S3.lo
  have at3 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 3)).toNat ∧ (AccountView.keyPtr (b.slotPtr 3)).toNat + 32 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  have F := F (slot_fits bounds b nd (by omega)) (slot_fits bounds b nd L0) at3 ns
  by_cases e : k = (metas[0]'L0).key
  · subst e
    by_cases w : metaIsWritable metas (metas[0]'L0).key = true
    · rw [at0 rfl] at S0 H0
      have lo := S0.lo
      have dp := S0.dp
      have z := V.size
      have mem : ∀ x : UInt64, (b.slotPtr 0).toNat ≤ x.toNat → x.toNat < (b.slotPtr 0).toNat + 256 →
          ¬ ((b.slotPtr 0).toNat + 72 ≤ x.toNat ∧ x.toNat < (b.slotPtr 0).toNat + 80) → post.mem x = b.sPre.mem x := fun x x1 x2 x3 =>
        F x (by omega) (slot_near bounds b nd L0 (j := 1) (by omega) (by decide) x1 (by rw [at0 rfl]; omega)) x3
      have lam : b.sPre.readU64 (b.slotPtr 0 + ABI.accLamportsOffset) = A.lamports := S0.lam
      rw [lam] at fit sum
      have more : (post.readU64 (b.slotPtr 0 + ABI.accLamportsOffset)).toNat = A.lamports.toNat + (b.sPre.readU64 (ptr + 1)).toNat := by
        rw [sum, u64_add_toNat_noWrap fit]
      have alive := live _ w A V.here
      obtain ⟨A', h1, h2, h3, h4, h5, _⟩ := slot_back bounds b nd L0 V.here w (post := post)
        (fun x x1 x2 => mem x (by omega) (by omega) (by omega)) (fun x x1 x2 => mem x (by omega) (by omega) (by omega))
        (fun zero => alive (UInt64.toNat_inj.mp (by rw [zero] at more; have : (0 : UInt64).toNat = 0 := rfl; omega)))
      rw [exec] at h1
      have data : A'.data = A.data := byteArray_ext_of_read_eq h3 fun i hi => by
        have hi : i < 168 := by omega
        have e : (AccountView.dataPtr (b.slotPtr 0) + UInt64.ofNat i).toNat = (b.slotPtr 0).toNat + 88 + i := by
          have : (UInt64.ofNat i).toNat = i := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          rw [u64_add_toNat_noWrap (by omega), this, dp]
        rw [← h5 i (by omega), ← S0.bytes i (by omega)]
        exact mem _ (by omega) (by omega) (by omega)
      exact ⟨A', V.stays h1 h2 data, .kept data (by rw [h4]; omega)⟩
    · refine same ?_
      rw [← exec, commitTx_not_writable_eq c metas signers post (Bool.eq_false_iff.mpr w)]
      exact V.here
  · refine same (exec ▸ same_back bounds b nd V.here live fun i hi at_ x x1 x2 => ?_)
    have ai : b.acct ⟨i, hi⟩ = A := by subst at_; exact acctOrEmpty_eq V.here
    have i0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with z | z
      · subst z; exact absurd at_.symm e
      · exact z
    have O := slot_order bounds b nd i0 hi
    have lo := (slot_at b nd hi).lo
    have ne := not_place bounds b nd V.here V.ours hi (by omega) at_ foreign
    exact F x (by omega) (slot_near bounds b nd hi (by omega) ne (by omega) (by rw [ai]; exact x2)) (by omega)

end
end Vault
