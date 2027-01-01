/- Who can touch the coins and the SOL outside the vault account, and what follows for everybody who is not the owner. -/
import Vault.Whole
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LinkedCpiAuto LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
namespace Vault
open Vault.Program
set_option maxHeartbeats 2000000
variable {c c' : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

/-- Neither the owner nor the trader signed: the vault has the same settings and not fewer lamports. -/
theorem outsiders (tx : Tx c c' progId metas signers ix) {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A)
    (o : ownerOf A ∉ signers) (t : traderOf A ∉ signers) :
    ∃ A', IsVault c' progId k A' ∧ A'.data = A.data ∧ A.lamports.toNat ≤ A'.lamports.toNat := by
  obtain ⟨A', V', D⟩ := vault_safe tx V
  cases D with
  | kept d m => exact ⟨A', V', d, m⟩
  | limits h => exact absurd h o
  | withdrawn _ h => exact absurd h o
  | drawn _ h => exact absurd h t

/-- The owner did not sign: the owner, the till, the launchpad and the limits are the same, and the vault lost at most
`max`, all of it to its own till. -/
theorem without_owner (tx : Tx c c' progId metas signers ix) {k : Pubkey} {A : ChainAcct} (V : IsVault c progId k A) (o : ownerOf A ∉ signers) :
    ∃ A', IsVault c' progId k A' ∧ (∀ i, i < 168 → ¬ (152 ≤ i ∧ i < 160) → byteArrayRead A'.data i = byteArrayRead A.data i) ∧
      A.lamports.toNat ≤ A'.lamports.toNat + (maxOf A).toNat ∧
      (A'.lamports.toNat < A.lamports.toNat → traderOf A ∈ signers ∧
        (c'.acctOrEmpty (tillOf A)).lamports.toNat + A'.lamports.toNat = (c.acctOrEmpty (tillOf A)).lamports.toNat + A.lamports.toNat) := by
  obtain ⟨A', V', D⟩ := vault_safe tx V
  refine ⟨A', V', ?_⟩
  cases D with
  | kept d m => exact ⟨fun i _ _ => by rw [d], by omega, fun h => by omega⟩
  | limits h => exact absurd h o
  | withdrawn _ h => exact absurd h o
  | drawn amt t P small =>
    have := P.less
    have := P.more
    exact ⟨fun i h1 h2 => P.same i h1 (by omega), by omega, fun _ => ⟨t, by omega⟩⟩

theorem mem_of {x y : Pubkey} {l : List Pubkey} (e : x = y) (h : y ∈ l) : x ∈ l := e ▸ h

/-- Any account that is not one of this program's (a coin account, a wallet): its data and its owner change only when
the vault that the instruction is about is traded by its trader, when that vault's owner takes coins out, or when it is
the till itself that pays the vault. -/
theorem coins_move (tx : Tx c c' progId metas signers ix) {q : Pubkey} {B : ChainAcct} (hB : c.accts q = some B) (other : B.owner ≠ progId) :
    (∃ B', c'.accts q = some B' ∧ B'.owner = B.owner ∧ B'.data = B.data) ∨
    ∃ k A, IsVault c progId k A ∧ ((byteArrayRead ix 0 = 5 ∧ traderOf A ∈ signers) ∨ (byteArrayRead ix 0 = 6 ∧ ownerOf A ∈ signers) ∨
      (q = tillOf A ∧ (ownerOf A ∈ signers ∨ traderOf A ∈ signers))) := by
  obtain ⟨bounds, once, live, ns, L0, h, exec⟩ := tx
  obtain ⟨b, nd⟩ : ∃ b : TxSlotBundle c metas signers ix progId metas.length, ∀ j, b.nonDup j = true :=
    ⟨TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds once, fun _ => rfl⟩
  have code : executeChainTxnWithCpi c progId entrypoint metas signers ix h =
      match entrypoint ACC_MEM_LO (b.sPreCpi h) with
      | .ok () post => commitTx c metas signers post
      | .err _ _ => c := rfl
  rw [code] at exec
  split at exec
  case h_2 => subst exec; exact .inl ⟨B, hB, rfl, rfl⟩
  rename_i post run
  obtain ⟨ptr, len, D⟩ := dispatch bounds b (h := h) run
  clear run code
  have cur : ∀ {i : Nat} {q : Ptr}, i < metas.length → AccountView.nextCursor (b.slotPtr i) (b.sPreCpi h) = .ok q (b.sPreCpi h) → q = b.slotPtr (i + 1) :=
    fun hi e => (SvmStep.ok.inj (e.symm.trans (b.nextCursor_at_cpi h hi))).1
  have top : (b.sPreCpi h).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  have room : 2048 ≤ (b.sPreCpi h).stackSp.toNat := by change 2048 ≤ STACK_MEM_HI.toNat; decide
  have low : (b.sPreCpi h).stackSp.toNat ≤ ACC_MEM_LO.toNat := by change STACK_MEM_HI.toNat ≤ _; decide
  have H0 := (slot_at b nd L0).hi
  have same : c'.accts q = some B → (∃ B', c'.accts q = some B' ∧ B'.owner = B.owner ∧ B'.data = B.data) := fun e => ⟨B, e, rfl, rfl⟩
  have apart : ∀ {A}, IsVault c progId (metas[0]'L0).key A → q ≠ (metas[0]'L0).key := fun V e => by
    subst e; exact other ((congrArg ChainAcct.owner (Option.some.inj (hB.symm.trans V.here))).trans V.ours)
  rcases D with ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, run⟩ | ⟨L, op, run⟩ | ⟨L, op, run⟩
  · have own := (create_run run room top).2.1
    rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, b.lift_progId, (slot_at b nd L0).owner] at own
    have mem := (create_run run room top).2.2 (by omega)
    rw [b.sPreCpi_mem] at mem
    refine .inl (same (exec ▸ others_same bounds b nd L0 mem live (fun e => ?_) hB))
    subst e
    exact other ((congrArg ChainAcct.owner (acctOrEmpty_eq hB)).symm.trans own)
  · have run' := (free_withdraw _ _ _ _).ok defaultCpiHandler [] run
    have com : c' = commitTx c metas signers (swapCpi defaultCpiHandler [] post) := by rw [commit_swap]; exact exec.symm
    obtain ⟨A0, V0⟩ := here b nd L0 (by unfold withdraw at run'; exact opens run')
    obtain ⟨_, _, P, _⟩ := withdraw_core bounds b nd once live L com V0 run'
    obtain ⟨B', h1, h2, h3, _⟩ := P.other (apart V0) hB
    exact .inl ⟨B', h1, h2, h3⟩
  · have V := here b nd L0 (by
      have run := run
      unfold Program.set at run
      have O := opens run
      rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, b.sPreCpi_readU64, b.sPreCpi_readU8] at O
      exact O)
    obtain ⟨A0, V0⟩ := V
    obtain ⟨_, _, _, _, _, mem⟩ := set_run run
    have mem := mem (by omega)
    rw [b.sPreCpi_mem] at mem
    exact .inl (same (exec ▸ others_same bounds b nd L0 (fun x x1 x2 => mem x (by omega) (by omega) (by omega)) live (apart V0) hB))
  · have run' := (free_draw _ _ _ _).ok defaultCpiHandler [] run
    have com : c' = commitTx c metas signers (swapCpi defaultCpiHandler [] post) := by rw [commit_swap]; exact exec.symm
    obtain ⟨A0, V0⟩ := here b nd L0 (by unfold draw at run'; exact opens run')
    obtain ⟨_, _, P, _⟩ := draw_core bounds b nd once live L com V0 run'
    obtain ⟨B', h1, h2, h3, _⟩ := P.other (apart V0) hB
    exact .inl ⟨B', h1, h2, h3⟩
  · obtain ⟨A0, V0⟩ := here b nd L0 (by
      have run := run
      unfold bank at run
      have O := opens run
      rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, b.sPreCpi_readU64, b.sPreCpi_readU8] at O
      exact O)
    obtain ⟨till, who, sys, ⟨c1, c2, c3⟩, kept, _, sg, sb, _, _, F⟩ := bank_run run room top rfl
    obtain rfl := cur L0 c1
    obtain rfl := cur (by omega) c2
    obtain rfl := cur (by omega) c3
    have L1 : 1 < metas.length := by omega
    have L2 : 2 < metas.length := by omega
    have S0 := slot_at b nd L0
    rw [show b.acct ⟨0, L0⟩ = A0 from acctOrEmpty_eq V0.here] at S0
    have z := V0.size
    simp only [b.sPreCpi_readPubkey, b.sPreCpi_readU8] at kept sg sb
    have tk : tillOf A0 = (metas[1]'L1).key := (S0.address (o := 72) (by omega)).symm.trans (kept.trans (slot_at b nd L1).key)
    by_cases e : q = (metas[1]'L1).key
    · refine .inr ⟨_, A0, V0, .inr (.inr ⟨e.trans tk.symm, ?_⟩)⟩
      have sg := signed b nd L2 sg
      have w2 := (slot_at b nd L2).key
      rcases sb with r | r
      · exact .inl (mem_of ((S0.address (o := 8) (by omega)).symm.trans (r.trans w2)) sg)
      · exact .inr (mem_of ((S0.address (o := 40) (by omega)).symm.trans (r.trans w2)) sg)
    · have S3 := slot_at b nd (i := 3) (by omega)
      have H3 := S3.hi
      have l3 := S3.lo
      have k3 : (AccountView.keyPtr (b.slotPtr 3)).toNat = (b.slotPtr 3).toNat + 8 := by
        have e : ABI.accKeyOffset.toNat = 8 := rfl
        have : (b.slotPtr 3).toNat + ABI.accKeyOffset.toNat < 2 ^ 64 := by rw [e]; omega
        exact (u64_add_toNat_noWrap this).trans (by rw [e])
      have at3 : ACC_MEM_LO.toNat ≤ (AccountView.keyPtr (b.slotPtr 3)).toNat ∧ (AccountView.keyPtr (b.slotPtr 3)).toNat + 32 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
      simp only [near_cpi, fits_cpi, b.sPreCpi_mem, b.sPreCpi_readPubkey, b.lift_progId] at F
      have F := F (slot_fits bounds b nd L1) (slot_fits bounds b nd L0) at3 ns
      refine .inl (same (exec ▸ same_back bounds b nd hB live fun i hi at_ x x1 x2 => ?_))
      have ai : b.acct ⟨i, hi⟩ = B := by subst at_; exact acctOrEmpty_eq hB
      have i0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with z | z
        · subst z; exact absurd at_.symm (apart V0)
        · exact z
      have O := slot_order bounds b nd i0 hi
      have lo := (slot_at b nd hi).lo
      have ne : i ≠ 1 := by rintro rfl; exact e at_.symm
      exact F x (by omega) (slot_near bounds b nd hi L1 ne (by omega) (by rw [ai]; exact x2)) (by omega)
  · obtain ⟨A0, V0⟩ := here b nd L0 (by
      have run := run
      unfold swap at run
      have O := opens run
      rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, b.sPreCpi_readU64, b.sPreCpi_readU8] at O
      exact O)
    obtain ⟨trader, _, _, _, _, _, _, _, _, _, ⟨c1, _⟩, _, ⟨kept, sg⟩, _⟩ := swap_run run room top
    obtain rfl := cur L0 c1
    have L1 : 1 < metas.length := by omega
    have S0 := slot_at b nd L0
    rw [show b.acct ⟨0, L0⟩ = A0 from acctOrEmpty_eq V0.here] at S0
    have z := V0.size
    simp only [b.sPreCpi_readPubkey, b.sPreCpi_readU8] at kept sg
    exact .inr ⟨_, A0, V0, .inl ⟨op, mem_of ((S0.address (o := 40) (by omega)).symm.trans (kept.trans (slot_at b nd L1).key)) (signed b nd L1 sg)⟩⟩
  · obtain ⟨A0, V0⟩ := here b nd L0 (by
      have run := run
      unfold take at run
      have O := opens run
      rw [b.sPreCpi_readPubkey, b.sPreCpi_readPubkey, b.sPreCpi_readU64, b.sPreCpi_readU8] at O
      exact O)
    obtain ⟨owner, _, _, _, _, _, ⟨c1, _⟩, ⟨kept, sg⟩, _⟩ := take_run run room top
    obtain rfl := cur L0 c1
    have L1 : 1 < metas.length := by omega
    have S0 := slot_at b nd L0
    rw [show b.acct ⟨0, L0⟩ = A0 from acctOrEmpty_eq V0.here] at S0
    have z := V0.size
    simp only [b.sPreCpi_readPubkey, b.sPreCpi_readU8] at kept sg
    exact .inr ⟨_, A0, V0, .inr (.inl ⟨op, mem_of ((S0.address (o := 8) (by omega)).symm.trans (kept.trans (slot_at b nd L1).key)) (signed b nd L1 sg)⟩)⟩
end Vault
