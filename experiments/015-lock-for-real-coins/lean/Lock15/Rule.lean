/- What this experiment assumes about the two token programs, and what one call of them does to the chain. -/
import Lock15.Sent
import LeanSVM.Verify.TransactionHandlerAccepted
import LeanSVM.Verify.TransactionHandlerTransfer
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.CallRecord LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.VerifiedHandler
namespace Lock15
open Lock15.Program
set_option maxHeartbeats 1000000
variable {cpi : VerifyCpiHandler} {n : Nat}

/-- The accounts of a `TransferChecked`, with their writable and signer marks. -/
def transferAccounts (src mint dst auth : Pubkey) : List (Pubkey × Bool × Bool) :=
  [(src, true, false), (mint, false, false), (dst, true, false), (auth, false, true)]

/-- A token account of 165 bytes that received a transfer: `v` before, `v'` after. Only its count of coins (bytes 64 to
71) and its lamports can differ, and neither fell. -/
structure Received (v v' : ChainAcct) : Prop where
  owner : v'.owner = v.owner
  size : v'.data.size = v.data.size
  rest : ∀ o, o < v.data.size → ¬ (64 ≤ o ∧ o < 72) → byteArrayRead v'.data o = byteArrayRead v.data o
  coins : v.splAmount.toNat ≤ v'.splAmount.toNat
  lamports : v.lamports.toNat ≤ v'.lamports.toNat

/-- The first assumption, about the deployed token programs. If one of them answers success to a `TransferChecked`
between two different accounts of its own, and the receiver has 165 bytes, then the receiver is as `Received` says. It
asks nothing of the mint: it is true with a fee and with a hook too. It says nothing of the sender. -/
def TokensArrive (cpi : VerifyCpiHandler) : Prop :=
  ∀ (c c' : Chain) (token src mint dst auth : Pubkey) (amount : UInt64) (decimals : UInt8),
    TokenProgram token → src ≠ dst → (c.acctOrEmpty src).owner = token → (c.acctOrEmpty dst).owner = token →
    (c.acctOrEmpty dst).data.size = 165 →
    AfterCall cpi token (transferCheckedData amount decimals) (transferAccounts src mint dst auth) c c' →
    Received (c.acctOrEmpty dst) (c'.acctOrEmpty dst)

section
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

theorem full (bounds : AgaveTxBounds c metas signers ix) (once : (metas.map TxAccMeta.key).Nodup) (j : Fin metas.length) :
    (canonical (ix := ix) (sg := signers) bounds progId).nonDup j = true := by
  have h := (TxCommitFrame.AgaveConstructiveStep.ofBounds (progId := progId) bounds once).hNonDup j rfl
  simp only [canonical, h, Bool.not_false]

theorem called (bounds : AgaveTxBounds c metas signers ix) (once : (metas.map TxAccMeta.key).Nodup) (L7 : 7 ≤ metas.length)
    {u t : SvmState} {amount : UInt64} {decimals bump : UInt8}
    (on : OnStack ((canonical (ix := ix) (sg := signers) bounds progId).sPreCpi cpi) u n)
    (low : 449 ≤ u.stackSp.toNat) (high : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 6)
      ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 3) ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 2)
      ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 4) ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 5)
      amount decimals tag (AccountView.keyPtr ((canonical (ix := ix) (sg := signers) bounds progId).slotPtr 0)) bump u = .ok () t) :
    AfterCall cpi (metas[6]'(by omega)).key (transferCheckedData amount decimals)
      (transferAccounts (metas[3]'(by omega)).key (metas[2]'(by omega)).key (metas[4]'(by omega)).key (metas[5]'(by omega)).key)
      (commitIx c metas signers u) (commitIx c metas signers t) ∧
    ∀ key, key ≠ (metas[3]'(by omega)).key → key ≠ (metas[4]'(by omega)).key →
      (commitIx c metas signers t).accts key = (commitIx c metas signers u).accts key := by
  let b : TxSlotBundle c metas signers ix progId metas.length := canonical bounds progId
  let idx := prefixIndex 7 L7
  have nd : ∀ j, b.nonDup j = true := full bounds once
  have memory : MemStackOr b.sPre u (dirtyData b []) := fun y out =>
    on.mem y (Nat.le_of_not_lt fun under => out (Or.inl under))
  have shape := on.state
  have window : ∀ j, j < metas.length → CpiInvokeAuto.AccWindow (b.slotPtr j) := fun j hj => by
    have S := slot_at b nd (i := j) hj
    have lo := S.lo; have hi := S.hi
    have up : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    exact ⟨by omega, by omega⟩
  obtain ⟨w, x, call, slice, S⟩ := sent (by
    intro a member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact window 6 (by omega)
    · exact window 3 (by omega)
    · exact window 2 (by omega)
    · exact window 4 (by omega)
    · exact window 5 (by omega)) low high run
  have mem := S.keep; have wHigh := S.high; have wire := S.wire; have step := S.step; have bytes := S.bytes
  have signed := CpiInvokeAuto.signedCall_of_run step
  have uPriv : u.callerSlotPrivileges = b.sPre.callerSlotPrivileges := by rw [shape]; rfl
  have uLens : u.callerSlots = b.sPre.callerSlots := by rw [shape]; rfl
  have uClock : u.sysvars = c.sysvars := by rw [shape]; rfl
  have uCpi : u.cpiHandler = cpi := by rw [shape]; rfl
  have whole := transfer_env _ _ _ _ _ _ _ _ _ _ _ _ _ run
  have last := keep_call _ _ _ _ _ _ _ _ step
  have wPriv : w.callerSlotPrivileges = u.callerSlotPrivileges :=
    wire.privileges.symm.trans (last.privileges.symm.trans whole.privileges)
  have wLens : w.callerSlots = u.callerSlots := wire.origDataLens.symm.trans (last.slots.symm.trans whole.slots)
  have wClock : w.sysvars = u.sysvars := wire.sysvars.symm.trans (last.sysvars.symm.trans whole.sysvars)
  have wCpi : w.cpiHandler = u.cpiHandler :=
    wire.handler.symm.trans ((TxCpiWallAuto.cpi_keeps_cfg step).2.handler.symm.trans whole.handler)
  obtain ⟨mem', shown, accepted, answered, -⟩ := Handler.answered_of_tables (program := (metas[6]'(by omega)).key) bounds idx
    (fun _ _ => DslPdaExt.prefixIndex_injective) 7 (fun i => nd _)
    (es := [(3, true, false), (2, false, false), (4, true, false), (5, false, true)])
    (prog := 6) (dirty := []) (by simp) rfl memory uLens mem wHigh (wPriv.trans uPriv) (wLens.trans uLens) (wClock.trans uClock)
    wire signed bytes
  rw [wire.handler, wCpi, uCpi] at accepted
  have tables : MemStackOr b.sPre w (dirtyData b []) := fun y out =>
    (mem y (Nat.le_of_not_lt fun under => out (Or.inl under))).trans (memory y out)
  have untouched : ∀ key, key ≠ (metas[3]'(by omega)).key → key ≠ (metas[4]'(by omega)).key →
      (commitIx c metas signers t).accts key = (commitIx c metas signers u).accts key := by
    intro key src dst
    refine commitIx_agree bounds (fun j hj keyJ nodup y lo hi => ?_) (fun j hj keyJ nodup => ?_)
    · refine (slot_kept_of_tables (b := b) (k := key)
        (entries := [(idx 3, true, false), (idx 2, false, false), (idx 4, true, false), (idx 5, false, true)]) wire signed
        (fun e member => nd _) tables wHigh
        wire.infosEnd (fun e member yes => ?_) hj keyJ nodup bounds y lo hi).trans (mem y ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl
        · exact fun same => src same.symm
        · cases yes
        · exact fun same => dst same.symm
        · cases yes
      · have mine : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat :=
          (serializeTx_slot_info c metas signers ix progId bounds hj nodup).1
        have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        omega
    · exact (len_after_writes b memory hj nodup).trans (by rw [keyJ])
  refine ⟨⟨x.mem, _, mem', shown, accepted, fun key free => ?_, answered⟩, untouched⟩
  unfold Chain.acctOrEmpty
  rw [untouched key (fun same => free false (same ▸ List.mem_cons_self)) fun same =>
    free false (same ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))]
end
end Lock15
