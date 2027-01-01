/- Payments in SOL and in coins leave the network's clock alone, and the list of who may sign and write. -/
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.CallLinked
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.AccountFrameAuto LeanSVM.Verify.CpiCallerFrame LeanSVM.Verify.CallLinked
namespace Promises.Whole
set_option maxHeartbeats 1000000

/-- `m` leaves alone the list of who may sign and write, and the clock. -/
def Keeps {α : Type} (m : SolanaM α) : Prop := ∀ s v t, m s = .ok v t → t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.unixTimestamp = s.unixTimestamp

namespace Keeps
theorem bind {α β : Type} {m : SolanaM α} {k : α → SolanaM β} (hm : Keeps m)
    (hk : ∀ a, Keeps (k a)) : Keeps (m >>= k) := fun _ _ _ run => by
  obtain ⟨a, _, first, rest⟩ := (bind_ok_iff ..).mp run
  have x := hk a _ _ _ rest
  have y := hm _ _ _ first
  exact ⟨x.1.trans y.1, x.2.trans y.2⟩
theorem stack (n : UInt64) : Keeps (stackAlloc n) := fun _ _ _ run => by
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp run; exact ⟨rfl, rfl⟩
theorem meta' (p : Ptr) (acc : AccountView) (w g : UInt8) : Keeps (CPI.writeMeta p acc w g) := fun _ _ _ run => by
  have stores := (writeMeta_ok run).2
  unfold storeU64 rawStoreU64 storeU8 rawStoreU8 at stores
  cases stores; exact ⟨rfl, rfl⟩
theorem info (p : Ptr) (acc : AccountView) : Keeps (CPI.writeAccountInfo p acc) := fun _ _ _ run => by
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
  cases run; exact ⟨rfl, rfl⟩
theorem instruction (a b c d e f : UInt64) : Keeps (CPI.writeInstruction a b c d e f) := fun _ _ _ run => by cases run; exact ⟨rfl, rfl⟩
theorem store32 (p off : UInt64) (v : UInt32) : Keeps (storeU32 p off v) := fun _ _ _ run => by cases run; exact ⟨rfl, rfl⟩
theorem store8 (p off : UInt64) (v : UInt8) : Keeps (storeU8 p off v) := fun _ _ _ run => by cases run; exact ⟨rfl, rfl⟩
theorem load (p off : UInt64) : Keeps (loadU64 p off) := fun _ _ _ run => by cases run; exact ⟨rfl, rfl⟩
theorem input (p n : UInt64) : Keeps (inputAddr p n) := fun _ _ _ run => by
  unfold inputAddr at run
  obtain ⟨_, _, h, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, h', run⟩ := (bind_ok_iff ..).mp run
  cases run
  rw [((require_ok_iff ..).mp h').2, ((require_ok_iff ..).mp h).2]
  exact ⟨rfl, rfl⟩
theorem store64 (p off v : UInt64) : Keeps (storeU64 p off v) := fun _ _ _ run => by cases run; exact ⟨rfl, rfl⟩
theorem call (args : CpiCallArgs) : Keeps (sysInvokeSignedC args.ixPtr args.infosPtr args.infosLen args.seedsPtr
    args.seedsLen >>= fun rc => SolanaM.require (rc == 0) rc) := fun _ _ _ run => by
  have step := cpi_require_rc0_elim (err := id) run
  unfold sysInvokeSignedC at step
  split at step
  · cases step
  dsimp only at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  cases step
  exact ⟨rfl, rfl⟩
end Keeps

theorem keeps_systemTransfer (sysProg fromAcc toAcc : AccountView) (lamports : UInt64) :
    Keeps (CPI.systemTransfer sysProg fromAcc toAcc lamports) := by
  unfold CPI.systemTransfer
  exact (Keeps.stack _).bind fun buf => (Keeps.store32 _ _ _).bind fun _ =>
    (Keeps.store64 _ _ _).bind fun _ => (Keeps.meta' _ _ _ _).bind fun _ =>
    (Keeps.meta' _ _ _ _).bind fun _ => (Keeps.info _ _).bind fun _ =>
    (Keeps.info _ _).bind fun _ => (Keeps.instruction _ _ _ _ _ _).bind fun _ =>
    Keeps.call ⟨buf, buf + 72, 2, 0, 0⟩


/-- The framework's call of `TransferChecked`. It keeps this function for itself, so here it is once more, word for word:
`exact` below finds that they are the same. -/
def transferBody (t : AccountView) (p : Ptr) (amount : UInt64) (d : UInt8) (signers : Ptr) : SolanaM Unit := do
  let source ← inputAddr (← loadU64 p 0) (ABI.accDataLenOffset + 8)
  let mint ← inputAddr (← loadU64 p 8) (ABI.accDataLenOffset + 8)
  let dest ← inputAddr (← loadU64 p 16) (ABI.accDataLenOffset + 8)
  let authority ← inputAddr (← loadU64 p 24) (ABI.accDataLenOffset + 8)
  let buf ← stackAlloc 344
  let metas := buf + 40
  let infos := buf + 104
  let data := buf + 328
  storeU8 data 0 12
  storeU64 data 1 amount
  storeU8 data 9 d
  CPI.writeMeta metas source 1 0
  CPI.writeMeta (metas + 16) mint 0 0
  CPI.writeMeta (metas + 32) dest 1 0
  CPI.writeMeta (metas + 48) authority 0 1
  CPI.writeAccountInfo infos source
  CPI.writeAccountInfo (infos + 56) mint
  CPI.writeAccountInfo (infos + 112) dest
  CPI.writeAccountInfo (infos + 168) authority
  CPI.writeInstruction buf (AccountView.keyPtr t) metas 4 data 10
  let signersLen : UInt64 := if signers == 0 then 0 else 1
  let rc ← sysInvokeSignedC buf infos 4 signers signersLen
  SolanaM.require (rc == 0) rc

theorem keeps_exec (t : AccountView) (p : Ptr) (amount : UInt64) (d : UInt8) (signers : Ptr) : Keeps (transferBody t p amount d signers) := by
  unfold transferBody
  refine (Keeps.load _ _).bind fun _ => (Keeps.input _ _).bind fun _ => (Keeps.load _ _).bind fun _ => (Keeps.input _ _).bind fun _ =>
    (Keeps.load _ _).bind fun _ => (Keeps.input _ _).bind fun _ => (Keeps.load _ _).bind fun _ => (Keeps.input _ _).bind fun _ =>
    (Keeps.stack _).bind fun buf => (Keeps.store8 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store8 _ _ _).bind fun _ =>
    (Keeps.meta' _ _ _ _).bind fun _ => (Keeps.meta' _ _ _ _).bind fun _ => (Keeps.meta' _ _ _ _).bind fun _ => (Keeps.meta' _ _ _ _).bind fun _ =>
    (Keeps.info _ _).bind fun _ => (Keeps.info _ _).bind fun _ => (Keeps.info _ _).bind fun _ => (Keeps.info _ _).bind fun _ =>
    (Keeps.instruction _ _ _ _ _ _).bind fun _ => Keeps.call ⟨buf, buf + 104, 4, signers, if signers == 0 then 0 else 1⟩

theorem keeps_transfer (t a m b o : AccountView) (amount : UInt64) (d : UInt8) : Keeps (CPI.tokenTransferChecked t a m b o amount d) := by
  unfold CPI.tokenTransferChecked
  exact (Keeps.stack _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ =>
    (Keeps.store64 _ _ _).bind fun _ => keeps_exec _ _ _ _ _

theorem keeps_transferSigned (t a m b o : AccountView) (amount : UInt64) (d : UInt8) (tag : UInt32) (seed : Ptr) (bump : UInt8) :
    Keeps (CPI.tokenTransferCheckedSigned t a m b o amount d tag seed bump) := by
  unfold CPI.tokenTransferCheckedSigned
  exact (Keeps.stack _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ =>
    (Keeps.store64 _ _ _).bind fun _ => (Keeps.store32 _ _ _).bind fun _ => (Keeps.store8 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ =>
    (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ =>
    (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => (Keeps.store64 _ _ _).bind fun _ => keeps_exec _ _ _ _ _
end Promises.Whole
