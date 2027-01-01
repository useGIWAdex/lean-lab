/- What a token transfer leaves alone outside the memory: the clock, the program model, and what the runtime recorded
about the accounts. -/
import Lock15.Runs
import LeanSVM.Verify.TxCpiWallAuto
import LeanSVM.Verify.TransactionHandlerTransfer
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
namespace Lock15
set_option maxHeartbeats 400000

structure SameEnv (s t : SvmState) : Prop where
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges
  slots : t.callerSlots = s.callerSlots
  sysvars : t.sysvars = s.sysvars
  handler : t.cpiHandler = s.cpiHandler

def KeepsEnv {α : Type} (m : SolanaM α) : Prop := ∀ s a t, m s = .ok a t → SameEnv s t

theorem KeepsEnv.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (h : KeepsEnv m) (k : ∀ a, KeepsEnv (f a)) :
    KeepsEnv (m >>= f) := by
  intro s b t run
  obtain ⟨a, u, h1, h2⟩ := (bind_ok_iff ..).mp run
  have A := h s a u h1
  have B := k a u b t h2
  exact ⟨B.1.trans A.1, B.2.trans A.2, B.3.trans A.3, B.4.trans A.4⟩

theorem KeepsEnv.pure {α : Type} (a : α) : KeepsEnv (Pure.pure a : SolanaM α) := by
  intro s b t run; cases run; exact ⟨rfl, rfl, rfl, rfl⟩

theorem keep_u8 (p o : Ptr) (v : UInt8) : KeepsEnv (storeU8 p o v) := by
  intro s b t run; cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_u32 (p o : Ptr) (v : UInt32) : KeepsEnv (storeU32 p o v) := by
  intro s b t run; cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_u64 (p o v : UInt64) : KeepsEnv (storeU64 p o v) := by
  intro s b t run; cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_load (p o : Ptr) : KeepsEnv (loadU64 p o) := by
  intro s b t run; cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_alloc (k : UInt64) : KeepsEnv (stackAlloc k) := by
  intro s b t run
  cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_meta (m : Ptr) (a : AccountView) (w g : UInt8) : KeepsEnv (CPI.writeMeta m a w g) := by
  intro s b t run
  have stores := (writeMeta_ok run).2
  unfold storeU64 rawStoreU64 storeU8 rawStoreU8 at stores
  cases stores; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_info (p : Ptr) (a : AccountView) : KeepsEnv (CPI.writeAccountInfo p a) := by
  intro s b t run
  unfold CPI.writeAccountInfo AccountView.dataLen rawLoadU64 rawLoadU8 storeU64 rawStoreU64 storeU8 rawStoreU8 at run
  cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_ix (a b c d e f : UInt64) : KeepsEnv (CPI.writeInstruction a b c d e f) := by
  intro s _ t run
  unfold CPI.writeInstruction storeU64 rawStoreU64 at run
  cases run; exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_require (b : Bool) (e : UInt64) : KeepsEnv (SolanaM.require b e) := by
  intro s _ t run
  obtain ⟨-, rfl⟩ := (require_ok_iff _ _ _ _ _).mp run
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem keep_input (p n : UInt64) : KeepsEnv (inputAddr p n) := by
  intro s _ t run
  obtain ⟨-, rfl⟩ := inputAddr_inv run
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem call_sysvars {ip ap al sp sl rc : UInt64} {s t : SvmState} (run : sysInvokeSignedC ip ap al sp sl s = .ok rc t) :
    t.sysvars = s.sysvars := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    repeat' split at run
    all_goals first | cases run; done | (cases run; rfl)

theorem keep_call (ip ap al sp sl : UInt64) : KeepsEnv (sysInvokeSignedC ip ap al sp sl) := by
  intro s _ t run
  have h := (TxCpiWallAuto.cpi_keeps_cfg run).2
  exact ⟨h.privileges, h.lengths, call_sysvars run, h.handler⟩

theorem transfer_env (T s m d a : AccountView) (amount : UInt64) (dec : UInt8) (tg : UInt32) (k : Ptr) (bump : UInt8) :
    KeepsEnv (CPI.tokenTransferCheckedSigned T s m d a amount dec tg k bump) := by
  have body : CPI.tokenTransferCheckedSigned T s m d a amount dec tg k bump =
      (do let sbuf ← stackAlloc 104; storeU64 sbuf 0 s; storeU64 sbuf 8 m; storeU64 sbuf 16 d; storeU64 sbuf 24 a
          storeU32 (sbuf + 32) 0 tg; storeU8 (sbuf + 32) 4 bump
          storeU64 (sbuf + 40) 0 (sbuf + 32); storeU64 (sbuf + 40) 8 4; storeU64 (sbuf + 40) 16 k
          storeU64 (sbuf + 40) 24 32; storeU64 (sbuf + 40) 32 (sbuf + 32 + 4); storeU64 (sbuf + 40) 40 1
          storeU64 (sbuf + 88) 0 (sbuf + 40); storeU64 (sbuf + 88) 8 3
          mirrorExecTransferChecked T sbuf amount dec (sbuf + 88)) := rfl
  rw [body]
  unfold mirrorExecTransferChecked
  repeat' first
    | with_reducible exact keep_alloc _
    | with_reducible exact keep_u64 _ _ _
    | with_reducible exact keep_u32 _ _ _
    | with_reducible exact keep_u8 _ _ _
    | with_reducible exact keep_load _ _
    | with_reducible exact keep_input _ _
    | with_reducible exact keep_meta _ _ _ _
    | with_reducible exact keep_info _ _
    | with_reducible exact keep_ix _ _ _ _ _ _
    | with_reducible exact keep_call _ _ _ _ _
    | with_reducible exact keep_require _ _
    | with_reducible refine KeepsEnv.bind ?_ fun _ => ?_
end Lock15
