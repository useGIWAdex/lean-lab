/- The last step of a trade never refuses: whatever the network's clock says, `softNow` answers and `watch` ends well.
So the creator's patience can't stop a sale. -/
import Promises.Whole.Watch
import LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveAuto (TransferInputs TransferInputsGeneral)
namespace Promises.Whole
open Promises.Program
set_option maxHeartbeats 2000000

/-- One step that succeeds, and then the rest. -/
theorem andThen {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t u : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : f a t = .ok r u) : (m >>= f) s = .ok r u := (bind_ok_iff ..).mpr ⟨a, t, h, next⟩

theorem andSome {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {a : α} {r : β}
    (h : m s = .ok a t) (next : ∃ u, f a t = .ok r u) : ∃ u, (m >>= f) s = .ok r u := next.imp fun _ n => andThen h n

/-- The stack pointer is where a clock can be read: in the stack, with 40 bytes left, at a multiple of 8. -/
structure Level (s : SvmState) : Prop where
  room : 40 < s.stackSp.toNat
  top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  even : s.stackSp.toNat % 8 = 0

/-- The network always answers a program that asks for the time. -/
theorem clock_answers {s : SvmState} (h : Level s) : ∃ p s₁ t, stackAlloc 40 s = .ok p s₁ ∧ sysGetClock p s₁ = .ok 0 t ∧
    t.stackSp.toNat + 40 = s.stackSp.toNat := by
  have hi : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have r := h.room; have t := h.top; have v := h.even
  have pn : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; rfl
  let s₁ : SvmState := { s with stackSp := s.stackSp - 40 }
  have n0 : ((s.stackSp - 40) == 0) = false := beq_eq_false_iff_ne.mpr fun z => by
    have := congrArg UInt64.toNat z
    change _ = 0 at this
    omega
  have n1 : (decide ((s.stackSp - 40).toNat ≥ ACC_MEM_LO.toNat) || (s.stackSp - 40).toNat % 8 != 0) = false := by
    rw [Bool.or_eq_false_iff]
    exact ⟨decide_eq_false (by omega), by rw [pn, show (s.stackSp.toNat - 40) % 8 = 0 by omega]; rfl⟩
  let p := s.stackSp - 40
  refine ⟨p, s₁, ((((s₁.writeU64 p s₁.slot).writeU64 (p + 8) s₁.epochStartTimestamp).writeU64 (p + 16) s₁.epoch).writeU64 (p + 24)
    s₁.leaderScheduleEpoch).writeU64 (p + 32) s₁.unixTimestamp, (stackAlloc_ok_iff ..).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
  · unfold sysGetClock
    rw [show (p == 0) = false from n0, show (decide (p.toNat ≥ ACC_MEM_LO.toNat) || p.toNat % 8 != 0) = false from n1]
    rfl
  · change (s.stackSp - 40).toNat + 40 = _
    omega

/-- The soft clock always answers. -/
theorem softNow_answers {s : SvmState} (h : Level s) : ∃ v t, softNow s = .ok v t := by
  obtain ⟨p, s₁, t, r₁, r₂, _⟩ := clock_answers h
  refine ⟨if (0 : UInt64) == 0 && decide (t.readU64 (p + 32) ≤ maxDate) then t.readU64 (p + 32) else 0, t, ?_⟩
  unfold softNow
  refine andThen r₁ ?_
  refine andThen r₂ ?_
  exact andThen (a := t.readU64 (p + 32)) (t := t) rfl rfl

/-- The strict clock answers when the time is a date. -/
theorem readNow_answers {s : SvmState} (h : Level s) (date : s.unixTimestamp ≤ maxDate) : ∃ t, readNow s = .ok s.unixTimestamp t := by
  obtain ⟨p, s₁, t, r₁, r₂, _⟩ := clock_answers h
  have rd := (clock_read r₁ r₂ h.room h.top).2.1
  refine ⟨t, ?_⟩
  unfold readNow
  refine andThen r₁ ?_
  refine andThen r₂ ?_
  refine andThen (require_succeeds _ _ _ rfl) ?_
  refine andThen (a := s.unixTimestamp) (t := t) (congrArg (fun x => SvmStep.ok x t) rd) ?_
  exact andThen (require_succeeds _ _ _ (decide_eq_true date)) rfl

/-- Asking for the time also leaves alone what the network keeps about the calls of this transaction. -/
theorem readNow_quiet {s t : SvmState} {v : UInt64} (run : readNow s = .ok v t) : t.linkedCalleeProgs = s.linkedCalleeProgs ∧
    t.txDataAllocated = s.txDataAllocated ∧ t.cpiBaselineMem = s.cpiBaselineMem := by
  unfold readNow at run
  obtain ⟨p, s₁, h₁, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rc, s₂, h₂, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := SymExec.step_require run
  obtain ⟨now, s₃, h₃, run⟩ := (bind_ok_iff ..).mp run
  cases h₃
  obtain ⟨_, run⟩ := SymExec.step_require run
  cases run
  obtain ⟨_, rfl⟩ := (stackAlloc_ok_iff ..).mp h₁
  unfold sysGetClock at h₂
  repeat' split at h₂
  all_goals cases h₂
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- **The note never stands in the way.** `watch` ends well for every coin and every clock. -/
theorem watch_answers {s : SvmState} (a : AccountView) (o : Bool) (h : Level s) : ∃ t, watch a o s = .ok () t := by
  obtain ⟨now, s₁, r⟩ := softNow_answers h
  unfold watch
  by_cases z : (s.readU64 (a + (ABI.accDataOffset + oPatient)) == 0) = true
  · refine ⟨s, andThen (a := s.readU64 (a + (ABI.accDataOffset + oPatient))) (t := s) rfl ?_⟩
    rw [ite_eq_left z]; rfl
  · refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oPatient))) (t := s) rfl ?_
    rw [ite_eq_right z]
    refine andSome (a := s.readU8 (a + (ABI.accDataOffset + oStage))) (t := s) rfl ?_
    refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oVSol))) (t := s) rfl ?_
    refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oVTok))) (t := s) rfl ?_
    refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oTopSol))) (t := s) rfl ?_
    refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oTopTok))) (t := s) rfl ?_
    refine andSome (a := s.readU64 (a + (ABI.accDataOffset + oSince))) (t := s) rfl ?_
    refine andSome r ?_
    exact ⟨_, rfl⟩

theorem context_of_inputs {s : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8}
    (i : TransferInputs s token S M D auth amt dec) (hS : S.toNat + 88 + 165 + 10240 < 2 ^ 64) (hD : D.toNat + 88 + 165 + 10240 < 2 ^ 64) :
    AgaveAuto.TransferContext s token S M D auth := by
  have e : (165 : UInt64).toNat = 165 := rfl
  refine ⟨i.tokenSpan.1, i.tokenSpan.2, i.tokenKey, i.sourceSpan.1, ?_, i.destSpan.1, ?_, i.mintSpan.1, i.mintSpan.2, i.authoritySpan.1,
    i.authoritySpan.2, i.distinct, i.srcDstDisjoint, i.records _ (by simp), i.records _ (by simp), i.records _ (by simp)⟩
  · rw [show Harness.readAccDataLen s S = 165 from i.sourceSize, e]; exact hS
  · rw [show Harness.readAccDataLen s D = 165 from i.destSize, e]; exact hD

/-- After a transfer of coins the clock can still be read. -/
theorem level_after {s u : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8}
    (i : TransferInputs s token S M D auth amt dec) (hS : S.toNat + 88 + 165 + 10240 < 2 ^ 64) (hD : D.toNat + 88 + 165 + 10240 < 2 ^ 64)
    (room : MathSpecs.StackRoom s 600) (even : s.stackSp.toNat % 8 = 0)
    (run : CPI.tokenTransferChecked token S M D auth amt dec s = .ok () u) : Level u := by
  have ctx := context_of_inputs i hS hD
  have r := room.1; have t := room.2
  have sp := (SplTokenSpecs.tokenTransferChecked_general_ok (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) i.handler (by omega) room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run).1
  have n : u.stackSp.toNat = s.stackSp.toNat - 376 := by
    rw [sp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 376 ≤ _; omega))]; rfl
  exact ⟨by omega, by omega, by omega⟩

theorem context_of_general {s : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8}
    (i : TransferInputsGeneral s token S M D auth amt dec) (hS : S.toNat + 88 + 165 + 10240 < 2 ^ 64) (hD : D.toNat + 88 + 165 + 10240 < 2 ^ 64) :
    AgaveAuto.TransferContext s token S M D auth := by
  have e : (165 : UInt64).toNat = 165 := rfl
  refine ⟨i.tokenSpan.1, i.tokenSpan.2, i.tokenKey, i.sourceSpan.1, ?_, i.destSpan.1, ?_, i.mintSpan.1, i.mintSpan.2, i.authoritySpan.1,
    i.authoritySpan.2, i.distinct, i.srcDstDisjoint, i.records _ (by simp), i.records _ (by simp), i.records _ (by simp)⟩
  · rw [show Harness.readAccDataLen s S = 165 from i.sourceSize, e]; exact hS
  · rw [show Harness.readAccDataLen s D = 165 from i.destSize, e]; exact hD

/-- The same for a transfer that the program signs for the vault. -/
theorem level_after_signed {s u : SvmState} {token S M D auth : AccountView} {amt : UInt64} {dec : UInt8} {tag : UInt32} {seed : Ptr} {bump : UInt8}
    (i : TransferInputsGeneral s token S M D auth amt dec) (hS : S.toNat + 88 + 165 + 10240 < 2 ^ 64) (hD : D.toNat + 88 + 165 + 10240 < 2 ^ 64)
    (room : MathSpecs.StackRoom s 600) (even : s.stackSp.toNat % 8 = 0) (sLo : ACC_MEM_LO.toNat ≤ seed.toNat) (sEnd : seed.toNat + 32 < 2 ^ 64)
    (run : CPI.tokenTransferCheckedSigned token S M D auth amt dec tag seed bump s = .ok () u) : Level u := by
  have ctx := context_of_general i hS hD
  have r := room.1; have t := room.2
  have sp := (SplTokenSpecs.tokenTransferCheckedSigned_general_ok_spec (defaultCpiHandler_satisfies_cpiPolicyAgave Pubkey.zero) i.handler (by omega) room.2 ctx.tokenLo ctx.tokenEnd
      ctx.tokenId ctx.srcLo ctx.srcEnd ctx.dstLo ctx.dstEnd ctx.mintLo ctx.mintEnd ctx.authorityLo
      ctx.authorityEnd sLo sEnd ctx.distinct ctx.disjoint ctx.srcRec ctx.dstRec ctx.authorityRec run).1
  have n : u.stackSp.toNat = s.stackSp.toNat - 448 := by
    rw [sp, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by change 448 ≤ _; omega))]; rfl
  exact ⟨by omega, by omega, by omega⟩
end Promises.Whole
