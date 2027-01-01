/- The program's arithmetic is the rule. -/
import Vest.Program
import Vest.Rules
import LeanSVM.Verify
open LeanSVM LeanSVM.Verify
namespace Vest
open Vest.Program

/-- If the program lets `amount` more out, the time has come, and everything taken so far stays within what came free. -/
theorem mayTake_is_the_rule {start stop total taken amount now q : UInt64} {s t : SvmState}
    (run : mayTake start stop total taken amount now s = .ok q t) :
    t = s ∧ 0 < amount.toNat ∧ start.toNat ≤ now.toNat ∧ start.toNat < stop.toNat ∧ q.toNat = taken.toNat + amount.toNat ∧
    q.toNat ≤ Rules.unlocked start.toNat stop.toNat total.toNat now.toNat := by
  unfold mayTake at run
  obtain ⟨h1, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨h2, run⟩ := SymExec.step_checkedSub64 run
  obtain ⟨f, s₁, hf, rest⟩ := (bind_ok_iff ..).mp run
  clear run
  obtain ⟨pos, hq, rfl⟩ := (Math.mulDiv64_ok_iff ..).mp hf
  obtain ⟨some_, run⟩ := SymExec.step_require rest
  obtain ⟨add, run⟩ := SymExec.step_checkedAdd64 run
  obtain ⟨le, run⟩ := SymExec.step_require run
  obtain ⟨rfl, rfl⟩ := SymExec.step_final run
  have m : (if now < stop then now else stop).toNat = min now.toNat stop.toNat := by
    split <;> rename_i h
    · have := UInt64.lt_iff_toNat_lt.mp h; omega
    · have := mt UInt64.lt_iff_toNat_lt.mpr h; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)] at pos hq
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1), m] at hq
  rw [m] at h1
  have a := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true some_)
  have b := UInt64.le_iff_toNat_le.mp (of_decide_eq_true le)
  have e0 : (0 : UInt64).toNat = 0 := rfl
  refine ⟨rfl, by omega, by omega, by omega, u64_add_toNat_noWrap add, ?_⟩
  unfold Rules.unlocked
  rw [← hq]; exact b
end Vest
