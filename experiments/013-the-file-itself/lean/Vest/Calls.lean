/- What the token program is shown by the vesting program: nothing but the accounts, the amount and the seeds. -/
import Vest.Program
import Seen
set_option autoImplicit false
namespace Vest.Calls
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LeanSVM.Compiler LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeCalm Vest.Program Seen

@[calls_clear_lemma]
theorem entrypoint_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entrypoint := by
  have derive := derive_blind
  refine start fun specs ixLen ix pid s a small => ?_
  dsimp only
  refine require_step fun _ => ?_
  refine read_step (Reads.load8 _) fun op => ?_
  split
  · refine same_blind ?_ s
    unfold create
    calm
  split
  · refine require_step fun n => ?_
    have n : 7 ≤ specs.length := enough small n
    unfold withdraw requireVest readNow requireKept requireTokenOwned mayTake
    dsimp only
    repeat step a
    refine alloc_step (room := 960) (n := 40) a (by decide) fun buf t at_ _ b => ?_
    have high := a.high
    have n40 : (40 : UInt64).toNat = 40 := rfl
    repeat step b
    refine clock_step b (by omega) fun _ u c => ?_
    repeat step c
    refine then_blind ?_ fun _ => by calm
    refine signed_same (fun _ _ h => h) (c.holds [0, 1, 2, 3, 4, 5, 6] (by checked)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 6 · member
    exact Nat.le_trans (Nat.add_le_add_left (by decide) _) c.low
  · rfl

end Vest.Calls
#print axioms Vest.Calls.entrypoint_runsSame
