/- What the token program and the System program are shown by the program: nothing but the accounts, the instruction
and the seeds. -/
import Graduate.Program
import Seen
set_option autoImplicit false
namespace Graduate.Calls
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LeanSVM.Compiler LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeCalm Graduate.Program Seen

@[calls_clear_lemma]
theorem entrypoint_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entrypoint := by
  have derive := derive_blind
  refine start fun specs ixLen ix pid s a small => ?_
  dsimp only
  refine require_step fun _ => ?_
  refine read_step (Reads.load8 _) fun op => ?_
  split
  · refine same_blind ?_ s
    unfold launch
    calm
  split
  · refine require_step fun n => ?_
    have n : 8 ≤ specs.length := enough small n
    unfold buy requireCurve requireKept quoteBuy
    dsimp only
    repeat step a
    have low := a.low
    have h := a.holds [0, 1, 2, 3, 4, 5, 6, 7] (by checked)
    refine system_step (fun _ _ h => h) h ?_ ?_ ?_ ?_ fun w hw below => ?_
    iterate 3 · member
    · exact Nat.le_trans (Nat.add_le_add_left (by decide) _) low
    refine read_step ((Reads.flag _).2.2.2.1 _) fun bump => ?_
    refine then_blind ?_ fun _ => by calm
    refine signed_same (fun _ _ h => h) hw ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 6 · member
    generalize AllocBound.frameTop _ = F at *
    omega
  split
  · refine require_step fun n => ?_
    have n : 6 ≤ specs.length := enough small n
    unfold sell requireCurve requireKept quoteSell
    dsimp only
    repeat step a
    refine then_blind ?_ fun _ => by calm
    refine token_same (fun _ _ h => h) (a.holds [0, 1, 2, 3, 4, 5] (by checked)) ?_ ?_ ?_ ?_ ?_ ?_
    iterate 5 · member
    exact Nat.le_trans (Nat.add_le_add_left (by decide) _) a.low
  refine same_blind ?_ s
  calm

end Graduate.Calls
#print axioms Graduate.Calls.entrypoint_runsSame
