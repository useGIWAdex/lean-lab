/- What the token program is shown by the lock: nothing but the accounts, the amount and the seeds. -/
import Lock.Program
import Seen
set_option autoImplicit false
namespace Lock.Calls
open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Compiler LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeCalm Lock.Program Seen

@[calls_clear_lemma]
theorem entrypoint_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entrypoint := by
  refine start fun specs ixLen ix pid s a small => ?_
  dsimp only
  refine require_step fun _ => ?_
  refine read_step (Reads.load8 _) fun op => ?_
  split
  · refine require_step fun n => ?_
    have n : 4 ≤ specs.length := enough small n
    unfold create
    refine same_blind ?_ s
    have derive := derive_blind
    calm
  split
  · refine require_step fun n => ?_
    have n : 7 ≤ specs.length := enough small n
    unfold withdraw requireLock requireOpen requireKept requireTokenOwned loadU64
    dsimp only
    repeat step a
    refine alloc_step (room := 960) (n := 40) a (by decide) fun buf t at_ _ b => ?_
    have high := a.high
    have n40 : (40 : UInt64).toNat = 40 := rfl
    repeat step b
    refine clock_step b (by omega) fun _ u c => ?_
    repeat step c
    have h := (c.holds [0, 1, 2, 3, 4, 5, 6] (by checked))
    refine signed_same (fun _ _ h => h) h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 6 · member
    exact Nat.le_trans (Nat.add_le_add_left (by decide) _) c.low
  split
  · refine same_blind ?_ s
    unfold extend
    calm
  · rfl

end Lock.Calls
#print axioms Lock.Calls.entrypoint_runsSame
