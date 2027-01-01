/- What the token program and the System program are shown by the launchpad with promises: nothing but the accounts, the
instruction and the seeds. -/
import Promises.Program
import Seen
set_option autoImplicit false
namespace Promises.Calls
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.CPI LeanSVM.Compiler LeanSVM.Compiler.CpiSafe LeanSVM.Compiler.LowerStackCell
open LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeCalm Promises.Program Seen

macro "sums" : tactic => `(tactic| with_reducible repeat first
  | exact Reads.pure _ | exact Reads.require _ _ | exact Reads.mul _ _ _ | exact Reads.math.1 _ _ | exact Reads.math.2 _ _ _
  | refine Reads.ite ?_ ?_ | refine Reads.bind ?_ fun _ => ?_)

/-- Reading the clock doesn't look at the handler of calls. -/
theorem clock_blind (b : Ptr) : LeanSVM.Verify.CpiInvokeClear.Blind (fun s => sysGetClock b s) := quiet_blind (clock_quiet' b)

theorem buys (stage graduates : UInt8) (v0 bps vSol vTok x : UInt64) : Reads (anyBuy stage graduates v0 bps vSol vTok x) := by
  unfold anyBuy goalBuy quoteBuy; sums
theorem sells (stage graduates : UInt8) (v0 bps vSol vTok x : UInt64) : Reads (anySell stage graduates v0 bps vSol vTok x) := by
  unfold anySell goalSell quoteSell; sums
theorem takes (a b c d e f : UInt64) : Reads (mayTake a b c d e f) := by
  unfold mayTake; sums

@[calls_clear_lemma]
theorem entrypoint_runsSame : RunsSameGuarded (fun _ => Seen cpiPriv) entrypoint := by
  have derive := derive_blind
  have clock := clock_blind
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
    unfold buy requireCurve requireKept
    try dsimp only
    repeat (first | step a | refine read_step (buys ..) fun _ => ?_)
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
    unfold sell requireCurve requireKept
    try dsimp only
    repeat (first | step a | refine read_step (sells ..) fun _ => ?_)
    refine then_blind ?_ fun _ => by calm
    refine token_same (fun _ _ h => h) (a.holds [0, 1, 2, 3, 4, 5] (by checked)) ?_ ?_ ?_ ?_ ?_ ?_
    iterate 5 · member
    exact Nat.le_trans (Nat.add_le_add_left (by decide) _) a.low
  split
  · refine same_blind ?_ s
    calm
  split
  · refine same_blind ?_ s
    calm
  split
  · refine same_blind ?_ s
    calm
  split
  · refine require_step fun n => ?_
    have n : 3 ≤ specs.length := enough small n
    unfold buyHeld requireCurve requireKept readNow
    try dsimp only
    repeat step a
    refine alloc_step (room := 960) (n := 40) a (by decide) fun buf t at_ _ b => ?_
    have high := a.high
    have n40 : (40 : UInt64).toNat = 40 := rfl
    repeat step b
    refine clock_step b (by omega) fun _ u c => ?_
    repeat (first | step c | refine read_step (buys ..) fun _ => ?_)
    have h := c.holds [0, 1, 2] (by checked)
    refine system_step (fun _ _ h => h) h ?_ ?_ ?_ ?_ fun w hw below => ?_
    iterate 3 · member
    · exact Nat.le_trans (Nat.add_le_add_left (by decide) _) c.low
    refine same_blind ?_ w
    calm
  split
  · refine require_step fun n => ?_
    have n : 7 ≤ specs.length := enough small n
    unfold release requireCurve requireKept readNow
    try dsimp only
    repeat step a
    refine alloc_step (room := 960) (n := 40) a (by decide) fun buf t at_ _ b => ?_
    have high := a.high
    have n40 : (40 : UInt64).toNat = 40 := rfl
    repeat step b
    refine clock_step b (by omega) fun _ u c => ?_
    repeat (first | step c | refine read_step (takes ..) fun _ => ?_)
    have h := c.holds [0, 1, 2, 3, 4, 5, 6] (by checked)
    refine then_blind ?_ fun _ => by calm
    refine signed_same (fun _ _ h => h) h ?_ ?_ ?_ ?_ ?_ ?_ ?_
    iterate 6 · member
    exact Nat.le_trans (Nat.add_le_add_left (by decide) _) c.low
  · rfl

end Promises.Calls
#print axioms Promises.Calls.entrypoint_runsSame
