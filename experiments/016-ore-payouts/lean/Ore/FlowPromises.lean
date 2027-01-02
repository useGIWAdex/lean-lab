import Ore.FlowProofs

/-!
## What we prove about a round from the first deposit to its end

Each theorem starts from a state where nobody has played yet and holds after every list of events: any number of
players and rounds, calls in any order, calls made twice, calls by strangers.
-/
namespace Ore

/-- **Nobody is paid twice.** A round pays each player at most once. -/
theorem paid_once (events : List Event) (round player : Nat) :
    ((run start events).paid round player).length ≤ 1 := by
  rcases (run_inv start_inv events).paid round player with h | ⟨h, -⟩ <;> simp [h]

/-- **There is always enough.** Until a round is closed, its account holds at least what it still owes to all players who
haven't collected, together. -/
theorem always_covered (events : List Event) (round : Nat)
    (still : ((run start events).rounds round).gone = false) :
    (run start events).owed round ≤ ((run start events).rounds round).lamports :=
  (run_inv start_inv events).covered round still

/-- **The fees can be sent.** When a round is drawn, the account holds the two fees, whichever square wins. -/
theorem fees_covered (events : List Event) (winner : Nat) :
    let s := run start events
    (s.rounds s.current).fees winner ≤ (s.rounds s.current).lamports := by
  intro s
  have I : Inv s := run_inv start_inv events
  have all := payouts_within_deposits _ (players_ok I s.current) winner
  have cash := I.cash _ (Nat.le_refl _)
  rw [fees_eq I winner]
  omega

/-- **Who collects in time is paid in full.** A player who hasn't collected a round that has ended, and comes before its
deadline, gets exactly what the rules say, and the account has it. -/
theorem collect_pays (events : List Event) (player : Nat) :
    let s := run start events
    let round := (s.miners player).round
    let due := (s.rounds round).owes (s.bets round player)
    (s.miners player).checkpoint ≠ round → round < s.current → s.slot < (s.rounds round).closesAt →
      (step s (.checkpoint player round)).paid round player = [due] ∧ due ≤ (s.rounds round).lamports ∧
      ((step s (.checkpoint player round)).rounds round).lamports = (s.rounds round).lamports - due := by
  intro s round due waits past early
  have I : Inv s := run_inv start_inv events
  have here : (s.rounds round).gone = false := by
    cases h : (s.rounds round).gone
    · rfl
    · have := (I.shut round h).2; omega
  have w : s.waits round player = true := by simp [State.waits, round] at waits ⊢; exact waits
  have empty : s.paid round player = [] := (I.paid round player).resolve_right fun ⟨_, n, _⟩ => by simp [w] at n
  have some : (s.miners player).round ≠ 0 := by have := I.behind player; omega
  have mem : player ∈ s.who round := I.member player some
  have mine : (s.miners player).sol = s.bets round player := I.mine player
  have enough : due ≤ (s.rounds round).lamports := by
    have := le_sum_of_mem (fun m => if s.waits round m = true then (s.rounds round).owes (s.bets round m) else 0) mem
    simp only [w, ite_true] at this
    exact Nat.le_trans this (I.covered round here)
  have go : step s (.checkpoint player round) = { s with
      miners := put s.miners player { s.miners player with checkpoint := round }
      rounds := put s.rounds round { s.rounds round with lamports := (s.rounds round).lamports - due }
      paid := put s.paid round (put (s.paid round) player (due :: s.paid round player)) } := by
    simp only [step, checkpoint]
    rw [ite_eq_right waits, ite_eq_right (fun h => h rfl), ite_eq_right (by rw [here]; exact Bool.false_ne_true), ite_eq_right (by omega),
      ite_eq_right (by omega), mine]
  rw [go]
  simp only [put_same, empty]
  exact ⟨trivial, enough, trivial⟩

/-- What `collect_pays` calls due is the `payout` of `Rules.lean` when a square has won. -/
theorem due_is_payout (events : List Event) (round winner player : Nat)
    (drawn : ((run start events).rounds round).phase = .drawn winner) :
    let s := run start events
    (s.rounds round).owes (s.bets round player) = payout (s.players round) winner (s.bets round player) :=
  owes_drawn (run_inv start_inv events) drawn _

/-- **The sum is right at the end.** In a round with a winning square, all payments ever made and the fees are together
never more than what players put in. -/
theorem round_within_deposits (events : List Event) (round winner : Nat)
    (drawn : ((run start events).rounds round).phase = .drawn winner) :
    (run start events).paidOut round + roundFees ((run start events).players round) winner ≤
      deposited ((run start events).players round) := by
  have I := run_inv start_inv events
  refine Nat.le_trans (Nat.add_le_add_right ?_ _) (payouts_within_deposits _ (players_ok I round) winner)
  simp only [State.players, List.map_map]
  refine sum_le_sum _ fun m _ => ?_
  rcases I.paid round m with h | ⟨h, -⟩
  · simp [h]
  · rw [h, owes_drawn I drawn]; simp [State.players]

/-- **A full day to collect.** After a round has ended, nobody can close it for a day of slots, whatever is called. -/
theorem a_day_to_collect (before after : List Event) (ending : Event)
    (ends : ending = .refund ∨ ∃ winner, ending = .draw winner) :
    let s := run start before
    let t := run (step s ending) after
    t.slot < s.slot + oneDay → (t.rounds s.current).gone = false := by
  intro s t early
  have I : Inv t := run_inv (step_inv (run_inv start_inv before) ending) after
  have past : s.current < (step s ending).current ∧
      s.slot + oneDay ≤ ((step s ending).rounds s.current).closesAt := by
    rcases ends with rfl | ⟨w, rfl⟩
    · simp only [step, refund, put_same]; omega
    · simp only [step, draw, put_same]; omega
  have same : (t.rounds s.current).closesAt = ((step s ending).rounds s.current).closesAt :=
    closesAt_run after _ past.1
  cases h : (t.rounds s.current).gone
  · rfl
  · have := (I.shut _ h).2; omega

end Ore
