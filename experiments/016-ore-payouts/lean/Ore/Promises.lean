import Ore.Proofs

/-! ## What we prove about ORE's payout formulas

Each theorem is for every number of players, every amount and every winning square. -/
namespace Ore

/-- **Payouts stay within deposits.** What all players are paid and what is kept as fees is never more than what was
put in. -/
theorem payouts_within_deposits (players : List Player) (ok : Allowed players) (winner : Nat) :
    (players.map (payout players winner)).sum + roundFees players winner ≤ deposited players := by
  have := paid_le players winner
  have := board_exact ok winner
  omega

/-- **The last one is paid too.** The fees leave the round first. Whoever has collected by then, in any order, what is
left covers every player who hasn't. -/
theorem last_is_paid (players : List Player) (ok : Allowed players) (winner : Nat) (done : List Player) (next : Player)
    (some : (next :: done).Sublist players ∨ ∃ order, order.Perm players ∧ (next :: done).Sublist order) :
    payout players winner next ≤
      deposited players - roundFees players winner - (done.map (payout players winner)).sum := by
  have all := payouts_within_deposits players ok winner
  have part : ((next :: done).map (payout players winner)).sum ≤ (players.map (payout players winner)).sum := by
    rcases some with h | ⟨order, perm, h⟩
    · exact sum_sublist _ h
    · rw [← (perm.map _).sum_nat]
      exact sum_sublist _ h
  simp only [List.map_cons, List.sum_cons] at part
  omega

/-- **Rounding never overpays.** A share is never more than the exact part. -/
theorem share_rounds_down (amount pot total : Nat) : share amount pot total * total ≤ amount * pot :=
  share_mul_le amount pot total

/-- **Little is lost.** On each square less than one lamport for each player stays behind through rounding. -/
theorem little_is_lost (players : List Player) (pot i : Nat) (some : 0 < onSquare players i) :
    pot ≤ (players.map fun p => share (p i) pot (onSquare players i)).sum + players.length := by
  have := shares_mul_ge pot (onSquare players i) some (players.map (· i))
  simp only [List.map_map, Function.comp_def, List.length_map] at this
  change onSquare players i * pot ≤ _ at this
  rw [Nat.mul_comm (onSquare players i) pot] at this
  exact Nat.le_of_mul_le_mul_right this some

/-- **Nobody gains SOL on a square.** A player gets back at most what they put there. -/
theorem back_at_most (players : List Player) (won : Bool) (p : Player) (i : Nat) :
    share (p i) (returned won (onSquare players i)) (onSquare players i) ≤ p i := by
  rcases Nat.eq_zero_or_pos (onSquare players i) with h | h
  · simp only [share, h, Nat.div_zero, Nat.zero_le]
  · exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (onSquare players i)]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- **Shared ORE stays within the round.** However the reward is given out, the players get at most the reward and the
motherlode of the round. -/
theorem ore_within_round (split : Bool) (reward motherlode sample : Nat) (amounts : List Nat)
    (inside : sample < amounts.sum) : orePaid split reward motherlode sample amounts ≤ reward + motherlode := by
  rw [orePaid_eq]
  have lode := shares_le motherlode amounts
  cases split
  · have := top_one (l := amounts) (Nat.zero_le sample) (by omega) reward
    simp only [Bool.false_eq_true, ite_false, this]
    omega
  · have := shares_le reward amounts
    simp only [ite_true]
    omega

/-- **Exactly one top miner.** When the reward isn't shared, one player gets all of it: never nobody, never two. -/
theorem one_top_miner (reward sample : Nat) (amounts : List Nat) (inside : sample < amounts.sum) :
    orePaid false reward 0 sample amounts = reward := by
  rw [orePaid_eq]
  have := top_one (l := amounts) (Nat.zero_le sample) (by omega) reward
  simp only [Bool.false_eq_true, ite_false, this, share, Nat.mul_zero, Nat.zero_div, sum_zero, Nat.add_zero]

/-- **Why the smallest deposit is two lamports.** One lamport on a square that lost costs two lamports of fees. ORE's
own test checks this too. -/
theorem one_lamport_is_too_little : fees false 1 = 2 := by decide

end Ore
