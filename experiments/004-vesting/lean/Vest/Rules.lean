/- The rule, in plain numbers. Nothing here knows about the network. -/
namespace Vest.Rules

/-- What has come free at `now` of `total` tokens that open evenly from `start` to `stop`. Parts of the smallest unit
stay locked, and subtraction stops at 0, so before `start` the answer is 0. -/
def unlocked (start stop total now : Nat) : Nat := total * (min now stop - start) / (stop - start)

variable {start stop total : Nat}

theorem nothing_before {now : Nat} (h : now ≤ start) : unlocked start stop total now = 0 := by
  unfold unlocked
  rw [show min now stop - start = 0 by omega, Nat.mul_zero, Nat.zero_div]

theorem more_with_time {a b : Nat} (h : a ≤ b) : unlocked start stop total a ≤ unlocked start stop total b :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

theorem never_more_than_total {now : Nat} : unlocked start stop total now ≤ total := by
  unfold unlocked
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_comm (stop - start)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem all_at_the_end {now : Nat} (real : start < stop) (h : stop ≤ now) : unlocked start stop total now = total := by
  unfold unlocked
  rw [show min now stop = stop by omega]
  exact Nat.mul_div_cancel _ (by omega)

/-- In between it is the even share: at most one unit less than the exact fraction. -/
theorem even_share {now : Nat} (real : start < stop) (h₂ : now ≤ stop) :
    unlocked start stop total now * (stop - start) ≤ total * (now - start) ∧
    total * (now - start) < (unlocked start stop total now + 1) * (stop - start) := by
  unfold unlocked
  rw [show min now stop = now by omega]
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  rw [Nat.mul_comm _ (stop - start)]
  exact Nat.lt_mul_div_succ _ (by omega)

end Vest.Rules
