import Ore.Rules

/-! The proofs. The sentences themselves are in `Promises.lean`. -/
namespace Ore

/-! ## Sums -/

theorem sum_le_sum {α : Type} {f g : α → Nat} : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl _
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (sum_le_sum l fun b hb => h b (by simp [hb]))

theorem sum_add {α : Type} (f g : α → Nat) : ∀ l : List α,
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_add f g l]; omega

theorem sum_zero {α : Type} : ∀ l : List α, (l.map fun _ => 0).sum = 0
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, sum_zero l]

/-- Counting by player or by square gives the same. -/
theorem sum_swap {α β : Type} (f : α → β → Nat) (m : List β) : ∀ l : List α,
    (l.map fun a => (m.map (f a)).sum).sum = (m.map fun b => (l.map fun a => f a b).sum).sum
  | [] => by simp only [List.map_nil, List.sum_nil, sum_zero]
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_swap f m l, sum_add]

theorem sum_sublist {α : Type} (f : α → Nat) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem le_sum_of_mem {α : Type} (f : α → Nat) : ∀ {l : List α} {a : α}, a ∈ l → f a ≤ (l.map f).sum
  | b :: l, a, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := le_sum_of_mem f h; omega

theorem sum_mul (k : Nat) : ∀ l : List Nat, (l.map (· * k)).sum = l.sum * k
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, sum_mul k l, Nat.add_mul]

/-! ## One square -/

theorem fees_le {won : Bool} {t : Nat} (h : t = 0 ∨ minDeposit ≤ t) : fees won t ≤ t := by
  simp only [fees, adminFee, protocolFee, minDeposit] at *
  split
  · omega
  · cases won
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]; omega

theorem square_exact {won : Bool} {t : Nat} (h : t = 0 ∨ minDeposit ≤ t) : returned won t + fees won t = t := by
  have := fees_le (won := won) h
  unfold returned
  omega

theorem share_mul_le (a pot t : Nat) : share a pot t * t ≤ a * pot := Nat.div_mul_le_self _ _

/-- The shares of a pot never add up to more than the pot. -/
theorem shares_mul_le (pot t : Nat) : ∀ l : List Nat, (l.map (share · pot t)).sum * t ≤ l.sum * pot
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.add_le_add (share_mul_le a pot t) (shares_mul_le pot t l)

theorem shares_le (pot : Nat) (l : List Nat) : (l.map (share · pot l.sum)).sum ≤ pot := by
  rcases Nat.eq_zero_or_pos l.sum with h | h
  · simp only [h, share, Nat.div_zero, sum_zero]; exact Nat.zero_le _
  · have := shares_mul_le pot l.sum l
    rw [Nat.mul_comm l.sum pot] at this
    exact Nat.le_of_mul_le_mul_right this h

/-- Rounding loses less than one unit for each deposit. -/
theorem shares_mul_ge (pot t : Nat) (h : 0 < t) : ∀ l : List Nat,
    l.sum * pot ≤ ((l.map (share · pot t)).sum + l.length) * t
  | [] => by simp
  | a :: l => by
    have ih := shares_mul_ge pot t h l
    have one : a * pot < (share a pot t + 1) * t := by
      have := Nat.lt_div_mul_add (a := a * pot) h
      simp only [share, Nat.add_mul, Nat.one_mul]
      exact this
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul] at *
    omega

theorem onSquare_ok {players : List Player} (ok : Allowed players) (i : Nat) :
    onSquare players i = 0 ∨ minDeposit ≤ onSquare players i := by
  by_cases h : ∃ p ∈ players, p i ≠ 0
  · obtain ⟨p, hp, hi⟩ := h
    have := le_sum_of_mem (fun q : Player => q i) hp
    have := (ok p hp i).resolve_left hi
    exact Or.inr (by unfold onSquare; omega)
  · refine Or.inl ?_
    have : players.map (· i) = players.map fun _ => 0 :=
      List.map_congr_left fun p hp => Classical.byContradiction fun c => h ⟨p, hp, c⟩
    rw [onSquare, this, sum_zero]

/-! ## The round -/

theorem paid_on_square (players : List Player) (pot i : Nat) :
    (players.map fun p => share (p i) pot (onSquare players i)).sum ≤ pot := by
  have := shares_le pot (players.map (· i))
  simpa only [List.map_map, Function.comp_def, onSquare] using this

theorem paid_le (players : List Player) (winner : Nat) :
    (players.map (payout players winner)).sum ≤
      overBoard fun i => returned (i == winner) (onSquare players i) := by
  unfold payout overBoard
  rw [sum_swap (fun (p : Player) i =>
    share (p i) (returned (i == winner) (onSquare players i)) (onSquare players i)) (List.range squares) players]
  exact sum_le_sum _ fun i _ => paid_on_square players _ i

theorem board_exact {players : List Player} (ok : Allowed players) (winner : Nat) :
    (overBoard fun i => returned (i == winner) (onSquare players i)) + roundFees players winner =
      deposited players := by
  unfold roundFees deposited overBoard
  rw [← sum_add]
  exact congrArg _ (List.map_congr_left fun i _ => square_exact (onSquare_ok ok i))

/-! ## The top miner -/

theorem top_none {sample : Nat} : ∀ {l : List Nat} {before : Nat}, sample < before →
    ∀ reward, ((stacked before l).map fun d => if isTop sample d then reward else 0).sum = 0
  | [], _, _, _ => rfl
  | a :: l, before, h, reward => by
    have rest := top_none (l := l) (show sample < before + a by omega) reward
    have no : isTop sample (before, a) = false := by simp [isTop]; omega
    simp only [stacked, List.map_cons, List.sum_cons, no, rest, Bool.false_eq_true, ite_false]

theorem top_one {sample : Nat} : ∀ {l : List Nat} {before : Nat}, before ≤ sample → sample < before + l.sum →
    ∀ reward, ((stacked before l).map fun d => if isTop sample d then reward else 0).sum = reward
  | [], before, lo, hi, _ => by simp at hi; omega
  | a :: l, before, lo, hi, reward => by
    simp only [List.sum_cons] at hi
    simp only [stacked, List.map_cons, List.sum_cons]
    by_cases h : sample < before + a
    · have yes : isTop sample (before, a) = true := by simp [isTop]; omega
      simp only [yes, ite_true, top_none h reward, Nat.add_zero]
    · have no : isTop sample (before, a) = false := by simp [isTop]; omega
      have := top_one (l := l) (show before + a ≤ sample by omega) (by omega) reward
      simp only [no, this, Bool.false_eq_true, ite_false, Nat.zero_add]

theorem stacked_share (pot t : Nat) : ∀ (l : List Nat) (before : Nat),
    ((stacked before l).map fun d => share d.2 pot t) = l.map (share · pot t)
  | [], _ => rfl
  | _ :: l, _ => by simp only [stacked, List.map_cons, stacked_share pot t l]

theorem orePaid_eq (split : Bool) (reward motherlode sample : Nat) (l : List Nat) :
    orePaid split reward motherlode sample l =
      (if split then (l.map (share · reward l.sum)).sum
        else ((stacked 0 l).map fun d => if isTop sample d then reward else 0).sum) +
      (l.map (share · motherlode l.sum)).sum := by
  unfold orePaid oreOf
  rw [sum_add, stacked_share]
  cases split
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, stacked_share]

end Ore
