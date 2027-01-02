import Ore.Promises

/-! ## The same formulas in 64-bit numbers

The chain doesn't count in natural numbers. Here are the lines of `calculate_fees` and `process_checkpoint` with Rust's
`u64` and `u128`, where a result that is too big is cut off. As long as all deposits of a round together fit in a `u64`,
nothing is cut off, and every number is the one of `Rules.lean`. -/
namespace Ore

/-- `saturating_sub` -/
def satSub (a b : UInt64) : UInt64 := if a ≤ b then 0 else a - b

/-- `.max(1)` -/
def atLeastOne (a : UInt64) : UInt64 := if a < 1 then 1 else a

/-- `let sq_admin = (sq_total / 100).max(1);` -/
def adminFee64 (t : UInt64) : UInt64 := atLeastOne (t / 100)

/-- `let sq_protocol = ((sq_total.saturating_sub(sq_admin)) / 10).max(1);` -/
def protocolFee64 (t : UInt64) : UInt64 := atLeastOne (satSub t (adminFee64 t) / 10)

/-- `let sq_returned = ...;` on the winning square and on the others -/
def returned64 (won : Bool) (t : UInt64) : UInt64 :=
  if won then satSub t (adminFee64 t) else satSub t (adminFee64 t + protocolFee64 t)

/-- `(amount as u128 * pot as u128 / total as u128) as u64` -/
def share64 (amount pot total : UInt64) : UInt64 :=
  UInt64.ofNat (BitVec.ofNat 128 amount.toNat * BitVec.ofNat 128 pot.toNat / BitVec.ofNat 128 total.toNat).toNat

/-- The loop of `process_checkpoint` over the squares: `rewards_sol += ...`, and nothing for a square without a deposit
of this player. -/
def payout64 (sol : Nat → UInt64) (winner : Nat) (p : Nat → UInt64) : UInt64 :=
  (List.range squares).foldl (fun sum i =>
    if p i = 0 then sum else sum + share64 (p i) (returned64 (i == winner) (sol i)) (sol i)) 0

/-- The loop of `calculate_fees`: the two fees, each added up over the squares that have deposits. -/
def adminTotal64 (sol : Nat → UInt64) : UInt64 :=
  (List.range squares).foldl (fun sum i => if sol i = 0 then sum else sum + adminFee64 (sol i)) 0

/-- `if i != winning_square { protocol_fee += ... }` -/
def protocolTotal64 (sol : Nat → UInt64) (winner : Nat) : UInt64 :=
  (List.range squares).foldl (fun sum i =>
    if sol i = 0 then sum else if i == winner then sum else sum + protocolFee64 (sol i)) 0

theorem satSub_toNat (a b : UInt64) : (satSub a b).toNat = a.toNat - b.toNat := by
  unfold satSub
  split
  · rename_i h
    have := UInt64.le_iff_toNat_le.mp h
    simp only [UInt64.toNat_zero]
    omega
  · rename_i h
    have := mt UInt64.le_iff_toNat_le.mpr h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))

theorem atLeastOne_toNat (a : UInt64) : (atLeastOne a).toNat = max a.toNat 1 := by
  unfold atLeastOne
  split
  · rename_i h
    have := UInt64.lt_iff_toNat_lt.mp h
    simp only [UInt64.toNat_one] at *
    omega
  · rename_i h
    have := mt UInt64.lt_iff_toNat_lt.mpr h
    simp only [UInt64.toNat_one] at *
    omega

theorem adminFee64_toNat (t : UInt64) : (adminFee64 t).toNat = adminFee t.toNat := by
  rw [adminFee64, atLeastOne_toNat, UInt64.toNat_div]
  rfl

theorem protocolFee64_toNat (t : UInt64) : (protocolFee64 t).toNat = protocolFee t.toNat := by
  rw [protocolFee64, atLeastOne_toNat, UInt64.toNat_div, satSub_toNat, adminFee64_toNat]
  rfl

/-- The fees and the returned part of a square are those of the rules. -/
theorem returned64_toNat (won : Bool) (t : UInt64) (some : t ≠ 0) :
    (returned64 won t).toNat = returned won t.toNat := by
  have big := t.toNat_lt
  have pos : t.toNat ≠ 0 := fun h => some (UInt64.toNat_inj.mp (by simpa using h))
  cases won
  · simp only [returned64, returned, fees, pos, Bool.false_eq_true, ite_false, satSub_toNat, UInt64.toNat_add,
      adminFee64_toNat, protocolFee64_toNat]
    simp only [adminFee, protocolFee]
    omega
  · simp only [returned64, returned, fees, pos, ite_true, ite_false, satSub_toNat, adminFee64_toNat]

/-- A share fits whenever the player's amount isn't more than the total of the square. -/
theorem share64_toNat (amount pot total : UInt64) (part : amount.toNat ≤ total.toNat) :
    (share64 amount pot total).toNat = share amount.toNat pot.toNat total.toNat := by
  have h1 := amount.toNat_lt
  have h2 := pot.toNat_lt
  have h3 := total.toNat_lt
  have product : amount.toNat * pot.toNat < 2 ^ 128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' h1 h2) (by decide)
  have small : share amount.toNat pot.toNat total.toNat ≤ pot.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ part)
  simp only [share64, BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (by decide : 2 ^ 64 ≤ 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h2 (by decide : 2 ^ 64 ≤ 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h3 (by decide : 2 ^ 64 ≤ 2 ^ 128)), Nat.mod_eq_of_lt product,
    UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small h2)

theorem foldl_toNat (f : Nat → UInt64 → UInt64) (g : Nat → Nat)
    (step : ∀ i s, s.toNat + g i < 2 ^ 64 → (f i s).toNat = s.toNat + g i) :
    ∀ (l : List Nat) (s : UInt64), s.toNat + (l.map g).sum < 2 ^ 64 →
      (l.foldl (fun s i => f i s) s).toNat = s.toNat + (l.map g).sum
  | [], _, _ => by simp
  | i :: l, s, h => by
    simp only [List.map_cons, List.sum_cons] at h
    have one := step i s (by omega)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_toNat f g step l _ (by omega), one]
    omega

/-- **The program's number is the one of the rules.** For a round whose deposits together fit in a `u64`, the loop of
`process_checkpoint` gives each player exactly `payout`. -/
theorem payout64_exact (players : List Player) (sol : Nat → UInt64) (winner : Nat) (p : Nat → UInt64)
    (mine : (fun i => (p i).toNat) ∈ players) (totals : ∀ i, (sol i).toNat = onSquare players i)
    (fits : deposited players < 2 ^ 64) :
    (payout64 sol winner p).toNat = payout players winner fun i => (p i).toNat := by
  have part : ∀ i, (p i).toNat ≤ onSquare players i := fun i => le_sum_of_mem (fun q : Player => q i) mine
  have bound : payout players winner (fun i => (p i).toNat) ≤ deposited players := by
    refine sum_le_sum _ fun i _ => ?_
    exact Nat.le_trans (back_at_most players (i == winner) (fun i => (p i).toNat) i) (part i)
  have := foldl_toNat
    (fun i sum => if p i = 0 then sum else sum + share64 (p i) (returned64 (i == winner) (sol i)) (sol i))
    (fun i => share (p i).toNat (returned (i == winner) (onSquare players i)) (onSquare players i))
    (fun i s h => by
      by_cases zero : p i = 0
      · simp [zero, share]
      · have some : sol i ≠ 0 := by
          intro none
          have a := part i
          rw [← totals i, none] at a
          exact zero (UInt64.toNat_inj.mp (by simpa using a))
        have eq := share64_toNat (p i) (returned64 (i == winner) (sol i)) (sol i) (totals i ▸ part i)
        rw [returned64_toNat _ _ some, totals i] at eq
        simp only [zero, ite_false, UInt64.toNat_add, eq]
        exact Nat.mod_eq_of_lt h)
    (List.range squares) 0 (by
      simp only [UInt64.toNat_zero, Nat.zero_add]
      exact Nat.lt_of_le_of_lt bound fits)
  simpa only [payout64, payout, overBoard, UInt64.toNat_zero, Nat.zero_add] using this

/-- **The fees too.** The two fees that `process_reset` sends away are together `roundFees`. -/
theorem fees64_exact (players : List Player) (ok : Allowed players) (sol : Nat → UInt64) (winner : Nat)
    (totals : ∀ i, (sol i).toNat = onSquare players i) (fits : deposited players < 2 ^ 64) :
    (adminTotal64 sol).toNat + (protocolTotal64 sol winner).toNat = roundFees players winner := by
  let a := fun i => if onSquare players i = 0 then 0 else adminFee (onSquare players i)
  let b := fun i => if onSquare players i = 0 then 0 else if i == winner then 0 else protocolFee (onSquare players i)
  have both : overBoard a + overBoard b = roundFees players winner := by
    unfold overBoard roundFees
    rw [← sum_add]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [a, b, fees]
    split
    · rfl
    · split <;> rfl
  have bound : roundFees players winner ≤ deposited players :=
    sum_le_sum _ fun i _ => fees_le (onSquare_ok ok i)
  have zero : ∀ i, sol i = 0 ↔ onSquare players i = 0 := fun i => by
    rw [← totals i]
    exact ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.mp (by simpa using h)⟩
  have one := foldl_toNat (fun i sum => if sol i = 0 then sum else sum + adminFee64 (sol i)) a
    (fun i s h => by
      simp only [a, zero i] at h ⊢
      split
      · rfl
      · rename_i n
        simp only [n, ite_false] at h
        rw [UInt64.toNat_add, adminFee64_toNat, totals i]
        exact Nat.mod_eq_of_lt h)
    (List.range squares) 0 (by
      simp only [UInt64.toNat_zero, Nat.zero_add]
      change overBoard a < _
      omega)
  have two := foldl_toNat (fun i sum =>
      if sol i = 0 then sum else if i == winner then sum else sum + protocolFee64 (sol i)) b
    (fun i s h => by
      simp only [b, zero i] at h ⊢
      split
      · rfl
      · rename_i n
        simp only [n, ite_false] at h
        split
        · rfl
        · rename_i w
          simp only [w] at h
          rw [UInt64.toNat_add, protocolFee64_toNat, totals i]
          exact Nat.mod_eq_of_lt h)
    (List.range squares) 0 (by
      simp only [UInt64.toNat_zero, Nat.zero_add]
      change overBoard b < _
      omega)
  simp only [UInt64.toNat_zero, Nat.zero_add] at one two
  rw [adminTotal64, protocolTotal64, one, two]
  exact both

end Ore
