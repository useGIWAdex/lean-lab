/-
  From the curve to the pool: what a holder gains or loses when a coin moves.

  The curve is the one of experiment 001. Its formula starts at 30 SOL against 1,073,000,000 coins. Both are numbers and
  not money, so the curve really holds 30 SOL and 73,000,000 coins less than its formula says. All of that goes into the
  pool. Fees are left out here: they are the same 1 % on both sides.
-/
import Pool.Rules
namespace Pool.Bridge
open Pool.Rules

def V0 : Nat := 30000000000
def T0 : Nat := 1073000000000000
/-- The coins in the curve's formula that are not in its vault. -/
def GAP : Nat := T0 - SUPPLY

/-- The numbers of a curve that is ready to move. All four hold for every state of 001 (`Good` there), except that
`some_` leaves out the two ends: nothing sold yet, and everything sold. -/
structure Curve (vSol vTok : Nat) : Prop where
  low : V0 < vSol
  some_ : GAP < vTok ∧ vTok < T0
  product : V0 * T0 ≤ vSol * vTok

/-- Coins in people's wallets, and what goes into the pool. -/
def wallets (vTok : Nat) : Nat := T0 - vTok
def poolSol (vSol : Nat) : Nat := vSol - V0
def poolTok (vTok : Nat) : Nat := vTok - GAP

/-- The pool's price is the curve's price or higher. -/
def PriceKept (vSol vTok : Nat) : Prop := V0 * vTok ≤ GAP * vSol
/-- The pool's price is the curve's price or lower. -/
def PriceNotRaised (vSol vTok : Nat) : Prop := GAP * vSol ≤ V0 * vTok

/-- A pool can open with what such a curve holds. So everything in `Rules` holds for it from then on. -/
theorem can_open {vSol vTok : Nat} (c : Curve vSol vTok) : Start (poolSol vSol) (poolTok vTok) := by
  have := c.low; have := c.some_
  have hT : T0 = 1073000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  unfold Start poolSol poolTok GAP at *
  omega

/-- For exact numbers: the pool pays at least the share `wallets / SUPPLY` of what the curve would. -/
theorem share {vSol vTok : Nat} (c : Curve vSol vTok) (p : PriceKept vSol vTok) {n : Nat} (h : n ≤ wallets vTok) :
    vSol * wallets vTok * (poolTok vTok + n) ≤ SUPPLY * poolSol vSol * (vTok + n) := by
  obtain ⟨low, ⟨s1, s2⟩, prod⟩ := c
  have hT : T0 = 1073000000000000 := rfl
  have hS : SUPPLY = 1000000000000000 := rfl
  have hG : GAP = 73000000000000 := rfl
  have eT : GAP + poolTok vTok = vTok := by unfold poolTok; omega
  have eS : V0 + poolSol vSol = vSol := by unfold poolSol; omega
  have eW : vTok + wallets vTok = T0 := by unfold wallets; omega
  unfold PriceKept at p
  generalize poolTok vTok = b at *
  generalize poolSol vSol = e at *
  generalize wallets vTok = w at *
  have wS : b + w = SUPPLY := by omega
  -- nothing sold: the price
  have at0 : vSol * b ≤ e * vTok := by
    have x1 : vSol * (GAP + b) = vSol * vTok := by rw [eT]
    have x2 : (V0 + e) * vTok = vSol * vTok := by rw [eS]
    rw [Nat.mul_add] at x1; rw [Nat.add_mul] at x2
    have := Nat.mul_comm GAP vSol
    omega
  -- everything sold: the product
  have at1 : vSol * w ≤ e * T0 := by
    have x1 : vSol * (vTok + w) = vSol * T0 := by rw [eW]
    have x2 : (V0 + e) * T0 = vSol * T0 := by rw [eS]
    rw [Nat.mul_add] at x1; rw [Nat.add_mul] at x2
    omega
  have f0 : vSol * w * b ≤ SUPPLY * e * vTok := by
    calc vSol * w * b = vSol * b * w := Nat.mul_right_comm ..
      _ ≤ e * vTok * SUPPLY := Nat.mul_le_mul at0 (by omega)
      _ = SUPPLY * e * vTok := by rw [Nat.mul_comm, Nat.mul_assoc]
  have f1 : vSol * w * (b + w) ≤ SUPPLY * e * (vTok + w) := by
    rw [wS, eW, Nat.mul_comm SUPPLY e, Nat.mul_right_comm e]
    exact Nat.mul_le_mul_right _ at1
  rcases Nat.le_total (vSol * w) (SUPPLY * e) with up | down
  · rw [Nat.mul_add, Nat.mul_add]; exact Nat.add_le_add f0 (Nat.mul_le_mul_right _ up)
  · obtain ⟨r, rfl⟩ : ∃ r, w = n + r := ⟨w - n, by omega⟩
    have d := Nat.mul_le_mul_right r down
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_add _ (b + n), Nat.mul_add _ (vTok + n)] at f1
    omega

/-- **How much a holder keeps.** If a coin moves when the pool's price is not below the curve's, then the first sale in
the pool, of any amount, brings at least the share `wallets / SUPPLY` of what it would have brought on the curve. (The
`+ 1` is one lamport of rounding.) -/
theorem first_sale_keeps {vSol vTok : Nat} (c : Curve vSol vTok) (p : PriceKept vSol vTok) {n : Nat} (h : n ≤ wallets vTok) :
    solFor vSol vTok n * wallets vTok ≤ (solFor (poolSol vSol) (poolTok vTok) n + 1) * SUPPLY := by
  have s := share c p h
  have o := can_open c
  have pos : 0 < poolTok vTok + n := by have := o.2.1; omega
  have pos' : 0 < vTok + n := by have := c.some_; omega
  have up : solFor vSol vTok n * (vTok + n) ≤ n * vSol := Nat.div_mul_le_self ..
  have lo : n * poolSol vSol ≤ (solFor (poolSol vSol) (poolTok vTok) n + 1) * (poolTok vTok + n) := by
    unfold solFor
    have := Nat.lt_div_mul_add (a := n * poolSol vSol) pos
    rw [Nat.add_mul, Nat.one_mul]; omega
  generalize solFor vSol vTok n = x at *
  generalize solFor (poolSol vSol) (poolTok vTok) n + 1 = y at *
  generalize wallets vTok = w at *
  generalize poolSol vSol = e at *
  generalize poolTok vTok + n = b at *
  generalize vTok + n = v at *
  refine Nat.le_of_mul_le_mul_right (c := v * b) ?_ (Nat.mul_pos pos' pos)
  calc x * w * (v * b) = x * v * (w * b) := by ac_rfl
    _ ≤ n * vSol * (w * b) := Nat.mul_le_mul_right _ up
    _ = n * (vSol * w * b) := by ac_rfl
    _ ≤ n * (SUPPLY * e * v) := Nat.mul_le_mul_left _ s
    _ = n * e * (SUPPLY * v) := by ac_rfl
    _ ≤ y * b * (SUPPLY * v) := Nat.mul_le_mul_right _ lo
    _ = y * SUPPLY * (v * b) := by ac_rfl

/-- **It is never more** if the move doesn't raise the price: no first sale in the pool brings more than on the curve. So
when the two prices meet, a real pool keeps every promise of `Rules`, but not the curve's "all SOL is there for the
holders". -/
theorem first_sale_no_more {vSol vTok : Nat} (c : Curve vSol vTok) (p : PriceNotRaised vSol vTok) (n : Nat) :
    solFor (poolSol vSol) (poolTok vTok) n ≤ solFor vSol vTok n := by
  have o := can_open c
  have pos : 0 < poolTok vTok + n := by have := o.2.1; omega
  have pos' : 0 < vTok + n := by have := c.some_; omega
  have low := c.low; have s1 := c.some_.1
  have eT : GAP + poolTok vTok = vTok := by unfold poolTok; omega
  have eS : V0 + poolSol vSol = vSol := by unfold poolSol; omega
  have key : poolSol vSol * (vTok + n) ≤ vSol * (poolTok vTok + n) := by
    unfold PriceNotRaised at p
    generalize poolTok vTok = b at *
    generalize poolSol vSol = e at *
    have x1 : vSol * (GAP + b) = vSol * vTok := by rw [eT]
    have x2 : (V0 + e) * vTok = vSol * vTok := by rw [eS]
    rw [Nat.mul_add] at x1; rw [Nat.add_mul] at x2
    have := Nat.mul_comm GAP vSol
    have := Nat.mul_le_mul_right n (show e ≤ vSol by omega)
    rw [Nat.mul_add, Nat.mul_add]; omega
  refine (Nat.le_div_iff_mul_le pos').mpr ?_
  have up : solFor (poolSol vSol) (poolTok vTok) n * (poolTok vTok + n) ≤ n * poolSol vSol := Nat.div_mul_le_self ..
  generalize solFor (poolSol vSol) (poolTok vTok) n = y at *
  generalize poolSol vSol = e at *
  generalize poolTok vTok + n = b at *
  generalize vTok + n = v at *
  refine Nat.le_of_mul_le_mul_right (c := b) ?_ pos
  calc y * v * b = y * b * v := Nat.mul_right_comm ..
    _ ≤ n * e * v := Nat.mul_le_mul_right _ up
    _ = n * (e * v) := Nat.mul_assoc ..
    _ ≤ n * (vSol * b) := Nat.mul_le_mul_left _ key
    _ = n * vSol * b := (Nat.mul_assoc ..).symm

/-- **The gap is real.** With our numbers, at the first moment when the pool's price is not below the curve's: 793,126,814
coins are in wallets and the curve holds 85.02 SOL. If everybody sells at once, the curve pays all of it but one
lamport, and the pool pays 67.43 SOL. -/
theorem everybody_at_once :
    let vTok := 279873185568035
    let vSol := V0 * T0 / vTok + 1
    Curve vSol vTok ∧ PriceKept vSol vTok ∧ solFor vSol vTok (wallets vTok) + 1 = poolSol vSol ∧
      solFor (poolSol vSol) (poolTok vTok) (wallets vTok) * 100 / poolSol vSol = 79 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try unfold PriceKept) <;> decide
end Pool.Bridge
