/-
  Should a launchpad coin move to an outside pool? What is kept, and what is lost.

  The curve is the one of experiment 001: `v0` SOL and `f` coins in its formula are numbers, not money.
  So with the formula at `vSol` and `vTok`, the curve really holds `vSol - v0` SOL and `vTok - f` coins.
  The move puts all of both into a pool with the usual `x * y = k` formula. Nobody can take its liquidity out.
  Fees are left out on both sides.
-/
namespace Graduation

/-- What `c` coins are worth in a formula that stands at `sol` and `tok`. -/
def solFor (sol tok c : Nat) : Nat := c * sol / (tok + c)

/-- The curve at the moment of the move. `all` is the supply: every coin is in the vault or with a holder. -/
structure Curve where
  v0 : Nat
  f : Nat
  vSol : Nat
  vTok : Nat
  all : Nat
  sold : v0 < vSol
  left : f < vTok
  within : vTok ≤ f + all

namespace Curve
variable (s : Curve)

/-- The SOL and the coins that the curve really holds, and that the pool starts with. -/
def sol : Nat := s.vSol - s.v0
def coins : Nat := s.vTok - s.f
/-- The coins in people's wallets. -/
def out : Nat := s.all - s.coins

theorem wallets : s.coins + s.out = s.all := by
  have := s.within; unfold out coins; omega

/-- The moment from which the pool does not start below the curve's price. -/
def Ready : Prop := s.v0 * s.vTok ≤ s.f * s.vSol

/-- **The price does not fall with the move** exactly when the curve is ready. (`sol / coins ≥ vSol / vTok`,
written without a division.) -/
theorem price_not_lower : s.vSol * s.coins ≤ s.sol * s.vTok ↔ s.Ready := by
  have h1 := s.sold; have h2 := s.left
  unfold Ready sol coins
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_comm s.f s.vSol]
  have a : s.vSol * s.f ≤ s.vSol * s.vTok := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
  have b : s.v0 * s.vTok ≤ s.vSol * s.vTok := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
  omega

/-- **Everybody can still sell.** For any amount, the pool pays less than it has, so it never runs dry. -/
theorem can_always_sell (c : Nat) : solFor s.sol s.coins c < s.sol := by
  have hs : 0 < s.sol := by have := s.sold; unfold sol; omega
  have hc : 0 < s.coins := by have := s.left; unfold coins; omega
  unfold solFor
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hs

/-- On the curve, the holders together get back all the SOL it took in. -/
theorem curve_pays_all (k : s.vSol * s.vTok = s.v0 * (s.f + s.all)) : solFor s.vSol s.vTok s.out = s.sol := by
  have h := s.within; have h1 := s.sold; have h2 := s.left
  have e : s.vTok + s.out = s.f + s.all := by have := s.wallets; unfold coins at this; omega
  unfold solFor sol
  rw [e]
  have pos : 0 < s.f + s.all := by omega
  apply Nat.div_eq_of_eq_mul_left pos
  have o : s.out = s.f + s.all - s.vTok := by omega
  rw [o, Nat.sub_mul, Nat.sub_mul, Nat.mul_comm s.vTok s.vSol, k, Nat.mul_comm (s.f + s.all) s.vSol]

/-- **In the pool they do not.** All together they get the share of the SOL that their coins are of the supply;
the rest stays in the pool for good. -/
theorem pool_keeps_a_part : solFor s.sol s.coins s.out = s.out * s.sol / s.all := by
  unfold solFor; rw [s.wallets]

/-- **A sale right after the move never brings more than the same sale on the curve**, when the move happens
at the moment the two prices are equal. -/
theorem pool_pays_no_more (now : s.v0 * s.vTok = s.f * s.vSol) (c : Nat) :
    solFor s.sol s.coins c ≤ solFor s.vSol s.vTok c := by
  have h1 := s.sold; have h2 := s.left
  unfold solFor
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hq : c * s.sol / (s.coins + c) * (s.coins + c) ≤ c * s.sol := Nat.div_mul_le_self ..
  have key : s.sol * (s.vTok + c) ≤ s.vSol * (s.coins + c) := by
    have a : s.vSol * s.f ≤ s.vSol * s.vTok := Nat.mul_le_mul_left _ (Nat.le_of_lt h2)
    have b : s.v0 * s.vTok ≤ s.vSol * s.vTok := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
    have d : s.v0 * c ≤ s.vSol * c := Nat.mul_le_mul_right _ (Nat.le_of_lt h1)
    unfold sol coins
    rw [Nat.mul_add, Nat.mul_add, Nat.sub_mul, Nat.sub_mul, Nat.mul_sub]
    rw [Nat.mul_comm s.f s.vSol] at now
    omega
  have pos : 0 < s.coins + c := by unfold coins; omega
  apply Nat.le_of_mul_le_mul_right (c := s.coins + c) _ pos
  calc c * s.sol / (s.coins + c) * (s.vTok + c) * (s.coins + c)
      = c * s.sol / (s.coins + c) * (s.coins + c) * (s.vTok + c) := by rw [Nat.mul_right_comm]
    _ ≤ c * s.sol * (s.vTok + c) := Nat.mul_le_mul_right _ hq
    _ = c * (s.sol * (s.vTok + c)) := Nat.mul_assoc ..
    _ ≤ c * (s.vSol * (s.coins + c)) := Nat.mul_le_mul_left _ key
    _ = c * s.vSol * (s.coins + c) := (Nat.mul_assoc ..).symm

end Curve

/-! ### The numbers of our launchpad (SOL in lamports, coins with 6 decimals) -/

/-- The curve of experiment 001 at the first moment it is ready. -/
def atTheMove : Curve where
  v0 := 30000000000
  f := 73000000000000
  vSol := 115016377631
  vTok := 279873185567305
  all := 1000000000000000
  sold := by decide
  left := by decide
  within := by decide

theorem is_ready : atTheMove.Ready := by unfold Curve.Ready; decide

/-- 85.016377631 SOL and 206,873,185.567305 coins go to the pool; 793,126,814.432695 coins are in wallets. -/
theorem moved : atTheMove.sol = 85016377631 ∧ atTheMove.coins = 206873185567305 ∧ atTheMove.out = 793126814432695 := by decide

/-- If everybody sold on the curve, they would get 85.016377630 SOL. -/
theorem all_on_the_curve : solFor atTheMove.vSol atTheMove.vTok atTheMove.out = 85016377630 := by decide

/-- If everybody sold in the pool, they would get 67.428768765 SOL. -/
theorem all_in_the_pool : solFor atTheMove.sol atTheMove.coins atTheMove.out = 67428768765 := by decide

end Graduation
