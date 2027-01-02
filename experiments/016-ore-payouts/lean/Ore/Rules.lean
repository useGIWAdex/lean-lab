/-
  016 · The payout formulas of ORE, a mining game on Solana, in natural numbers.

  Written from ORE's public code (regolith-labs/ore, commit bb6cad010572a99b411322a43b2a75c614d2339a):
  `calculate_fees` in api/src/state/round.rs, `process_checkpoint` in program/src/checkpoint.rs, `process_reset` in
  program/src/reset.rs and `process_deploy` in program/src/deploy.rs.
-/
namespace Ore

/-- The number of squares on the board. -/
def squares : Nat := 25

/-- `MIN_DEPLOY_LAMPORTS`: the smallest deposit on a square. -/
def minDeposit : Nat := 2

/-! ## SOL -/

/-- `(sq_total / 100).max(1)` -/
def adminFee (total : Nat) : Nat := max (total / 100) 1

/-- `((sq_total.saturating_sub(sq_admin)) / 10).max(1)`, only on a square that lost -/
def protocolFee (total : Nat) : Nat := max ((total - adminFee total) / 10) 1

/-- What is kept of a square. A square without deposits keeps nothing. -/
def fees (won : Bool) (total : Nat) : Nat :=
  if total = 0 then 0 else if won then adminFee total else adminFee total + protocolFee total

/-- `sq_returned`: what goes back to the players of a square. -/
def returned (won : Bool) (total : Nat) : Nat := total - fees won total

/-- `(amount * pot / total)`, rounded down: how ORE shares anything between the players of a square. -/
def share (amount pot total : Nat) : Nat := amount * pot / total

/-- What a player has put on each square (`miner.sol`). -/
abbrev Player := Nat → Nat

/-- What all players put on square `i` (`round.sol[i]`). -/
def onSquare (players : List Player) (i : Nat) : Nat := (players.map (· i)).sum

/-- A sum over the squares of the board. -/
def overBoard (f : Nat → Nat) : Nat := ((List.range squares).map f).sum

/-- `round.total_deployed()` -/
def deposited (players : List Player) : Nat := overBoard (onSquare players)

/-- `admin_fee + protocol_fee` of `calculate_fees`: what leaves the round in `process_reset`. -/
def roundFees (players : List Player) (winner : Nat) : Nat :=
  overBoard fun i => fees (i == winner) (onSquare players i)

/-- `rewards_sol` of `process_checkpoint`: what one player is paid. -/
def payout (players : List Player) (winner : Nat) (p : Player) : Nat :=
  overBoard fun i => share (p i) (returned (i == winner) (onSquare players i)) (onSquare players i)

/-- `process_deploy` refuses a deposit below the smallest one. -/
def Allowed (players : List Player) : Prop := ∀ p ∈ players, ∀ i, p i = 0 ∨ minDeposit ≤ p i

/-! ## ORE -/

/-- How `process_deploy` counts on one square: each deposit keeps the sum of those before it (`sol_cumulative`). -/
def stacked : Nat → List Nat → List (Nat × Nat)
  | _, [] => []
  | before, a :: rest => (before, a) :: stacked (before + a) rest

/-- The test for the top miner: the sample falls into the player's part. -/
def isTop (sample : Nat) (d : Nat × Nat) : Bool := decide (d.1 ≤ sample) && decide (sample < d.1 + d.2)

/-- `rewards_ore` of one player on the winning square. The motherlode is always shared, the reward of the round is
shared or goes to the top miner. -/
def oreOf (split : Bool) (reward motherlode sample total : Nat) (d : Nat × Nat) : Nat :=
  (if split then share d.2 reward total else if isTop sample d then reward else 0) + share d.2 motherlode total

/-- All ORE that the players of the winning square get. -/
def orePaid (split : Bool) (reward motherlode sample : Nat) (amounts : List Nat) : Nat :=
  ((stacked 0 amounts).map (oreOf split reward motherlode sample amounts.sum)).sum

end Ore
