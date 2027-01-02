import Ore.Promises

/-!
# The way of the SOL through a round

`Rules.lean` has the formulas. Here is what happens around them: players put SOL on squares, the round is drawn, each
player collects, and a day later the round is closed. Every way to call these, in any order and by anybody, is a list
of `Event`s. A call that ORE refuses, or that does nothing there, leaves the state as it is.

Written from `process_deploy`, `process_reset`, `process_checkpoint` and `process_close` at the same commit.
-/
namespace Ore

/-- `ONE_DAY_SLOTS` -/
def oneDay : Nat := 288000

/-- The parts of a `Miner` account that decide who is paid. -/
structure Miner where
  /-- `round_id`: the last round they played -/
  round : Nat := 0
  /-- `checkpoint_id`: the last round they collected -/
  checkpoint : Nat := 0
  sol : Player := fun _ => 0

inductive Phase where
  | playing
  /-- with the winning square -/
  | drawn (winner : Nat)
  /-- there was no random number, so everybody gets everything back -/
  | refunded
deriving DecidableEq

/-- A `Round` account. -/
structure Round where
  sol : Nat → Nat := fun _ => 0
  /-- what the account holds beyond its rent -/
  lamports : Nat := 0
  phase : Phase := .playing
  closesAt : Nat := 0
  gone : Bool := false

structure State where
  slot : Nat
  /-- `board.round_id` -/
  current : Nat
  miners : Nat → Miner
  rounds : Nat → Round
  /-- who played round `k`. This and the next two are our notebook for the theorems: no rule reads them. -/
  who : Nat → List Nat
  /-- what player `m` put on the squares of round `k` -/
  bets : Nat → Nat → Player
  /-- every payment of round `k` to player `m` -/
  paid : Nat → Nat → List Nat

inductive Event where
  | wait (slots : Nat)
  /-- anybody can send SOL to an account -/
  | gift (round amount : Nat)
  | deploy (player : Nat) (mask : Nat → Bool) (amount : Nat)
  | draw (winner : Nat)
  | refund
  | checkpoint (player round : Nat)
  | close (round : Nat)

/-- `f` with another value at `a` -/
def put {α : Type} (f : Nat → α) (a : Nat) (b : α) : Nat → α := fun x => if x = a then b else f x

/-- `rewards_sol` of `process_checkpoint`, from the numbers in the two accounts. -/
def Round.owes (r : Round) (p : Player) : Nat :=
  match r.phase with
  | .playing => 0
  | .drawn w => overBoard fun i => share (p i) (returned (i == w) (r.sol i)) (r.sol i)
  | .refunded => overBoard p

/-- The two fees of `calculate_fees`, from the numbers in the account. -/
def Round.fees (r : Round) (w : Nat) : Nat := overBoard fun i => Ore.fees (i == w) (r.sol i)

/-- What a call puts on square `i`: nothing if the player is already there. -/
def added (base : Player) (mask : Nat → Bool) (amount i : Nat) : Nat :=
  if i < squares ∧ mask i = true ∧ base i = 0 then amount else 0

def deploy (s : State) (m : Nat) (mask : Nat → Bool) (amount : Nat) : State :=
  let me := s.miners m
  let r := s.rounds s.current
  let base : Player := if me.round = s.current then me.sol else fun _ => 0
  let more := added base mask amount
  if amount < minDeposit ∧ (List.range squares).any mask = true then s
  else if me.round ≠ s.current ∧ me.checkpoint ≠ me.round then s
  else { s with
    miners := put s.miners m { me with round := s.current, sol := fun i => base i + more i }
    rounds := put s.rounds s.current
      { r with sol := fun i => r.sol i + more i, lamports := r.lamports + overBoard more }
    who := put s.who s.current (if m ∈ s.who s.current then s.who s.current else m :: s.who s.current)
    bets := put s.bets s.current (put (s.bets s.current) m fun i => s.bets s.current m i + more i) }

def draw (s : State) (w : Nat) : State :=
  let r := s.rounds s.current
  { s with
    current := s.current + 1
    rounds := put s.rounds s.current
      { r with phase := .drawn w, lamports := r.lamports - r.fees w, closesAt := max r.closesAt (s.slot + oneDay) } }

def refund (s : State) : State :=
  let r := s.rounds s.current
  { s with
    current := s.current + 1
    rounds := put s.rounds s.current
      { r with phase := .refunded, sol := fun _ => 0, closesAt := max r.closesAt (s.slot + oneDay) } }

def checkpoint (s : State) (m k : Nat) : State :=
  let me := s.miners m
  let r := s.rounds k
  let done := put s.miners m { me with checkpoint := me.round }
  if me.checkpoint = me.round then s
  else if k ≠ me.round then s
  else if r.gone = true then { s with miners := done }
  else if k = s.current then s
  else if r.closesAt ≤ s.slot then { s with miners := done }
  else { s with
    miners := done
    rounds := put s.rounds k { r with lamports := r.lamports - r.owes me.sol }
    paid := put s.paid k (put (s.paid k) m (r.owes me.sol :: s.paid k m)) }

def close (s : State) (k : Nat) : State :=
  let r := s.rounds k
  if k < s.current ∧ r.closesAt < s.slot ∧ r.gone = false then
    { s with rounds := put s.rounds k { r with lamports := 0, gone := true } }
  else s

def step (s : State) : Event → State
  | .wait n => { s with slot := s.slot + n }
  | .gift k a => { s with rounds := put s.rounds k { s.rounds k with lamports := (s.rounds k).lamports + a } }
  | .deploy m mask a => deploy s m mask a
  | .draw w => draw s w
  | .refund => refund s
  | .checkpoint m k => checkpoint s m k
  | .close k => close s k

def run (s : State) (events : List Event) : State := events.foldl step s

/-- Nobody has played yet. Round 0 is over, as a new player's account says that they have collected it. -/
def start : State where
  slot := 1
  current := 1
  miners := fun _ => {}
  rounds := fun k => if k = 0 then { phase := .refunded, gone := true } else {}
  who := fun _ => []
  bets := fun _ _ _ => 0
  paid := fun _ _ => []

/-- Player `m` played round `k` and hasn't collected it. -/
def State.waits (s : State) (k m : Nat) : Bool :=
  decide ((s.miners m).round = k) && decide ((s.miners m).checkpoint ≠ k)

/-- What round `k` still has to pay. -/
def State.owed (s : State) (k : Nat) : Nat :=
  ((s.who k).map fun m => if s.waits k m = true then (s.rounds k).owes (s.bets k m) else 0).sum

/-- What everybody put into round `k`. -/
def State.players (s : State) (k : Nat) : List Player := (s.who k).map (s.bets k)

/-- All payments of round `k`. -/
def State.paidOut (s : State) (k : Nat) : Nat := ((s.who k).map fun m => (s.paid k m).sum).sum

end Ore
