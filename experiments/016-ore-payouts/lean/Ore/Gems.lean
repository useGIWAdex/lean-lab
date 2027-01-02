import Ore.FlowProofs

/-!
# The ORE that a player mines

`Flow.lean` has the SOL. Here is the ORE: a round mints it to ORE's treasury, a player collects their part of it as
"unrefined", and a tenth of what somebody takes out goes to those who still wait, as "refined".

Written from `process_reset`, `process_checkpoint`, `process_claim_ore`, `process_bury`, and `claim_ore` and
`update_rewards` in api/src/state/miner.rs at the same commit.
-/
namespace Ore

/-- One, in numbers with 48 bits after the point (`Numeric` of the crate steel 4.0.9). -/
def unit : Nat := 2 ^ 48

/-- `DENOMINATOR_BPS`: all of it -/
def whole : Nat := 10000

/-- The three numbers of a `Miner` account that say how much ORE it has. -/
structure Wallet where
  refined : Nat := 0
  unrefined : Nat := 0
  /-- `rewards_factor`: up to where it has its part of the fees -/
  factor : Nat := 0

/-- What a round gives to its winning square. -/
structure Prize where
  split : Bool := false
  reward : Nat := 0
  motherlode : Nat := 0
  /-- `top_miner_sample` -/
  sample : Nat := 0

structure Mine where
  /-- the SOL side, with the rounds and who played them -/
  game : State
  /-- `sol_cumulative`: what lay on a square before this player's deposit. It counts only where they have one. -/
  before : Nat → Nat → Player
  prize : Nat → Prize
  wallet : Nat → Wallet
  motherlode : Nat
  totalRefined : Nat
  totalUnrefined : Nat
  factor : Nat
  /-- the ORE on the treasury's token account -/
  tokens : Nat
  /-- who has ever collected. A notebook for the theorems: no rule reads it. -/
  all : List Nat

inductive Dig where
  /-- a call of `Flow.lean`. A draw is the next one instead. -/
  | play (event : Event)
  | draw (winner : Nat) (split hit : Bool) (random reward motherlode : Nat)
  /-- take out `bps` ten-thousandths -/
  | claim (player bps : Nat)
  /-- anybody can send ORE to the treasury -/
  | donate (amount : Nat)
  /-- ORE comes in, a tenth goes to the stakers and the rest is burned -/
  | bury (amount : Nat)

/-- `update_rewards`: a player gets their part of the fees since the last time, rounded down. -/
def Wallet.refresh (w : Wallet) (factor : Nat) : Wallet :=
  { w with refined := w.refined + (factor - w.factor) * w.unrefined / unit, factor }

/-- `rewards_ore` of `process_checkpoint`. -/
def gemOf (r : Round) (z : Prize) (before p : Player) : Nat :=
  match r.phase with
  | .drawn w => oreOf z.split z.reward z.motherlode z.sample (r.sol w) (before w, p w)
  | _ => 0

/-- The call gets to the line that pays. -/
def pays (s : State) (m k : Nat) : Prop :=
  (s.miners m).checkpoint ≠ (s.miners m).round ∧ k = (s.miners m).round ∧ (s.rounds k).gone = false ∧
    k ≠ s.current ∧ s.slot < (s.rounds k).closesAt

instance (s : State) (m k : Nat) : Decidable (pays s m k) := by unfold pays; infer_instance

def collect (s : Mine) (m k : Nat) : Mine :=
  if pays s.game m k then
    let gem := gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.miners m).sol
    let w := (s.wallet m).refresh s.factor
    { s with
      game := checkpoint s.game m k
      wallet := put s.wallet m { w with unrefined := w.unrefined + gem }
      totalUnrefined := s.totalUnrefined + gem
      all := if m ∈ s.all then s.all else m :: s.all }
  else { s with game := checkpoint s.game m k }

def drawOre (s : Mine) (w : Nat) (split hit : Bool) (random reward motherlode : Nat) : Mine :=
  let k := s.game.current
  let on := (s.game.rounds k).sol w
  { s with
    game := Ore.draw s.game w
    prize := put s.prize k
      { split, reward, motherlode := if hit then s.motherlode else 0, sample := if on = 0 then 0 else random % on }
    motherlode := (if hit then 0 else s.motherlode) + motherlode
    tokens := s.tokens + (reward + motherlode) }

/-- `claim_ore`, and the payment after it. Two products have to fit in 64 bits, or the call fails. -/
def claim (s : Mine) (m bps : Nat) : Mine :=
  let w := (s.wallet m).refresh s.factor
  let part := min bps whole
  if 2 ^ 64 ≤ w.refined * part ∨ 2 ^ 64 ≤ w.unrefined * part then s
  else
    let refined := w.refined * part / whole
    let unrefined := w.unrefined * part / whole
    let rest := s.totalUnrefined - unrefined
    let fee := if 0 < unrefined ∧ 0 < rest then max 1 (unrefined / 10) else 0
    { s with
      wallet := put s.wallet m { w with refined := w.refined - refined, unrefined := w.unrefined - unrefined }
      totalRefined := s.totalRefined - refined + fee
      totalUnrefined := rest
      factor := s.factor + fee * unit / rest
      tokens := s.tokens - (refined + unrefined - fee) }

def dig (s : Mine) : Dig → Mine
  | .play (.draw _) => s
  | .play (.checkpoint m k) => collect s m k
  | .play (.deploy m mask amount) =>
    let k := s.game.current
    let mine : Player := if (s.game.miners m).round = k then (s.game.miners m).sol else fun _ => 0
    { s with
      game := deploy s.game m mask amount
      before := put s.before k (put (s.before k) m fun i =>
        if mine i = 0 then (s.game.rounds k).sol i else s.before k m i) }
  | .play e => { s with game := step s.game e }
  | .draw w split hit random reward motherlode => drawOre s w split hit random reward motherlode
  | .claim m bps => claim s m bps
  | .donate a => { s with tokens := s.tokens + a }
  | .bury a => { s with tokens := s.tokens + a - a / 10 - (a - a / 10) }

def digAll (s : Mine) (events : List Dig) : Mine := events.foldl dig s

/-- Nothing is mined yet. -/
def open_ : Mine where
  game := start
  before := fun _ _ _ => 0
  prize := fun _ => {}
  wallet := fun _ => {}
  motherlode := 0
  totalRefined := 0
  totalUnrefined := 0
  factor := 0
  tokens := 0
  all := []

/-- What round `k` still has to give to player `m`. -/
def Mine.gem (s : Mine) (k m : Nat) : Nat :=
  if s.game.waits k m = true then gemOf (s.game.rounds k) (s.prize k) (s.before k m) (s.game.bets k m) else 0

/-- What round `k` still has to give, until it is closed. -/
def Mine.uncollected (s : Mine) (k : Nat) : Nat :=
  if (s.game.rounds k).gone = true then 0 else ((s.game.who k).map (s.gem k)).sum

/-- What all rounds that have ended still have to give. -/
def Mine.toCome (s : Mine) : Nat := ((List.range s.game.current).map s.uncollected).sum

/-- The refined ORE of a player, with their part of the fees up to now. -/
def Mine.refined (s : Mine) (m : Nat) : Nat := ((s.wallet m).refresh s.factor).refined

def Mine.unrefined (s : Mine) (m : Nat) : Nat := (s.wallet m).unrefined

end Ore
