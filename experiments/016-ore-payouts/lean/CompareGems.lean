import Ore.Gems

/-! Reads the calls that ORE's own Rust code went through and keeps the same books with our definitions. -/
open Ore

/-- The same state, with its accounts written down. -/
def settled (s : Mine) : Mine :=
  let g := s.game
  let rounds := (Array.range 16).map fun k =>
    let r := g.rounds k
    let sol := (Array.range squares).map r.sol
    { r with sol := fun i => sol.getD i 0 }
  let miners := (Array.range 8).map fun m =>
    let p := g.miners m
    let sol := (Array.range squares).map p.sol
    { p with sol := fun i => sol.getD i 0 }
  let before := (Array.range 8).map fun m => (Array.range squares).map (s.before (g.miners m).round m)
  let at_ := (Array.range 8).map fun m => (g.miners m).round
  let prize := (Array.range 16).map s.prize
  let wallet := (Array.range 8).map s.wallet
  { s with
    game := { g with
      rounds := fun k => rounds.getD k {}, miners := fun m => miners.getD m {}
      who := fun _ => [], bets := fun _ _ _ => 0, paid := fun _ _ => [] }
    before := fun k m i => if at_.getD m 0 = k then (before.getD m #[]).getD i 0 else 0
    prize := fun k => prize.getD k {}
    wallet := fun m => wallet.getD m {}
    all := [] }

def numbers (s : String) : Array Nat := (s.splitOn " ").filterMap String.toNat? |>.toArray

def event (kind : String) (a : Array Nat) : IO Dig :=
  match kind with
  | "w" => pure (.play (.wait a[0]!))
  | "d" => pure (.play (.deploy a[0]! (fun i => a[1]!.testBit i) a[2]!))
  | "x" => pure (.draw a[0]! (a[1]! == 1) (a[2]! == 1) a[3]! a[4]! a[5]!)
  | "r" => pure (.play .refund)
  | "c" => pure (.play (.checkpoint a[0]! a[1]!))
  | "z" => pure (.play (.close a[0]!))
  | "k" => pure (.claim a[0]! a[1]!)
  | "o" => pure (.donate a[0]!)
  | "b" => pure (.bury a[0]!)
  | _ => throw (IO.userError s!"no such call: {kind}")

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let mut s := open_
  let mut n := 0
  let mut line := 0
  let mut count : Nat := 0
  let mut prizes := 0
  let mut fees := 0
  for l in lines do
    line := line + 1
    if l == "new" then s := open_; count := count + 1; continue
    let [call, after] := l.splitOn " | " | throw (IO.userError s!"line {line}")
    let a := numbers after
    let (k, m) := (a[0]!, a[1]!)
    let was := s
    s := settled (dig s (← event ((call.splitOn " ").head!) (numbers call)))
    let w := s.wallet m
    let stop {α : Type} (what : String) : IO α := throw (IO.userError s!"line {line}, {call}: our {what} isn't ORE's")
    if s.motherlode != a[2]! then stop "motherlode"
    if s.totalRefined != a[3]! || s.totalUnrefined != a[4]! then stop "book of the treasury"
    if s.factor != a[5]! then stop "factor"
    if s.tokens != a[6]! then stop "balance of the treasury"
    if w.refined != a[7]! || w.unrefined != a[8]! || w.factor != a[9]! then stop "wallet of the player"
    if (s.game.miners m).checkpoint != a[10]! then stop "record of the player"
    if s.totalUnrefined - was.totalUnrefined != a[11]! then stop "prize of the player"
    if (s.prize k).reward != a[12]! || (s.prize k).motherlode != a[13]! then stop "prize of the round"
    if (s.game.rounds k).gone != (a[14]! == 1) then stop "closing of the round"
    for i in List.range squares do
      let d := (s.game.miners m).sol i
      if d != a[15 + 2 * i]! then stop "deposit of the player"
      if d != 0 && s.before (s.game.miners m).round m i != a[16 + 2 * i]! then stop "place of a deposit"
    if a[11]! != 0 then prizes := prizes + 1
    if s.factor != was.factor then fees := fees + 1
    n := n + 1
  if prizes == 0 || fees == 0 then throw (IO.userError "nobody mined or paid a fee")
  IO.println s!"{count} games, {n} calls, {prizes} prizes, {fees} fees: every number in the books is the same as in ORE's code"
