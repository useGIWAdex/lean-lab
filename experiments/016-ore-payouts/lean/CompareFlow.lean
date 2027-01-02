import Ore.Flow

/-! Reads the calls that ORE's own Rust code went through and takes the same steps with our definitions. -/
open Ore

/-- The same state, with its accounts written down. -/
def settled (s : State) : State :=
  let rounds := (Array.range 16).map fun k =>
    let r := s.rounds k
    let sol := (Array.range squares).map r.sol
    { r with sol := fun i => sol.getD i 0 }
  let miners := (Array.range 8).map fun m =>
    let p := s.miners m
    let sol := (Array.range squares).map p.sol
    { p with sol := fun i => sol.getD i 0 }
  { s with rounds := fun k => rounds.getD k {}, miners := fun m => miners.getD m {}, who := fun _ => [], bets := fun _ _ _ => 0 }

def numbers (s : String) : Array Nat := (s.splitOn " ").filterMap String.toNat? |>.toArray

def event (kind : String) (a : Array Nat) : IO Event :=
  match kind with
  | "w" => pure (.wait a[0]!)
  | "g" => pure (.gift a[0]! a[1]!)
  | "d" => pure (.deploy a[0]! (fun i => a[1]!.testBit i) a[2]!)
  | "x" => pure (.draw a[0]!)
  | "r" => pure .refund
  | "c" => pure (.checkpoint a[0]! a[1]!)
  | "z" => pure (.close a[0]!)
  | _ => throw (IO.userError s!"no such call: {kind}")

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let mut s := start
  let mut n := 0
  let mut line := 0
  let mut count : Nat := 0
  let mut payments := 0
  for l in lines do
    line := line + 1
    if l == "new" then s := start; count := count + 1; continue
    let [call, after] := l.splitOn " | " | throw (IO.userError s!"line {line}")
    let a := numbers after
    let (k, m) := (a[0]!, a[1]!)
    let was := (s.paid k m).length
    s := settled (step s (← event ((call.splitOn " ").head!) (numbers call)))
    let r := s.rounds k
    let p := s.miners m
    let paid := s.paid k m
    let stop {α : Type} (what : String) : IO α := throw (IO.userError s!"line {line}, {call}: our {what} isn't ORE's")
    if r.lamports != a[2]! then stop "balance of the round"
    if r.gone != (a[3]! == 1) then stop "closing of the round"
    if k < s.current && !r.gone && r.closesAt != a[4]! then stop "deadline"
    if p.round != a[5]! || p.checkpoint != a[6]! then stop "record of the player"
    if (if paid.length == was then 0 else paid.head! + 1) != a[7]! then stop "payment"
    for i in List.range squares do
      if r.sol i != a[8 + 2 * i]! then stop "sum on a square"
      if p.sol i != a[9 + 2 * i]! then stop "deposit of the player"
    if a[7]! != 0 then payments := payments + 1
    n := n + 1
  if payments == 0 then throw (IO.userError "nobody was paid")
  IO.println s!"{count} games, {n} calls, {payments} payments: every account is the same as in ORE's code after every call"
