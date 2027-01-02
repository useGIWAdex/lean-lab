import Ore.Machine

/-! Reads the rounds that ORE's own Rust code played and works out every number again with our definitions. -/
open Ore

def stop {α : Type} (round : Nat) (what : String) : IO α :=
  throw (IO.userError s!"round {round}: our {what} isn't ORE's")

def playRound (k : Nat) (a : Array Nat) : IO Nat := do
  let n := a[0]!; let w := a[1]!; let split := a[2]! == 1
  let player := fun m i => if i < squares then a[8 + 27 * m + 2 + i]! else 0
  let players : List Player := (List.range n).map player
  let sol := fun i => UInt64.ofNat (onSquare players i)
  if (adminTotal64 sol).toNat != a[6]! then stop k "admin fee"
  if (protocolTotal64 sol w).toNat != a[7]! then stop k "protocol fee"
  let total := onSquare players w
  let mut before := 0
  let mut ore := 0
  for m in List.range n do
    let mine := a[8 + 27 * m]!
    if (payout64 sol w fun i => UInt64.ofNat (player m i)).toNat != mine then stop k "SOL payout"
    if payout players w (player m) != mine then stop k "SOL payout in natural numbers"
    let o := if player m w == 0 then 0 else oreOf split a[3]! a[4]! a[5]! total (before, player m w)
    if o != a[8 + 27 * m + 1]! then stop k "ORE payout"
    before := before + player m w
    ore := ore + o
  let amounts := (List.range n).map fun m => player m w
  if total != 0 && orePaid split a[3]! a[4]! a[5]! (amounts.filter (· != 0)) != ore then stop k "sum of all ORE"
  return n

def main (args : List String) : IO Unit := do
  let lines ← IO.FS.lines args[0]!
  let mut k := 0
  let mut payouts := 0
  for l in lines do
    payouts := payouts + (← playRound k (l.splitOn " " |>.map String.toNat! |>.toArray))
    k := k + 1
  if k == 0 then throw (IO.userError "no rounds")
  IO.println s!"{k} rounds, {payouts} players: every fee and every payout is the same as in ORE's code"
