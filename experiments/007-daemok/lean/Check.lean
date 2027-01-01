import Daemok.Limits
open Daemok
#print axioms five_coins
#print axioms books_balance
#print axioms every_buy
#print axioms brake_stops
#print axioms look_first
#print axioms worst_case
#print axioms stop_costs
-- the rules do buy: the promises above aren't about an empty set
example : ((step 16 begin (.look 0)).bind (step 16 · (.buy 1000000000000 false))).map (·.pos.map (·.s0)) = some [50000000] := by decide
-- halfway to the brake (1.5 % down): 55 % of the size
example : size 16 985000000 985000000 1000000000000 false 985000000 1000000000 = 27080000 := by decide
