import Daemok.Limits
import Daemok.Portfolio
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

-- round 3: one account in two parts
#print axioms Portfolio.one_each
#print axioms Portfolio.books_balance
#print axioms Portfolio.every_buy
#print axioms Portfolio.part_under_share
#print axioms Portfolio.brake_stops
#print axioms Portfolio.look_first
#print axioms Portfolio.stops_first
#print axioms Portfolio.degen_worst
#print axioms Portfolio.stop_costs
#print axioms Portfolio.no_floor
-- the rules do buy: 5 %, 3 % and 1 % of the account
example : (Portfolio.run Portfolio.begin [.look 0, .buy 1 .big 1000000000000 false]).map (·.pos.map (·.s0)) = some [50000000] := by decide
example : (Portfolio.run Portfolio.begin [.look 0, .buy 1 .small 1000000000000 false]).map (·.pos.map (·.s0)) = some [30000000] := by decide
example : (Portfolio.run Portfolio.begin [.look 0, .buy 1 .new 1000000000000 false]).map (·.pos.map (·.s0)) = some [10000000] := by decide
-- halfway to the brake (4 % down): 55 % of the size
example : Portfolio.size .big 960000000 960000000 1000000000000 false 1000000000 0 = 26400000 := by decide
