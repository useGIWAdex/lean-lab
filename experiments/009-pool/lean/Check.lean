/- Prints what each theorem of this experiment rests on. `check.sh` fails on anything unexpected. -/
import Pool

open Pool

#print axioms Rules.supply_fixed
#print axioms Rules.can_always_sell
#print axioms Rules.only_sales_and_fees
#print axioms Rules.liquidity_stays
#print axioms Rules.floor
#print axioms Rules.buy_split
#print axioms Rules.sell_split
#print axioms Bridge.can_open
#print axioms Bridge.first_sale_keeps
#print axioms Bridge.first_sale_no_more
#print axioms Bridge.everybody_at_once
#print axioms Matches.quoteBuy_is_the_rule
#print axioms Matches.quoteSell_is_the_rule
#print axioms Whole.open_whole
#print axioms Whole.buy_whole
#print axioms Whole.sell_whole
#print axioms Whole.claimCreator_whole
#print axioms Whole.claimPad_whole
#print axioms Whole.known_instruction
#print axioms Whole.whole
#print axioms Whole.whole_history
#print axioms Whole.floor_on_chain
#print axioms Whole.sell_accepted
#print axioms Whole.Example.accepted
