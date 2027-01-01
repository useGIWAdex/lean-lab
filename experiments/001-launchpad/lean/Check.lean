/- Prints what each theorem of this experiment rests on. `check.sh` fails on anything unexpected. -/
import Launch

open Launch

#print axioms Rules.supply_fixed
#print axioms Rules.can_always_sell
#print axioms Rules.only_sales_and_fees
#print axioms Rules.fees_are_extra
#print axioms Rules.buy_split
#print axioms Rules.sell_split
#print axioms Matches.quoteBuy_is_the_rule
#print axioms Matches.quoteSell_is_the_rule
