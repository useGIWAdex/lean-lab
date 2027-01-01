# 007 · Can a trading bot prove its limits?

**Question.** A bot says "at most 5 % in one coin" and "we stop buying after a bad day". Can that be proved for every market, and not only for the days we have seen?

**Short answer.** Yes, for the rules. Whatever prices do, the limits hold. A proof says nothing about profit.

[Daemok](https://giwadex.com/daemok) is a crew of trading bots that we run in public. It trades with practice money: there is no wallet and no order. We wrote its money rules down in Lean and proved what they promise.

## Proved

In all of these, a price can become anything at any moment, zero included. The theorems are in [`Daemok/Limits.lean`](lean/Daemok/Limits.lean).

| Theorem | What it says |
| --- | --- |
| `five_coins` | The crew never holds more than five coins. |
| `every_buy` | A buy is at most 5 % of the account and 0.5 % of the coin's pool. It is paid in full from cash, and right before it the account is less than 3 % under the day's highest worth. |
| `brake_stops` | When the account is 3 % or more under any worth it saw in the last 24 hours, nothing is bought until the next look. |
| `look_first` | After a price changes, nothing is bought before the account is looked at again. |
| `worst_case` | If every coin held went to zero at once, the loss on them is at most 25.25 % of the highest worth the account ever had. |
| `stop_costs` | A coin sold exactly at the 14 % stop costs about 0.8 % of the account, both trading costs included. |
| `books_balance` | The cash is always the start, plus the closed trades, less what is still out. |

The one to read is `worst_case`. The brake limits new buys. It can't limit what the coins already held do, so the honest number for a crash is 25 % and not 3 %.

## Compared with the live code

The live bot is JavaScript, and the theorems are about our Lean model of it. To see how close they are, we gave both the same 20,000 random accounts and compared the size of the buy.

- 19,992 sizes were equal, and the other 8 differed by one cent.
- No size was over 5 %.

## What the proof changed

The first version of `every_buy` could only be proved for 3.25 %, and not for the 3 % we had announced. The reason was in the live code: it read the brake once a minute. When the crew bought two coins in the same minute, the cost of the first buy wasn't counted before the second.

The bot now reads the brake again before every buy, the model does the same, and the theorem says 3 %.

## Not proved

- **Any profit.** The crew's results are on its page, losses included.
- **The live code itself.** Somebody has to keep the model and the code the same.
- **That a stop sells at 14 %.** A price can fall through it. `stop_costs` is about a sale at exactly that price, and `worst_case` covers the rest.
- **How the crew picks coins.** Only the money rules are here.

## Assumed

- Every trade costs 1 % on each side. A real trade can cost more.
- Money is counted in millionths of a dollar. The live code uses ordinary JavaScript numbers.
- The live code keeps one worth for every five minutes, with the highest inside them. So its 24 hours can end up to five minutes early.

## Repeat it

```
git clone https://github.com/useGIWAdex/lean-lab
cd lean-lab/experiments/007-daemok
lean/check.sh
```

The theorems rest on Lean's three standard axioms only. Practice money only. Nothing here is advice to trade.
