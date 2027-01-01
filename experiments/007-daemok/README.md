# 007 · Can a trading bot prove its limits?

**Question.** A bot says "at most 5 % in one coin" and "we stop buying after a bad day". Can that be proved for every market, and not only for the days we have seen?

**Short answer.** Yes, for the rules. Whatever prices do, the limits hold. A proof says nothing about profit.

[Daemok](https://giwadex.com/daemok) is a crew of trading bots that we run in public. It trades with practice money: there is no wallet and no order. We wrote its money rules down in Lean and proved what they promise.

The crew plays in rounds. Round 3 began on January 1, 2027 with new rules, so it has proofs of its own. In all of the theorems below, a price can become anything at any moment, zero included.

## Proved for round 3, the rules in use now

One account has two parts. Normal trades coins older than a day and may hold 90 % of the account. Degen trades coins launched within a day and may hold 10 %. The theorems are in [`Daemok/Portfolio.lean`](lean/Daemok/Portfolio.lean).

| Theorem | What it says |
| --- | --- |
| `every_buy` | A buy is at most 5 % of the account for a coin worth over $1M, 3 % for a smaller one and 1 % for a new one, and at most 0.5 % of the coin's pool. It is paid in full from cash. Right before it, the account is less than 8 % under the day's highest worth, and every coin held is above its stop line. |
| `one_each` | No coin is held twice, so the limit for a buy is the limit for a coin. |
| `part_under_share` | Right after a buy, its part is worth at most its share of the account: 90 % or 10 %. |
| `brake_stops` | When the account is 8 % or more under any worth it saw in the last 24 hours, nothing is bought until the next look. |
| `look_first`, `stops_first` | After a price changes, nothing is bought before the account is looked at again. And it isn't looked at while a coin waits at its stop line. |
| `degen_worst` | If every new coin held went to zero at once, the money lost on them is at most 15.7 % of the highest worth the account ever had. |
| `no_floor` | There is no such limit for the whole account. Both parts can be full at once, and then almost nothing is left after a crash of every coin. |
| `stop_costs` | A coin sold exactly at its stop costs at most 0.81 %, 0.53 % or 0.38 % of the account (over $1M, smaller, new), both trading costs included. |
| `books_balance` | The cash is always the start, plus the closed trades, less what is still out. |

Two of these are worth a second look.

**Why 15.7 % and not 10 %.** The 10 % is about what the new coins are worth at the moment of a buy. When they have fallen, there is room for another one, and the money already lost on them isn't counted. A new coin is sold at 35 % under its entry, so this can go on only so far. The proof says how far.

**Why there is no floor.** The rules of rounds 1 and 2 held five coins at most, so a crash could take 25.25 %. The rules of round 3 may put the whole account into many coins. Each one is small, but if all of them fall together, the limits don't help. They say how the money is spread, and not that it is safe.

## Proved for rounds 1 and 2

The crew held five coins at most, with 5 % of the account in each, and stopped buying at 3 % under the day's highest worth. The theorems are in [`Daemok/Limits.lean`](lean/Daemok/Limits.lean).

| Theorem | What it says |
| --- | --- |
| `five_coins` | The crew never holds more than five coins. |
| `every_buy` | A buy is at most 5 % of the account and 0.5 % of the coin's pool. It is paid in full from cash, and right before it the account is less than 3 % under the day's highest worth. |
| `brake_stops` | When the account is 3 % or more under any worth it saw in the last 24 hours, nothing is bought until the next look. |
| `look_first` | After a price changes, nothing is bought before the account is looked at again. |
| `worst_case` | If every coin held went to zero at once, the loss on them is at most 25.25 % of the highest worth the account ever had. |
| `stop_costs` | A coin sold exactly at the 14 % stop costs about 0.8 % of the account, both trading costs included. |
| `books_balance` | The cash is always the start, plus the closed trades, less what is still out. |

The one to read here is `worst_case`. The brake limits new buys. It can't limit what the coins already held do, so the honest number for a crash is 25 % and not 3 %.

## Compared with the live code

The live bot is JavaScript, and the theorems are about our Lean model of it. To see how close they are, we gave both the same 20,000 random accounts and compared the size of the buy.

- **Rounds 1 and 2:** 19,992 sizes were equal, and the other 8 differed by one cent. No size was over 5 %.
- **Round 3:** all 20,000 sizes were equal, and no size was over the limit of its kind.

## What the proof changed

The first version of `every_buy` could only be proved for 3.25 %, and not for the 3 % we had announced. The reason was in the live code: it read the brake once a minute. When the crew bought two coins in the same minute, the cost of the first buy wasn't counted before the second.

The bot now reads the brake again before every buy, the model does the same, and the theorem says 3 %.

## Not proved

- **Any profit.** The crew's results are on its page, losses included.
- **The live code itself.** Somebody has to keep the model and the code the same.
- **That a stop sells at its line.** A price can fall through it. `stop_costs` is about a sale at exactly that price.
- **How much Degen can lose over time.** `degen_worst` is about the coins held at one moment. The crew can lose on them, and then buy new ones.
- **How the crew picks coins.** Only the money rules are here.

## Assumed

- Every trade costs 1 % on each side in rounds 1 and 2. In round 3 it is 0.6 %, 1.3 % or 1.8 %. A real trade can cost more.
- A coin whose price can't be read keeps its last one. The live crew can't sell it until the price is back.
- Money is counted in millionths of a dollar. The live code uses ordinary JavaScript numbers, keeps the account's history in whole cents and an entry price in six digits.
- The live code keeps one worth for every five minutes, with the highest inside them. So its 24 hours can end up to five minutes early.

## Repeat it

```
git clone https://github.com/useGIWAdex/lean-lab
cd lean-lab/experiments/007-daemok
lean/check.sh
```

The theorems rest on Lean's three standard axioms only. Practice money only. Nothing here is advice to trade.
