# 003 · What a holder gives up when a coin graduates

**Question.** Many launchpads move a coin to an outside pool once its curve has sold enough. They call it graduation. Does "holders can always sell" survive the move?

**Short answer.** Yes, they can still sell any amount. But the promise gets weaker. On our curve, all holders together get back all the SOL the curve took in. After the move they get 79 % of it, and the other 21 % stays in the pool for good.

These are proofs about the rules. [009](../009-pool) is a real pool program with the same formula. In [010](../010-graduation-in-place) the curve turns into such a pool without moving anything.

## The setting

The curve is the one from 001. Its formula starts at 30 SOL against 1,073,000,000 coins, and both are numbers, not money. So the curve really holds 30 SOL and 73,000,000 coins less than its formula says.

The move puts all of its SOL and all of its coins into a pool with the usual `x · y = k` formula. Nobody can take the liquidity out. Fees are left out on both sides.

## Proved

[`Rules.lean`](lean/Graduation/Rules.lean), for every curve of this kind and every amount:

| Theorem | What it says |
| --- | --- |
| `price_not_lower` | The pool starts at the curve's price or above it exactly when `30 · vTok ≤ 73,000,000 · vSol`. There is one right moment, and it follows from the two starting numbers. |
| `can_always_sell` | For any amount, the pool pays less than it holds. It never runs dry. |
| `curve_pays_all` | On the curve, a sale of every coin in the wallets returns all the SOL. (This is for exact numbers. With rounding, one lamport stays behind in the example below.) |
| `pool_keeps_a_part` | In the pool, it returns only as large a share of the SOL as those coins are of the supply. |
| `pool_pays_no_more` | If the move happens when the two prices meet, no sale right after it brings more than the same sale on the curve. |

With our launchpad's numbers:

| | At the right moment |
| --- | --- |
| SOL in the curve | 85.02 |
| Coins in wallets | 793,126,814 |
| Coins that go to the pool | 206,873,186 |
| Everybody sells on the curve | 85.02 SOL |
| Everybody sells in the pool | 67.43 SOL |

The reason is simple. The coins that go into the pool have to be priced too, and the SOL behind them never comes out.

There is no `sorry`, and the theorems rest only on Lean's standard axioms.

## Not proved

- **Anything about a real pool.** The theorems hold for a pool that follows the formula and whose liquidity is locked. Whether a given pool does is a question about its program, its upgrade key and its fees.
- **What happens later.** Once people trade in the pool, its price moves. `can_always_sell` still holds for such a pool, but the comparison with the curve is only about the moment of the move.
- **The gain.** A pool can be reached by every exchange and wallet. That has a value, and no theorem here measures it.

## What we take from it

A launchpad that graduates coins can keep "you can always sell". It should not say "the money is there for everyone at the curve's price" after the move. The coins of [001](../001-launchpad) stay on the curve.

## Repeat it

You only need [elan](https://github.com/leanprover/elan). This one takes seconds.

```sh
cd lean
./check.sh
```

Version: Lean 4.36.0.
