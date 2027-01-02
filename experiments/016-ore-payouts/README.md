# 016 · Do ORE's payouts always add up?

**Question.** [ORE](https://github.com/regolith-labs/ore) is a mining game on Solana. In each round players put SOL on a board of 25 squares, one square wins, and the SOL and the new ORE are shared out by formulas. Can those formulas ever pay out more than there is?

**Short answer.** No, for every number of players, every amount and every winning square. That is proved for the formulas, and our version of them gives the same numbers as ORE's own Rust code in 20,000 made-up rounds.

This is an independent test of the payout formulas in ORE's public code, at commit [`bb6cad0`](https://github.com/regolith-labs/ore/tree/bb6cad010572a99b411322a43b2a75c614d2339a) of 30 December 2026. It is not a review of the whole program, and ORE's team has not asked for it or checked it.

## The formulas

- Of each square 1 % is kept as a fee, and of each square that lost another 10 % of the rest. Both are at least one lamport.
- What is left of a square goes back to its players, each by their part and rounded down.
- The new ORE of the round goes to the players of the winning square. Either it is shared in the same way, or one drawn player gets all of it. A motherlode is always shared.
- The smallest deposit is two lamports.

[`Rules.lean`](lean/Ore/Rules.lean) says this in natural numbers, with the lines of the Rust code next to it.

## Proved

[`Promises.lean`](lean/Ore/Promises.lean):

| Theorem | What it says |
| --- | --- |
| `payouts_within_deposits` | What all players are paid and all fees together are never more than what was put in. |
| `last_is_paid` | The fees leave first. Whoever has collected by then, in any order, there is enough left for everybody who hasn't. |
| `share_rounds_down` | Rounding never gives anybody more than their exact part. |
| `little_is_lost` | On each square less than one lamport for each player stays behind through rounding. |
| `back_at_most` | Nobody gets more SOL back from a square than they put on it. |
| `ore_within_round` | The ORE that players get is never more than the reward and the motherlode of the round. |
| `one_top_miner` | When one player gets the whole reward, it is exactly one: never nobody, never two. |
| `one_lamport_is_too_little` | A single lamport on a square that lost would cost two lamports of fees. This is why the smallest deposit matters, and ORE's own test says so too. |

[`Machine.lean`](lean/Ore/Machine.lean) has the same lines with Rust's 64-bit and 128-bit numbers:

| Theorem | What it says |
| --- | --- |
| `payout64_exact` | If all deposits of a round fit in a `u64`, nothing is cut off, and each player's number is exactly the one of the rules. |
| `fees64_exact` | The same for the two fees. |

A `u64` holds 18.4 billion SOL, so a real round always fits.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`run.sh`](run.sh) downloads two files of ORE at that commit and takes the payout code out of them, word for word. Only the accounts and the log are replaced. It plays 20,000 rounds with 69,918 players: tiny deposits, everyday ones, and rounds that nearly fill a `u64`. Our definitions work out every fee and every payout again, and all of them are the same.

As a check of the check, the script changes one fee in ORE's code from a tenth to an eleventh. The comparison stops in the second round.

## Not covered

- That the Rust code does what our definitions say is tested and not proved.
- The accounts: who may call what, how SOL is moved, and that a player collects only once.
- How a deposit is counted. We take from `deploy.rs` that each deposit on a square starts where the one before it ended.
- The random number, the draw of shared and unshared rounds, and how much ORE is made.
- Rounds that are refunded in full, and payouts that nobody collects in time.
- Staking, automation, buybacks and everything else in the program.
- What is deployed on Solana today. We read the source and not the deployed file.

## What we learned

We found no error in these formulas. The interesting part is the two lamports: with the fees "at least one lamport", one lamport on a losing square would cost more than it is. A single number in `deploy.rs` keeps the sum right, and the proof can't be finished without it.

## Repeat it

You need [elan](https://github.com/leanprover/elan), Rust and Node. It takes about ten seconds after the first download.

```sh
experiments/016-ore-payouts/run.sh
```
