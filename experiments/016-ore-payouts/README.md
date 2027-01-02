# 016 · Do ORE's payouts always add up?

**Question.** [ORE](https://github.com/regolith-labs/ore) is a mining game on Solana. In each round players put SOL on a board of 25 squares, one square wins, and the SOL and the new ORE are shared out by formulas. Can a round ever pay out more than there is, or pay somebody twice?

**Short answer.** No, for every number of players, every amount, every winning square and calls in any order. That is proved for our version of ORE's rules. It gives the same numbers as ORE's own Rust code in 20,000 made-up rounds and after each of 167,952 made-up calls.

This is an independent test of how SOL goes through a round in ORE's public code, and of its payout formulas, at commit [`bb6cad0`](https://github.com/regolith-labs/ore/tree/bb6cad010572a99b411322a43b2a75c614d2339a) of 30 December 2026. It is not a review of the whole program, and ORE's team has not asked for it or checked it.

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

### The way of the SOL

The formulas are one half. The other half is who can call what and when: deposit, draw, collect, close. [`Flow.lean`](lean/Ore/Flow.lean) has these as steps, and [`FlowPromises.lean`](lean/Ore/FlowPromises.lean) says what holds after every list of them: any number of players and rounds, calls in any order, calls made twice, calls by strangers.

| Theorem | What it says |
| --- | --- |
| `paid_once` | A round pays each player at most once. |
| `always_covered` | Until a round is closed, its account holds at least what it still owes to all players who haven't collected, together. |
| `fees_covered` | When a round is drawn, the account can pay the two fees, whichever square wins. |
| `collect_pays` | Whoever hasn't collected and comes before the deadline gets exactly what the rules say, and the account has it. |
| `round_within_deposits` | All payments ever made from a round and its fees are together never more than what was put in. |
| `a_day_to_collect` | After a round has ended, nobody can close it for a day of slots. |

A round without a random number is part of this: everybody gets everything back. So is a player who comes too late, who gets nothing. That is ORE's rule, and what is left goes to ORE's treasury.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`run.sh`](run.sh) downloads five files of ORE at that commit and takes the payout code out of them, word for word. Only the accounts and the log are replaced. It plays 20,000 rounds with 69,918 players: tiny deposits, everyday ones, and rounds that nearly fill a `u64`. Our definitions work out every fee and every payout again, and all of them are the same.

As a check of the check, the script changes one fee in ORE's code from a tenth to an eleventh. The comparison stops in the second round.

For the way of the SOL it takes the lines of `deploy.rs`, `reset.rs`, `checkpoint.rs` and `close.rs` that read and change a round, again word for word, and makes 167,952 calls in 1,000 games with four players: deposits, draws, refunds, payments, closings and waiting in any order, many of them too late or for the wrong round. After every call we compare the balance and the deadline of the round, the squares, the player's record and the payment. All are the same, and no account ever had too little.

Without the line that stops a second payment, the comparison stops as well.

## Not covered

- That the Rust code does what our definitions say is tested and not proved.
- The accounts: signatures, addresses and owners. We take it that each call is given the right ones, and the program checks them.
- To whom the SOL of a player goes after it has left the round.
- When a round may start and end. Our steps allow more than ORE does, so what is proved holds for ORE's times too.
- For the new ORE, how a deposit is counted. We take from `deploy.rs` that each deposit on a square starts where the one before it ended.
- The random number, the draw of shared and unshared rounds, and how much ORE is made.
- Staking, automation, buybacks and everything else in the program.
- What is deployed on Solana today. We read the source and not the deployed file.

## What we learned

We found no error in these rules. The interesting part is the two lamports: with the fees "at least one lamport", one lamport on a losing square would cost more than it is. A single number in `deploy.rs` keeps the sum right, and the proof can't be finished without it.

## Repeat it

You need [elan](https://github.com/leanprover/elan), Rust and Node. It takes about twenty seconds after the first download.

```sh
experiments/016-ore-payouts/run.sh
```
