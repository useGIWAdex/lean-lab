# 016 · Do ORE's payouts always add up?

**Question.** [ORE](https://github.com/regolith-labs/ore) is a mining game on Solana. In each round players put SOL on a board of 25 squares, one square wins, and the SOL and the new ORE are shared out by formulas. Can a round ever pay out more than there is, or pay somebody twice?

**Short answer.** No, for every number of players, every amount, every winning square and calls in any order. That is proved for our version of ORE's rules. It gives the same numbers as ORE's own Rust code in 20,000 made-up rounds and after each of 358,641 made-up calls. The ORE that players mine is covered as well: the treasury always has enough for everybody who waits. We found one limit there, and nothing is lost through it: [a claim of everything fails from about 18,446 ORE](#a-limit-that-we-found).

This is an independent test of how SOL and new ORE go through a round in ORE's public code, and of its payout formulas, at commit [`bb6cad0`](https://github.com/regolith-labs/ore/tree/bb6cad010572a99b411322a43b2a75c614d2339a) of 30 December 2026. It is not a review of the whole program, and ORE's team has not asked for it or checked it.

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

### The ORE that players mine

A round mints new ORE to ORE's treasury. A player collects their part as "unrefined" ORE. Whoever takes unrefined ORE out leaves a tenth of it behind as a fee, and those who still wait get it as "refined" ORE. [`Gems.lean`](lean/Ore/Gems.lean) has these steps together with all of the SOL side, and [`GemPromises.lean`](lean/Ore/GemPromises.lean) says what holds after every list of them, whatever the random numbers are and however much a round mints:

| Theorem | What it says |
| --- | --- |
| `ore_always_covered` | The ORE of all players, the motherlode, and what the rounds still have to give are together never more than the ORE in the treasury. |
| `claim_is_paid` | Whenever a player comes and whatever part they ask for, the treasury has it and pays exactly that, less the fee. |
| `fee_stays` | What a claim takes out of the books is exactly what it pays. None of the fee disappears or comes from nowhere. |
| `fee_is_a_tenth` | The fee is a tenth of the unrefined ORE, rounded down, and at least one unit. Only the last one who takes everything pays none, as nobody is left to get it. |
| `waiting_never_costs` | Nothing that anybody else does, and no time that passes, makes the ORE of a player less. |
| `prize_within_round` | All players of a round together get at most its reward and its motherlode, whoever collects first. |
| `nobody_is_left_out` | The list of players behind these sums is complete. |

Each player's part of the fees is rounded down. The crumbs stay in the treasury.

### A limit that we found

`claim_ore` multiplies the ORE of a player by 10,000 before it divides, and the product has to fit in a `u64`. With 18,446.74407370956 ORE or more of one kind, refined or unrefined, a claim of everything at once fails (`too_much_at_once`). Nothing is lost, and a smaller part still works (`a_part_works`). ORE's own code stops at the same number.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`run.sh`](run.sh) downloads eight files of ORE at that commit and takes the payout code out of them, word for word. Only the accounts and the log are replaced. It plays 20,000 rounds with 69,918 players: tiny deposits, everyday ones, and rounds that nearly fill a `u64`. Our definitions work out every fee and every payout again, and all of them are the same.

As a check of the check, the script changes one fee in ORE's code from a tenth to an eleventh. The comparison stops in the second round.

For the way of the SOL it takes the lines of `deploy.rs`, `reset.rs`, `checkpoint.rs` and `close.rs` that read and change a round, again word for word, and makes 167,952 calls in 1,000 games with four players: deposits, draws, refunds, payments, closings and waiting in any order, many of them too late or for the wrong round. After every call we compare the balance and the deadline of the round, the squares, the player's record and the payment. All are the same, and no account ever had too little.

Without the line that stops a second payment, the comparison stops as well.

For the new ORE it adds the lines of `miner.rs`, `emissions.rs` and `bury.rs`, and the number type of the crate steel that ORE uses. In another 1,000 games it makes 190,689 calls: 9,057 prizes and 33,195 claims of all sizes, 2,566 of them too big for 64 bits. After every call we compare the books of the treasury and of the player, the prizes of the round, and where each deposit starts on its square. All are the same, and the treasury could always pay. With a fee that is one unit short the comparison stops.

## Not covered

- That the Rust code does what our definitions say is tested and not proved.
- The accounts: signatures, addresses and owners. We take it that each call is given the right ones, and the program checks them.
- To whom the SOL of a player goes after it has left the round.
- When a round may start and end. Our steps allow more than ORE does, so what is proved holds for ORE's times too.
- The random number, the draw of shared and unshared rounds, and how much ORE is made. Our theorems hold for every draw and every amount.
- What stakers get. A tenth of each buyback leaves for them, and there our steps end.
- Automation, buybacks and everything else in the program.
- What is deployed on Solana today. We read the source and not the deployed file.

## What we learned

We found no way to get too much out, and one limit that stops a very large claim. The interesting part is the two lamports: with the fees "at least one lamport", one lamport on a losing square would cost more than it is. A single number in `deploy.rs` keeps the sum right, and the proof can't be finished without it.

## Repeat it

You need [elan](https://github.com/leanprover/elan), Rust and Node. It takes about half a minute after the first download.

```sh
experiments/016-ore-payouts/run.sh
```
