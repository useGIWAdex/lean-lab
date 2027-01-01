# 009 · A pool that keeps the promises after graduation

**Question.** [003](../003-graduation) showed what a holder gives up when a coin moves from its curve to a pool. It was about rules on paper. Can we write the pool itself, and prove that the promises of [001](../001-launchpad) still hold in it?

**Short answer.** Four of them do, for the whole program: everybody can always sell, nobody can take the liquidity, no more coins can be made, and the fees stay as announced. A new one comes on top: part of the SOL can never leave. One promise doesn't survive in a pool of this kind: that all SOL is there for the holders.

Not audited, and only on the test network.

## The pool

- One coin, one pool, no operator. The program has five instructions: open, buy, sell, and two that pay out fees. None of them takes liquidity out.
- The price follows `x · y = k` with the SOL and the coins that are really there.
- Opening needs a coin of which all 1,000,000,000 exist and which nobody can mint or freeze.
- The fee is the one of 001: 1 % of each trade, 80 % to the coin's creator and 20 % to the platform.

## Proved

[`Rules.lean`](lean/Pool/Rules.lean) describes the pool in natural numbers. These hold after any sequence of buys, sales, fee payouts and gifts:

| Theorem | What it says |
| --- | --- |
| `can_always_sell` | Any amount in people's wallets can be sold, all of it at once included, and the pool has the SOL for it. |
| `only_sales_and_fees` | SOL leaves the pool only for a sale at the formula's price, or as fees already earned. |
| `liquidity_stays` | SOL times coins never goes down. |
| `floor` | A pool that opens with `l` lamports and `n` coins always keeps at least the same share of `l` as `n` is of the supply, whatever happens. |
| `supply_fixed` | The coins in the vault and outside it are always 1,000,000,000 together. |
| `buy_split`, `sell_split` | The fee and its two shares are always the ones above. |

[`Bridge.lean`](lean/Pool/Bridge.lean) is about the moment of the move, without fees:

| Theorem | What it says |
| --- | --- |
| `can_open` | A pool can open with what a curve of 001 holds. |
| `first_sale_keeps` | If the pool's price isn't below the curve's, a first sale of any size brings at least the share of the supply that is in wallets, times what the curve would have paid. |
| `first_sale_no_more` | If the pool's price isn't above the curve's, no first sale brings more than on the curve. |
| `everybody_at_once` | With the launchpad's numbers, 85.02 SOL move. If everybody sells at once, the curve would pay all of it but one lamport. The pool pays 67.43 SOL. |

[`Matches.lean`](lean/Pool/Matches.lean) shows that the program's 64-bit arithmetic gives exactly the numbers of the rules. [`Whole.lean`](lean/Pool/Whole.lean) and [`Whole/`](lean/Pool/Whole) cover the whole program from its entrypoint:

| Theorem | What it says |
| --- | --- |
| `open_whole` | After an accepted opening the pool is in the starting state, and nobody can make or freeze coins. The creator signed it. |
| `buy_whole`, `sell_whole`, `claimCreator_whole`, `claimPad_whole` | Each accepted trade and payout is exactly the one of the rules, and no other account changes. |
| `known_instruction` | The program has no sixth instruction. |
| `whole_history` | After an opening and any number of transactions, the pool holds all the SOL of its formula and every unpaid fee. |
| `floor_on_chain` | The floor holds for the real account: no transaction by anybody can take the pool below it. |
| `sell_accepted` | The program accepts every honest sale. In [the example](lean/Pool/Whole/AcceptExample.lean) one holder sells all 793,126,814 coins at once and gets 66.75 SOL after the fee. |

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What we learned

We hoped to prove that a holder never gets less in the pool than on the curve. That is false. At the moment when the two prices meet, a first sale brings between 79 % and 100 % of what the curve would pay, and big sales are at the lower end. The coins that go into the pool have to be priced too, and the SOL behind them stays there.

So the floor and the loss are two sides of one thing. A pool is always there and can be reached by every wallet and exchange. For that, its last part can never be paid out. A launchpad should say so before the move, and not after it.

## Tested

[`test/pool.mjs`](test/pool.mjs) runs the compiled program in LiteSVM with Solana's real token program:

- 400 random trades by four wallets, each compared with the rules and with everything above, and then everybody sells everything
- one holder with every coin outside sells them all at once, and gets the amount of the proof to the lamport
- attacks, such as the creator taking SOL or coins out, opening a pool a second time with less SOL, a coin that somebody can still mint, or the same account given twice. All are refused.

1,426 checks, 0 wrong. The program is 13,472 bytes. A buy takes 3,257 compute units, a sale 1,979 and a fee payout 315, the calls to other programs included.

## On the test network

On January 1, 2027 a small pool ran on Solana's test network. [`client/devnet.mjs`](client/devnet.mjs) sent these and checked every balance in between:

| Step | The network's answer |
| --- | --- |
| A pool opens with 0.2 SOL and 206,873,185 coins | [accepted](https://explorer.solana.com/tx/pRgmTbTesBheaur9j72FM6SLtiw4mNWpJxDUaQvJBXfgTuwAc2qhD4k743FvTdQcKRdi2TD8C6sfCZF59M2AaQp?cluster=devnet) |
| A buy of 0.02 SOL | [accepted](https://explorer.solana.com/tx/2aFP1Sh4evnrbDZA1gVPA4phXWSKpKVWwKgxpYbcPPPuK1hGCR5wP57gS9bWVrS97ia4EWokmjGoeZgWNXbFZo7P?cluster=devnet) |
| The creator takes SOL with the pool's own key | [refused](https://explorer.solana.com/tx/2EqzcE6hVHaSirqskXbC8ssAsGnDHfwU5mn3i4Z3zZGN9d96MBhJJGBbPxcWncWHyrGWoksJqQBvJVxL9RGRbRR9?cluster=devnet) |
| The creator takes coins out of the vault | [refused](https://explorer.solana.com/tx/4niMq7wvHm1d6gtZQjMiDWKmp5KFNuF6AsXZvCm36v1e4BAMSMFrMyCbDjKWqRNyKuBMEc4BB7Nxm8bsjPMz8i3p?cluster=devnet) |
| The creator opens the pool again with 1 lamport | [refused](https://explorer.solana.com/tx/45bUEY6hzxsx9ji4sDMM8Q27s9mdL4n8CHDSewCR74y72pCngs6mspWbWexbPsZMzdoi38RDKgSgXf7p9BAyTGQ3?cluster=devnet) |
| Every coin outside is sold at once | [accepted](https://explorer.solana.com/tx/5esGJ4hrfN1LSaRMH1CU4RGyd8m4hfDB3UW7LyQFPZtAFiejMvyTgMv9z7WARCrtsp3ySdcRvLSsSC9jZrVTe1T2?cluster=devnet) |
| The creator's fees | [accepted](https://explorer.solana.com/tx/51TzxeEEtbkxXg5D8Qb68k6rS3EWikgcCYiVKAhLjM7Y9RgmJvTjJSTMQstc4x5738X3XRcSv3Vqt7VJaEzvCAsG?cluster=devnet) |

The sale of every coin paid 0.176641109 SOL. After that the pool still held 0.041771488 SOL. The floor of the proof is 0.041374637 SOL for this pool.

- Program: [`E7FE72R18uevE4N1Z1MY7oQPREXKPWWA4tgxa7y3vpnN`](https://explorer.solana.com/address/E7FE72R18uevE4N1Z1MY7oQPREXKPWWA4tgxa7y3vpnN?cluster=devnet), byte for byte `build/pool.so`
- Pool: [`HtBfLKrkQnDLEjg5vNhLMr5iK97PhJVmJoVCf3D7eCnb`](https://explorer.solana.com/address/HtBfLKrkQnDLEjg5vNhLMr5iK97PhJVmJoVCf3D7eCnb?cluster=devnet)

## Not proved

- **The move itself.** 001 has no instruction that sends a curve's SOL and coins to a pool. Whoever opens a pool puts them there, and can open one with any amounts. In [010](../010-graduation-in-place) the curve turns into the pool in place, and that step is proved.
- **That every honest opening, buy and fee payout is accepted.** This is proved for sales. The others are tested.
- **That the vault's authority is the program's own address.** The program checks it, but `open_whole` doesn't restate it.
- **Any comparison with the curve after the first trade.** From then on the pool has its own price.
- **The upgrade key.** Whoever can replace the program can replace its rules. On the test network we still hold that key.

## Assumed

- Solana's runtime does what it says, and the token and system programs behave like lean-svm's models of them.
- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- Two accounts of a coin never hold more than its supply together, and the coin is never marked as wrapped SOL. The token program keeps both true.
- Without this program, others can only send SOL to the pool or coins to its vault.
- The step from the Lean source to the compiled file. `build --certify` accepts this program, except that its separate read-bounds check finds no certificate.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Pool.Program Pool.Program.entrypoint -o ../build/pool.so --certify
cd ..

# run the tests
npm install
npm test

# test network
node client/devnet.mjs key.json <pool program>
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. Most files in `Whole/` are adapted from 001. SHA-256 of `build/pool.so`:

```
c2fca2e643918a1fdfec2a34de1d47590b840a43076dd922d119a2a0adc04fef
```
