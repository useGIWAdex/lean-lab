# 001 · A launchpad where holders can always sell

**Question.** A launchpad asks people to believe four things: no more coins can be made, they can always sell, nobody can take the money, and the fees stay as announced. Can we prove them?

**Short answer.** Yes, for this program, with the assumptions listed below. The four promises are proved for the rules, and every transaction that the program accepts is proved to be one step of those rules, from the bytes of the transaction to the accounts on the chain.

Not audited. Test network only. You can try it at [giwadex.com/lean](https://giwadex.com/lean).

## The launchpad

- 1,000,000,000 coins are made once and all go into a vault. The program refuses a coin that somebody can still mint or freeze.
- The curve sells coins for SOL and buys them back. Its price starts at 30 SOL against 1,073,000,000 coins. Both are numbers in the formula, not money.
- Each trade pays a 1 % fee: 80 % to the coin's creator and 20 % to the platform. No instruction changes this.
- Coins stay on the curve. There is no move to an outside pool.

## Proved

[`Rules.lean`](lean/Launch/Rules.lean) describes the launchpad in natural numbers. These hold after any sequence of buys, sales, fee payouts and gifts, of any length:

| Theorem | What it says |
| --- | --- |
| `supply_fixed` | The coins in the vault and outside it are always 1,000,000,000 together. |
| `can_always_sell` | Any amount held outside the vault can be sold, all of it at once included, and the curve has the SOL for it. |
| `only_sales_and_fees` | SOL leaves the curve only for a sale at the formula's price, or as fees already earned. |
| `fees_are_extra` | The SOL covers all fees on top of what holders are owed. |
| `buy_split`, `sell_split` | The fee and its two shares are always the ones above. |

[`Matches.lean`](lean/Launch/Matches.lean) connects the program to the rules. Whenever `quoteBuy` or `quoteSell`, which work on 64-bit numbers, let a trade through, the result is exactly the one in the rules.

[`Whole.lean`](lean/Launch/Whole.lean) and the files in [`Whole/`](lean/Launch/Whole) do the same for the whole program, from its entrypoint. They cover which accounts it reads, what it checks, what it writes, and what the calls to the token and system programs move:

| Theorem | What it says |
| --- | --- |
| `launch_whole` | After an accepted launch the curve is in the starting state, the vault holds all coins, and nobody can make or freeze any. The creator signed it. |
| `launch_accepted` | The program accepts every honest launch, and the curve starts in the rules' starting state. |
| `buy_accepted` | The program accepts every honest buy. The buyer pays exactly what they sent and gets exactly the coins of the rules. |
| `sell_accepted` | The program accepts every honest sale and pays what the rules say. |
| `buy_whole`, `sell_whole` | An accepted trade is exactly the trade of the rules. The trader pays and gets exactly those amounts, and no other account changes. |
| `claimCreator_whole`, `claimPad_whole` | A fee payout is exactly the payout of the rules. |
| `known_instruction` | The program has no sixth instruction. |
| `whole` | Any accepted transaction about a curve is one step of the rules. |
| `whole_history` | After a launch and any number of such transactions, with other people's activity in between, the curve's account still holds all the SOL it owes to holders and every unpaid fee. |

The three `…_accepted` theorems are the other direction. The rest of the table says what an accepted transaction does. These say that an honest one is accepted. Each has a list of every condition and an example, a concrete chain on which all of them hold:

| | Conditions | Example |
| --- | --- | --- |
| Launch | `HonestLaunch` in [`AcceptLaunch.lean`](lean/Launch/Whole/AcceptLaunch.lean) | [`AcceptLaunchExample.lean`](lean/Launch/Whole/AcceptLaunchExample.lean) |
| Buy | `HonestBuy` in [`AcceptBuy.lean`](lean/Launch/Whole/AcceptBuy.lean) | [`AcceptBuyExample.lean`](lean/Launch/Whole/AcceptBuyExample.lean): the first buy of a new coin, for 1 SOL |
| Sale | `HonestSale` in [`Accept.lean`](lean/Launch/Whole/Accept.lean) | [`AcceptExample.lean`](lean/Launch/Whole/AcceptExample.lean) |

A buy pays SOL into an account that holds data. lean-svm proves that the system program accepts a payment into an account without data. [`PayIn.lean`](lean/Launch/Whole/PayIn.lean) adapts that proof, under lean-svm's Apache License 2.0.

Writing the conditions down showed us things that the tests had not:

- **A very small sale can pay nothing.** In the example, selling less than about 0.0335 of a coin pays 0 lamports after rounding. The seller's price limit prevents it when it is above 0.
- **A seller who is also written as the delegate of their own account** is left out. The token program then counts the delegate's allowance and not the balance.
- **A buy is never filled in part.** On a new coin the rules accept a buy of 415.110004150 SOL and refuse one lamport more, because fewer coins are left than it asks for.
- **The program doesn't open the buyer's coin account.** A buyer who has none yet must create it first, for example in the same transaction.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/launch.mjs`](test/launch.mjs) runs the compiled program in LiteSVM with Solana's real token program:

- 400 random trades by four wallets, each compared with the rules, and then everybody sells everything
- 144 attacks, such as selling somebody else's coins, a fake token program, the vault of another coin, a launch with coins held back, or the same account given twice. All are refused.

1,407 checks, 0 wrong. The program is 13,336 bytes. A buy takes 3,142 compute units, a sale 1,979 and a fee payout 315, the calls to other programs included.

We also ran it on Solana's test network on December 31, 2026: a launch, a buy, a sale, a fee payout, and a sale of everything that was left. All coins came back to the vault.

- Program: [`B9VFviEcddU4FnC25xAEZdTvKj2LggvYufQSggq4datY`](https://explorer.solana.com/address/B9VFviEcddU4FnC25xAEZdTvKj2LggvYufQSggq4datY?cluster=devnet)
- First coin: [`8h8dbn2LFUUhVxRw5GC79KEQYUbvcBs6o3aFgoxnoXvC`](https://explorer.solana.com/address/8h8dbn2LFUUhVxRw5GC79KEQYUbvcBs6o3aFgoxnoXvC?cluster=devnet)

## Broken on purpose

Who would notice if we made a mistake? We changed the program in 86 ways, one at a time. Most changes take out one check, and 14 put in a real mistake, such as a fee of 2 % or one lamport too much for a seller. Then we ran the tests and the proofs again.

The compiler refused to build five of them: without the check on the number of accounts, it can no longer show that every write lands where it may. That leaves 81:

| Who noticed | First run | Now |
| --- | --- | --- |
| The proofs and the tests | 24 | 27 |
| Only the proofs | 39 | 42 |
| Only the tests | 2 | 2 |
| Neither | 16 | 10 |

"Now" is after two changes that the first run led to:

- **The tests missed a real mistake.** In one change, a second coin could be launched on a curve that was already in use. 13 of the 14 mistakes were noticed by the tests and the proofs, and this one only by the proofs. Now it has a test. We also added tests that give every account twice, in every instruction.
- **The theorems missed a signature.** Nothing proved said that the creator signed the launch. Now `launch_whole` says it. `sell_accepted` was added in the same days.

"The proofs noticed" means that a proof no longer compiles. It doesn't always mean that the changed program would break a promise.

- **Only the tests:** that the vault belongs to the program's own address, and that a launch has exactly two bytes of data. The first is in the list below.
- **Neither:** eight checks that an account isn't listed twice, one that the buyer signed, and one that making the vault's address worked. Without any one of them, every attack in our tests is still refused. An account given twice doesn't look like one the program accepts, and the system program asks for the buyer's signature itself. We keep all ten.

## Not proved

- **That every honest fee payout is accepted.** This is proved for launches, buys and sales. Payouts are tested.
- **The steps before a launch.** Creating the curve account, the coin and the vault, making the coins and giving up the right to make more happen in other programs. `launch_accepted` starts after them.
- **That `launch` leaves the vault with the program's own address.** The program checks it, but `launch_whole` doesn't restate it.
- **Selling is not guaranteed by a wallet or a network.** The theorem is about the curve. It does not cover a seller's price limit, a wallet without SOL for the network fee, or a cluster that is down.
- **The upgrade key.** On the test network we can still replace the program. The promises would need that key to be gone.

## Assumed

- Solana's runtime does what it says, and the token and system programs behave like lean-svm's models of them.
- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- Two accounts of a coin never hold more than its supply together, and a launched coin is never marked as wrapped SOL. The token program keeps both true.
- For `whole_history`: without this program, others can only send SOL to the curve or coins to its vault.
- The step from the Lean source to the compiled file. `build --certify` accepts this program, with its lowering, optimization and refinement checks passing. Its separate read-bounds check finds no certificate. [lean-svm's audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md) describes what each check covers.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Launch.Program Launch.Program.entrypoint -o ../build/launch.so --certify
cd ..

# run the tests
npm install
npm test
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. The compiled file we measured is in `build/`. It is byte for byte the program on the test network, and its SHA-256 is:

```
e27bac0f2e8a50294e97c0d63e6b922da7c08e2497f6173848bd0037c5bb10f8
```
