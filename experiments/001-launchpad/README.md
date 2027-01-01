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
| `sell_accepted` | The program accepts every honest sale and pays what the rules say. |
| `buy_whole`, `sell_whole` | An accepted trade is exactly the trade of the rules. The trader pays and gets exactly those amounts, and no other account changes. |
| `claimCreator_whole`, `claimPad_whole` | A fee payout is exactly the payout of the rules. |
| `known_instruction` | The program has no sixth instruction. |
| `whole` | Any accepted transaction about a curve is one step of the rules. |
| `whole_history` | After a launch and any number of such transactions, with other people's activity in between, the curve's account still holds all the SOL it owes to holders and every unpaid fee. |

[`Accept.lean`](lean/Launch/Whole/Accept.lean) is the other direction. The theorems above say what an accepted transaction does. `sell_accepted` says that an honest sale is accepted: the seller signed, has the coins, asks for no more than the rules pay, and sends the right accounts. `HonestSale` lists every condition, and [`AcceptExample.lean`](lean/Launch/Whole/AcceptExample.lean) shows a chain on which all of them hold.

Writing it down showed us two things that the tests had not:

- **A very small sale can pay nothing.** In the example, selling less than about 0.0335 of a coin pays 0 lamports after rounding. The seller's price limit prevents it when it is above 0.
- **A seller who is also written as the delegate of their own account** is left out. The token program then counts the delegate's allowance and not the balance.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/launch.mjs`](test/launch.mjs) runs the compiled program in LiteSVM with Solana's real token program:

- 400 random trades by four wallets, each compared with the rules, and then everybody sells everything
- 38 attacks, such as selling somebody else's coins, a fake token program, the vault of another coin, or a launch with coins held back. All are refused.

1,299 checks, 0 wrong. The program is 13,336 bytes. A buy takes 3,142 compute units, a sale 1,979 and a fee payout 315, the calls to other programs included.

We also ran it on Solana's test network on December 31, 2026: a launch, a buy, a sale, a fee payout, and a sale of everything that was left. All coins came back to the vault.

- Program: [`B9VFviEcddU4FnC25xAEZdTvKj2LggvYufQSggq4datY`](https://explorer.solana.com/address/B9VFviEcddU4FnC25xAEZdTvKj2LggvYufQSggq4datY?cluster=devnet)
- First coin: [`8h8dbn2LFUUhVxRw5GC79KEQYUbvcBs6o3aFgoxnoXvC`](https://explorer.solana.com/address/8h8dbn2LFUUhVxRw5GC79KEQYUbvcBs6o3aFgoxnoXvC?cluster=devnet)

## Not proved

- **That every honest launch, buy and fee payout is accepted.** This is proved for sales. The others are tested.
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
