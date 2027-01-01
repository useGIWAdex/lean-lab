# 004 · A lock that opens little by little

**Question.** Someone says their tokens come free evenly between two dates. Can a program prove that they never take out more than the time passed gives?

**Short answer.** Yes, for this program. Whatever the network accepts from it, everything the owner has taken out so far is at most the share that is free at that moment, and the rest is in the vault. That is proved for every instruction, every signer and every history.

Not audited. Test network only. You can try it at [giwadex.com/lean](https://giwadex.com/lean).

## The program

- `create` writes down a vault, its coin, an owner, a first date and a last date. The total is what the vault holds at that moment. The program refuses an empty vault, and a vault that anyone else may move, spend from or close.
- `withdraw` gives the owner the amount they ask for, if it is free and not taken yet. Only the owner can ask.
- There is no admin and no third instruction. Nobody can change the dates, the total or the owner.

Before the first date nothing is free. Between the two dates it is `total · (now − start) / (end − start)`, rounded down. From the last date on it is everything.

Coins sent to the vault later are not part of the total. They can't be taken out, not even at the end. Wrapped SOL is refused.

## Proved

The last four are about the program from its entrypoint, starting with the bytes of a transaction and ending with the accounts on the chain. They are not about a simplified model.

| Theorem | What it says |
| --- | --- |
| [`Rules`](lean/Vest/Rules.lean) | The free share is 0 until the first date, never shrinks with time, is never more than the total, and is all of it from the last date on. In between it is the even share, less than one unit short. |
| [`create_starts`](lean/Vest/Start.lean) | After an accepted `create`, the account holds the dates, owner, coin and vault that the transaction names. The total is what the vault holds and nothing is taken. The vault belongs to an address derived from this account. Nothing else on the chain changed. |
| [`takes_its_share`](lean/Vest/Share.lean) | An accepted instruction about a vesting account is a withdrawal signed by its owner, on the first date or later. All that was taken, this withdrawal included, is at most the free share. The vault has exactly that many coins less and the receiver exactly that many more. Nothing else changed. |
| [`never_too_much`](lean/Vest/Whole.lean) | The same guarantee after any accepted transaction to the program, whoever signed it and whichever vesting account it was about. |
| [`always_the_rest`](lean/Vest/Whole.lean) | After any number of transactions, in any order, with other people's activity in between: the vault holds at least the total minus the free share. |
| [`withdraw_accepted`](lean/Vest/Accept.lean) | The program accepts the owner's honest withdrawal of anything up to the free share. The receiving account gets exactly that much, and no other holder's account changes. |

There is no `sorry`, and the theorems rest only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/vest.mjs`](test/vest.mjs) runs the compiled program in LiteSVM with Solana's real token program. At ten moments, from before the first date until after the last, it asks for one coin too many, for huge numbers, as somebody else and without the owner's signature. It tries wrong vaults, coins and accounts, the same transaction twice, two withdrawals in one transaction, and a supply of 2^64 − 1. Then it makes 300 withdrawals at random times and compares each with the rule.

473 checks, 0 wrong. The program is 9,448 bytes. Creating a vesting account takes 2,582 compute units for the whole transaction, and a withdrawal 2,090.

We also ran it on Solana's test network on January 1, 2027. We locked coins for five minutes and took some out while the time was running. Asking for too much, signing as somebody else and moving the coins straight out of the vault were all refused.

- Program: [`EaeuTo1hqxqcC46Dj4u3jCDcyBuqJQDtUXumK2nxw76y`](https://explorer.solana.com/address/EaeuTo1hqxqcC46Dj4u3jCDcyBuqJQDtUXumK2nxw76y?cluster=devnet)
- A lock that opens until 2030: [`8GzP3UTDPfH5ezCc4rMMD23sSVVvBa1M5j8DmqbjeUuN`](https://explorer.solana.com/address/8GzP3UTDPfH5ezCc4rMMD23sSVVvBa1M5j8DmqbjeUuN?cluster=devnet)

## Not proved

- **That no coin can be frozen in the vault.** `withdraw_accepted` needs a vault and a receiving account that nobody has frozen. The issuer of some coins can freeze accounts, and the program doesn't refuse such coins. `HonestWithdrawal` lists every condition, and [`AcceptExample.lean`](lean/Vest/AcceptExample.lean) shows a chain on which all of them hold.
- **The upgrade key.** Whoever can replace a program can replace its rules. The theorems are about this program only, so a real lock would need that key to be gone.

## Assumed

Each of these is a hypothesis you can read in the theorems, or a step outside them.

- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- The token program behaves like lean-svm's model of it.
- Nobody has a key for the vault's authority, and the transaction doesn't bring another vesting account that gives the same address through SHA-256.
- For `always_the_rest`: without this program, others can only send coins to the vault. Solana guarantees this by letting only an account's own program change its data.
- The network's clock is the time the theorems speak about. If it runs ahead of the real time, coins come free that much sooner. `always_the_rest` holds for the latest time that the clock has shown, so a clock that stops or goes back breaks nothing.
- The step from the Lean source to the compiled file. `build --certify` accepts it: lowering, optimization and refinement pass. Its separate read-bounds check finds no certificate. [lean-svm's audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md) describes what each check covers.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Vest.Program Vest.Program.entrypoint -o ../build/vest.so --certify
cd ..

# run the tests
npm install
npm test
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. SHA-256 of `build/vest.so`:

```
38afde8872adb01609d82a0f95c0dfcb685279ac340ea2c1d39aa1f603c6d6d3
```
