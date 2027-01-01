# 008 · A vault for a trading bot

**Question.** A bot needs a key to trade. Can the owner hand it one without handing over the money?

**Short answer.** Yes, within a limit. Only the owner can take money out. The bot's key can only move a limited amount at a time into a till that belongs to the same program, and trade from there. So there is a limit for a whole day too. What is in the till can still be lost to bad trades.

This is a study for [Daemok](https://giwadex.com/daemok), our crew of trading bots. Daemok doesn't use it: it trades with practice money. The program is not audited and only on the test network.

## The vault

There are two keys. The **owner** puts SOL in and sets the limits. The **trader** is the bot.

| Instruction | Who signs | What it does |
| --- | --- | --- |
| `create` | the new account | Writes down the owner, the trader, the till, the launchpad and the limits. |
| `withdraw` | owner | SOL from the vault to the owner. |
| `set` | owner | New limits, or a new trader. |
| `draw` | trader | SOL from the vault to the till: at most `max`, once in `gap` seconds. |
| `swap` | trader | Buys or sells with what is in the till, on the one launchpad that was chosen at the start. |
| `bank` | owner or trader | SOL from the till back to the vault. |
| `take` | owner | Coins from the till to an account the owner names. |

The till and its coins belong to an address of this program. Nobody has a key for it. The launchpad in our tests is the one of [001](../001-launchpad).

## Proved

These cover the whole program: every instruction it accepts, whoever signs, and whatever the programs it calls do. They are in [`Whole.lean`](lean/Vault/Whole.lean), [`Coins.lean`](lean/Vault/Coins.lean) and [`Days.lean`](lean/Vault/Days.lean).

| Theorem | What it says |
| --- | --- |
| `vault_safe` | Only four things can happen to a vault. It stays as it was or gets more SOL, the owner changes the limits, the owner withdraws to their own account, or the trader draws into the till within both limits. |
| `outsiders` | Without the owner's or the trader's signature, the vault's settings don't change and its SOL doesn't go down. |
| `without_owner` | Without the owner's signature, the owner, the trader, the till, the launchpad and the limits stay the same. One instruction takes out `max` at most, and all of it goes to the till. |
| `coins_move` | An account that isn't this program's changes its data or its owner only in a swap signed by the trader, a `take` signed by the owner, or when the till pays its vault. |
| `loss_over_time`, `day_limit` | While the owner signs nothing, the vault loses in any 24 hours at most `max` × (86,400 / `gap` + 1), rounded down inside the brackets. It doesn't matter how many instructions are sent or who signs them. |
| `daemoks_day` | With 0.05 SOL once in 2 hours, that is 0.65 SOL a day at most. |
| `withdraw_accepted` | The program accepts every honest withdrawal. The owner gets exactly what they asked for, and no other account changes. It is in [`Accept.lean`](lean/Vault/Accept.lean). |

The day's limit counts one draw more than you may expect: 24 hours hold 12 gaps of 2 hours, and a draw at both ends makes 13.

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/vault.mjs`](test/vault.mjs) runs the compiled program in LiteSVM with Solana's real token program and our launchpad:

- deposits, draws, buys, sales and withdrawals, and 300 random steps with the limits checked after each
- a greedy bot that asks for the maximum again and again for three days. In its best 24 hours it gets exactly the 0.65 SOL of `daemoks_day`
- attacks, such as a second draw too early, another program in the launchpad's place, the vault of a thief with this till, and the bot's key used to withdraw. All are refused.

921 checks, 0 wrong. The program is 14,392 bytes.

## On the test network

On January 1, 2027 a bot traded through a vault on Solana's test network. It did what it may do, and tried what it may not. [`client/devnet.mjs`](client/devnet.mjs) sent these and checked every balance in between:

| Step | The network's answer |
| --- | --- |
| The owner makes a vault: 0.05 SOL at most, once in 2 hours | [accepted](https://explorer.solana.com/tx/3ZfVALFEbPeYmDSzZ2576Y9NwX784Cos4AcccvLCRoBj6CDhQ4FY7G4P6bomsqUJno83UYG6esFUEhctNzb8jZVq?cluster=devnet) |
| The owner puts SOL in | [accepted](https://explorer.solana.com/tx/CGTRVHb2mfFuXJkz5gejP8Kz7Nkjo8tXDjn1pk6EopGL5z8JvfzwpH6Y1y6n9KC3syiK8imbCfMS8TV4gbNqdRq?cluster=devnet) |
| The bot moves one lamport more than the limit | [refused](https://explorer.solana.com/tx/3nCmE5tGVfWyvbW2awH9nsCYqnANG2PFB6svg63ez6CDS5uiFx2sGKcw8cu7QwknyBphMCzwKsH85VGu9SrbmcKh?cluster=devnet) |
| The bot moves the limit to the till | [accepted](https://explorer.solana.com/tx/5rjFE2Yq8hTKwB3n9ALYEgskeTmkcosm8HHcPaSso6U43SwTkbasycpzdZ4Ga9x3awc5m6o3B5kizENrWwdjyGYD?cluster=devnet) |
| The bot moves more in the same 2 hours | [refused](https://explorer.solana.com/tx/3jHXfhi4Va3DZq5NzJLikzCos8keqv1kTa3zevEhUQ6fkszRedwd6bKvBanRNk5GayXXLKGh1zLZPRQ5nt95a4cB?cluster=devnet) |
| The bot buys | [accepted](https://explorer.solana.com/tx/rYczsybJf9PZTzRSofTfMjewqwcnEQK9AeaSWYfZyFPPqA8ZDamjVva144Y1UdR6BLtzK95iyBARpRYKhNEaoLc?cluster=devnet) |
| The bot withdraws from the vault | [refused](https://explorer.solana.com/tx/2DU6WHTRne7jjyX16wiZvLG525YfkngYovB1xqtb5bAUPcZJdxToHFEZGvpY6ag8vbYp4bNb2gmbHKYb4nHjywUq?cluster=devnet) |
| The bot takes the coins | [refused](https://explorer.solana.com/tx/dxpAHANDBwJYujcmxV54efyxmsDRSL5BpkoH6sTGQtjq1QFZp2hg2EsrWSHUmdKJSZxENuMuNoz6TvsJdj8F3wd?cluster=devnet) |
| The bot raises its own limit | [refused](https://explorer.solana.com/tx/2NzeveDfYn5myuj4E2uvdhGQX1DwYwih44aGWa9QDPyPoLAeqrez7ZH7uP3GPACsFZMkRH7QQQBjkBDL5wrpxnTj?cluster=devnet) |
| The bot sells everything | [accepted](https://explorer.solana.com/tx/558Zh9VbEEMi4BF9Ch2t3qgDYsFbYkUu4oj5NLqLDV2fM6wciLCaRUtSEQhafUfoJeFFpxAv1Rvus3BUUQJsdcsZ?cluster=devnet) |
| The bot puts the SOL back into the vault | [accepted](https://explorer.solana.com/tx/5MzEaZY35vVfbRTj42FV28vrjRaDqKv34XEeUwpqPDiWbSdoonZFs5JaAGqjHTfqy4VLYLGeq2cFf6Ax4p85pGy5?cluster=devnet) |

The bot's own wallet held 0 SOL before and after. A full round trip cost the vault 0.000597 SOL, which is the launchpad's 1 % fee on both sides.

- Program: [`C6dEVukJhJjgraz9Pdsxd3xrcTJdX4LBVUgmwomMGn2p`](https://explorer.solana.com/address/C6dEVukJhJjgraz9Pdsxd3xrcTJdX4LBVUgmwomMGn2p?cluster=devnet), byte for byte `build/vault.so`
- Vault: [`5P5uU2mpjgWsmABpHcLs9E3w39MYNj5EJSTiA8Wo5Uv2`](https://explorer.solana.com/address/5P5uU2mpjgWsmABpHcLs9E3w39MYNj5EJSTiA8Wo5Uv2?cluster=devnet)
- Bot: [`5eiMTHwarWnecGh1Vu1EkcqJ8gvyRgYkhYQL3XeTpXnV`](https://explorer.solana.com/address/5eiMTHwarWnecGh1Vu1EkcqJ8gvyRgYkhYQL3XeTpXnV?cluster=devnet)

## What a stolen bot key can still do

The vault limits how much is at risk. It doesn't make trades good. A thief with the trader's key could buy a worthless coin of their own with everything in the till, and draw `max` again after every `gap`, until the owner sets a new trader. `day_limit` says how much that is in a day. So the limits have to be small enough to lose.

## Not proved

- **That a swap's SOL and coins come back to the till.** The program checks that the coin account belongs to the till, and this is tested. It isn't a theorem.
- **That another vault can't sign for this till.** This needs two different vaults never to share an address, which comes from SHA-256.
- **The network's own rule for a deposit.** `withdraw_accepted` is about the program, which asks that at least one lamport stays. The network also refuses to leave an account with less than its storage deposit. So the owner can take everything above that deposit.
- **A limit on what is already in the till.** `day_limit` is about the vault. SOL and coins that are in the till at the start of the day come on top.
- **The upgrade key.** Whoever can replace the program can replace its rules. On the test network we still hold that key.

## Assumed

- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- For the day's limit: the network's clock doesn't go back, and without this program others can only send SOL to the vault.
- Solana's runtime behaves like lean-svm's model of it.
- The step from the Lean source to the compiled file. `build --certify` accepts this program, except that its separate read-bounds check finds no certificate.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Vault.Program Vault.Program.entrypoint -o ../build/vault.so --certify
cd ..

# run the tests
npm install
npm test

# test network: a bot trades through a vault and tries what it may not do
node client/devnet.mjs owner.json trader.json <vault program> <launchpad program>
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. `build/launch.so` is the launchpad of 001. SHA-256 of `build/vault.so`:

```
9be5bef6ac4337c9cd0b64cad15ea5adaecc509e202a611cdbea6271f5ca6bda
```
