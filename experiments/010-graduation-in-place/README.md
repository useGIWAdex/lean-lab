# 010 · A coin that graduates without moving its money

**Question.** In [009](../009-pool) the pool keeps its promises, but somebody has to carry the SOL and the coins from the curve to the pool. That step wasn't part of any proof. Can it be one instruction that anybody may send and nobody can misuse?

**Short answer.** Yes, if nothing moves. Here the curve turns into the pool inside the same account. Graduation changes two numbers and one byte. No SOL and no coin goes anywhere, so there is no moment at which somebody else holds them. This is proved for the whole program.

Not audited, and only on the test network. The graduation itself ran only in our tests, because it needs 85 SOL.

## How it works

The curve of [001](../001-launchpad) counts 30 SOL and 73,000,000 coins that don't exist. They only shape the price. The pool of 009 uses the same formula with real amounts. So to graduate, the program takes those two numbers out of the formula.

- One coin, one account, two stages. The program has six instructions: launch, buy, sell, two that pay out fees, and graduate.
- **Graduate** needs no signature from the creator or the platform. It names one account, the coin's own.
- It is accepted once, and only when the pool's price would not be below the curve's. That is at about 85 SOL.
- The curve stops selling shortly after that moment, at about 85.4 SOL. The reason is under "What we learned".
- The fee is the same in both stages: 1 % of each trade, 80 % to the coin's creator and 20 % to the platform.

## Proved

[`Rules.lean`](lean/Graduate/Rules.lean) describes the coin in natural numbers. These hold after any sequence of buys, sales, fee payouts, gifts and graduation:

| Theorem | What it says |
| --- | --- |
| `can_always_sell` | In both stages, any amount in people's wallets can be sold, all of it at once included, and the SOL for it is there. |
| `only_sales_and_fees` | SOL leaves only for a sale at the formula's price, or as fees already earned. Graduation is neither. |
| `graduation_moves_nothing` | The SOL, the coins in the vault and the unpaid fees are the same before and after. |
| `graduates_once` | After a graduation, no other one is ever accepted. |
| `price_kept` | The pool's first price is not below the curve's last one. |
| `never_thin` | A coin graduates with at least 85 SOL and 206,000,000 coins in its pool, whatever trades came before. |
| `floor`, `floor_of_all` | From then on part of the SOL can never leave: at least 17.51 SOL for every graduated coin, even if everybody sells everything. |
| `supply_fixed` | The coins in the vault and outside it are always 1,000,000,000 together. |
| `buy_split`, `sell_split` | The fee and its two shares are always the ones above. |

[`Moment.lean`](lean/Graduate/Moment.lean) compares the two stages at the moment of graduation, without fees. `first_sale_keeps` says that a first sale in the pool brings at least the share of the supply that is in wallets, times what the curve would have paid. `of_ready` shows that this covers every coin that this program can graduate.

[`Matches.lean`](lean/Graduate/Matches.lean) shows that the program's 64-bit arithmetic gives exactly the numbers of the rules. [`Whole.lean`](lean/Graduate/Whole.lean) and [`Whole/`](lean/Graduate/Whole) cover the whole program from its entrypoint:

| Theorem | What it says |
| --- | --- |
| `graduate_whole` | An accepted graduation is exactly the one of the rules. The account keeps every lamport, and no other account changes. |
| `launch_whole`, `buy_whole`, `sell_whole`, `claimCreator_whole`, `claimPad_whole` | The same for the other five instructions. |
| `known_instruction` | The program has no seventh instruction. |
| `whole_history` | After a launch and any number of transactions, the account holds all the SOL of its formula and every unpaid fee. |
| `once_on_chain` | After an accepted graduation the program never accepts another one for that coin. |
| `floor_on_chain` | The floor holds for the real account: no transaction by anybody can take it below. |
| `graduate_accepted` | When the moment has come, the program accepts the graduation from anybody. In [the example](lean/Graduate/Whole/AcceptGraduateExample.lean) no one signs it. |
| `launch_accepted`, `buy_accepted`, `sell_accepted` | The program accepts every honest launch, buy and sale. Buys and sales in both stages. |

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What we learned

**Our first version could be robbed, and its proofs were all correct.** It let the curve sell almost everything before graduation. Then somebody could do this in one go:

1. Others have paid 80 SOL into the curve.
2. The attacker buys nearly all the coins that are left, for 335.11 SOL.
3. The attacker graduates the coin. The pool has plenty of SOL and hardly any coins, so its price is far too high.
4. The attacker sells back and gets 406.85 SOL. The other holders can still sell, for nothing.

Every theorem was true: selling was always possible, and the price didn't fall. None of them said that the pool has to be a reasonable one. We saw it when a test printed a coin that graduated with 411 SOL.

Now the curve stops selling just after the right moment. `never_thin` is the theorem that was missing. In the same attack today, the buyer pays 6.24 SOL and gets 6.01 SOL back.

**What a holder gives up is the same as in [003](../003-graduation) and 009.** If everybody sells right after graduation, they get 79 % of the SOL together. The rest stays for good.

## Tested

[`test/graduate.mjs`](test/graduate.mjs) runs the compiled program in LiteSVM with Solana's real token program:

- 780 random trades on five coins, each compared with the rules. A stranger tries to graduate the coin after nearly every one of them, and the program must accept it exactly when the rules do.
- the exact moment: with one lamport less the program refuses, with one more it accepts
- the attack above, with 1, 20, 60 and 85 SOL from other buyers. It loses money each time.
- everybody sells everything, before and after graduation
- other attacks, such as graduating twice, too early or with another account, launching again on a graduated account, taking the pool's SOL or coins, or the same account given twice. All are refused.

3,478 checks, 0 wrong. The program is 13,880 bytes. A graduation takes 256 compute units, a buy 3,265 and a sale 1,985, the calls to other programs included.

## On the test network

On January 1, 2027 the program ran on Solana's test network. [`client/devnet.mjs`](client/devnet.mjs) sent these and checked the balances in between:

| Step | The network's answer |
| --- | --- |
| A coin is launched | [accepted](https://explorer.solana.com/tx/4zbFj7K6XyuxCSBUp1eC5nppcx5H7ypgnmfWMgAhzFLpTGVwGGxCk2AjMLsPy3wmCPVoLuike1hpnPWyebgknv7S?cluster=devnet) |
| Graduation of a new coin | [refused](https://explorer.solana.com/tx/5Xy7wBvFRYemiy5vbFVjGepVjTtEWqrmvwZeoP45yFwfwwFWfb3eRJXYe2P58VnE25j5CV8MSj6LAngwMmC1uXg2?cluster=devnet) |
| A buy of 0.05 SOL | [accepted](https://explorer.solana.com/tx/4z5SZoVXvaxwJmD8t2jXBcw4EAZGyVmT6v6gJjn525odBSprZqkpnP9anzw9UoJ7CTNyYGy7TFjhZb2qQZRLxvKv?cluster=devnet) |
| Graduation with 0.0495 SOL on the curve | [refused](https://explorer.solana.com/tx/4Pnz6wKuWnAyo1prmP4G2STTFAXanAva5eWv8oufdKvCa7k9VSQAVB7nCmiepvLAJTdsKDSveveCc5MtGQqRrzGp?cluster=devnet) |
| A buy of more than the curve sells | [refused](https://explorer.solana.com/tx/2YQYGh8q7BNSWUihnzU32JBAGXAEpjASdHs2xQQg3ywPurVu966RzNd1wN3CFcrwS6wyGmHJaqkF5fGFubMoEPzT?cluster=devnet) |
| The creator takes SOL with the account's own key | [refused](https://explorer.solana.com/tx/2Ayp6tKfx5euRQJA9kD8ZXdZAP3sfju5rwV3ViVGuh1piXDtemxqKcbsW8tbF57D42kejbyoTmR9mU42jx4Tb3s?cluster=devnet) |
| Every coin outside is sold at once | [accepted](https://explorer.solana.com/tx/eakuHj7uUm4tvEJT5B7PFD5XD1babALSEVZzYuRbipDhSc7tTy9w24ESmCXqje4GTFRWQwf57dR6VWkpWi6i4aJ?cluster=devnet) |
| The creator's fees | [accepted](https://explorer.solana.com/tx/27SLBCX1nRJC4SVrLYEQk5rP1aJGbymzuaBXz6pU9nWjsVPV2Hb9zZrCCC4StXFH43o6KbmBN3i7cFYTmQJVSSLv?cluster=devnet) |

- Program: [`CRoDQVeECAPDG4UGaxej11LVea8xkGwXdNgpDQww4x9p`](https://explorer.solana.com/address/CRoDQVeECAPDG4UGaxej11LVea8xkGwXdNgpDQww4x9p?cluster=devnet), byte for byte `build/graduate.so`
- Coin: [`4JeoBwbqzMbZSyCxeVmXvFAj62Yci4AymmSvmY8Zaj1h`](https://explorer.solana.com/address/4JeoBwbqzMbZSyCxeVmXvFAj62Yci4AymmSvmY8Zaj1h?cluster=devnet)

No coin has graduated there yet. That needs 85 SOL, and the limit is part of the program, so a cheaper version would be a different program.

## Not proved

- **That nobody can profit from the graduation.** `never_thin` rules out an empty pool. That buying, graduating and selling back always costs money is tested, not proved.
- **How far the price can rise at graduation.** It can't fall. In the tests it rises by less than 0.23 %.
- **That a buy of the right size always exists.** The last buyer has to stop between 85.0 and 85.4 SOL. A bigger buy is refused as a whole.
- **That every honest fee payout is accepted.** This is tested.
- **That somebody sends the graduation.** Anybody can. Until then the coin stays on its curve, where holders can sell as before.
- **Any comparison with the curve after the first trade in the pool.**
- **The upgrade key.** Whoever can replace the program can replace its rules. On the test network we still hold that key.

## Assumed

- Solana's runtime does what it says, and the token and system programs behave like lean-svm's models of them.
- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- Two accounts of a coin never hold more than its supply together, and the coin is never marked as wrapped SOL. The token program keeps both true.
- Without this program, others can only send SOL to the coin's account or coins to its vault.
- The step from the Lean source to the compiled file. `build --certify` accepts this program, except that its separate read-bounds check finds no certificate.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Graduate.Program Graduate.Program.entrypoint -o ../build/graduate.so --certify
cd ..

# run the tests
npm install
npm test

# test network
node client/devnet.mjs key.json <program>
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. Most files in `Whole/` are adapted from 001. SHA-256 of `build/graduate.so`:

```
ff17bf622f0288eaf8a56e55d1b587d1df61f2bb281ee3c0d3ecd4763b02fc89
```
