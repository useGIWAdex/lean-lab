# 011 · A launchpad where the creator picks promises

**Question.** In [010](../010-graduation-in-place) every coin has the same promises. A creator may want others: a lower fee, a lock on their own coins, a refund. Can one program offer a choice, and can one proof cover every choice?

**Short answer.** Yes. The creator picks at the launch, and nothing can change it later. The theorems are about all choices that the program accepts, so no coin needs a proof of its own. They cover the whole program, from its entrypoint.

Not audited, and only on the test network. There we ran one coin of each kind, with two graduations.

## What a creator picks

| Choice | Values | What the program keeps |
| --- | --- | --- |
| Fee | 0 % to 2 % of each trade | It is never another number. 80 % goes to the creator and 20 % to the platform. |
| Way to grow: **stays** | | The coin never graduates. All the SOL on its curve is there for the holders, for good. |
| Way to grow: **leaves its curve** | | The curve turns into a pool in the same account, as in 010. |
| Way to grow: **has a goal** | | Everybody pays the same price, without a fee. Until the goal is reached, a sale gives the money back to the lamport. Then the pool opens at that price. |
| Start of the curve, or the goal | 0.01 to 100 SOL | |
| Own coins that wait | two dates | What the creator buys this way stays in the vault. Nothing comes out before the first date. From then on it comes free evenly until the last date. |
| Patient creator | yes or no | The creator's fees are paid only after the pool has stood a whole day at or above the highest price before it opened. |

There are eight instructions: the six of 010, and two for the coins that wait. None of them changes a choice.

Smaller starts make a graduation cheap enough to watch. A curve that starts at 30 SOL graduates when buyers have paid about 86 SOL. One that starts at 0.01 SOL needs about 0.029 SOL.

## Proved

[`Rules.lean`](lean/Promises/Rules.lean) and [`Patient.lean`](lean/Promises/Patient.lean) describe the coin in natural numbers. These hold for every choice and after every history:

| Theorem | What it says |
| --- | --- |
| `choices_stay` | No instruction changes a choice. |
| `can_always_sell` | Anybody can sell any amount that is in people's wallets, all of it at once included, and the SOL for it is there. Before a goal is reached, the amount has to be worth whole lamports. |
| `only_sales_and_fees` | SOL leaves only for a sale at the formula's price, or as fees already earned. |
| `supply_fixed` | The coins in the vault and outside it are always 1,000,000,000 together. |
| `buy_split`, `sell_split`, `fee_at_most` | The fee is exactly the one that was picked, and never above 2 %. |
| `never_graduates`, `curve_covers_all` | A coin that stays never gets a pool, and its SOL covers all coins outside. |
| `held_never_early`, `nothing_before_cliff` | The creator has never taken more of the waiting coins than the dates allow, and none before the first one. |
| `held_is_there`, `release_moves_only_held` | The waiting coins are really in the vault. When they come out, the price and the SOL stay the same. |
| `held_buy_is_a_buy` | The creator pays the same price for them as everybody else. |
| `same_price`, `full_refund` | Before the goal, every lamport buys the same number of coins, and what somebody paid comes back to the lamport. |
| `everybody_together`, `only_refunds` | All buyers can leave before the goal, one after the other or together. Nobody else gets SOL. |
| `goal_in_reach` | One buy of exactly the missing SOL always reaches the goal, so nobody can block it. |
| `opens_at_that_price` | The pool starts with the whole goal, at the price that everybody paid. |
| `graduates_once`, `price_kept`, `never_thin`, `floor` | The promises of 010, now for every start of the curve. |
| `paid_only_after_a_good_day` | A patient creator is paid only when the price was high enough after every trade of the last day. |
| `no_quick_claim` | Pushing the price up and taking the fees in the same moment doesn't work. |
| `nobody_paid_more` | When such a creator can be paid, the price is at least what anybody paid before the pool, the fee not counted. |

[`Whole.lean`](lean/Promises/Whole.lean) and [`Whole/`](lean/Promises/Whole) say it about the real accounts:

| Theorem | What it says |
| --- | --- |
| `launch_whole`, `buy_whole`, `sell_whole`, `claimCreator_whole`, `claimPad_whole`, `graduate_whole`, `held_whole`, `release_whole` | Each accepted instruction is exactly one step of the rules, and no other account changes. |
| `known_instruction` | The program has no ninth instruction. |
| `whole_history` | After any number of transactions by anybody, the accounts show a state that the rules can reach. |
| `choices_on_chain`, `held_on_chain`, `stays_on_chain`, `refundable_on_chain`, `patient_on_chain`, `once_on_chain`, `floor_on_chain` | The promises above, for the bytes and lamports on the chain. |
| `launch_accepted`, `buy_accepted`, `sell_accepted`, `graduate_accepted` | The program accepts every honest launch with any allowed choice, every honest buy and sale, and a graduation at the right moment by anybody. |
| `held_accepted`, `release_accepted` | It accepts every honest purchase of coins that wait, and gives out every waiting coin that the dates have set free. |
| `claimCreator_accepted`, `claimPad_accepted` | It never refuses the fees that wait, whoever asks. A patient creator is paid as soon as the day is over. |

### What "honest" means in the last two rows

These are all the conditions. A wallet can check each of them before it sends the transaction. One concrete chain on which all of them hold is in [`AcceptMoreExample.lean`](lean/Promises/Whole/AcceptMoreExample.lean) for each instruction.

For all of them:

- The coin was launched here, so its account shows a state of the rules. `whole_history` proves that this stays true.
- The accounts are the ones that `client/promises.mjs` lists, all different, and the instruction data is what it builds.
- Accounts that exist hold some lamports, and none holds more than 10 MiB of data.

| Instruction | Also |
| --- | --- |
| The creator buys coins that wait | The creator signs. The clock shows a date before the first one of the coin, and no waiting coin has come out yet. `nothing_before_cliff` proves that none can have. The payment is worth at least a millionth of a coin, and the curve keeps as many coins as its stage asks for. The creator asks for no more coins than the price gives. The SOL comes from a plain wallet that has it. The coin's account is not a program. Its lamports, the payment and 100 SOL fit in 64 bits together. |
| Waiting coins come out | The creator signs. The clock shows a date. The amount is more than zero, and with what came out before it is at most what the dates allow now. The coin, the vault and the vault's authority are as the launch checked them. The vault and the receiving account are usable accounts of the coin: they exist, aren't frozen and aren't programs. |
| The creator's fees | The address is the one that launched the coin. Its balance and the fees fit in 64 bits together. For a patient creator: the coin has its pool, the price has been high enough since a noted moment, and a day has passed since then. Nobody has to sign. |
| The platform's fees | The address is the platform's. Its balance and the fees fit in 64 bits together. Nobody has to sign. |

There is no `sorry`. The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## What we learned

**A refund can be blocked with a few lamports.** In our first version a sale before the goal was rounded down, as everywhere. Then anybody could sell a little more than one lamport's worth. The number of coins left would never fit the goal again, and the pool could never open. Now such a sale has to be worth whole lamports, and `goal_in_reach` is the theorem for it.

**"Above its opening price" was the wrong promise.** A curve can be bought past the right moment and sold back before somebody sends the graduation. Then the pool opens up to 0.62 % below the highest price that somebody paid. So the program notes the highest price before the pool, and the creator waits for that one.

**The patient creator can be kept waiting.** Somebody with enough coins can push the price down for a moment once a day and buy back. In our test that cost 0.0099 SOL and 1 % of the coins used. Nobody earns anything from it, and the fees aren't lost, but they wait. The promise can also be met with money: a creator who holds the price up for a day is paid.

## Tested

[`test/promises.mjs`](test/promises.mjs) runs the compiled program in LiteSVM with Solana's real token program:

- random trades on 13 coins with different choices, each compared with the rules. Anybody tries to graduate the coins and to claim the fees in between, and the program must accept it exactly when the rules do.
- the exact moment of graduation for the smallest and the largest curve, and the buy that reaches a goal
- refunds while strangers trade and pass coins on
- the day of a patient creator, with dips, clocks that jump, and a buy, claim and sale in one transaction
- buying all that is left, graduating and selling back. It loses money each time.
- other attacks: launches with choices that aren't allowed, waiting coins too early or for somebody else, a fake clock, a second graduation, a wrong vault, the same account given twice. All are refused.
- one thing wrong at a time: an instruction that goes through is changed in one place, such as another vault, a program that says yes to everything in place of the token program, or a limit that is off by one unit. All are refused.

8,821 checks, 0 wrong. The program is 22,824 bytes. A buy takes 3,177 to 3,583 compute units, a sale 1,910 to 2,448 and a graduation 268 to 720, the calls to other programs included.

## On the test network

On January 1, 2027 [`client/devnet.mjs`](client/devnet.mjs) ran three coins on Solana's test network and checked the balances in between. The program is [`33iBEE31uecuPPYv6oHQgvP7tM3ZGz4X8DyQmHk9aL6k`](https://explorer.solana.com/address/33iBEE31uecuPPYv6oHQgvP7tM3ZGz4X8DyQmHk9aL6k?cluster=devnet), byte for byte `build/promises.so`.

**A coin that stays on its curve, with a fee of 0.5 %** ([the coin](https://explorer.solana.com/address/BwsWo2MZVjTWC2dqmB4sAGhFz9Ct619PiTSS9UZEaQAD?cluster=devnet))

| Step | The network's answer |
| --- | --- |
| Launch | [accepted](https://explorer.solana.com/tx/4ZMWat9sMJsva5YFjAzPYyjHfFjV7gNtdBrgnm62z6hq85f8Luui64aA8SAzxAVRcaGdqZ8n4fERpnqf4ZGmbBp8?cluster=devnet) |
| The creator buys coins that wait | [accepted](https://explorer.solana.com/tx/3Mibi7QeYnjhRJtjEYZ3bDcisq3e9pD6mRtY46PYweDruHJmteWSGkjhvweX6B1a3UzmaPv6zzmcfJcVGcWV4Hvg?cluster=devnet) |
| One of them comes out before its date | [refused](https://explorer.solana.com/tx/5A1pUtKopeo5ohdVZAngHNVB8cejQHvho4aReXrdJGxxdyJ3DWeWhb9GQGpvZCdUYgipWHkhrTniJ4PFsd4YCw9U?cluster=devnet) |
| A buy of 0.1 SOL | [accepted](https://explorer.solana.com/tx/2FdTjjejbnv3AsqkWyhEf6KpEnPwPmAQ86PdDRhbAFpLdQsw13VvvjtjrSrag9aatnRvVnzo6icZFgGqvRDDVFJL?cluster=devnet) |
| Graduation | [refused](https://explorer.solana.com/tx/4G9e84fHov9t9QF1HXbeQHTFygSGwDoMQMKMvze1jxaXUPuPe9fwBisHwgccaqXgNwihe6AyvwpvSHPNcGcx2ppL?cluster=devnet) |
| The creator takes SOL with the account's own key | [refused](https://explorer.solana.com/tx/2sZn3jndWez1wbFeQzCvXNJKEQNSpMSBt6ywgTQRNwb7vYTDYBYxJywUZfuyDMCxYtTq27Go2hAXxrPfopXXyCFs?cluster=devnet) |
| Everything in wallets is sold at once | [accepted](https://explorer.solana.com/tx/4L5xj7e3HbBgWSBnfTyPNb88aqkJjQhtgWpaurDEtELA6C31HkrSRFriKLkjKykkHrSKnaLuhv3cnEps57fTYXYJ?cluster=devnet) |
| All waiting coins right after the first date | [refused](https://explorer.solana.com/tx/DoyXbspPWeSKLZBMnmG9XemFr4hYr3uKHg4swrnzdK7qAsnGjzMysCmpCGFXRUQC7BAnH3YpRYyEoUSerY8SCEM?cluster=devnet) |
| The creator buys more of them after the first date | [refused](https://explorer.solana.com/tx/3kXjozzL4o5Pt5Na1gZuaFgFStJxwAn1znwzg1zBuPcQ2VGUFNqkfZEsToeGmthhwiz7f1pUw5v4yvnZhxfr6Lqf?cluster=devnet) |
| All waiting coins after the last date | [accepted](https://explorer.solana.com/tx/3oGK5ozB5ERGyVQ7AaMhtvGz6waZhoCC3UPAApTqZk6hWiEo9G6ot9nf62WUFdfCNqPYDtbugCqvx9hD6AEYxBn6?cluster=devnet) |
| The creator sells them | [accepted](https://explorer.solana.com/tx/5v7uPzPLJK4FxT7nj1TvUxk4TMNgrcR2Vtn8uvRMkm25X2ZJC3AP2hUfCmc3U1syTj3HBo525RVA1MFBZuqqRHcT?cluster=devnet) |
| The creator's fees | [accepted](https://explorer.solana.com/tx/4znmeWR5gcPF2KobL7RUKsoCPRM8ZH6AEMNpWiQT5XTYujiVfPJSKSMKuLqSzihBQqKWc1fxprM5PguuhguNjuog?cluster=devnet) |

**A coin that leaves its curve, with a patient creator** ([the coin](https://explorer.solana.com/address/49sKiekF3vLwMK73JeiAAgf6t35oc3DVr9p2yaoYL64D?cluster=devnet))

| Step | The network's answer |
| --- | --- |
| Launch | [accepted](https://explorer.solana.com/tx/4LT59DcWiJCnUTJy85sPZEfNgF9M4gzm6JpF8Ub1A9Qs3H5GG9wHx8TGbTpiRfzgxPAayVVvQCejcdhH6GfFyEsy?cluster=devnet) |
| A buy of 0.02 SOL | [accepted](https://explorer.solana.com/tx/5JmgrjCJzoZyfGwxmSVH7yq1XEn6fMzhLmbGTE1t1nmgS4Vt7eYdKTJKqnzjNbk2kJfRKd2WbkHpAHFHdGSHkycW?cluster=devnet) |
| Graduation too early | [refused](https://explorer.solana.com/tx/3hX5kfcua1oL37u5WVwFPWcob6qSLB6xqQWBYeRPAqnt34saAnfFXEwsPZiXwT6dE1AZsPpAjH9R9hU8Ew2Gwv3a?cluster=devnet) |
| The buy that reaches the moment, 0.008625043 SOL | [accepted](https://explorer.solana.com/tx/4e9NaquTG595UgEttn5CbdjjoiaddWfhYBh2EgJcSbfKaMD8hxCcUY1EhhvGUetvt2gYCRRqFguaw9tfvdHSsg3q?cluster=devnet) |
| Graduation | [accepted](https://explorer.solana.com/tx/2QFYVgSCSGbEykv45tTLQyWjh5NbrXs4TYm8Tbcak87zNqUoo99EyeprscC12jnvbvsJgZ76KZHPkp34g6KPz9tN?cluster=devnet) |
| A second graduation | [refused](https://explorer.solana.com/tx/5ag11CaRsK6zno2EHHRtymSeQzscAhRMpV4v3fs6nA4UWGLrESH3mh3kxphvsLrpPt6WeVv4x7mQu1ZPVTCbYGog?cluster=devnet) |
| The creator's fees on the first day | [refused](https://explorer.solana.com/tx/4XkKnf16ajJm6vigAuUwftdB5vsfJrttkP68ATSS2vAnF2FaUY4q5BbAFXP2xukqEhSapA45y2WT7kr5kpqvEyW4?cluster=devnet) |
| Everything in wallets is sold at once | [accepted](https://explorer.solana.com/tx/5avRo82MV2Eu8xgb1gRNh2chzerstudAL6y22MTPwn12mEhYy3KbLeLqeR8Jp9MitnUEBqM752gkSAgDQTEXdfPR?cluster=devnet) |
| The creator's fees while the price is low | [refused](https://explorer.solana.com/tx/5jtCGG582WkEZsrtB9X48kaZ2fDCHoEuCmzwbqJwzFDAReL7GxqCKCqCiATeuLeMvJt6Niaz14frjizPJCTwKNFy?cluster=devnet) |

**A coin with a goal of 0.02 SOL** ([the coin](https://explorer.solana.com/address/J3mheSW3jQEvNppEhPCNkVuKyyqeAaC9S2J5Cawm29jp?cluster=devnet))

| Step | The network's answer |
| --- | --- |
| Launch | [accepted](https://explorer.solana.com/tx/3Nr2Eqx8RFmmenSQyAXRd8MnxPqJXz1WtNhA4GCsAUVuihFyZJn7beCH1XJm3gPtgzJ9tRckQMjWAmB1rWkq3PqR?cluster=devnet) |
| A buy of 0.01 SOL | [accepted](https://explorer.solana.com/tx/3sqU9pxmqjrwtZXpkoQA8pEuDygLdhLiwda5XQcYfxjKrKB2PoSYbkaaFMYvmJhGBvXBCW6Wu5XBURG6Xw8FYYcZ?cluster=devnet) |
| The money back | [accepted](https://explorer.solana.com/tx/gHvdKg4xgzhRqAYKobkpGQnagXxw2SDbikCyaLyeBzA9eEdSEivadA9SjmhoTd7kTsw8PTECEVYu8ZiPRpasV9G?cluster=devnet) |
| Another buy of 0.01 SOL | [accepted](https://explorer.solana.com/tx/2652iLhkUDGhVR7BXXjo3AVekUFMokj4gRL2Qd5SoRCieocvcKtX2ikMhYKqNCoL2dwu8qbDLcVJ235zRVaXbwtP?cluster=devnet) |
| Graduation before the goal | [refused](https://explorer.solana.com/tx/2ZUh9VVYu7CyNapwoDxXeqWMeh9WpWe8ae5GdpjtFx56GDUzzAZiGUpYMpCmF9YTQ5bVECkVcqpU6Y8XGQvXN2sD?cluster=devnet) |
| A sale of less than one lamport's worth | [refused](https://explorer.solana.com/tx/2nf4Yo3suhjuA9cRKogWSrAua7nEWDAZuZQVzLneHYr8v3mgYoxACnSK6eXnDiSsnzmj9ydZfatojhB6S37PN5Y8?cluster=devnet) |
| A buy of more than what is missing | [refused](https://explorer.solana.com/tx/4HyKwstaFDr9v2H6TFwdUScyAJYtmgxPtxZBXRU91YyypsujNPhdrxfMGtuyBketXNFw9MDLs8V39jzipDsDzQZk?cluster=devnet) |
| The last buy and the graduation together | [accepted](https://explorer.solana.com/tx/3RRbudt5vVTv8gniGzBVsrLJrchtXHnR1BHpztSFJv8Y68WWoZU6eHp3jZ5c8ypGN2THF1sthyUfdvf8kzzc4Nv8?cluster=devnet) |
| A second graduation | [refused](https://explorer.solana.com/tx/27DmKWVjci6WBJY2tUNK36i69PHkuj4CVsZ887MgamzYpakECWa2JcpRdqR2AkPoqJtXqe6LDassUQY5hCiujxTq?cluster=devnet) |
| Everything in wallets is sold at once | [accepted](https://explorer.solana.com/tx/wSfWx1z6f8gXB5crDTBWtgfocKEBC9uK6MRkqRhUUAZ8nhZSkHNBN326t4kQtQ3b3KE48MSSyWrAFA7vR7P1UtB?cluster=devnet) |

A launch with a fee of 2.01 % was [refused](https://explorer.solana.com/tx/LCieJJgdwrkmLgs3BpeoJwrE1mrYdKV4qJKtAmbT61Wt2UetXd4ZdvGZaixgoJme6CZ8CC9E4V5q4TFZi6o9jCW?cluster=devnet) too.

The payout after a good day ran only in our tests.

## Broken on purpose

Who would notice if we made a mistake? We changed the program in 185 ways, one at a time. 123 changes take out one check. The other 62 put in a mistake, such as one lamport too much for a seller, a day of 23 hours, or the platform's fees for the creator. Then we ran the tests and the proofs again.

| Who noticed | First run | Now |
| --- | --- | --- |
| The proofs and the tests | 94 | 147 |
| Only the proofs | 84 | 31 |
| The proofs, and lean-svm's compiler refused to build it | 7 | 7 |
| Only the tests, or nobody | 0 | 0 |

"The proofs noticed" means that a proof no longer compiles. It doesn't always mean that the changed program would break a promise.

"Now" is after 102 more checks. The program didn't change. The first run showed that our tests were weaker than our proofs:

- **11 of the 62 mistakes got past the tests.** Most were off by one: a graduation one step too early, or one unit more than the curve may sell. Now the tests notice all 62.
- **Some attacks were refused for the wrong reason.** We had tested that nobody else can take the creator's waiting coins, but only before the date, when nobody can. Without the check on the owner, that test still passed. Now it is also tried after the date.

The 31 that only the proofs notice each take out one check, and every attack in our tests is still refused without it. Solana asks for a signature itself, for example, or another check refuses the same transaction. We keep all 31.

## Not proved

- **That nobody loses money.** After a graduation prices move. If everybody sells right after a goal is reached, they get half of the SOL together. On a coin that left its curve it is about 79 %.
- **That the creator owns no other coins.** The dates cover only what was bought through that instruction. A creator can always buy from another wallet.
- **That nobody can profit from the graduation.** Tested, as in 010.
- **That somebody sends the graduation.** Anybody can, also in the same transaction as the last buy.
- **The upgrade key.** Whoever can replace the program can replace its rules. On the test network we still hold that key.

## Assumed

- Solana's runtime does what it says, and the token and system programs behave like lean-svm's models of them.
- The network's clock. The dates and the day of a patient creator are measured with it. A clock that jumps ahead by a day counts as a day.
- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- The network's rule on deposits is not in the model. It refuses a transaction that leaves an account with some SOL but less than the deposit for its size. So a small payout to an empty wallet can still be refused.
- Two accounts of a coin never hold more than its supply together, and the coin is never marked as wrapped SOL. The token program keeps both true.
- Without this program, others can only send SOL to the coin's account or coins to its vault.
- The step from the Lean source to the compiled file. `build --certify` accepts this program, except that its separate read-bounds check finds no certificate.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Promises.Program Promises.Program.entrypoint -o ../build/promises.so --certify
cd ..

# run the tests
npm install
npm test

# test network
node client/devnet.mjs key.json <program>
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. The program and many files in `Whole/` are adapted from 010. SHA-256 of `build/promises.so`:

```
281680b70dea1c12b415289f3ed163e1c3f874c6f9918d7b48ac3a16456fd754
```
