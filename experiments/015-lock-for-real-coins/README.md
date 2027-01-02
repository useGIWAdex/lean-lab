# 015 · The lock for coins that people have

**Question.** Our lock from [002](../002-lock) works with Solana's older token program only. Most coins that start today, pump.fun's among them, belong to the newer one, Token-2022. Can one proved lock hold both kinds?

**Short answer.** Yes. It is one program, and the four promises of 002 hold for the whole program again. It refuses a coin whose rules could break them, such as one that somebody can freeze, tax or take back.

Not on any network yet, and nobody outside has reviewed it.

## The lock

The three instructions are those of 002, with the same bytes and the same accounts.

- `create` writes down a vault, its coin, an owner and a date. It refuses a vault that anyone else may move, spend from or close.
- `withdraw` gives the whole vault to an account the owner picks, on the date or later. Only the owner can ask for it.
- `extend` moves the date further away. It can't bring it closer.
- There is no admin and no fourth instruction.

## Which coins it takes

A Token-2022 coin can carry extensions, and some of them would make a lock worthless. A permanent delegate, for example, can take coins out of any account. So the program has a short list of what it allows and refuses everything else, also extensions that don't exist yet.

| Coin | |
| --- | --- |
| SPL Token | yes |
| Token-2022 without extensions | yes |
| Token-2022 with its name and picture in the coin (metadata, metadata pointer), or part of a group (group and member, and their pointers) | yes |
| Token-2022 with any other extension: transfer fee, transfer hook, permanent delegate, pausable, frozen from the start, confidential, and so on | no |
| Any coin that somebody can still freeze | no |

The last line also refuses well-known coins such as USDC. In 002 it was an open point: its lock takes such a coin, and the issuer could then freeze the vault.

A coin whose supply can still grow is allowed. The locked coins stay locked, but they can become a smaller part of all coins.

## Proved

These are about the program from its entrypoint, starting with the bytes of a transaction and ending with the accounts on the chain. They are not about a simplified model.

| Theorem | What it says |
| --- | --- |
| [`create_locks`](lean/Lock15/Whole.lean) | After an accepted `create`, the account is a lock with the date, owner, coin and vault that the transaction names, and the vault belongs to this lock's own address. Nobody can freeze the coin, and it has no extension that isn't on the list. Nothing else on the chain changed. |
| [`stays_locked`](lean/Lock15/Whole.lean) | Before the date, after any accepted transaction to the program, the lock is still there with the same terms, its date is the same or later, and the vault has the same coins or more. It doesn't matter who signed or which lock the transaction was about. |
| [`never_early`](lean/Lock15/Whole.lean) | The same after any number of transactions, in any order, with other people's activity in between. |
| [`unlock_accepted`](lean/Lock15/Accept.lean) | From the date on, the program accepts the owner's honest withdrawal. The vault goes to zero, the owner's account gets every coin, and no other account changes. |

[`AcceptExample.lean`](lean/Lock15/AcceptExample.lean) shows that the conditions of the last one can hold together. It has a chain with a Token-2022 coin that carries its name, and a stand-in for the token program.

There is no `sorry`, and the theorems rest only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/lock.mjs`](test/lock.mjs) runs the compiled program in LiteSVM with Solana's real token programs. All coins in it are made up.

- Everything that 002 tests, three times: for an SPL Token coin, for a plain Token-2022 coin, and for one shaped like pump.fun's.
- Each extension that isn't allowed, one coin for each, and coins that can be frozen.
- Every extension number from 1 to 40, damaged mints, wrong token programs, and vaults that don't fit.
- Locks written by hand with one thing wrong at a time: no signature, another owner, another vault, an account listed twice, a program with almost the same address, a clock before 1970. A refused withdrawal must not even reach the token program.

480 checks, 0 wrong. The program is 8,176 bytes. Compute units, for the whole transaction that creates a lock with its two accounts, and for a withdrawal:

| Coin | Create | Withdraw |
| --- | --- | --- |
| SPL Token | 2,652 | 3,611 |
| Token-2022, plain | 5,787 | 5,419 |
| Token-2022, like pump.fun's | 6,873 | 5,936 |

## Broken on purpose

Who would notice if we made a mistake? We changed the program in 87 ways, one at a time. 63 changes take out one check. The other 24 put in a mistake, such as opening one second early, allowing a transfer fee, or looking at the first extension only. Then we ran the tests and the proofs again.

| Who noticed | Changes |
| --- | --- |
| The proofs and the tests | 66 |
| Only the proofs | 16 |
| Only the tests | 1 |
| The proofs, and lean-svm's compiler refused to build it | 1 |
| Neither | 3 |

"The proofs noticed" means that a proof no longer compiles. It doesn't always mean that the changed lock could be opened early.

The three that nobody noticed each take out a check in `create` that an account isn't listed twice, for the lock, the coin and the vault. The lock is the first account, and the first can't repeat an earlier one. For the other two, the theorems leave out transactions that list an account twice. The tests have such transactions, and another check refused them.

The first round showed that our tests were weaker than our proofs: 36 changes were noticed by the proofs only. One of them let anybody move a date further away without the owner's signature. The program never had that mistake, but no test would have seen it. We added 78 checks. We also found that a few older checks could fail by chance, about once in 256 runs each, and corrected them.

## Not proved

- **That the real token programs do what we assume.** lean-svm doesn't contain Solana's token programs. The two assumptions below are written in Lean, and we compared them with what Token-2022 does by reading and testing, not by proof.
- **That a withdrawal fits the network's compute limit.** The theorem is about what the program does. The numbers above are from tests.
- **The upgrade key.** Whoever can replace a program can replace its rules. The theorems are about this program only, so a real lock would need that key to be gone. The same is true of Token-2022, whose key Solana's developers hold.

## Assumed

Each of these is a hypothesis you can read in the theorems, or a step outside them.

- [`TokensArrive`](lean/Lock15/Rule.lean), for `stays_locked` and `never_early`: if a token program answers success to a transfer between two of its accounts, the account that receives has no fewer coins than before, and only its balance and its lamports changed. It is needed for one case only, another lock that pays into this vault. Before the date the program makes no call for this lock at all.
- [`HonestTransfersWork`](lean/Lock15/Accept.lean), for `unlock_accepted`: a token program accepts a transfer that it has no reason to refuse, moves that many coins, and changes nothing else. `HonestTransfer` lists what "no reason to refuse" means.
- `create_locks` needs neither of them. It holds however the token program behaves.
- The transaction fits the network's limits and lists each account once. Every account on the chain holds some lamports.
- Nobody has a key for the vault's address, the transaction doesn't bring another lock that gives the same address through SHA-256, and the lock program isn't itself a token program.
- For `never_early`: without this program, others can only send coins to the vault. Solana guarantees this by letting only an account's own program change its data.
- The network's clock is right.
- The step from the Lean source to the compiled file. `build --certify` accepts it: lowering, optimization and refinement pass. Its separate read-bounds check finds no certificate. [lean-svm's audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md) describes what each check covers.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Lock15.Program Lock15.Program.entrypoint -o ../build/lock.so --certify
cd ..

# run the tests
npm install
npm test
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. SHA-256 of `build/lock.so`:

```
67b7ca8725e7cf786976d61d3c3fb29308bc4124766ea6d2215333bb40d4e1cf
```
