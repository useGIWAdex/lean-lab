# 002 · A lock that even its author can't open early

**Question.** Someone says their tokens are locked until a date. Can a program prove that nobody can take them out before, the person who locked them and the program's author included?

**Short answer.** Yes, for this program. Until the date comes, whatever the network accepts from it, the vault never has fewer coins and the date never comes closer. That is proved for every instruction, every signer and every history.

Not audited, and not on any network yet.

## The lock

- `create` writes down a vault, its coin, an owner and a date. The program refuses a vault that anyone else may move, spend from or close.
- `withdraw` gives the whole vault to an account the owner picks, on the date or later. Only the owner can ask for it.
- `extend` moves the date further away. It can't bring it closer.
- There is no admin and no fourth instruction.

## Proved

These are about the program from its entrypoint, starting with the bytes of a transaction and ending with the accounts on the chain. They are not about a simplified model.

| Theorem | What it says |
| --- | --- |
| [`create_locks`](lean/Lock/Start.lean) | After an accepted `create`, the account is a lock with the date, owner, coin and vault that the transaction names. Nothing else on the chain changed. |
| [`stays_locked`](lean/Lock/Whole.lean) | Before the date, after any accepted transaction to the program, the lock is still there, its date is the same or later, and the vault has the same coins or more. It doesn't matter who signed or which lock the transaction was about. |
| [`never_early`](lean/Lock/Whole.lean) | The same after any number of transactions, in any order, with other people's activity in between. |
| [`unlock_accepted`](lean/Lock/Accept.lean) | From the date on, the program accepts the owner's honest withdrawal. The vault goes to zero, the owner's account gets every coin, and no other account changes. |

`stays_locked` has two halves. In [`Stays.lean`](lean/Lock/Stays.lean) the transaction is about this lock. In [`Others.lean`](lean/Lock/Others.lean) and [`Draw.lean`](lean/Lock/Draw.lean) it is about another lock, or about a new one made for the same vault.

There is no `sorry`, and the theorems rest only on `propext`, `Classical.choice` and `Quot.sound`.

## Tested

[`test/lock.mjs`](test/lock.mjs) runs the compiled program in LiteSVM with Solana's real token program. It tries to open a lock on the first day, one second before the date, and one second before an extended date. It tries an open lock on a closed lock's vault, a new lock on someone else's vault, a fake lock and a fake token program.

60 checks, 0 wrong. The program is 7,328 bytes. Creating a lock takes 2,565 compute units for the whole transaction, and a withdrawal 1,993.

## Broken on purpose

Who would notice if we made a mistake? We changed the program in 56 ways, one at a time. Most changes take out one check, and five put in a real mistake, such as opening one second early. Then we ran the tests and the proofs again. One of the changed programs didn't compile, which leaves 55:

| Who noticed | Changes |
| --- | --- |
| The proofs and the tests | 14 |
| Only the proofs | 32 |
| Only the tests | 3 |
| Neither | 6 |

All five real mistakes were noticed by both.

"The proofs noticed" means that a proof no longer compiles. It doesn't always mean that the changed lock could be opened early.

- **Only the tests:** the largest date allowed, in `create` and in `extend`, and the check that the vault belongs to this lock's address. The theorems are true without the first two. The third is in the list below.
- **Neither:** four checks that an account isn't listed twice, one that the instruction has exactly 9 bytes, and one that making the vault's address worked. The theorems assume that no account is listed twice, and the tests didn't try it. We keep all six checks.

So tests alone would have missed 38 of the 55 changes, and proofs alone 9.

## Not proved

- **That no coin can be frozen in the vault.** `unlock_accepted` needs a vault and a receiving account that nobody has frozen. The issuer of some coins can freeze accounts, and the program doesn't refuse such coins. `HonestUnlock` lists every condition, and [`AcceptExample.lean`](lean/Lock/AcceptExample.lean) shows a chain on which all of them hold.
- **That `create` leaves the vault with this lock's own address.** The program checks it, but `create_locks` doesn't restate it.
- **The upgrade key.** Whoever can replace a program can replace its rules. The theorems are about this program only, so a real lock would need that key to be gone.

## Assumed

Each of these is a hypothesis you can read in the theorems, or a step outside them.

- The transaction fits the network's limits and lists each account once. Accounts that it may write hold some lamports.
- The token program behaves like lean-svm's model of it.
- Nobody has a key for the vault's authority, and the transaction doesn't bring another lock that gives the same address through SHA-256.
- For `never_early`: without this program, others can only send coins to the vault. Solana guarantees this by letting only an account's own program change its data.
- The network's clock is right.
- The step from the Lean source to the compiled file. `build --certify` accepts it: lowering, optimization and refinement pass. Its separate read-bounds check finds no certificate. [lean-svm's audit guide](https://github.com/aeyakovenko/lean-svm/blob/main/AUDIT.md) describes what each check covers.

## Repeat it

You need [elan](https://github.com/leanprover/elan) and Node 22. Building lean-svm the first time takes a while.

```sh
# check the proofs, then compile
cd lean
./check.sh
lake exe lean-svm build Lock.Program Lock.Program.entrypoint -o ../build/lock.so --certify
cd ..

# run the tests
npm install
npm test
```

Versions: Lean 4.36.0, lean-svm `1e4b405`, LiteSVM 1.6.6. SHA-256 of `build/lock.so`:

```
f320db8bd7998e8600c208b7f5538b554964d1c5abc4c262399924e166d5eca8
```
