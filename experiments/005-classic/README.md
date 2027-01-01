# 005 · The same proofs on Solana Classic

**Question.** Our programs are written in Lean and compiled for the newest Solana. Can they run on [Solana Classic](https://solanaclassic.io) too, without writing or proving them again?

**Short answer.** Yes, in our tests with Classic's settings. Every instruction stays the same and it costs the same compute units. Only two things about the file change.

Tested on our own machines. We have not put it on Solana Classic yet.

## What changes

lean-svm writes files for SBPF v3, the newest format of Solana programs. Solana Classic uses the earlier one. [`build.py`](build.py) takes the compiled file and writes it in that format:

- **Calls into the network** are linked by name. In v3 they are numbers.
- **One place on the stack moves.** lean-svm keeps a note of how much of the stack is in use in the stack's last 8 bytes. In the earlier layout that page isn't there, so the note goes one page lower.

Nothing else may change. The script compares the two files and stops if any other instruction is different.

## Tested

We ran the tests of [001](../001-launchpad) and [002](../002-lock) again, in LiteSVM with three features switched off. Solana Classic's public RPC shows the same three as not active.

| Program | Checks | Wrong | Size | Compute units |
| --- | --- | --- | --- | --- |
| Launchpad | 1,299 | 0 | 14,832 bytes | The same as on Solana: a buy 3,142, a sale 1,979 |
| Lock | 60 | 0 | 8,872 bytes | The same as on Solana |

## Not proved

- **The step from one file to the other.** The theorems are about the Lean source. `build.py` is checked by comparing instructions and by the tests, and there is no proof about it.
- **The earlier stack layout.** lean-svm's model describes the new one.

## Repeat it

You need Node 22, Python 3 and Solana platform-tools v1.58.

```sh
# make the files
python3 build.py ../001-launchpad/build/launch.so build/launch-v0.so
python3 build.py ../002-lock/build/lock.so build/lock-v0.so

# run the tests
cd ../001-launchpad && npm install && CLASSIC=1 node test/launch.mjs ../005-classic/build/launch-v0.so
cd ../002-lock && npm install && CLASSIC=1 node test/lock.mjs ../005-classic/build/lock-v0.so
```

SHA-256:

```
59ba01a2c49f4485baf8df7bb8a0be877984ceacbf7f1dd2ede907bb7e8961c3  launch-v0.so
3824b539a76e8de4f7f773fb75b7087b92ebbe8dcaf5872508b316eab953dac4  lock-v0.so
```
