# 013 · A proof for the file itself

**Question.** Our proofs are about programs written in Lean. The network runs a file that a compiler made from them. Can Lean's own kernel check that the file does what the source says, and do our promises then hold for the file?

**Short answer.** Not for the files that we published: the check refuses all seven, each within seconds. But for six of the programs a small change is enough. Their new files are proved, byte for byte, and our whole-program theorems now hold for these files too. The vault is not done yet.

## What this check is

[lean-svm](https://github.com/aeyakovenko/lean-svm) has checked our files before: it compares the steps of the compiler one by one. But that comparison is itself a program that one has to trust. With `certify --kernel-proof` there is a theorem at the end, about the bytes of the file, and the kernel of Lean checks it. Then no compiler, assembler or checking program has to be trusted any more.

We used lean-svm at commit `48006e3`. This check is new and changes almost every day, so a later version may accept more. Our published files were made with an older version. The compiler of this one makes exactly the same seven files.

## The seven published files

| File | SHA-256 begins | Answer |
| --- | --- | --- |
| [001](../001-launchpad) launchpad | `e27bac0f` | refused |
| [002](../002-lock) lock | `f320db8b` | refused |
| [004](../004-vesting) vesting | `38afde88` | refused |
| [008](../008-vault) vault | `9be5bef6` | refused |
| [009](../009-pool) pool | `c2fca2e6` | refused |
| [010](../010-graduation-in-place) graduation in place | `ff17bf62` | refused |
| [011](../011-promises) promises | `281680b7` | refused |

Refused doesn't mean that a file is wrong. It means that the check can't follow it. The reason is the same for all seven:

```
a load or store is not shown to stay off the stack cell and the saved registers
```

The check must know for every read and write that it can't touch the few places where the compiled code keeps its own notes. Our programs first ask whether enough accounts came with the transaction, and then call a separate function for each instruction. The check looks at each function alone. Inside it, nobody has asked that question, so an account could be anywhere. The version of lean-svm that our experiments use, `1e4b405`, refuses them too, for a reason of the same kind.

## Six files that are proved

Written into the place where they are used, the functions keep what was asked before. That is most of the change. What a user sees stays the same.

| Program | What we changed | Bytes before | after | SHA-256 begins | Kernel proof |
| --- | --- | --- | --- | --- | --- |
| lock | where functions are written out | 7,328 | 6,928 | `b8f74377` | 295 s, 6.0 GB |
| vesting | the same | 9,448 | 8,768 | `c8a10017` | 346 s, 6.0 GB |
| launchpad | and one check each in a buy and a sale | 13,336 | 12,760 | `2ecc0630` | 560 s, 7.8 GB |
| pool | the same as the launchpad | 13,472 | 12,920 | `b058bb29` | 584 s, 7.9 GB |
| graduation in place | the same as the launchpad | 13,880 | 13,240 | `718dfb18` | 696 s, 8.2 GB |
| promises | and five checks, and one function in two parts | 22,824 | 22,848 | `6962e1bb` | 1,756 s, 14.0 GB |

The times are from the free machines of GitHub, with one job at a time. The files are in [`build`](build), the changes in [`lean/patches`](lean/patches). They are not on the network, and the seven experiments stay as they are.

The extra checks ask something that is always true or was asked before:

- **The first account is no repetition of an earlier one.** There is no earlier one, so on the network this can't fail. But what lean-svm assumes about a transaction allows it.
- **The account has the right size**, again in a function that stays apart.
- **The instruction has at least 36 bytes**, before the check that it has exactly 36. lean-svm learns from the first and not from the second.

Promises also met two gaps in the part that reads the program back: a separate function that reads the clock and returns it, and a function that ends in two ways and is the last step of several instructions. Both have a way around.

### What it costs

Every test of the six experiments passes with the new files too, 15,563 checks in all. Compute units, before and after:

| Program | Launch or start | Buy | Sale | Others |
| --- | --- | --- | --- | --- |
| launchpad | 3,102 → 3,107 | 3,142 → 3,120 | 1,979 → 1,953 | fees 315 → 295 |
| pool | 3,618 → 3,622 | 3,257 → 3,232 | 1,979 → 1,953 | fees 315 → 295 |
| graduation in place | 3,105 → 3,108 | 3,265 → 3,241 | 1,985 → 1,957 | graduation 256 → 243 |
| promises, the most in our tests | 3,320 → 3,326 | 3,583 → 3,556 | 2,448 → 2,431 | graduation 720 → 715 |
| lock | 2,565 → 2,561 | | | withdrawal 1,993 → 1,966 |
| vesting | 2,582 → 2,574 | | | withdrawal 2,090 → 2,053 |

So almost everything gets a little cheaper. Only a launch costs 3 to 6 units more.

## What the theorem says

For each of the six files, `certifiedElf_so` says, in plain words:

- **If the program accepts a transaction, the file does too.** It leaves the same bytes in the accounts and makes the same calls.
- **If the program refuses, the file doesn't succeed.** It may give another error.

It holds if the following is true of the network:

- A program that is called keeps the runtime's rules: it takes lamports and changes data only where it may. The token program and the System program do what lean-svm's model says, and don't call others themselves.
- A called program sees the accounts and the instruction, and nothing else of our memory.
- A transaction has at most 255 accounts and fits Solana's limits.

It uses only Lean's three usual axioms.

## Together with our promises

A theorem about one run is not yet one about the life of a coin. [`FileRuns.lean`](lean/FileRuns.lean) connects them: what the file does to the chain in one transaction is what the program does in our theorems. From there every history carries over. In [`lean/together`](lean/together) each theorem names the exact bytes:

| Program | What now holds for the file |
| --- | --- |
| lock | No history takes coins out before the date. |
| vesting | What hasn't come free yet is always still there, whatever happened. |
| launchpad, pool, graduation in place, promises | `whole_history`: whatever was done to a coin since its launch, in any order, the accounts show a state that the rules can reach. So what we proved about the rules holds there. |

The machine that runs the bytes is lean-svm's model of Solana's, not the validator itself.

## Not done yet: the vault

There is no proved file for the vault.

Written out, and with its eight accounts passed on directly and not through a list in memory, the vault passes every check of the generator. What is missing is one proof about its calls: that the token program, the System program and the launchpad are shown only accounts and instructions. The other six make their calls with lean-svm's own functions, and for these we could use its proofs. The vault puts its three calls together by hand. We have not done that proof yet.

## What this doesn't say

- **Nothing about the published files.** The programs on the test network are still those, and for them no such theorem exists.
- **Nothing about compute units.** A file that runs out of them stops, and the transaction changes nothing. That a request is cheap enough is only tested.
- **Nothing about the real validator.** The model of the machine can be wrong. That it agrees with Solana's is tested, also in [012](../012-second-engine), and not proved.
- **Not yet that the file of promises accepts every honest request.** We carried over its `whole_history` and not the proofs of [011](../011-promises) about honest requests. For the other programs the proofs about honest requests hold for the changed source. We didn't restate them for the file.

## Repeat it

You need [elan](https://github.com/leanprover/elan). The first build of lean-svm takes about half an hour. Promises needs the most memory, about 14 GB. On a machine with 16 GB add some swap.

```sh
cd lean
./prepare.sh       # puts the seven programs and the six changed ones together
./refused.sh       # the seven published files
./prove.sh Lock    # or Vest, Pool, Launch, Graduate, Promises
```

`prove.sh` checks the source theorems, proves the file in `build`, and then checks the theorem that puts both together. GitHub runs all of it when something in this folder changes.
