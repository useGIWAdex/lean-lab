![Lean Lab: Solana programs with proofs](images/banner.jpg)

# Lean Lab

Experiments in writing Solana programs in [Lean 4](https://lean-lang.org), where the promises of a program can be proved and not only tested. We compile with [lean-svm](https://github.com/aeyakovenko/lean-svm).

A test tries many cases. A proof covers all of them. We want to know how much of a real program can be proved today, what it costs, and what is still left to trust.

The sign on the coins, `⊢`, is Lean's own: it stands before the thing that has to be proved.

**Try it: [giwadex.com/lean](https://giwadex.com/lean).** Launch a test coin, trade it, check the promises and try to break them. It runs on Solana's test network, and no real money is used.

## Experiments

| No. | Question | Status |
| --- | --- | --- |
| [001](experiments/001-launchpad) | Can a token launchpad prove that holders can always sell? | The rules and the arithmetic are proved. The account handling is tested only. |
| [000](https://github.com/useGIWAdex/lean-vs-rust) | Is a program written in Lean slower than one written in Rust? | Done. About 1 % more compute units in one small program. |

What we want to find out next is in [QUESTIONS.md](QUESTIONS.md).

## How we work

1. **One question for each experiment.** It is written down before the code.
2. **Proved, tested and assumed are kept apart.** Every note has a list for each, and we do not call something proved when it is only tested.
3. **Anybody can repeat it.** Each note pins the versions and gives the commands.
4. **What did not work stays in the note.**
5. **Test networks only.** Nothing here has been audited. Don't put funds behind it.

Found a mistake, or a promise that a theorem does not really cover? Please open an issue. That is the most useful thing you can do here.

MIT license. Made by [GIWAdex](https://giwadex.com).
