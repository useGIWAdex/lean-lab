![Lean Lab: Solana programs with proofs](images/banner.jpg)

# Lean Lab

[![proofs](https://github.com/useGIWAdex/lean-lab/actions/workflows/proofs.yml/badge.svg)](https://github.com/useGIWAdex/lean-lab/actions/workflows/proofs.yml)

Experiments in writing Solana programs in [Lean 4](https://lean-lang.org), where the promises of a program can be proved and not only tested. We compile with [lean-svm](https://github.com/aeyakovenko/lean-svm).

A test tries many cases. A proof covers all of them. We want to know how much of a real program can be proved today, what it costs, and what is still left to trust.

The sign on the coins, `⊢`, is Lean's own: it stands before the thing that has to be proved.

**Try it: [giwadex.com/lean](https://giwadex.com/lean).** Launch a test coin, trade it, check the promises and try to break them. It runs on Solana's test network, and no real money is used.

## Experiments

| No. | Question | Status |
| --- | --- | --- |
| [016](experiments/016-ore-payouts) | Do the payouts of ORE, a mining game on Solana, always add up? | Yes, for its payout rules: never more out than in, nobody is paid twice, and there is always enough for the last player. Our version does the same as ORE's own code in 20,000 rounds and 358,641 calls, now with the ORE that players mine. One limit found: a claim of everything fails from about 18,446 ORE, and smaller parts work. An independent test, and not of the whole program. |
| [015](experiments/015-lock-for-real-coins) | Can one proved lock hold the coins that people have today? | Yes, in our tests, for both of Solana's token programs. The four promises of 002 are proved again, with two written assumptions about the token programs. It refuses coins that somebody can freeze, tax or take back. Not on a network yet. |
| [014](experiments/014-sbpf-on-6502) | Can an 8-bit chip from the 1970s run our Solana programs? | Yes, in a simulator, up to the point where a program calls another one. All 7,930 recorded calls are the same as in Solana's engine so far. Half of those that stay inside our program take less than 0.12 seconds at 380 kHz. |
| [013](experiments/013-the-file-itself) | Can Lean's kernel check the program file itself, and not only the source? | Not the seven files that we published. With small changes yes for six programs, and then our whole-program theorems hold for these files too. The vault is not done yet. |
| [012](experiments/012-second-engine) | Do our programs do the same in an engine that somebody else wrote? | Yes, in 8,367 transactions. One refusal cost one compute unit more, and that was the engine. |
| [011](experiments/011-promises) | Can creators pick their promises, and one proof cover every choice? | Yes, for the whole program: the fee, a lock on the creator's own coins, a goal with a full refund, and a creator who is paid only after a good day. It also accepts every honest request. Our first refund could be blocked for a few lamports. |
| [010](experiments/010-graduation-in-place) | Can a coin graduate without anybody moving its money? | Yes, for the whole program. The curve turns into the pool in the same account, once, and anybody can start it. Our first version could be robbed although its proofs were correct. |
| [009](experiments/009-pool) | Can a pool keep a launchpad's promises after graduation? | Yes, four of them, for the whole program, and part of the SOL can never leave. Not that all SOL is there for the holders. |
| [008](experiments/008-vault) | Can a bot trade with a key that can't take the money? | Yes, within a limit, and the limit for a day is proved too. Only the owner can withdraw. What the bot has drawn can still be lost in bad trades. |
| [007](experiments/007-daemok) | Can a trading bot prove its limits? | Yes, for its money rules, whatever prices do. For its new rules the proof also shows that the whole account has no floor. Not for profit. |
| [006](experiments/006-speed) | Does a whole launchpad in Lean cost more than one in Rust? | Done. They are close: a buy costs 0.8 % more, a sale 6.1 % less. |
| [005](experiments/005-classic) | Can the same programs run on Solana Classic? | Yes, in our tests with Classic's settings. Not on the network yet. |
| [004](experiments/004-vesting) | Can a program prove that coins come free only as time passes? | Yes, for this program. Proved for every instruction, signer and history. |
| [003](experiments/003-graduation) | Does "holders can always sell" survive a move to an outside pool? | Done for the rules. They can still sell, but together they get 79 % of the SOL and not all of it. |
| [002](experiments/002-lock) | Can a lock prove that nobody, its author included, can open it early? | Yes, for this program. Proved for every instruction, signer and history. |
| [001](experiments/001-launchpad) | Can a token launchpad prove that holders can always sell? | Yes, for this program. Every transaction it accepts is proved to be one step of the rules, and it accepts every honest launch, buy and sale. |
| [000](https://github.com/useGIWAdex/lean-vs-rust) | Is a program written in Lean slower than one written in Rust? | Done. About 1 % more compute units in one small program. |

What we want to find out next is in [QUESTIONS.md](QUESTIONS.md). What an outside reviewer needs is in [AUDIT.md](AUDIT.md).

## How we work

1. **One question for each experiment.** It is written down before the code.
2. **Proved, tested and assumed are kept apart.** Every note has a list for each, and we do not call something proved when it is only tested.
3. **Anybody can repeat it.** Each note pins the versions and gives the commands. GitHub runs them again after every change, and the badge above shows the result.
4. **What did not work stays in the note.**
5. **Test networks only.** Nothing here has been audited. Don't put funds behind it.

Found a mistake, or a promise that a theorem does not really cover? Please [open an issue](https://github.com/useGIWAdex/lean-lab/issues/new?template=gap.yml). That is the most useful thing you can do here.

MIT license. Made by [GIWAdex](https://giwadex.com).
