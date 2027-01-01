# For an auditor

Nothing here has been audited. This page collects what an outside reviewer needs, so that a review can start with the questions that the proofs leave open. We won't put [001](experiments/001-launchpad) or [002](experiments/002-lock) on mainnet before an independent review.

## What to review

| | 001 launchpad | 002 lock |
| --- | --- | --- |
| Source | [`Program.lean`](experiments/001-launchpad/lean/Launch/Program.lean) | [`Program.lean`](experiments/002-lock/lean/Lock/Program.lean) |
| Compiled file | `build/launch.so`, 13,336 bytes | `build/lock.so`, 7,328 bytes |
| SHA-256 | `e27bac0f2e8a50294e97c0d63e6b922da7c08e2497f6173848bd0037c5bb10f8` | `f320db8bd7998e8600c208b7f5538b554964d1c5abc4c262399924e166d5eca8` |
| Instructions | launch, buy, sell, two fee payouts | create, withdraw, extend |
| Other programs it calls | token program, system program | token program |
| Main theorems | `whole`, `whole_history` | `stays_locked`, `never_early` |

Compiler: lean-svm at `1e4b405`, Lean 4.36.0. The client files in `client/` build transactions. They hold no keys and decide nothing, but a wrong client can still mislead its user.

## Questions we would ask first

1. **Do the theorems say what we claim?** A correct proof of the wrong sentence is the most likely mistake. Please read `Shows`, `Good` and `Accepted` in 001, and `Locked`, `Derived` and `Outside` in 002.
2. **Are the assumptions true on the real network?** Each note lists them under "Assumed". The important ones are lean-svm's models of the token and system programs, and `CoinFacts` in 001.
3. **Does the compiled file do what the Lean source does?** `build --certify` accepts both programs, but its read-bounds check finds no certificate for either.
4. **What happens in the cases that the theorems leave out?** These are transactions that list an account twice, and honest requests that the program might refuse.
5. **Does the model match today's runtime?** Account resizing, rent and compute limits change over time.

## Attacks we tried

001 has 38 in [`test/launch.mjs`](experiments/001-launchpad/test/launch.mjs), and the tests of 002 are in [`test/lock.mjs`](experiments/002-lock/test/lock.mjs). They cover wrong accounts, wrong signers, fake token programs, swapped vaults, a second launch or lock on the same account, short instructions and numbers at their limits. All are refused.

## Before mainnet

- [ ] An independent review, published with our answers
- [ ] The reviewed commit built again by someone else, with the same SHA-256
- [ ] The upgrade key given up after the review, in a public transaction. Until then the theorems hold only as long as nobody replaces the program.

## Report a problem

Please open an issue if it can be public. These programs run on test networks only, so no funds are at risk today.
