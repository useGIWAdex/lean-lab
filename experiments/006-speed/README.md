# 006 · What the proofs cost in speed

**Question.** [000](https://github.com/useGIWAdex/lean-vs-rust) compared Lean and Rust on one small program. Does the answer hold for a whole launchpad?

**Short answer.** Yes. The two are close. Rust is a little cheaper for three instructions and Lean for one.

## What we compared

[`rust/src/lib.rs`](rust/src/lib.rs) is the launchpad of [001](../001-launchpad) written by hand in Rust, without a framework: the same accounts, the same checks, in the same order. Both pass the same 1,407 checks.

| Compute units | Lean, with proofs | Rust | Difference |
| --- | --- | --- | --- |
| Launch | 3,102 | 3,037 | Lean +2.1 % |
| Buy | 3,142 | 3,116 | Lean +0.8 % |
| Sell | 1,979 | 2,107 | Lean −6.1 % |
| Fee payout | 315 | 249 | Lean +66 units |
| File size | 13,336 bytes | 19,080 bytes | Lean −30 % |

The launch is counted for the whole transaction. The calls to other programs are included everywhere.

## What this doesn't say

- We wrote the Rust version. Somebody else could make it cheaper, and the same is true for the Lean one. If you can, please open a pull request.
- It is one program, measured with LiteSVM 1.6.6.
- The Rust version has tests and no proofs.

## Repeat it

You need Node 22, and Solana platform-tools v1.58 to build the Rust version.

```sh
rust/build.sh
cd ../001-launchpad && npm install
node test/launch.mjs                                   # Lean
node test/launch.mjs ../006-speed/build/launch-rust.so # Rust
```
