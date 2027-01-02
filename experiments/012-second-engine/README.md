# 012 · The same programs in a second engine

**Question.** All our tests run in LiteSVM, which uses the engine of Solana's validators. Do our programs do exactly the same in an engine that somebody else wrote?

**Short answer.** Yes. In 8,367 transactions nothing that a program did was different. One refused transaction cost one compute unit more, and that was the engine and not the program.

## What we compared

[lean-svm-jit](https://github.com/aeyakovenko/lean-svm-jit) is a new engine for Solana programs. It turns them into code for the processor, and parts of it are proved in Lean. It was not made with our programs.

[`record.mjs`](record.mjs) writes down every step that the tests of our seven programs take. [`engines`](engines/src/main.rs) gives the same steps to LiteSVM 0.18.2 and to lean-svm-jit at commit `3fadd19`, in both of its modes. After every transaction it compares

- whether it was accepted,
- the compute units, also with the ones from the recording,
- the lamports, data and owner of every account in the transaction,
- what the programs logged and returned.

| Program | Transactions | of these refused | Different |
| --- | --- | --- | --- |
| [001](../001-launchpad) launchpad | 592 | 145 | 0 |
| [002](../002-lock) lock | 55 | 45 | 0 |
| [004](../004-vesting) vesting | 461 | 310 | the cost of 1 refusal |
| [008](../008-vault) vault | 590 | 309 | 0 |
| [009](../009-pool) pool | 609 | 158 | 0 |
| [010](../010-graduation-in-place) graduation in place | 1,837 | 864 | 0 |
| [011](../011-promises) promises | 4,223 | 2,242 | 0 |
| Together | 8,367 | 4,073 | the cost of 1 refusal |

Almost half of the transactions are attacks and mistakes. Two engines that agree only on honest calls would not tell us much.

## The one difference

When a program calls another one, the engine has to check that it may: nobody can sign for somebody else. Solana's engine checks this first and then charges for the list of accounts. lean-svm-jit charges first. So a call that is refused for this reason costs a little more there: 80 units for 250 accounts, one unit for four. If the list can't be read, the reason given for the refusal is another one too. A call that is allowed costs the same.

With the two steps in Solana's order, all 8,367 transactions are the same. We have written this change for lean-svm-jit, with a test.

Our first run looked much worse: almost everything was different. That was our mistake. The two engines start with different prices for storage, and we had not set them. Both now use what the real network asks for, 2,575 lamports a byte.

Some tests of 011 write an account straight into the engine, to see what the program does with a state that can't be reached on the network. Both engines get the same account.

## What this doesn't say

- It is a comparison and not a proof. It covers the transactions that our tests send.
- Both engines could make the same mistake. lean-svm-jit is itself tested against LiteSVM.
- We did not compare the speed, and we did not check the proofs of lean-svm-jit.
- The lines that the runtime adds to the log are left out. lean-svm-jit doesn't write them.

## Repeat it

You need Node 22 and Rust 1.97.1. The first build takes a few minutes.

```sh
./run.sh
```
