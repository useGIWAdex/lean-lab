# 014 · Solana programs on a 6502

**Question.** The 6502 is an 8-bit processor from 1975. Can it run our Solana programs, with the same results and the same compute units as Solana's engine?

**Short answer.** Yes, in a simulator, up to the point where a program calls another one. The board we simulate has 32 KiB of RAM and 32 KiB of ROM, and both the interpreter and the program fit. All 7,930 recorded calls of our seven programs are the same as in Solana's interpreter until they end or call another program. 4,594 of them never call one. Half of these take less than 0.12 seconds at 380 kHz. Deriving an address takes about 1.7 seconds.

Nothing was built. The chip is a program in JavaScript that counts its cycles.

**Look at it:** open [`index.html`](index.html) in a browser. You choose a call, press Run and watch the registers, the memory and the result next to Solana's.

## Where it comes from

Anatoly Yakovenko published the description of [a signer on a 65C02 breadboard](https://github.com/aeyakovenko/dts02-6502-signer). We took over the size of its memory and its clock of 380 kHz, and none of its code. A signer signs a transaction. We wanted to see whether such a chip can also run the program that receives it.

## How

Solana's programs are compiled to sBPF, a simple language with 64-bit registers. The 6502 has three registers of 8 bits. [`rom/sbpf.s`](rom/sbpf.s) is an interpreter in 65C02 assembly: it reads one sBPF instruction, does it byte by byte, and takes the next one.

| | On the 6502 | In JavaScript |
| --- | --- | --- |
| The instructions of sBPF version 3 | all | |
| Compute units, and the stop when they are used up | all | |
| The check of each memory access | all | |
| Reading the clock | all | |
| Deriving an address: SHA-256, and the test whether it is a point of the curve 25519 | all | |
| The accounts and the call, put into RAM in Solana's layout | | all |
| Reading the accounts afterwards, and naming the error | | all |
| Signatures, fees, and the runtime's own checks after a program | | not done |
| Calls of other programs, logs, return data, `memcpy` and the like | not done | not done |

Our programs only need three functions of the runtime: the clock, an address, and calls of other programs. At such a call the chip stops.

**The memory.** The interpreter takes 9,782 of the 10,240 bytes that we left for it in the ROM. The program has the other 22,528 bytes. Our largest one needs 22,488.

Solana leaves 10 KiB of zeros behind the data of every account, so that it can grow. Seven accounts would not fit into the RAM. A table says for each 256 bytes that the program can see where they are, and a page of zeros gets a place only when something is written to it. There are 97 such pages, and our calls need at most 20. A program that fills more stops with its own error, "the board is full", which Solana doesn't have. In our calls this never happened.

## What we compared

The recordings are the tests of our seven programs, made with [`record.mjs`](../012-second-engine/record.mjs) of experiment 012.

**Calls that stay inside our program**, against LiteSVM: the error or success, the compute units, and the lamports, data and owner of every account.

| Program | Refused | Accepted | Different | Fastest | Middle | Slowest |
| --- | --- | --- | --- | --- | --- | --- |
| [001](../001-launchpad) launchpad | 142 | 26 | 0 | 27 ms | 152 ms | 1.93 s |
| [002](../002-lock) lock | 41 | 4 | 0 | 66 ms | 99 ms | 1.91 s |
| [004](../004-vesting) vesting | 298 | 15 | 0 | 67 ms | 316 ms | 1.93 s |
| [008](../008-vault) vault | 249 | 143 | 0 | 31 ms | 177 ms | 1.94 s |
| [009](../009-pool) pool | 151 | 27 | 0 | 27 ms | 146 ms | 1.95 s |
| [010](../010-graduation-in-place) graduation in place | 858 | 88 | 0 | 29 ms | 88 ms | 1.94 s |
| [011](../011-promises) promises | 2,236 | 316 | 0 | 29 ms | 111 ms | 2.10 s |
| Together | 3,975 | 619 | 0 | 27 ms | 111 ms | 2.10 s |

The times are for 380 kHz. At another clock:

| Clock | Fastest | Middle | Slowest |
| --- | --- | --- | --- |
| 380 kHz, the board's | 27 ms | 111 ms | 2.10 s |
| 1 MHz | 10 ms | 42 ms | 0.80 s |
| 14 MHz, the most a W65C02S is made for | 0.7 ms | 3.0 ms | 57 ms |

The slowest calls are those that derive an address. The exact number changes a little with the keys, and the tests make new ones every time.

In one accepted call of the vault, the runtime undid the whole transaction afterwards. There were no accounts to compare there, only the answer and the units.

**All 7,930 calls**, against [solana-sbpf](https://github.com/anza-xyz/sbpf) 0.23.0, the interpreter in Solana's validators: 4,594 to their end and 3,336 up to the first call of another program. We compared the registers, the compute units and the whole memory. None was different.

**Random programs**, against the same interpreter: 350,000 small programs with all kinds of instructions on the ROM as it is now. Many of them end in an error, such as a division by zero or an access outside the memory. None was different.

**Would these tests see a mistake?** We changed one bit in the code of the ROM, 200 times, and ran 1,500 random programs. 185 changes were noticed and 15 were not. We have not looked into each of the 15. Some bits may change nothing, such as those of a safe but slower way, and some may be gaps in the random programs.

The chip itself passes [Klaus Dormann's tests](https://github.com/Klaus2m5/6502_65C02_functional_tests) for the 6502 and for the new instructions of the 65C02. They check what each instruction does, but not how many cycles it takes. We compared the cycles by hand with the table in [py65](https://github.com/mnaberez/py65), another simulator. They agree, except for five instructions where we keep the numbers known for the 65C02: shifts with `abs,x` take 6 cycles and not 7, and `dec abs` takes 6 and not 3. A few instructions have no number there.

## What an instruction costs

| sBPF instruction | Cycles of the 6502, on average |
| --- | --- |
| jump | 99 |
| add a number | 123 |
| move a register | 130 |
| compare two registers and jump | 173 |
| load 1 byte | 221 |
| return from a function | 300 |
| load 8 bytes | 336 |
| call a function | 429 |
| store 8 bytes | 503 |
| multiply | 1,684 |
| divide | 4,511 |
| read the clock | 5,162 |
| derive an address | 645,905 |

These are averages over every third recorded call ([`tools/cycles.mjs`](tools/cycles.mjs)).

## What did not work at first

- Three calls were different. The mistake was in what we put into RAM: the runtime makes some accounts read-only, whatever the transaction says, and we had not done that.
- Multiplication with a table of squares is fast, but making the table takes 30,000 cycles, and most calls multiply only a few times. Now the plain way is used, and the table is made only for the curve. After that and some smaller changes, the 4,594 calls needed 327 million cycles and not 473 million.

## What this doesn't say

- There is no real board. A real one could be slower, and it would need a way to get the accounts into its RAM.
- It is a comparison and not a proof. Nothing about the assembly is proved.
- It can't finish a transaction that moves tokens: the token program is not on the board, and it is much larger than the ROM.
- The program is taken as valid. Solana checks that before a program is stored, and our reference does too, but the 6502 doesn't.
- This is not a validator, and it is not a useful way to run a program.

## Repeat it

You need Node 22 and Rust 1.97. This builds the ROM and repeats all of the above except the longer random runs and the changed bits:

```sh
./run.sh
```

If `ca65` from [cc65](https://cc65.github.io) is installed, it also has to make the same ROM, byte for byte. The ROM alone needs only Node: `node tools/rom.mjs`. For the changed bits, after `run.sh`: `BREAK=200 node test/random.mjs 6000 41`. A new choice of calls for the page: `node tools/page.mjs <folder>`, with the folder that `tools/cases.mjs` writes.
