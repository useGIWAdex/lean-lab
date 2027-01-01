# Open questions

**About the programs we have**

- Can we prove that the launchpad accepts every honest fee payout too? For a launch, a buy and a sale we have it. In [011](experiments/011-promises) we have it for all eight instructions.
- Can we prove that the vault's address belongs to its curve or lock right after it is made? For the vesting lock and for [015](experiments/015-lock-for-real-coins) we have it. In 001 and 002 the programs check it, and the theorems don't restate it.
- Can the read-bounds check of `lean-svm build --certify` find a certificate for 001 and 002?
- Can we prove what the vault's calls show to other programs? It is the one proof that its file still needs: [013](experiments/013-the-file-itself).

**For later experiments**

- Can Lean prove what Token-2022 does in a transfer, so that the two assumptions of [015](experiments/015-lock-for-real-coins) become theorems?
- What has to be true of somebody else's pool, its program and its upgrade key included, before a coin may move there? For a pool of our own we have it: [009](experiments/009-pool).
- Can we prove that nobody profits from buying, graduating a coin and selling back? In [010](experiments/010-graduation-in-place) it is tested.
- Can the 64-bit arithmetic of the 6502 interpreter in [014](experiments/014-sbpf-on-6502) be proved, and not only tested?
- How large can a program get before the proofs take too long to check?

**Answered**

- Can a proved lock hold Token-2022 coins, and refuse those whose rules would break it? Yes, one program for both token programs: [015](experiments/015-lock-for-real-coins).
- Can an 8-bit chip with 32 KiB of memory run our programs, with the same results and the same compute units? Yes, in a simulator and without calls of other programs: [014](experiments/014-sbpf-on-6502).
- Do our promises hold for the file that the network runs, and not only for the source? For six files that differ a little from the published ones, yes: [013](experiments/013-the-file-itself).
- Do our programs do the same in an engine that somebody else wrote? Yes, in all the transactions of our tests: [012](experiments/012-second-engine).
- Can one proof cover every choice that a creator makes at a launch? Yes, if the choices are part of the theorem: [011](experiments/011-promises).
- Can one instruction turn a curve into its pool, so that nobody chooses the amounts? Yes, and no money has to move: [010](experiments/010-graduation-in-place).
- Can an honest owner always get their coins out? Yes, unless the coin's issuer freezes them: [002](experiments/002-lock), [004](experiments/004-vesting) and [008](experiments/008-vault).
- What does it cost to prove that a program accepts an honest request, and not only what it does when it accepts? About 480 lines for a sale, 1,040 for a buy and 620 for a launch: [001](experiments/001-launchpad).
- Can coins come free little by little, with a proof? Yes: [004](experiments/004-vesting).
- Can we prove the whole program, from the entrypoint, and not only its arithmetic? Yes: [001](experiments/001-launchpad) and [002](experiments/002-lock).
- What must be assumed about the token program for that? It is written down in Lean. See "Assumed" in both notes.
- Can a lock prove that nobody, its author included, can open it early? Yes: [002](experiments/002-lock).
- Can a coin move to an outside pool without breaking "holders can always sell"? It keeps that promise, but a weaker one: [003](experiments/003-graduation) for the rules, [009](experiments/009-pool) for a whole program.
