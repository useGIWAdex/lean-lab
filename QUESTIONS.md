# Open questions

**About the programs we have**

- What does it cost to prove that a program accepts every honest request, and not only what it does when it accepts?
- Can we prove that the vault's address belongs to its curve or lock right after it is made? The programs check it, and the theorems don't restate it.
- Can the read-bounds check of `lean-svm build --certify` find a certificate for 001 and 002?

**For later experiments**

- What has to be true of an outside pool, its program and its upgrade key included, before a coin may move there?
- How large can a program get before the proofs take too long to check?

**Answered**

- Can we prove the whole program, from the entrypoint, and not only its arithmetic? Yes: [001](experiments/001-launchpad) and [002](experiments/002-lock).
- What must be assumed about the token program for that? It is written down in Lean. See "Assumed" in both notes.
- Can a lock prove that nobody, its author included, can open it early? Yes: [002](experiments/002-lock).
- Can a coin move to an outside pool without breaking "holders can always sell"? It keeps that promise, but a weaker one: [003](experiments/003-graduation).
