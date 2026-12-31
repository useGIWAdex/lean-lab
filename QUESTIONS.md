# Open questions

**About 001, the launchpad**

- Can we prove the whole program, from the entrypoint, and not only its arithmetic? The aim: every accepted instruction is one `step` of the rules.
- What must be assumed about the token program for that, and can the assumption be written down in Lean?
- What does it cost to prove that the program refuses, and not only what it does when it accepts?

**For later experiments**

- Can a coin move from its curve to an outside pool without breaking "holders can always sell"?
- Can a timelock prove that nobody, its author included, can open it early?
- How large can a program get before the proofs take too long to check?
