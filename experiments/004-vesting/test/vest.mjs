// The compiled program in LiteSVM with Solana's real token program: what has to work, and what has to be refused.
import fs from "node:fs"; import { LiteSVM, FeatureSet, FailedTransactionMetadata } from "litesvm"; import * as K from "@solana/kit"; import * as L from "../client/vest.mjs";
// CLASSIC=1: a network without SBPF v3 and with the old stack layout, like Solana Classic (see experiments/004-classic)
function network() { if (!process.env.CLASSIC) return new LiteSVM(); const f = FeatureSet.allEnabled(); for (const x of ["5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC", "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"]) f.deactivate(K.getBase58Encoder().encode(x)); return new LiteSVM().withFeatureSet(f).withBuiltins(); }
const so = process.argv[2] || new URL("../build/vest.so", import.meta.url).pathname, svm = network(), prog = (await K.generateKeyPairSigner()).address;
svm.addProgram(prog, fs.readFileSync(so));
const user = async () => { const u = await K.generateKeyPairSigner(); svm.airdrop(u.address, K.lamports(10n ** 12n)); return u; };
const rent = (n) => svm.minimumBalanceForRentExemption(n), raw = (a) => Buffer.from(svm.getAccount(a).data), held = (a) => raw(a).readBigUInt64LE(64);
const at = (t) => { const c = svm.getClock(); c.unixTimestamp = t; svm.setClock(c); };
let turn = 0, ok = 0, bad = 0; const is = (c, w, x = "") => { if (c) ok++; else { bad++; console.log("WRONG", w, x); } };
async function send(payer, ixs) { const lim = Buffer.alloc(5); lim[0] = 2; lim.writeUInt32LE(1_400_000 - turn++, 1);
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(payer, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 10n ** 9n }, m),
    (m) => K.appendTransactionMessageInstructions([{ programAddress: K.address("ComputeBudget111111111111111111111111111111"), accounts: [], data: lim }, ...ixs], m));
  const r = svm.sendTransaction(await K.signTransactionMessageWithSigners(m)), f = r instanceof FailedTransactionMetadata; return { ok: !f, cu: Number((f ? r.meta() : r).computeUnitsConsumed()), logs: (f ? r.meta() : r).logs() }; }
const yes = async (w, p, ixs) => { const r = await send(p, ixs); is(r.ok, w, r.logs.slice(-4).join("\n")); return r; }, no = async (w, p, ixs) => { const r = await send(p, ixs); is(!r.ok, "refused: " + w); };

const T = 1_800_000_000n, DAY = 86_400n; at(T);
const owner = await user(), thief = await user(), mint = await K.generateKeyPairSigner();
const wallet = async (u, m = mint.address) => { const a = await L.ataOf(u.address, m); await send(u, [L.createAta(u, a, u.address, m)]); return a; };
await yes("a coin", owner, [L.createAccount(owner, mint, rent(82n), 82n, L.TOKEN), L.initMint(mint, owner.address)]);
const mine = await wallet(owner), his = await wallet(thief); await yes("coins", owner, [L.mintTo(mint.address, mine, owner, 10n ** 12n), L.mintTo(mint.address, his, owner, 10n ** 9n)]);
const make = async (who, from, amount, start, end, by = who) => { const a = await L.vestAll(prog, { payer: by, owner: who, mint: mint.address, from, amount, start, end, rent }); return { ...a, r: await send(by, a.ixs) }; };
const state = (v) => L.readVest(raw(v.vest)), swap = (i, n, a, role) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? { address: a, role: role ?? x.role } : x)) });

// 500,000 coins over 100 days, from day 10
const N = 10n ** 12n / 2n, S = T + 10n * DAY, E = S + 100n * DAY, A = await make(owner, mine, N, S, E), v = A.vest; is(A.r.ok, "a new account", A.r.logs.join("\n"));
{ const s = state(v); is(s.used === 1 && s.mint === mint.address && s.vault === v.vault && s.owner === owner.address && s.start === S && s.end === E && s.total === N && s.taken === 0n && held(v.vault) === N, "its numbers"); }
const take = (n, to = mine, who = owner) => L.withdraw(prog, v, who, to, n);
const attack = async (when) => { const was = [raw(v.vest), raw(v.vault)];
  const s = state(v), now = svm.getClock().unixTimestamp, free = L.unlocked(s, now) - s.taken;
  await no(when + ": one too many", owner, [take(free + 1n)]); await no(when + ": everything that is left and one more", owner, [take(s.total - s.taken + 1n)]); await no(when + ": nothing", owner, [take(0n)]);
  for (const x of [2n ** 64n - 1n, 2n ** 63n, ...(s.taken ? [2n ** 64n - s.taken] : [])]) await no(when + ": " + x, owner, [take(x)]);
  await no(when + ": somebody else", thief, [take(1n, his, thief)]); { const i = take(1n, his); await no(when + ": without the owner's signature", thief, [swap(i, 1, owner.address, 0)]); }
  await no(when + ": the token program, signed by the owner", owner, [L.transfer(v.vault, mine, owner, 1n)]);
  await no(when + ": the same account created again", owner, [L.create(prog, { ...A.signers, owner: owner.address, mint: mint.address }, A.bump, 1n, 2n)]);
  is(raw(v.vest).equals(was[0]) && raw(v.vault).equals(was[1]), when + ": nothing changed"); };
await attack("before the start"); at(S - 1n); await attack("the last second before"); at(S); await attack("the first second");
at(S + 1n); { const one = L.unlocked(state(v), S + 1n); is(one === N / (100n * DAY), "a second's worth"); await yes("a second's worth", owner, [take(one)]); await attack("after it"); }

// little by little
at(S + 25n * DAY); await yes("a part of a quarter", owner, [take(N / 8n)]); await attack("a part is left"); const W = await yes("the rest of the quarter", owner, [take(N / 4n - state(v).taken)]); is(state(v).taken === N / 4n && held(v.vault) === N - N / 4n, "a quarter"); await attack("a quarter is out");
{ svm.expireBlockhash(); at(S + 50n * DAY); const i = take(N / 4n); await yes("another quarter", owner, [i]); await no("the same again", owner, [i]); }
{ const r = await send(owner, [take(1n), take(1n)]); is(!r.ok, "two in one transaction, both too early"); at(S + 51n * DAY); await yes("two in one transaction", owner, [take(5n), take(7n)]); is(state(v).taken === N / 2n + 12n, "and both are counted"); }

// wrong accounts
at(S + 60n * DAY); const B = await make(thief, his, 10n ** 6n, T, T + 1n), q = B.vest; is(B.r.ok, "another account, already open");
const other = await K.generateKeyPairSigner(); await yes("another coin", owner, [L.createAccount(owner, other, rent(82n), 82n, L.TOKEN), L.initMint(other, owner.address)]); const mine2 = await wallet(owner, other.address);
await no("the vault of another through an open one", thief, [swap(L.withdraw(prog, q, thief, his, 1n), 3, v.vault)]); await no("and its authority", thief, [swap(swap(L.withdraw(prog, q, thief, his, 1n), 3, v.vault), 5, v.authority)]);
await no("another vault", owner, [swap(take(1n), 3, q.vault)]); await no("another coin", owner, [swap(take(1n), 2, other.address)]); await no("to an account of another coin", owner, [take(1n, mine2)]); await no("into the vault itself", owner, [take(1n, v.vault)]);
await no("a fake token program", owner, [swap(take(1n), 6, prog)]); await no("a fake vesting account", owner, [swap(take(1n), 0, mine)]); await no("another authority", owner, [swap(take(1n), 5, q.authority)]); await no("a vesting account that can't be written", owner, [swap(take(1n), 0, v.vest, 0)]);
await yes("the open one pays out", thief, [L.withdraw(prog, q, thief, his, 10n ** 6n)]); await no("and has no more", thief, [L.withdraw(prog, q, thief, his, 1n)]);

// coins sent later stay out of it
await yes("a gift to the vault", thief, [L.transfer(his, v.vault, thief, 1000n)]); await attack("after a gift");
at(E - 1n); await attack("one second before the end"); at(E); await attack("the end"); await yes("the rest", owner, [take(N - state(v).taken)]); is(state(v).taken === N && held(v.vault) === 1000n && held(mine) === 10n ** 12n, "every coin is back, the gift stays"); await attack("after the end");

{ const w = K.address("So11111111111111111111111111111111111111112"), C = await L.vestAll(prog, { payer: owner, owner, mint: w, from: mine, amount: 1n, start: E, end: E + DAY, rent }); C.ixs[0] = L.createAccount(owner, C.signers.vault, rent(165n) + 1000n, 165n, L.TOKEN); C.ixs.splice(2, 1); const r = await send(owner, C.ixs); is(!r.ok && r.logs.some((x) => x.startsWith(`Program ${prog} failed`)), "refused: create: wrapped SOL", r.logs.join("\n")); }

// accounts that should not exist
const alter = async (w, f, o = {}) => { const C = await L.vestAll(prog, { payer: owner, owner, mint: mint.address, from: mine, amount: 1n, start: E, end: E + DAY, rent, ...o }); f(C); await no("create: " + w, owner, C.ixs); };
await alter("a vault that the owner can move", (C) => { C.ixs[1] = L.initVault(C.signers.vault, mint.address, owner.address); }); await alter("a wrong bump", (C) => { C.ixs[4].data[1] ^= 1; }); await alter("an empty vault", () => {}, { amount: 0n });
await alter("an end before the start", () => {}, { end: E - 1n }); await alter("an end at the start", () => {}, { end: E }); await alter("an end of 2^63", () => {}, { end: 2n ** 63n }); await alter("dates of 2^64", () => {}, { start: 2n ** 64n - 2n, end: 2n ** 64n - 1n });
await alter("a short instruction", (C) => { C.ixs[4].data = C.ixs[4].data.slice(0, 17); }); await alter("the vault of another", (C) => { C.ixs[4] = swap(C.ixs[4], 3, v.vault); }); await alter("a vault of another coin", (C) => { C.ixs[4] = swap(C.ixs[4], 2, other.address); });
for (const x of [[], [1], [2], [3], [255], [1, 1]]) await no("data " + x, owner, [{ ...take(1n), data: Uint8Array.from(x) }]);

// the largest numbers: 2^64 - 1 coins until the last possible date
{ const m = await K.generateKeyPairSigner(), M = 2n ** 64n - 1n; await yes("a coin of 2^64 - 1", owner, [L.createAccount(owner, m, rent(82n), 82n, L.TOKEN), L.initMint(m, owner.address)]); const a = await wallet(owner, m.address); await yes("all of it", owner, [L.mintTo(m.address, a, owner, M)]);
  const C = await L.vestAll(prog, { payer: owner, owner, mint: m.address, from: a, amount: M, start: 0n, end: L.MAX_DATE, rent }); await yes("the largest account", owner, C.ixs); const now = svm.getClock().unixTimestamp, f = L.unlocked(state(C.vest), now);
  await no("one more than the rule", owner, [L.withdraw(prog, C.vest, owner, a, f + 1n)]); await yes("what the rule gives", owner, [L.withdraw(prog, C.vest, owner, a, f)]); is(held(a) === f, "and no more"); }

// random days and random amounts, against the rule
let seed = 20270101n; const rnd = (n) => { seed = (seed * 6364136223846793005n + 1442695040888963407n) % 2n ** 64n; return (seed >> 16n) % n; }; let paid = 0, refused = 0, now = E + DAY;
for (let g = 0; g < 12; g++) { const total = 1n + rnd(10n ** (1n + rnd(9n))), start = now + rnd(200n), end = start + 1n + rnd(5000n), C = await make(owner, mine, total, start, end), p = C.vest; is(C.r.ok, "random account " + g, C.r.logs.join("\n")); let taken = 0n;
  for (let i = 0; i < 25; i++) { now += rnd((end - start) / 10n + 2n); at(now); const free = L.unlocked({ start, end, total }, now) - taken, pick = rnd(4n), n = pick === 0n ? free : pick === 1n ? free + 1n : pick === 2n ? rnd(free + 1n) : rnd(total + 2n), want = n > 0n && n <= free, r = await send(owner, [L.withdraw(prog, p, owner, mine, n)]);
    if (want) { taken += n; paid++; } else refused++; const s = state(p); is(r.ok === want && s.taken === taken && held(p.vault) === total - taken, `random ${g}.${i}: ${n} of ${free}`); } }
console.log(`${ok} checks right, ${bad} wrong (random: ${paid} paid, ${refused} refused) · ${fs.statSync(so).size} bytes · compute units: create ${A.r.cu} (whole transaction), withdraw ${W.cu}`); process.exit(bad ? 1 : 0);
