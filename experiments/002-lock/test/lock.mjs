// The compiled lock in LiteSVM with Solana's real token program: what has to work, and what has to be refused.
import fs from "node:fs"; import { LiteSVM, FeatureSet, FailedTransactionMetadata } from "litesvm"; import * as K from "@solana/kit"; import * as L from "../client/lock.mjs";
// CLASSIC=1: a network without SBPF v3 and with the old stack layout, like Solana Classic (see experiments/005-classic)
function network() { if (!process.env.CLASSIC) return new LiteSVM(); const f = FeatureSet.allEnabled(); for (const x of ["5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC", "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"]) f.deactivate(K.getBase58Encoder().encode(x)); return new LiteSVM().withFeatureSet(f).withBuiltins(); }
const so = process.argv[2] || new URL("../build/lock.so", import.meta.url).pathname, svm = network(), prog = (await K.generateKeyPairSigner()).address;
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
const make = async (who, from, amount, date) => { const a = await L.lockAll(prog, { payer: who, owner: who, mint: mint.address, from, amount, date, rent }); return { ...a, r: await send(who, a.ixs) }; };

const A = await make(owner, mine, 5n * 10n ** 11n, T + 30n * DAY), l = A.lock; is(A.r.ok, "a lock", A.r.logs.join("\n"));
{ const s = L.readLock(raw(l.lock)); is(s.used === 1 && s.mint === mint.address && s.vault === l.vault && s.owner === owner.address && s.date === T + 30n * DAY && held(l.vault) === 5n * 10n ** 11n, "its numbers"); }

// before the date: nobody, in any way
const early = async (when) => {
  await no(when + ": the owner takes the coins", owner, [L.withdraw(prog, l, owner, mine)]); await no(when + ": somebody else does", thief, [L.withdraw(prog, l, thief, his)]);
  await no(when + ": an earlier date", owner, [L.extend(prog, l, owner, T)]); await no(when + ": one second earlier", owner, [L.extend(prog, l, owner, L.readLock(raw(l.lock)).date - 1n)]);
  await no(when + ": a date of 2^64 - 1", owner, [L.extend(prog, l, owner, 2n ** 64n - 1n)]); await no(when + ": the token program, signed by the owner", owner, [L.transfer(l.vault, mine, owner, 1n)]);
  svm.expireBlockhash(); await no(when + ": the same lock created again", owner, [L.create(prog, { ...A.signers, owner: owner.address, mint: mint.address }, A.bump, T)]);
  is(held(l.vault) === 5n * 10n ** 11n, when + ": all coins are there"); };
await early("first day"); at(T + 30n * DAY - 1n); await early("last second");
await yes("a later date", owner, [L.extend(prog, l, owner, T + 60n * DAY)]); await no("a later date from somebody else", thief, [L.extend(prog, l, thief, T + 90n * DAY)]);
at(T + 30n * DAY); await early("the old date"); at(T + 60n * DAY - 1n); await early("one second before the new date");

// another lock whose date has come cannot open this one
const B = await make(thief, his, 10n ** 6n, T); is(B.r.ok, "a lock that is already open");
const swap = (i, n, a, role) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? { address: a, role: role ?? x.role } : x)) });
await no("the vault of a closed lock through an open one", thief, [swap(L.withdraw(prog, B.lock, thief, his), 3, l.vault)]);
await no("and its authority too", thief, [swap(swap(L.withdraw(prog, B.lock, thief, his), 3, l.vault), 5, l.authority)]);
{ const C = await L.lockAll(prog, { payer: thief, owner: thief, mint: mint.address, from: his, amount: 1n, date: T, rent }); C.ixs[3] = swap(C.ixs[3], 3, l.vault); await no("a new lock on the vault of another", thief, C.ixs); }
await yes("the open lock pays out", thief, [L.withdraw(prog, B.lock, thief, his)]); is(held(B.lock.vault) === 0n && held(his) === 10n ** 9n, "all of it");

// on the date
at(T + 60n * DAY); await no("somebody else on the date", thief, [L.withdraw(prog, l, thief, his)]);
{ const i = L.withdraw(prog, l, owner, his); await no("without the owner's signature", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k === 1 ? { address: owner.address, role: 0 } : x)) }]); }
await no("a fake token program", owner, [swap(L.withdraw(prog, l, owner, mine), 6, prog)]); await no("a fake lock", owner, [swap(L.withdraw(prog, l, owner, mine), 0, mine)]);
const W = await yes("the owner on the date", owner, [L.withdraw(prog, l, owner, mine)]); is(held(l.vault) === 0n && held(mine) === 10n ** 12n, "every coin is back");

// locks that should not exist
const alter = async (w, f) => { const C = await L.lockAll(prog, { payer: owner, owner, mint: mint.address, from: mine, amount: 1n, date: T + 90n * DAY, rent }); f(C); await no("create: " + w, owner, C.ixs); };
await alter("a vault that the owner can move", (C) => { C.ixs[1] = L.initVault(C.signers.vault, mint.address, owner.address); }); await alter("a wrong bump", (C) => { C.ixs[3].data[1] ^= 1; });
await alter("a date of 2^63", (C) => { C.ixs[3].data.set(new Uint8Array(new BigUint64Array([2n ** 63n]).buffer), 2); }); await alter("a short instruction", (C) => { C.ixs[3].data = C.ixs[3].data.slice(0, 9); });
for (const x of [[], [3], [255], [2, 1]]) await no("data " + x, owner, [{ ...L.withdraw(prog, l, owner, mine), data: Uint8Array.from(x) }]);
{ const F = await make(owner, mine, 7n, L.MAX_DATE); is(F.r.ok, "a lock without an end"); at(4_000_000_000n); await no("a lock without an end, far in the future", owner, [L.withdraw(prog, F.lock, owner, mine)]); }
console.log(`${ok} checks right, ${bad} wrong · ${fs.statSync(so).size} bytes · compute units: create ${A.r.cu} (whole transaction), withdraw ${W.cu}`); process.exit(bad ? 1 : 0);
