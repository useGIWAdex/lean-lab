// The compiled program in LiteSVM with Solana's real token program: launches, random trades checked against the rules, and attacks.
import fs from "node:fs"; import { LiteSVM, FeatureSet, FailedTransactionMetadata } from "litesvm"; import * as K from "@solana/kit"; import * as L from "../client/launch.mjs";
// CLASSIC=1: a network without SBPF v3 and with the old stack layout, like Solana Classic (see experiments/005-classic)
function network() { if (!process.env.CLASSIC) return new LiteSVM(); const f = FeatureSet.allEnabled(); for (const x of ["5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC", "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"]) f.deactivate(K.getBase58Encoder().encode(x)); return new LiteSVM().withFeatureSet(f).withBuiltins(); }
const so = process.argv[2] || new URL("../build/launch.so", import.meta.url).pathname, svm = network(), prog = (await K.generateKeyPairSigner()).address; svm.addProgram(prog, fs.readFileSync(so));
const user = async (sol = 1000n) => { const u = await K.generateKeyPairSigner(); if (sol) svm.airdrop(u.address, K.lamports(sol * 10n ** 9n)); return u; };
const rent = (n) => svm.minimumBalanceForRentExemption(n), lam = (a) => svm.getBalance(a) ?? 0n, raw = (a) => Buffer.from(svm.getAccount(a).data), held = (a) => raw(a).readBigUInt64LE(64);
let turn = 0, ok = 0, bad = 0; const CB = K.address("ComputeBudget111111111111111111111111111111");
async function send(payer, ixs) { const lim = Buffer.alloc(5); lim[0] = 2; lim.writeUInt32LE(1_400_000 - turn++, 1);
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(payer, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 10n ** 9n }, m), (m) => K.appendTransactionMessageInstructions([{ programAddress: CB, data: lim }, ...ixs], m));
  const r = svm.sendTransaction(await K.signTransactionMessageWithSigners(m)), f = r instanceof FailedTransactionMetadata; return { ok: !f, cu: Number((f ? r.meta() : r).computeUnitsConsumed()), logs: (f ? r.meta() : r).logs(), err: f ? String(r.err()) : "" }; }
const is = (c, w, x = "") => { if (c) ok++; else { bad++; console.log("WRONG", w, x); } };
const payer = await user(), creator = await user();
const make = async (cr = creator) => { const a = await L.launchAll(prog, cr, rent), r = await send(cr, a.ixs); is(r.ok, "launch", r.logs.join("\n")); return { ...a.coin, cu: r.cu, a }; };
const wallet = async (c, u) => { const a = await L.ataOf(u.address, c.mint); await send(payer, [L.createAta(payer, a, u.address, c.mint)]); return a; };
const state = (c) => L.readCurve(raw(c.curve));
const check = (c, w) => { const s = state(c), sol = lam(c.curve) - rent(136n), out = L.SUPPLY - held(c.vault);
  is(s.vSol * s.vTok >= L.V0 * L.T0 && s.vTok <= L.T0 && s.vSol - L.V0 + s.creatorFees + s.padFees <= sol && out <= L.T0 - s.vTok && raw(c.mint).readBigUInt64LE(36) === L.SUPPLY && raw(c.mint).readUInt32LE(0) === 0, "always true: " + w, JSON.stringify([s, sol, out], (k, v) => (typeof v === "bigint" ? String(v) : v))); };

// 1. a launch, a buy, a sale: every number against the rules
const c = await make(); { const s = state(c); is(s.used === 1 && s.mint === c.mint && s.vault === c.vault && s.creator === creator.address && s.vSol === L.V0 && s.vTok === L.T0 && s.creatorFees === 0n, "new curve"); }
const U = await Promise.all([0, 1, 2, 3].map(() => user(5000n))), A = []; for (const u of U) A.push(await wallet(c, u));
let cu = {}, rnd = 12345; const rand = (n) => { rnd = (rnd * 1103515245 + 12345) & 0x7fffffff; return rnd % n; };
async function buy(i, l) { const s = state(c), want = L.coinsFor(s, l), h = held(A[i]), b = lam(U[i].address), k = lam(c.curve), r = await send(payer, [L.buy(prog, c, U[i], A[i], l, want)]);
  const can = l > 0n && want > 0n && s.vTok - want >= L.T0 - L.SUPPLY; is(r.ok === can, "buy goes through", l + " " + r.logs.slice(-3)); if (!r.ok) return; cu.buy = r.cu; const t = state(c), f = L.fee(l);
  is(held(A[i]) - h === want && b - lam(U[i].address) === l && lam(c.curve) - k === l && t.vSol === s.vSol + L.net(l) && t.vTok === s.vTok - want && t.padFees - s.padFees === L.padPart(f) && t.creatorFees - s.creatorFees === L.creatorPart(f), "buy numbers"); check(c, "buy"); }
async function sell(i, n) { const s = state(c), x = L.solFor(s, n), h = held(A[i]), b = lam(U[i].address), k = lam(c.curve), r = await send(payer, [L.sell(prog, c, U[i], A[i], n, L.net(x))]);
  is(r.ok, "sale goes through", n + " " + r.logs.slice(-3)); if (!r.ok) return; cu.sell = r.cu; const t = state(c), f = L.fee(x);
  is(h - held(A[i]) === n && lam(U[i].address) - b === L.net(x) && k - lam(c.curve) === L.net(x) && t.vSol === s.vSol - x && t.vTok === s.vTok + n && t.padFees - s.padFees === L.padPart(f) && t.creatorFees - s.creatorFees === L.creatorPart(f), "sale numbers"); check(c, "sale"); }
await buy(0, 10n ** 9n); await sell(0, held(A[0]) / 2n);
for (let n = 0; n < 400; n++) { const i = rand(4), h = held(A[i]); if (rand(2) || !h) await buy(i, BigInt(1 + rand(2_000_000_000)) * BigInt(1 + rand(12))); else await sell(i, rand(6) ? 1n + (h * BigInt(rand(1000))) / 1001n : h);
  if (n % 40 === 7) { const s = state(c), b = lam(creator.address), p = lam(L.PAD); const r = await send(payer, [L.claimCreator(prog, c)]); is(r.ok && lam(creator.address) - b === s.creatorFees && state(c).creatorFees === 0n, "creator's fees"); cu.claim = r.cu; if (p || s.padFees > 890880n) { const q = await send(payer, [L.claimPad(prog, c)]); is(q.ok && lam(L.PAD) - p === s.padFees && state(c).padFees === 0n, "platform's fees", q.logs.slice(-3)); } check(c, "claim"); } }
await buy(1, 1n); await buy(1, 150n); await buy(2, 900n * 10n ** 9n); // dust; more than the curve has left
// gifts do not break it, then everybody sells everything
await send(payer, [{ programAddress: L.SYSTEM, accounts: [{ address: payer.address, role: 3, signer: payer }, { address: c.curve, role: 1 }], data: Uint8Array.of(2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0) }]); if (held(A[3]) > 9n) await send(payer, [L.transfer(A[3], c.vault, U[3], 9n)]); check(c, "gifts");
for (let i = 0; i < 4; i++) if (held(A[i])) await sell(i, held(A[i])); { const s = state(c); is(held(c.vault) === L.SUPPLY && s.vSol >= L.V0, "everybody is out, all coins are back"); await send(payer, [L.claimCreator(prog, c)]); await send(payer, [L.claimPad(prog, c)]); is(lam(c.curve) >= rent(136n), "the curve still has its deposit"); }

// 2. attacks: each must be refused
const no = async (w, p, ixs) => { const r = await send(p, ixs); is(!r.ok, "refused: " + w, r.logs.slice(-3).join("\n")); };
const d = await make(), thief = await user(), tA = await wallet(d, thief), v = await user(), vA = await wallet(d, v); await send(v, [L.buy(prog, d, v, vA, 5n * 10n ** 9n)]);
const swap = (i, n, a, role) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? (typeof a === "string" ? { address: a, role: role ?? x.role } : { address: a.address, role: role ?? x.role, signer: a }) : x)) });
await no("creator's fees to somebody else", thief, [swap(L.claimCreator(prog, d), 1, thief.address)]); await no("platform's fees to somebody else", thief, [swap(L.claimPad(prog, d), 1, thief.address)]);
await no("sell somebody else's coins", thief, [L.sell(prog, d, thief, vA, 1000n)]); await no("sell coins one does not have", thief, [L.sell(prog, d, thief, tA, 1000n)]);
{ const i = L.sell(prog, d, v, vA, 1000n); await no("sell without a signature", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k ? x : { address: v.address, role: 1 })) }]); }
{ const i = L.buy(prog, d, v, vA, 1000000n); await no("buy with somebody else's SOL", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k ? x : { address: v.address, role: 1 })) }]); }
await no("a fake token program", thief, [swap(L.sell(prog, d, thief, tA, 1000n), 5, prog)]); await no("a fake system program", thief, [swap(L.buy(prog, d, thief, tA, 1000n), 7, prog)]);
const e = await make(), eA = await wallet(e, thief); await send(thief, [L.buy(prog, e, thief, eA, 10n ** 9n)]);
await no("coins of another launch", thief, [L.sell(prog, { ...d, mint: e.mint }, thief, eA, 1000n)]); await no("coins of another launch, right mint named", thief, [L.sell(prog, d, thief, eA, 1000n)]); await no("another vault", thief, [L.buy(prog, { ...d, vault: e.vault }, thief, tA, 10n ** 8n)]); await no("own account as the vault", thief, [L.sell(prog, { ...d, vault: tA }, thief, tA, 0n)]);
await no("the vault as the buyer's account", thief, [L.buy(prog, d, thief, d.vault, 10n ** 8n)]); await no("too few coins for the buyer's limit", v, [L.buy(prog, d, v, vA, 10n ** 9n, 10n ** 14n)]); await no("too little SOL for the seller's limit", v, [L.sell(prog, d, v, vA, 1000000n, 10n ** 12n)]);
await no("buy 0", v, [L.buy(prog, d, v, vA, 0n)]); await no("sell 0", v, [L.sell(prog, d, v, vA, 0n)]); await no("buy with 2^64 - 1", v, [L.buy(prog, d, v, vA, 2n ** 64n - 1n)]); await no("sell 2^64 - 1", v, [L.sell(prog, d, v, vA, 2n ** 64n - 1n)]);
for (const [w, x] of [["no data", []], ["op 5", [5]], ["short buy", [1, 2, 3]], ["op 255", [255]]]) await no(w, thief, [{ ...L.buy(prog, d, thief, tA, 1n), data: Uint8Array.from(x) }]);
await no("no accounts", thief, [{ programAddress: prog, accounts: [], data: Uint8Array.of(3) }]); await no("a fake curve", thief, [L.claimCreator(prog, { curve: thief.address, creator: thief.address })]);
await no("the curve twice", thief, [L.claimCreator(prog, { curve: d.curve, creator: d.curve })]); svm.expireBlockhash(); await no("a second launch on the same curve", creator, [d.a.ixs[7]]); { const z = await L.launchAll(prog, creator, rent), n = z.ixs.slice(0, 6); n.push({ ...z.ixs[7], accounts: d.a.ixs[7].accounts.map((x, k) => (k < 2 ? x : z.ixs[7].accounts[k])), data: d.a.ixs[7].data }); await no("a used curve for a new coin", creator, n); } await no("a curve account that was never made", creator, [(await L.launchAll(prog, creator, rent)).ixs[7]]);
// launches that would break a promise
const alter = async (w, f) => { const z = await L.launchAll(prog, thief, rent); const x = await f(z); await no("launch: " + w, thief, x || z.ixs); };
await alter("somebody can still mint", (z) => z.ixs.filter((_, i) => i !== 5)); await alter("somebody can freeze", (z) => { z.ixs[1] = L.initMint(z.signers.mint, thief.address, thief.address); });
await alter("coins held back", (z) => { z.ixs[4] = L.mintTo(z.signers.mint, z.signers.vault, thief, L.SUPPLY - 1n); }); await alter("more coins than promised", (z) => { z.ixs[4] = L.mintTo(z.signers.mint, z.signers.vault, thief, L.SUPPLY + 1n); });
await alter("the launcher owns the vault", (z) => { z.ixs[3] = L.initVault(z.signers.vault, z.signers.mint, thief.address); }); await alter("a wrong bump", (z) => { z.ixs[7].data[1] ^= 1; });
await alter("the vault of another launch", (z) => { z.ixs[7] = swap(z.ixs[7], 3, d.vault); }); await alter("without the creator's signature", (z) => { z.ixs[7] = swap(z.ixs[7], 0, v.address, 0); });
{ const m = await user(0n), z = await L.launchAll(prog, thief, rent), t = await user(0n), tc = await wallet(d, t); await alter("part of the coins in a private account", (q) => { const side = z.signers.vault; q.ixs.splice(4, 1, L.createAccount(thief, side, rent(165n), 165n, L.TOKEN), L.initVault(side, q.signers.mint, thief.address), L.mintTo(q.signers.mint, q.signers.vault, thief, L.SUPPLY - 5n), L.mintTo(q.signers.mint, side, thief, 5n)); }); }
// any account given twice, in every instruction (added after we broke the program on purpose: see the note)
{ const z = await L.launchAll(prog, creator, rent), first = await send(creator, z.ixs.slice(0, 7)), l = z.ixs[7]; is(first.ok, "everything but the launch itself", first.logs.slice(-3)); await send(v, [L.buy(prog, d, v, vA, 10n ** 9n)]);
  const kinds = [["launch", creator, l], ["buy", v, L.buy(prog, d, v, vA, 10n ** 7n)], ["sell", v, L.sell(prog, d, v, vA, 10n ** 6n)], ["creator's fees", creator, L.claimCreator(prog, d)], ["platform's fees", v, L.claimPad(prog, d)]];
  for (const [w, who, i] of kinds) for (let a = 0; a < i.accounts.length; a++) for (let b = 0; b < i.accounts.length; b++) if (a !== b) await no(`${w}: account ${b} is account ${a} again`, who, [{ ...i, accounts: i.accounts.map((x, k) => (k === b ? { ...i.accounts[a], role: Math.max(i.accounts[a].role, x.role & 1) } : x)) }]);
  await no("launch without the curve's signature", creator, [swap(l, 1, l.accounts[1].address, 1)]); await no("launch with one byte too many", creator, [{ ...l, data: Uint8Array.from([...l.data, 0]) }]); await no("launch with one byte too few", creator, [{ ...l, data: l.data.slice(0, 1) }]);
  { const q = await L.launchAll(prog, creator, rent), vault = q.signers.vault, old = d.a.signers.curve; q.ixs[3] = L.initVault(vault, q.signers.mint, d.authority); await no("a second coin on a curve in use, everything else in order", creator, [...q.ixs.slice(0, 6), L.launch(prog, { creator, curve: old, mint: q.signers.mint, vault, bump: d.a.bump })]); }
  const r = await send(creator, [l]); is(r.ok, "the same launch, left as it was, goes through", r.logs.slice(-3)); }
check(d, "after the attacks"); { const n = held(vA), r = await send(v, [L.sell(prog, d, v, vA, n)]); is(r.ok, "after the attacks the holder still gets out"); }
console.log(`${ok} checks right, ${bad} wrong · ${fs.statSync(so).size} bytes · compute units: launch ${c.cu} (whole transaction), buy ${cu.buy}, sell ${cu.sell}, claim ${cu.claim}`); process.exit(bad ? 1 : 0);
