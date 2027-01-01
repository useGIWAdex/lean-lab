// The compiled program in LiteSVM with Solana's real token program: openings, random trades checked against the rules, and attacks.
import fs from "node:fs"; import { LiteSVM, FailedTransactionMetadata } from "litesvm"; import * as K from "@solana/kit"; import * as L from "../client/pool.mjs";
const so = process.argv[2] || new URL("../build/pool.so", import.meta.url).pathname, svm = new LiteSVM(), prog = (await K.generateKeyPairSigner()).address; svm.addProgram(prog, fs.readFileSync(so));
const user = async (sol = 1000n) => { const u = await K.generateKeyPairSigner(); if (sol) svm.airdrop(u.address, K.lamports(sol * 10n ** 9n)); return u; };
const rent = (n) => svm.minimumBalanceForRentExemption(n), lam = (a) => svm.getBalance(a) ?? 0n, raw = (a) => Buffer.from(svm.getAccount(a).data), held = (a) => raw(a).readBigUInt64LE(64);
let turn = 0, ok = 0, bad = 0; const CB = K.address("ComputeBudget111111111111111111111111111111");
async function send(payer, ixs) { const lim = Buffer.alloc(5); lim[0] = 2; lim.writeUInt32LE(1_400_000 - turn++, 1);
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(payer, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 10n ** 9n }, m), (m) => K.appendTransactionMessageInstructions([{ programAddress: CB, data: lim }, ...ixs], m));
  const r = svm.sendTransaction(await K.signTransactionMessageWithSigners(m)), f = r instanceof FailedTransactionMetadata; return { ok: !f, cu: Number((f ? r.meta() : r).computeUnitsConsumed()), logs: (f ? r.meta() : r).logs(), err: f ? String(r.err()) : "" }; }
const is = (c, w, x = "") => { if (c) ok++; else { bad++; console.log("WRONG", w, x); } };
// what a curve of 001 holds at the moment when its price and the pool's meet (see 003)
const LAM = 85_016_377_631n, IN = 206_873_185_568_035n, SOL = 10n ** 9n;
const payer = await user(), creator = await user();
const make = async (cr = creator, inside = IN, lamports = LAM) => { const a = await L.openAll(prog, cr, rent, inside, lamports), r = await send(cr, a.ixs); is(r.ok, "open", r.logs.join("\n")); return { ...a.coin, cu: r.cu, a, k: inside * lamports, floor: (inside * lamports) / L.SUPPLY }; };
const wallet = async (c, u) => { const a = await L.ataOf(u.address, c.mint); await send(payer, [L.createAta(payer, a, u.address, c.mint)]); return a; };
const state = (c) => L.readPool(raw(c.pool));
/** What is proved for every history, looked at after every step. */
const check = (c, w) => { const s = state(c), sol = lam(c.pool) - rent(136n), out = L.SUPPLY - held(c.vault);
  is(s.rSol * s.rTok >= c.k && s.rSol + s.creatorFees + s.padFees <= sol && s.rTok <= held(c.vault) && sol >= c.floor && L.solFor(s, out) < s.rSol && raw(c.mint).readBigUInt64LE(36) === L.SUPPLY && raw(c.mint).readUInt32LE(0) === 0, "always true: " + w, JSON.stringify([s, sol, out], (k, v) => (typeof v === "bigint" ? String(v) : v))); };

// 1. open, then trades: every number against the rules
const c = await make(); { const s = state(c); is(s.used === 1 && s.mint === c.mint && s.vault === c.vault && s.creator === creator.address && s.rSol === LAM && s.rTok === IN && s.creatorFees === 0n && s.padFees === 0n, "a new pool"); check(c, "open"); }
const U = await Promise.all([0, 1, 2, 3].map(() => user(5000n))), A = []; for (const u of U) { const a = await wallet(c, u); A.push(a); const r = await send(creator, [L.transfer(c.rest, a, creator, (L.SUPPLY - IN) / 4n)]); is(r.ok, "a holder from the curve"); }
let cu = {}, rnd = 12345; const rand = (n) => { rnd = (rnd * 1103515245 + 12345) & 0x7fffffff; return rnd % n; };
async function buy(i, l) { const s = state(c), want = L.coinsFor(s, l), h = held(A[i]), b = lam(U[i].address), k = lam(c.pool), r = await send(payer, [L.buy(prog, c, U[i], A[i], l, want)]);
  is(r.ok === (l > 0n && want > 0n), "buy goes through", l + " " + r.logs.slice(-3)); if (!r.ok) return; cu.buy = r.cu; const t = state(c), f = L.fee(l);
  is(held(A[i]) - h === want && b - lam(U[i].address) === l && lam(c.pool) - k === l && t.rSol === s.rSol + L.net(l) && t.rTok === s.rTok - want && t.padFees - s.padFees === L.padPart(f) && t.creatorFees - s.creatorFees === L.creatorPart(f), "buy numbers"); check(c, "buy"); }
async function sell(i, n) { const s = state(c), x = L.solFor(s, n), h = held(A[i]), b = lam(U[i].address), k = lam(c.pool), r = await send(payer, [L.sell(prog, c, U[i], A[i], n, L.net(x))]);
  is(r.ok, "sale goes through", n + " " + r.logs.slice(-3)); if (!r.ok) return; cu.sell = r.cu; const t = state(c), f = L.fee(x);
  is(h - held(A[i]) === n && lam(U[i].address) - b === L.net(x) && k - lam(c.pool) === L.net(x) && t.rSol === s.rSol - x && t.rTok === s.rTok + n && t.padFees - s.padFees === L.padPart(f) && t.creatorFees - s.creatorFees === L.creatorPart(f), "sale numbers"); check(c, "sale"); }
for (let n = 0; n < 400; n++) { const i = rand(4), h = held(A[i]); if (rand(2) || !h) await buy(i, BigInt(1 + rand(2_000_000_000)) * BigInt(1 + rand(12))); else await sell(i, rand(6) ? 1n + (h * BigInt(rand(1000))) / 1001n : h);
  if (n % 40 === 7) { const s = state(c), b = lam(creator.address), p = lam(L.PAD), r = await send(payer, [L.claimCreator(prog, c)]); is(r.ok && lam(creator.address) - b === s.creatorFees && state(c).creatorFees === 0n, "creator's fees"); cu.claim = r.cu; if (p || s.padFees > 890880n) { const q = await send(payer, [L.claimPad(prog, c)]); is(q.ok && lam(L.PAD) - p === s.padFees && state(c).padFees === 0n, "platform's fees", q.logs.slice(-3)); } check(c, "claim"); } }
await buy(1, 1n); await buy(2, 4000n * SOL); // dust; far more SOL than the pool has
await send(payer, [{ programAddress: L.SYSTEM, accounts: [{ address: payer.address, role: 3, signer: payer }, { address: c.pool, role: 1 }], data: Uint8Array.of(2, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0) }]); if (held(A[3]) > 9n) await send(payer, [L.transfer(A[3], c.vault, U[3], 9n)]); check(c, "gifts");
for (let i = 0; i < 4; i++) if (held(A[i])) await sell(i, held(A[i])); { const s = state(c); is(held(c.vault) + held(c.rest) === L.SUPPLY && held(c.rest) < 4n && s.rSol > 0n, "everybody is out, all coins are in the vault"); await send(payer, [L.claimCreator(prog, c)]); await send(payer, [L.claimPad(prog, c)]); is(lam(c.pool) - rent(136n) >= c.floor, "and the floor is still there"); check(c, "the end"); }

// 2. one holder has every coin outside and sells them all at once, right after the opening (`Example.accepted`)
{ const z = await make(), b = lam(creator.address), n = L.SUPPLY - IN, r = await send(payer, [L.sell(prog, z, creator, z.rest, n)]), got = lam(creator.address) - b; is(r.ok && got === 66_754_481_078n && got === L.net((n * LAM) / L.SUPPLY), "everything at once", String(got)); check(z, "everything at once"); console.log("everything at once pays", Number(got) / 1e9, "SOL after the fee; the floor", Number(z.floor) / 1e9, "SOL stays"); }

// 3. attacks: each must be refused
const no = async (w, p, ixs) => { const r = await send(p, ixs); is(!r.ok, "refused: " + w, r.logs.slice(-3).join("\n")); };
const d = await make(), thief = await user(), tA = await wallet(d, thief), v = await user(), vA = await wallet(d, v); await send(v, [L.buy(prog, d, v, vA, 5n * SOL)]);
const swap = (i, n, a, role) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? (typeof a === "string" ? { address: a, role: role ?? x.role } : { address: a.address, role: role ?? x.role, signer: a }) : x)) }), bare = (i) => ({ ...i, accounts: i.accounts.map((x, k) => (k ? x : { address: x.address, role: 1 })) });
await no("creator's fees to somebody else", thief, [swap(L.claimCreator(prog, d), 1, thief.address)]); await no("platform's fees to somebody else", thief, [swap(L.claimPad(prog, d), 1, thief.address)]);
await no("sell somebody else's coins", thief, [L.sell(prog, d, thief, vA, 1000n)]); await no("sell coins one does not have", thief, [L.sell(prog, d, thief, tA, 1000n)]);
{ const i = L.sell(prog, d, v, vA, 1000n); await no("sell without a signature", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k ? x : { address: v.address, role: 1 })) }]); }
{ const i = L.buy(prog, d, v, vA, 1000000n); await no("buy with somebody else's SOL", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k ? x : { address: v.address, role: 1 })) }]); }
await no("a fake token program", thief, [swap(L.sell(prog, d, thief, tA, 1000n), 5, prog)]); await no("a fake system program", thief, [swap(L.buy(prog, d, thief, tA, 1000n), 7, prog)]);
const e = await make(thief), eA = await wallet(e, thief); await send(thief, [L.buy(prog, e, thief, eA, 10n ** 9n)]);
await no("coins of another pool", thief, [L.sell(prog, { ...d, mint: e.mint }, thief, eA, 1000n)]); await no("coins of another pool, right mint named", thief, [L.sell(prog, d, thief, eA, 1000n)]); await no("another vault", thief, [L.buy(prog, { ...d, vault: e.vault }, thief, tA, 10n ** 8n)]); await no("own account as the vault", thief, [L.sell(prog, { ...d, vault: tA }, thief, tA, 0n)]);
await no("the vault as the buyer's account", thief, [L.buy(prog, d, thief, d.vault, 10n ** 8n)]); await no("too few coins for the buyer's limit", v, [L.buy(prog, d, v, vA, 10n ** 9n, 10n ** 14n)]); await no("too little SOL for the seller's limit", v, [L.sell(prog, d, v, vA, 1000000n, 10n ** 12n)]);
await no("buy 0", v, [L.buy(prog, d, v, vA, 0n)]); await no("sell 0", v, [L.sell(prog, d, v, vA, 0n)]); await no("buy with 2^64 - 1", v, [L.buy(prog, d, v, vA, 2n ** 64n - 1n)]); await no("sell 2^64 - 1", v, [L.sell(prog, d, v, vA, 2n ** 64n - 1n)]);
for (const [w, x] of [["no data", []], ["op 5", [5]], ["short buy", [1, 2, 3]], ["op 255", [255]]]) await no(w, thief, [{ ...L.buy(prog, d, thief, tA, 1n), data: Uint8Array.from(x) }]);
await no("no accounts", thief, [{ programAddress: prog, accounts: [], data: Uint8Array.of(3) }]); await no("a fake pool", thief, [L.claimCreator(prog, { pool: thief.address, creator: thief.address })]);
await no("the pool twice", thief, [L.claimCreator(prog, { pool: d.pool, creator: d.pool })]);
// the liquidity: nobody gets it, its creator included
const from = (a, to, n) => ({ programAddress: L.SYSTEM, accounts: [{ address: a, role: 1 }, { address: to.address, role: 3, signer: to }], data: Uint8Array.from([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([n]).buffer)]) });
await no("the creator takes SOL out of the pool", creator, [from(d.pool, creator, SOL)]); await no("the creator takes coins out of the vault", creator, [L.transfer(d.vault, d.rest, creator, 1000n)]); await no("with the pool's own key", creator, [swap(from(d.pool, creator, SOL), 0, d.a.signers.pool, 3)]);
for (let op = 5; op < 256; op += 25) await no("instruction " + op, creator, [{ ...L.buy(prog, d, v, vA, SOL), data: Uint8Array.from([op, ...new Uint8Array(16)]) }]);
svm.expireBlockhash(); await no("the same pool opened again", creator, [d.a.ixs[10]]); await no("opened again with the pool's key and less SOL", creator, [L.open(prog, { creator, pool: d.a.signers.pool, mint: d.mint, vault: d.vault, bump: d.a.bump, lamports: 1n })]);
// openings that would break a promise
const alter = async (w, f) => { const z = await L.openAll(prog, thief, rent, IN, LAM); await f(z); await no("open: " + w, thief, z.ixs); };
await alter("somebody can still mint", (z) => { z.ixs.splice(8, 1); }); await alter("somebody can freeze", (z) => { z.ixs[1] = L.initMint(z.signers.mint, thief.address, thief.address); });
await alter("fewer coins than promised", (z) => { z.ixs[7] = L.mintTo(z.signers.mint, z.signers.rest, thief, 5n); }); await alter("more coins than promised", (z) => { z.ixs[7] = L.mintTo(z.signers.mint, z.signers.rest, thief, L.SUPPLY - IN + 1n); });
await alter("no coins in the vault", (z) => { z.ixs[6] = L.mintTo(z.signers.mint, z.signers.rest, thief, IN); }); await alter("more SOL stated than there is", (z) => { z.ixs[10] = L.open(prog, { creator: thief, ...z.signers, bump: z.bump, lamports: LAM + rent(136n) }); }); await alter("no SOL", (z) => { z.ixs[10] = L.open(prog, { creator: thief, ...z.signers, bump: z.bump, lamports: 0n }); });
await alter("the opener owns the vault", (z) => { z.ixs[3] = L.initVault(z.signers.vault, z.signers.mint, thief.address); }); await alter("a wrong bump", (z) => { z.ixs[10].data[1] ^= 1; }); await alter("the vault of another pool", (z) => { z.ixs[10] = swap(z.ixs[10], 3, d.vault); });
await alter("without the creator's signature", (z) => { z.ixs[10] = swap(z.ixs[10], 0, v.address, 0); }); await alter("without the pool's signature", (z) => { z.ixs.pop(); z.ixs.push(swap(L.open(prog, { creator: thief, pool: z.signers.pool, mint: z.signers.mint, vault: z.signers.vault, bump: z.bump, lamports: LAM }), 1, d.pool, 1)); });
// any account given twice, in every instruction
{ const z = await L.openAll(prog, creator, rent, IN, LAM), first = await send(creator, z.ixs.slice(0, 10)), l = z.ixs[10]; is(first.ok, "everything but the opening itself", first.logs.slice(-3));
  const kinds = [["open", creator, l], ["buy", v, L.buy(prog, d, v, vA, 10n ** 7n)], ["sell", v, L.sell(prog, d, v, vA, 10n ** 6n)], ["creator's fees", creator, L.claimCreator(prog, d)], ["platform's fees", v, L.claimPad(prog, d)]];
  for (const [w, who, i] of kinds) for (let a = 0; a < i.accounts.length; a++) for (let b = 0; b < i.accounts.length; b++) if (a !== b) await no(`${w}: account ${b} is account ${a} again`, who, [{ ...i, accounts: i.accounts.map((x, k) => (k === b ? { ...i.accounts[a], role: Math.max(i.accounts[a].role, x.role & 1) } : x)) }]);
  await no("open with one byte too many", creator, [{ ...l, data: Uint8Array.from([...l.data, 0]) }]); await no("open with one byte too few", creator, [{ ...l, data: l.data.slice(0, 9) }]); const r = await send(creator, [l]); is(r.ok, "the same opening, left as it was, goes through", r.logs.slice(-3)); }
check(d, "after the attacks"); { const n = held(vA), r = await send(v, [L.sell(prog, d, v, vA, n)]); is(r.ok, "after the attacks the holder still gets out"); }
console.log(`${ok} checks right, ${bad} wrong · ${fs.statSync(so).size} bytes · compute units: open ${c.cu} (whole transaction), buy ${cu.buy}, sell ${cu.sell}, claim ${cu.claim}`); process.exit(bad ? 1 : 0);
