// The compiled lock in LiteSVM with Solana's real token programs, SPL Token and Token-2022: what has to work, and what has
// to be refused. Every coin and every account is made here.
import fs from "node:fs"; import { LiteSVM, FeatureSet, FailedTransactionMetadata } from "litesvm"; import * as K from "@solana/kit"; import * as L from "../client/lock.mjs";
// CLASSIC=1: a network without SBPF v3 and with the old stack layout, like Solana Classic (see experiments/005-classic)
function network() { if (!process.env.CLASSIC) return new LiteSVM(); const f = FeatureSet.allEnabled(); for (const x of ["5cC3foj77CWun58pC51ebHFUWavHWKarWyR5UUik7dnC", "7VgiehxNxu53KdxgLspGQY8myE6f7UokaWa4jsGcaSz", "CR3dVN2Yoo95Y96kLSTaziWDAQT2MNEpiWh5cqVq2pNE"]) f.deactivate(K.getBase58Encoder().encode(x)); return new LiteSVM().withFeatureSet(f).withBuiltins(); }
const so = process.argv[2] || new URL("../build/lock.so", import.meta.url).pathname, svm = network(), prog = (await K.generateKeyPairSigner()).address;
svm.addProgram(prog, fs.readFileSync(so));
const T = 1_800_000_000n, DAY = 86_400n, enc = K.getAddressEncoder();
const user = async () => { const u = await K.generateKeyPairSigner(); svm.airdrop(u.address, K.lamports(10n ** 12n)); return u; };
const rent = (n) => svm.minimumBalanceForRentExemption(n), raw = (a) => Buffer.from(svm.getAccount(a).data), held = (a) => raw(a).readBigUInt64LE(64);
const at = (t) => { const c = svm.getClock(); c.unixTimestamp = t; svm.setClock(c); };
let turn = 0, ok = 0, bad = 0; const is = (c, w, x = "") => { if (c) ok++; else { bad++; console.log("WRONG", w, x); } };
async function send(payer, ixs) { const lim = Buffer.alloc(5); lim[0] = 2; lim.writeUInt32LE(1_400_000 - turn++, 1);
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(payer, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: svm.latestBlockhash(), lastValidBlockHeight: 10n ** 9n }, m),
    (m) => K.appendTransactionMessageInstructions([{ programAddress: K.address("ComputeBudget111111111111111111111111111111"), accounts: [], data: lim }, ...ixs], m));
  const r = svm.sendTransaction(await K.signTransactionMessageWithSigners(m)), f = r instanceof FailedTransactionMetadata; return { ok: !f, cu: Number((f ? r.meta() : r).computeUnitsConsumed()), logs: (f ? r.meta() : r).logs() }; }
const yes = async (w, p, ixs) => { const r = await send(p, ixs); is(r.ok, w, r.logs.slice(-4).join("\n")); return r; }, no = async (w, p, ixs) => { const r = await send(p, ixs); is(!r.ok, "refused: " + w); };


// Token-2022's extensions: type, length, and the instruction that sets it up before the mint itself
const u16 = (n) => [n & 255, n >> 8], str = (s) => { const b = Buffer.from(s); return [...u16(b.length), 0, 0, ...b]; }, key = (a) => [...enc.encode(a)], full = (n) => new Array(n).fill(0);
const EXT = (me, mint) => ({ fee: [1, 108, [26, 0, 1, ...key(me), 1, ...key(me), ...u16(100), ...full(7), 1]], close: [3, 32, [25, 1, ...key(me)]], confidential: [4, 65, [27, 0, ...key(me), 1, ...full(32)]],
  frozen: [6, 1, [28, 0, 2]], open: [6, 1, [28, 0, 1]], soulbound: [9, 0, [32]], interest: [10, 52, [33, 0, ...key(me), ...u16(500)]], delegate: [12, 32, [35, ...key(me)]], hook: [14, 64, [36, 0, ...key(me), ...key(prog)]],
  confidentialFee: [16, 129, [37, 0, ...key(me), ...full(32)]], pointer: [18, 64, [39, 0, ...key(me), ...key(mint)]], group: [20, 64, [40, 0, ...key(me), ...key(mint)]], member: [22, 64, [41, 0, ...key(me), ...key(mint)]],
  confidentialMint: [24, 196, [42, 0, ...full(32), ...full(36)]], scaled: [25, 56, [43, 0, ...key(me), ...full(6), 240, 63]], pausable: [26, 33, [44, 0, ...key(me)]] });
/** A new coin. `name`: with a name and a picture kept in the mint itself, which then grows, as pump.fun makes its coins. */
function coin(owner, mint, P, name, exts = name ? ["pointer"] : [], freeze) {
  const E = EXT(owner.address, mint.address), size = BigInt(exts.length ? exts.reduce((n, e) => n + 4 + E[e][1], 166) : 82), a = (x, role) => (typeof x === "string" ? { address: x, role } : { address: x.address, role, signer: x });
  return [L.createAccount(owner, mint, rent(size + (name ? 400n : 0n)), size, P), ...exts.map((e) => ({ programAddress: P, accounts: [a(mint.address, 1)], data: Uint8Array.from(E[e][2]) })), L.initMint(mint, owner.address, P, freeze),
    ...(name ? [{ programAddress: P, accounts: [a(mint.address, 1), a(owner.address, 0), a(mint.address, 0), a(owner, 2)], data: Uint8Array.from([210, 225, 30, 162, 88, 184, 77, 141, ...str("A coin with a name"), ...str("NAME"), ...str("https://example.com/coin/metadata.json")]) }] : [])]; }
/** The right to make more coins is given up, as pump.fun does. `what` 1 is the right to freeze. */
const noMoreCoins = (mint, owner, P, what = 0, to) => ({ programAddress: P, accounts: [{ address: mint, role: 1 }, { address: owner.address, role: 2, signer: owner }], data: Uint8Array.from([6, what, ...(to ? [1, ...key(to)] : [0])]) });

const withdrawn = [];
async function lockOf(P, pump) { /* everything that experiment 002 tests, for a coin of the token program P */
at(T); const owner = await user(), thief = await user(), mint = await K.generateKeyPairSigner(), other = P === L.TOKEN ? L.TOKEN_2022 : L.TOKEN;
const wallet = async (u, m = mint.address) => { const a = await L.ataOf(u.address, m, P); await send(u, [L.createAta(u, a, u.address, m, P)]); return a; };
await yes("a coin", owner, coin(owner, mint, P, pump));
const mine = await wallet(owner), his = await wallet(thief); await yes("coins", owner, [L.mintTo(mint.address, mine, owner, 10n ** 12n, P), L.mintTo(mint.address, his, owner, 10n ** 9n, P), noMoreCoins(mint.address, owner, P)]);
const make = async (who, from, amount, date) => { const a = await L.lockAll(prog, { payer: who, owner: who, mint: mint.address, from, amount, date, rent, program: P }); return { ...a, r: await send(who, a.ixs) }; };

const A = await make(owner, mine, 5n * 10n ** 11n, T + 30n * DAY), l = A.lock; is(A.r.ok, "a lock", A.r.logs.join("\n"));
{ const s = L.readLock(raw(l.lock)); is(s.used === 1 && s.mint === mint.address && s.vault === l.vault && s.owner === owner.address && s.date === T + 30n * DAY && held(l.vault) === 5n * 10n ** 11n, "its numbers"); }

// before the date: nobody, in any way
const early = async (when) => {
  await no(when + ": the owner takes the coins", owner, [L.withdraw(prog, l, owner, mine)]); await no(when + ": somebody else does", thief, [L.withdraw(prog, l, thief, his)]);
  await no(when + ": an earlier date", owner, [L.extend(prog, l, owner, T)]); await no(when + ": one second earlier", owner, [L.extend(prog, l, owner, L.readLock(raw(l.lock)).date - 1n)]);
  await no(when + ": a date of 2^64 - 1", owner, [L.extend(prog, l, owner, 2n ** 64n - 1n)]); await no(when + ": the token program, signed by the owner", owner, [L.transfer(l.vault, mint, mine, owner, 1n, P)]);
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
{ const C = await L.lockAll(prog, { payer: thief, owner: thief, mint: mint.address, from: his, amount: 1n, date: T, rent, program: P }); C.ixs[3] = swap(C.ixs[3], 3, l.vault); await no("a new lock on the vault of another", thief, C.ixs); }
await yes("the open lock pays out", thief, [L.withdraw(prog, B.lock, thief, his)]); is(held(B.lock.vault) === 0n && held(his) === 10n ** 9n, "all of it");
{ const C = await make(thief, his, 9n, T); await yes("a payout into the vault of a closed lock", thief, [L.withdraw(prog, C.lock, thief, l.vault)]); is(held(l.vault) === 5n * 10n ** 11n + 9n, "adds to it"); }

// on the date
at(T + 60n * DAY); await no("somebody else on the date", thief, [L.withdraw(prog, l, thief, his)]);
{ const i = L.withdraw(prog, l, owner, his); await no("without the owner's signature", thief, [{ ...i, accounts: i.accounts.map((x, k) => (k === 1 ? { address: owner.address, role: 0 } : x)) }]); }
await no("a fake token program", owner, [swap(L.withdraw(prog, l, owner, mine), 6, prog)]); await no("the other token program", owner, [swap(L.withdraw(prog, l, owner, mine), 6, other)]); await no("into the lock itself", owner, [L.withdraw(prog, l, owner, l.lock)]); await no("into the vault", owner, [L.withdraw(prog, l, owner, l.vault)]); await no("into the mint", owner, [L.withdraw(prog, l, owner, mint.address)]); await no("a fake lock", owner, [swap(L.withdraw(prog, l, owner, mine), 0, mine)]);
const W = await yes("the owner on the date", owner, [L.withdraw(prog, l, owner, mine)]); is(held(l.vault) === 0n && held(mine) === 10n ** 12n + 9n, "every coin is back");

// locks that should not exist
const alter = async (w, f) => { const C = await L.lockAll(prog, { payer: owner, owner, mint: mint.address, from: mine, amount: 1n, date: T + 90n * DAY, rent, program: P }); f(C); await no("create: " + w, owner, C.ixs); };
await alter("a vault that the owner can move", (C) => { C.ixs[1] = L.initVault(C.signers.vault, mint.address, owner.address, P); }); await alter("a wrong bump", (C) => { C.ixs[3].data[1] ^= 1; });
await alter("a date of 2^63", (C) => { C.ixs[3].data.set(new Uint8Array(new BigUint64Array([2n ** 63n]).buffer), 2); }); await alter("a short instruction", (C) => { C.ixs[3].data = C.ixs[3].data.slice(0, 9); });
for (const x of [[], [3], [255], [2, 1]]) await no("data " + x, owner, [{ ...L.withdraw(prog, l, owner, mine), data: Uint8Array.from(x) }]);
{ const F = await make(owner, mine, 7n, L.MAX_DATE); is(F.r.ok, "a lock without an end"); at(4_000_000_000n); await no("a lock without an end, far in the future", owner, [L.withdraw(prog, F.lock, owner, mine)]); }
withdrawn.push([A.r.cu, W.cu]); return { owner, mine, mint, make }; }

const old = await lockOf(L.TOKEN, false), bare = await lockOf(L.TOKEN_2022, false), pump = await lockOf(L.TOKEN_2022, true);

// a coin like pump.fun's: what the account looks like
{ const d = raw(pump.mint.address); is(d.length > 234 && d[165] === 1 && d.readUInt16LE(166) === 18 && d.readUInt16LE(166 + 68) === 19 && d.readUInt32LE(0) === 0 && d.readUInt32LE(46) === 0 && L.refusal(d) === null, "the mint of a coin like pump.fun's"); is(raw(pump.mine).length === 170, "its wallet account says that its owner stays"); }
await no("the right to freeze, given later", pump.owner, [noMoreCoins(pump.mint.address, pump.owner, L.TOKEN_2022, 1, pump.owner.address)]);

// coins that the lock refuses. The vault is written by hand, so that only the mint decides
at(T); const boss = await user(), P2 = L.TOKEN_2022;
const put = (address, data, owner) => svm.setAccount({ address, data: Uint8Array.from(data), executable: false, lamports: K.lamports(10n ** 10n), programAddress: owner, space: BigInt(data.length) });
const vaultOf = (mint, authority) => { const v = Buffer.alloc(165); v.set(enc.encode(mint), 0); v.set(enc.encode(authority), 32); v.writeBigUInt64LE(5n, 64); v[108] = 1; return v; };
const ready = async (mint, P = P2, change = (v) => v, vaultOwner = P) => { const lock = await K.generateKeyPairSigner(), vault = (await K.generateKeyPairSigner()).address, [authority, bump] = await L.authorityOf(prog, lock);
  put(vault, change(vaultOf(mint, authority)), vaultOwner); return [L.createAccount(boss, lock, rent(112n), 112n, prog), L.create(prog, { lock, owner: boss.address, mint, vault }, bump, T)]; };
const real = async (w, good, exts, { P = P2, name = false, freeze } = {}) => { const mint = await K.generateKeyPairSigner(); await yes("the real token program makes: " + w, boss, coin(boss, mint, P, name, exts, freeze));
  is((L.refusal(raw(mint.address)) === null) === good, "the client's answer: " + w); await (good ? yes : no)("a lock for: " + w, boss, await ready(mint.address, P)); return raw(mint.address); };
await real("a plain coin", true, [], { P: L.TOKEN }); await real("a plain Token-2022 coin", true, []); const named = await real("a coin with a name", true, ["pointer"], { name: true });
await real("a coin of a group", true, ["pointer", "group", "member"]);
await real("an SPL Token coin that can be frozen", false, [], { P: L.TOKEN, freeze: boss.address }); await real("a Token-2022 coin that can be frozen", false, ["pointer"], { name: true, freeze: boss.address });
for (const [w, exts, more] of [["a transfer fee", ["fee"]], ["a transfer hook", ["hook"]], ["a permanent delegate", ["delegate"]], ["a pause", ["pausable"]], ["accounts frozen from the start", ["frozen"], { freeze: boss.address }], ["a default state", ["open"], { freeze: boss.address }],
  ["a mint that can be closed", ["close"]], ["confidential transfers", ["confidential"]], ["confidential fees", ["fee", "confidential", "confidentialFee"]], ["confidential supply", ["confidential", "confidentialMint"]], ["interest", ["interest"]], ["a scaled amount", ["scaled"]], ["coins that cannot move", ["soulbound"]],
  ["a name and a transfer fee", ["pointer", "fee"], { name: true }], ["a fee before the name", ["fee", "pointer"], { name: true }], ["a name and a permanent delegate", ["pointer", "delegate"], { name: true }]]) await real(w, false, exts, more);

// mints written by hand: every other extension type, and lists that are broken
const hand = async (w, good, data, P = P2) => { const mint = (await K.generateKeyPairSigner()).address; put(mint, data, P); if (P === P2) is((L.refusal(Buffer.from(data)) === null) === good, "the client's answer: " + w); await (good ? yes : no)("by hand: " + w, boss, await ready(mint, P)); };
const base = (tail, f = (d) => d) => { const d = Buffer.alloc(166); d[44] = 6; d[45] = 1; d[165] = 1; return f(Buffer.concat([d, Buffer.from(tail)])); }, entry = (ty, n = 4) => [...u16(ty), ...u16(n), ...full(n)];
for (let ty = 1; ty <= 40; ty++) await hand("extension " + ty, ty >= 18 && ty <= 23, base(entry(ty)));
for (const ty of [255, 256, 274, 4114, 32786, 65535]) await hand("extension " + ty, false, base(entry(ty)));
await hand("no extension", true, base([])); await hand("one byte more", true, base([7])); await hand("an empty rest", true, base(full(40))); await hand("an empty rest after a name", true, base([...entry(18, 64), ...full(9)]));
await hand("a length past the end", false, base([...u16(18), ...u16(5), 0, 0, 0, 0])); await hand("the longest length", false, base([...u16(18), 255, 255, 0])); await hand("a type without a length", false, base([18, 0])); await hand("half a length", false, base([18, 0, 0]));
await hand("a fee at the end of a long list", false, base([...Array.from({ length: 30 }, () => entry(19, 9)).flat(), ...entry(1, 108)])); await hand("a long list", true, base(Array.from({ length: 30 }, () => entry(19, 9)).flat()));
await hand("not a mint (type 2)", false, base(entry(18), (d) => { d[165] = 2; return d; })); await hand("a mint not in use", false, base(entry(18), (d) => { d[45] = 0; return d; })); await hand("a right to freeze", false, base(entry(18), (d) => { d[46] = 1; return d; }));
await hand("83 bytes", false, base([]).subarray(0, 83)); await hand("165 bytes", false, base([]).subarray(0, 165)); await hand("355 bytes", false, base(full(189))); await hand("a mint of another program", false, base([]), prog);

// vaults that the lock refuses
const vault = async (w, good, change, owner) => { const mint = (await K.generateKeyPairSigner()).address; put(mint, named, P2); await (good ? yes : no)("a vault: " + w, boss, await ready(mint, P2, change, owner)); }, set = (i, x) => (v) => { v[i] = x; return v; }, flip = (i) => (v) => { v[i] ^= 1; return v; };
await vault("as it should be", true); await vault("frozen", false, set(108, 2)); await vault("not in use", false, set(108, 0)); await vault("with a delegate", false, set(72, 1)); await vault("that somebody can close", false, set(129, 1)); await vault("of another coin", false, flip(0)); await vault("of another authority", false, flip(32));
await vault("of the other token program", false, undefined, L.TOKEN); await vault("of no token program", false, undefined, prog); await vault("170 bytes long", false, (v) => Buffer.concat([v, Buffer.from([2, 7, 0, 0, 0])]));

// one thing wrong at a time: everything else is as it should be, so only the check for that one thing can refuse. `calls`: a
// withdrawal that is refused must not even reach the token program
const other = await user(), coins = pump.mint.address, outside = pump.mine, wait = T + DAY;
const near = (address) => { const k = Uint8Array.from(enc.encode(address)); k[31] ^= 1; return K.getAddressDecoder().decode(k); }, NOBODY = K.address("11111111111111111111111111111111");
async function lockAt(date, { lockOwner = prog, size = 112, lock: f = (d) => d, vault: g = (d) => d, offCurve = true } = {}) { let lock, authority, bump;
  const me = (await K.generateKeyPairSigner()).address; [authority, bump] = await L.authorityOf(prog, me); lock = me;
  if (!offCurve) for (bump = 255; bump >= 0; bump--) { try { await K.createProgramDerivedAddress({ programAddress: prog, seeds: ["lock", enc.encode(me), Uint8Array.of(bump)] }); } catch { break; } }
  const vault = (await K.generateKeyPairSigner()).address, d = Buffer.alloc(size); d[0] = 1; d[1] = bump; d.set(enc.encode(coins), 8); d.set(enc.encode(vault), 40); d.set(enc.encode(boss.address), 72); d.writeBigUInt64LE(date, 104);
  put(lock, f(d), lockOwner); put(vault, g(vaultOf(coins, authority)), P2); return { lock, vault, mint: coins, owner: boss.address, authority, program: P2 }; }
const role = (i, n, r) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? { address: x.address, role: r } : x)) }), at0 = (i, n, a) => ({ ...i, accounts: i.accounts.map((x, k) => (k === n ? { address: a, role: x.role } : x)) });
const calls = (r) => r.logs.filter((x) => x.startsWith("Program Token") && x.includes("invoke")).length;
const shut = async (w, l, f = (i) => i, payer = boss) => { const r = await send(payer, [f(L.withdraw(prog, l, boss, outside))]); is(!r.ok && calls(r) === 0, "refused by the lock itself: " + w, r.logs.slice(-3).join("\n")); };
at(T); const before = held(outside);
await yes("by hand: a withdrawal", boss, [L.withdraw(prog, await lockAt(T), boss, outside)]); is(held(outside) === before + 5n, "five coins arrive");
await shut("one second early", await lockAt(T + 1n)); await shut("an account of another program", await lockAt(T, { lockOwner: P2 })); await shut("a longer account", await lockAt(T, { size: 120 }));
for (const x of [0, 2]) await shut("an account that isn't in use, " + x, await lockAt(T, { lock: set(0, x) })); await shut("another coin in the lock", await lockAt(T, { lock: flip(8) })); await shut("another vault in the lock", await lockAt(T, { lock: flip(40) })); await shut("another owner in the lock", await lockAt(T, { lock: flip(72) }));
await shut("a vault of another authority", await lockAt(T, { vault: flip(32) })); await shut("a bump that gives no address", await lockAt(T, { offCurve: false, vault: (v) => { v.fill(0, 32, 64); return v; } }));
{ const l = await lockAt(T); await shut("no signature", l, (i) => role(i, 1, 0), other); await shut("into the vault", l, (i) => at0(i, 4, l.vault)); await shut("into the coin", l, (i) => at0(i, 4, coins)); await shut("the lock as the account that receives", l, (i) => at0(i, 4, l.lock)); await shut("the vault as its own authority", l, (i) => at0(i, 5, l.vault)); await shut("the coin as the token program", l, (i) => at0(i, 6, coins));
  await shut("the other token program", l, (i) => at0(i, 6, L.TOKEN)); await shut("a program with almost the same address", l, (i) => at0(i, 6, near(P2))); await shut("six accounts", l, (i) => ({ ...i, accounts: i.accounts.slice(0, 6) }));
  await shut("into an account of the other token program", l, (i) => at0(i, 4, old.mine)); const small = (await K.generateKeyPairSigner()).address; put(small, Buffer.alloc(164), P2); await shut("into an account that is too short", l, (i) => at0(i, 4, small));
  await shut("a vault with another owner", await (async () => { const m = await lockAt(T); put(m.vault, raw(m.vault), L.TOKEN); return m; })()); await yes("the same lock with nothing wrong", boss, [L.withdraw(prog, l, boss, outside)]); }
{ const l = await lockAt(L.MAX_DATE); at(-1n); await shut("a clock before 1970", l); at(T); }

const longer = async (w, good, l, f = (i) => i, payer = boss, date = wait + 1n) => { const was = raw(l.lock).toString("hex"); await (good ? yes : no)("by hand: " + w, payer, [f(L.extend(prog, l, boss, date))]); is((raw(l.lock).toString("hex") === was) === !good, "what is in the lock after: " + w); };
await longer("a later date", true, await lockAt(wait)); await longer("the date moved without the owner's signature", false, await lockAt(wait), (i) => role(i, 1, 0), other); await longer("moved by somebody else", false, await lockAt(wait, { lock: flip(72) })); await longer("one second earlier", false, await lockAt(wait), undefined, boss, wait - 1n);
await longer("an account that isn't in use", false, await lockAt(wait, { lock: set(0, 0) })); await longer("a longer account", false, await lockAt(wait, { size: 120 })); await longer("an account of another program", false, await lockAt(wait, { lockOwner: P2 })); await longer("a lock that is only read", false, await lockAt(wait), (i) => role(i, 0, 0));
await longer("one byte too many", false, await lockAt(wait), (i) => ({ ...i, data: Uint8Array.from([...i.data, 0]) })); await longer("one account", false, await lockAt(wait), (i) => ({ ...i, accounts: i.accounts.slice(0, 1) }));

const empty = async (w, good, { lockOwner = prog, size = 112, first = 0, ix = (i) => i, signed = true, mint = coins, program = P2, change = (v) => v } = {}) => { const k = await K.generateKeyPairSigner(), [authority, bump] = await L.authorityOf(prog, k), v = (await K.generateKeyPairSigner()).address, d = Buffer.alloc(size); d[0] = first;
  put(k.address, d, lockOwner); put(v, change(vaultOf(mint, authority)), program); const i = ix(L.create(prog, { lock: k, owner: boss.address, mint, vault: v }, bump, wait), v, k.address); await (good ? yes : no)("by hand: " + w, boss, [signed ? i : role(i, 0, 1)]); is((raw(k.address)[0] === 1) === (good || first === 1), "in use or not after: " + w); };
await empty("a new lock", true); await empty("a new lock without its signature", false, { signed: false }); await empty("a longer account as a lock", false, { size: 120 }); await empty("a lock that is in use", false, { first: 1 }); await empty("a lock of another program", false, { lockOwner: P2 });
await empty("eleven bytes", false, { ix: (i) => ({ ...i, data: Uint8Array.from([...i.data, 0]) }) }); await empty("three accounts", false, { ix: (i) => ({ ...i, accounts: i.accounts.slice(0, 3) }) });
await empty("the lock as its own owner", false, { ix: (i, v, k) => at0(i, 1, k) }); await empty("the lock as the coin", false, { ix: (i, v, k) => at0(i, 2, k) }); await empty("the coin as the vault", false, { ix: (i) => at0(i, 3, coins) }); await empty("the owner as the coin", false, { ix: (i) => at0(i, 2, boss.address) });
for (const [w, P] of [["Token-2022", P2], ["SPL Token", L.TOKEN]]) { const m = (await K.generateKeyPairSigner()).address, far = near(P); put(m, raw(P === P2 ? coins : old.mint.address), far); await empty("a program with almost the address of " + w, false, { mint: m, program: far }); }
for (const n of [47, 48, 49]) await hand("a right to freeze written in byte " + n, false, base(entry(18), (d) => { d[n] = 1; return d; }));

const [a, b, c] = withdrawn; console.log(`${ok} checks right, ${bad} wrong · ${fs.statSync(so).size} bytes · compute units (create = whole transaction): SPL Token create ${a[0]}, withdraw ${a[1]} · Token-2022 create ${b[0]}, withdraw ${b[1]} · a coin like pump.fun's create ${c[0]}, withdraw ${c[1]}`); process.exit(bad ? 1 : 0);
