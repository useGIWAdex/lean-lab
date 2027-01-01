// Builds the program's instructions. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"), PAD = K.address("9Qe1r6JCvCZBdzuCMikZiYJa9NE6fD3GfHXyPPzDMJJ2");
export const SUPPLY = 10n ** 15n, GAP = 73_000_000_000_000n, T0 = SUPPLY + GAP, STOP = 279_000_000_000_000n, HALF = SUPPLY / 2n, NEVER = 0, CURVE = 1, GOAL = 2, MAX_FEE = 200n, MIN_V0 = 10_000_000n, MAX_V0 = 100_000_000_000n, CURVE_SIZE = 216n, DAY = 86_400n;
const enc = K.getAddressEncoder(), dec = K.getAddressDecoder(), { READONLY: R, WRITABLE: W, READONLY_SIGNER: RS, WRITABLE_SIGNER: WS } = K.AccountRole;
const acc = (a, role) => (typeof a === "string" ? { address: a, role } : { address: a.address, role, signer: a });
const bytes = (...p) => { const b = p.map((x) => (typeof x === "number" ? Uint8Array.of(x) : typeof x === "bigint" ? new Uint8Array(new BigUint64Array([x]).buffer) : typeof x === "string" ? enc.encode(x) : x)); return Uint8Array.from(b.flatMap((x) => [...x])); };
const u32 = (n) => new Uint8Array(new Uint32Array([n]).buffer), ix = (programAddress, accounts, ...d) => ({ programAddress, accounts, data: bytes(...d) });
export const adr = (x) => (typeof x === "string" ? x : x.address);

export const createAccount = (from, to, lamports, size, owner) => ix(SYSTEM, [acc(from, WS), acc(to, WS)], u32(0), lamports, size, owner);
export const initMint = (mint, authority, freeze) => ix(TOKEN, [acc(adr(mint), W)], 20, 6, authority, freeze ? 1 : 0, ...(freeze ? [freeze] : []));
export const initVault = (vault, mint, owner) => ix(TOKEN, [acc(adr(vault), W), acc(adr(mint), R)], 18, owner);
export const mintTo = (mint, to, authority, n) => ix(TOKEN, [acc(adr(mint), W), acc(adr(to), W), acc(authority, RS)], 7, n);
export const dropMintAuthority = (mint, authority) => ix(TOKEN, [acc(adr(mint), W), acc(authority, RS)], 6, 0, 0);
export const transfer = (from, to, owner, n) => ix(TOKEN, [acc(from, W), acc(to, W), acc(owner, RS)], 3, n);
export const createAta = (payer, ata, owner, mint) => ix(ATA, [acc(payer, WS), acc(ata, W), acc(owner, R), acc(mint, R), acc(SYSTEM, R), acc(TOKEN, R)], 1);
export const authorityOf = (programAddress, curve) => K.getProgramDerivedAddress({ programAddress, seeds: ["curv", enc.encode(adr(curve))] });
export const ataOf = async (owner, mint) => (await K.getProgramDerivedAddress({ programAddress: ATA, seeds: [enc.encode(owner), enc.encode(TOKEN), enc.encode(mint)] }))[0];

/** What the creator picks: `feeBps` in hundredths of a percent, how the coin grows (`graduates`: NEVER, CURVE or GOAL), the dates of the
 * held coins in seconds, and `v0`: the SOL that the curve's formula starts with, or the goal, which has to divide HALF.
 * `patient`: the creator's fees wait until the pool has stood a day at or above the price before it opened (not with NEVER). */
export const choices = (k = {}) => ({ feeBps: 100n, graduates: CURVE, cliff: 0n, stop: 0n, v0: 30_000_000_000n, patient: false, ...k });
export const launch = (prog, { creator, curve, mint, vault, bump }, k) => ix(prog, [acc(creator, RS), acc(curve, WS), acc(adr(mint), R), acc(adr(vault), R)], 0, bump, +k.graduates, k.feeBps, k.cliff, k.stop, k.v0, +k.patient);
export const buy = (prog, c, buyer, coins, lamports, min = 0n) => ix(prog, [acc(buyer, WS), acc(c.curve, W), acc(c.authority, R), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R), acc(SYSTEM, R)], 1, lamports, min);
export const sell = (prog, c, seller, coins, amount, min = 0n) => ix(prog, [acc(seller, WS), acc(c.curve, W), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R)], 2, amount, min);
export const claimCreator = (prog, c) => ix(prog, [acc(c.curve, W), acc(c.creator, W)], 3);
export const claimPad = (prog, c) => ix(prog, [acc(c.curve, W), acc(PAD, W)], 4);

/** Anybody may send it, and nobody has to sign: the curve is its only account. */
export const graduate = (prog, c) => ix(prog, [acc(c.curve, W)], 5);

/** The creator buys before the cliff, and the coins stay in the vault. */
export const buyHeld = (prog, c, creator, lamports, min = 0n) => ix(prog, [acc(creator, WS), acc(c.curve, W), acc(SYSTEM, R)], 6, lamports, min);
/** Held coins come out to the creator. The program asks the network for the time. */
export const release = (prog, c, creator, coins, amount) => ix(prog, [acc(creator, RS), acc(c.curve, W), acc(c.authority, R), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R)], 7, amount);

/** Everything a launch needs, in one transaction. `rent(size)` = the deposit for an account of that size. */
export async function launchAll(prog, creator, rent, picked) {
  const k = choices(picked);
  const [curve, mint, vault] = await Promise.all([0, 1, 2].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, curve);
  return { coin: { curve: curve.address, mint: mint.address, vault: vault.address, creator: creator.address, authority }, bump, signers: { curve, mint, vault },
    ixs: [createAccount(creator, mint, rent(82n), 82n, TOKEN), initMint(mint, creator.address), createAccount(creator, vault, rent(165n), 165n, TOKEN), initVault(vault, mint, authority),
      mintTo(mint, vault, creator, SUPPLY), dropMintAuthority(mint, creator), createAccount(creator, curve, rent(CURVE_SIZE), CURVE_SIZE, prog), launch(prog, { creator, curve, mint, vault, bump }, k)] };
}
export const readCurve = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)), n = (o) => v.getBigUint64(o, true); return { used: d[0], bump: d[1], pool: d[2] === 0, graduates: d[3], mint: a(8), vault: a(40), creator: a(72), vSol: n(104), vTok: n(112), creatorFees: n(120), padFees: n(128), feeBps: n(136), cliff: n(144), stop: n(152), held: n(160), taken: n(168), v0: n(176), patient: n(184) !== 0n, topSol: n(192), topTok: n(200), since: n(208) }; };

// the rules (lean/Promises/Rules.lean) in JavaScript, for quotes and for the tests. `s` is what `readCurve` returns
/** With a goal that isn't reached yet: one price for everybody, no fee, and the money back. */
export const early = (s) => !s.pool && s.graduates === GOAL, rate = (s) => HALF / s.v0;
export const fee = (s, x) => (early(s) ? 0n : (x * s.feeBps) / 10000n), net = (s, x) => x - fee(s, x), padPart = (f) => f / 5n, creatorPart = (f) => f - padPart(f);
export const coinsFor = (s, l) => (early(s) ? l * rate(s) : (net(s, l) * s.vTok) / (s.vSol + net(s, l))), worth = (s, c) => (early(s) ? c / rate(s) : (c * s.vSol) / (s.vTok + c)), pays = (s, c) => net(s, worth(s, c));
export const gapSol = (s) => (s.pool || s.graduates === GOAL ? 0n : s.v0), gapTok = (s) => (s.pool || s.graduates === GOAL ? 0n : GAP), minTok = (s) => (s.pool ? 0n : [GAP, STOP, HALF][s.graduates]);
export const ready = (s) => !s.pool && (s.graduates === CURVE ? s.v0 * s.vTok < GAP * s.vSol : s.graduates === GOAL && s.vTok === HALF);
/** The most coins of `c` that a sale can take now: before a goal is reached only whole lamports' worth come back. */
export const sellable = (s, c) => (early(s) ? c - (c % rate(s)) : c);
/** What is still missing to the goal, in lamports. A bigger buy is refused. */
export const missing = (s) => (early(s) ? (s.vTok - HALF) / rate(s) : 0n);
/** How many of the held coins may be out at the time `now`, in seconds. */
export const free = (s, now) => (now < s.cliff ? 0n : now >= s.stop ? s.held : (s.held * (now - s.cliff)) / (s.stop - s.cliff));
/** A patient coin: what the program notes after a trade or the graduation (`before`: the coin had no pool until now), and whether the creator can be paid. */
export const below = (s) => s.vSol * s.topTok < s.topSol * s.vTok;
const watch = (s, before, now) => { if (!s.patient) return s; const high = !below(s), top = before && high; return { ...s, topSol: top ? s.vSol : s.topSol, topTok: top ? s.vTok : s.topTok, since: s.pool && high ? s.since || now : 0n }; };
export const payable = (s, now) => !s.patient || (s.pool && s.since !== 0n && now >= s.since + DAY);
/** The state after a trade, or null when the program refuses it. `now` in seconds matters only for a patient coin. */
export const afterBuy = (s, l, now = 0n) => { const c = coinsFor(s, l), f = fee(s, l); return c > 0n && s.vTok - c >= minTok(s) ? watch({ ...s, vSol: s.vSol + net(s, l), vTok: s.vTok - c, creatorFees: s.creatorFees + creatorPart(f), padFees: s.padFees + padPart(f) }, !s.pool, now) : null; };
export const afterSell = (s, c, now = 0n) => { const x = worth(s, c), f = fee(s, x); return c > 0n && sellable(s, c) === c && s.vTok + c <= SUPPLY + gapTok(s) ? watch({ ...s, vSol: s.vSol - x, vTok: s.vTok + c, creatorFees: s.creatorFees + creatorPart(f), padFees: s.padFees + padPart(f) }, !s.pool, now) : null; };
export const afterGraduate = (s, now = 0n) => (ready(s) ? watch({ ...s, pool: true, vSol: s.vSol - gapSol(s), vTok: s.vTok - gapTok(s) }, true, now) : null);
