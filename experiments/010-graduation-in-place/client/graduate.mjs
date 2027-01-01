// Builds the program's instructions. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"), PAD = K.address("9Qe1r6JCvCZBdzuCMikZiYJa9NE6fD3GfHXyPPzDMJJ2");
export const SUPPLY = 10n ** 15n, V0 = 30_000_000_000n, GAP = 73_000_000_000_000n, T0 = SUPPLY + GAP, STOP = 279_000_000_000_000n, CURVE_SIZE = 136n;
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

export const launch = (prog, { creator, curve, mint, vault, bump }) => ix(prog, [acc(creator, RS), acc(curve, WS), acc(adr(mint), R), acc(adr(vault), R)], 0, bump);
export const buy = (prog, c, buyer, coins, lamports, min = 0n) => ix(prog, [acc(buyer, WS), acc(c.curve, W), acc(c.authority, R), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R), acc(SYSTEM, R)], 1, lamports, min);
export const sell = (prog, c, seller, coins, amount, min = 0n) => ix(prog, [acc(seller, WS), acc(c.curve, W), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R)], 2, amount, min);
export const claimCreator = (prog, c) => ix(prog, [acc(c.curve, W), acc(c.creator, W)], 3);
export const claimPad = (prog, c) => ix(prog, [acc(c.curve, W), acc(PAD, W)], 4);

/** Anybody may send it, and nobody has to sign: the curve is its only account. */
export const graduate = (prog, c) => ix(prog, [acc(c.curve, W)], 5);

/** Everything a launch needs, in one transaction. `rent(size)` = the deposit for an account of that size. */
export async function launchAll(prog, creator, rent) {
  const [curve, mint, vault] = await Promise.all([0, 1, 2].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, curve);
  return { coin: { curve: curve.address, mint: mint.address, vault: vault.address, creator: creator.address, authority }, bump, signers: { curve, mint, vault },
    ixs: [createAccount(creator, mint, rent(82n), 82n, TOKEN), initMint(mint, creator.address), createAccount(creator, vault, rent(165n), 165n, TOKEN), initVault(vault, mint, authority),
      mintTo(mint, vault, creator, SUPPLY), dropMintAuthority(mint, creator), createAccount(creator, curve, rent(CURVE_SIZE), CURVE_SIZE, prog), launch(prog, { creator, curve, mint, vault, bump })] };
}
export const readCurve = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)), n = (o) => v.getBigUint64(o, true); return { used: d[0], bump: d[1], pool: d[2] === 0, mint: a(8), vault: a(40), creator: a(72), vSol: n(104), vTok: n(112), creatorFees: n(120), padFees: n(128) }; };

// the rules (lean/Graduate/Rules.lean) in JavaScript, for quotes and for the tests
export const fee = (x) => x / 100n, net = (x) => x - fee(x), padPart = (f) => f / 5n, creatorPart = (f) => f - padPart(f);
export const coinsFor = (s, l) => (net(l) * s.vTok) / (s.vSol + net(l)), solFor = (s, c) => (c * s.vSol) / (s.vTok + c);
export const gapSol = (s) => (s.pool ? 0n : V0), gapTok = (s) => (s.pool ? 0n : GAP), minTok = (s) => (s.pool ? 0n : STOP), ready = (s) => !s.pool && V0 * s.vTok <= GAP * s.vSol;
