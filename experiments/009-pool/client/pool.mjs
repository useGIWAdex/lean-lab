// Builds the pool's instructions. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"), PAD = K.address("9Qe1r6JCvCZBdzuCMikZiYJa9NE6fD3GfHXyPPzDMJJ2");
export const SUPPLY = 10n ** 15n, POOL_SIZE = 136n;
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
export const authorityOf = (programAddress, pool) => K.getProgramDerivedAddress({ programAddress, seeds: ["pool", enc.encode(adr(pool))] });
export const ataOf = async (owner, mint) => (await K.getProgramDerivedAddress({ programAddress: ATA, seeds: [enc.encode(owner), enc.encode(TOKEN), enc.encode(mint)] }))[0];

export const open = (prog, { creator, pool, mint, vault, bump, lamports }) => ix(prog, [acc(creator, RS), acc(pool, WS), acc(adr(mint), R), acc(adr(vault), R)], 0, bump, lamports);
export const buy = (prog, c, buyer, coins, lamports, min = 0n) => ix(prog, [acc(buyer, WS), acc(c.pool, W), acc(c.authority, R), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R), acc(SYSTEM, R)], 1, lamports, min);
export const sell = (prog, c, seller, coins, amount, min = 0n) => ix(prog, [acc(seller, WS), acc(c.pool, W), acc(c.mint, R), acc(c.vault, W), acc(coins, W), acc(TOKEN, R)], 2, amount, min);
export const claimCreator = (prog, c) => ix(prog, [acc(c.pool, W), acc(c.creator, W)], 3);
export const claimPad = (prog, c) => ix(prog, [acc(c.pool, W), acc(PAD, W)], 4);

/** Everything an opening needs, in one transaction: `inside` coins and `lamports` go into the pool, the other coins to `rest`. */
export async function openAll(prog, creator, rent, inside, lamports) {
  const [pool, mint, vault, rest] = await Promise.all([0, 1, 2, 3].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, pool);
  return { coin: { pool: pool.address, mint: mint.address, vault: vault.address, creator: creator.address, authority, rest: rest.address }, bump, signers: { pool, mint, vault, rest },
    ixs: [createAccount(creator, mint, rent(82n), 82n, TOKEN), initMint(mint, creator.address), createAccount(creator, vault, rent(165n), 165n, TOKEN), initVault(vault, mint, authority),
      createAccount(creator, rest, rent(165n), 165n, TOKEN), initVault(rest, mint, creator.address), mintTo(mint, vault, creator, inside), mintTo(mint, rest, creator, SUPPLY - inside), dropMintAuthority(mint, creator),
      createAccount(creator, pool, rent(POOL_SIZE) + lamports, POOL_SIZE, prog), open(prog, { creator, pool, mint, vault, bump, lamports })] };
}
export const readPool = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)), n = (o) => v.getBigUint64(o, true); return { used: d[0], bump: d[1], mint: a(8), vault: a(40), creator: a(72), rSol: n(104), rTok: n(112), creatorFees: n(120), padFees: n(128) }; };

// the rules (lean/Pool/Rules.lean) in JavaScript, for quotes and for the tests
export const fee = (x) => x / 100n, net = (x) => x - fee(x), padPart = (f) => f / 5n, creatorPart = (f) => f - padPart(f);
export const coinsFor = (s, l) => (net(l) * s.rTok) / (s.rSol + net(l)), solFor = (s, c) => (c * s.rSol) / (s.rTok + c);
