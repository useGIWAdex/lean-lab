// Builds the lock's instructions, for coins of SPL Token and of Token-2022. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), TOKEN_2022 = K.address("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const LOCK_SIZE = 112n, MAX_DATE = 2n ** 63n - 1n;
const enc = K.getAddressEncoder(), dec = K.getAddressDecoder(), { READONLY: R, WRITABLE: W, READONLY_SIGNER: RS, WRITABLE_SIGNER: WS } = K.AccountRole;
const acc = (a, role) => (typeof a === "string" ? { address: a, role } : { address: a.address, role, signer: a });
export const adr = (x) => (typeof x === "string" ? x : x.address);
const u64 = (n) => new Uint8Array(new BigUint64Array([n]).buffer), u32 = (n) => new Uint8Array(new Uint32Array([n]).buffer);
const bytes = (...p) => { const b = p.map((x) => (typeof x === "number" ? Uint8Array.of(x) : typeof x === "bigint" ? u64(x) : typeof x === "string" ? enc.encode(x) : x)), o = new Uint8Array(b.reduce((n, x) => n + x.length, 0)); let at = 0; for (const x of b) { o.set(x, at); at += x.length; } return o; };
const ix = (programAddress, accounts, ...d) => ({ programAddress, accounts, data: bytes(...d) });

export const createAccount = (from, to, lamports, size, owner) => ix(SYSTEM, [acc(from, WS), acc(to, WS)], u32(0), lamports, size, owner);
// `program`: the coin's own token program, which is the owner of its mint account
export const initMint = (mint, authority, program = TOKEN, freeze) => ix(program, [acc(adr(mint), W)], 20, 6, authority, ...(freeze ? [1, freeze] : [0]));
export const initVault = (vault, mint, owner, program = TOKEN) => ix(program, [acc(adr(vault), W), acc(adr(mint), R)], 18, owner);
export const mintTo = (mint, to, authority, n, program = TOKEN) => ix(program, [acc(adr(mint), W), acc(adr(to), W), acc(authority, RS)], 7, n);
export const transfer = (from, mint, to, owner, n, program = TOKEN, decimals = 6) => ix(program, [acc(from, W), acc(adr(mint), R), acc(to, W), acc(owner, RS)], 12, n, decimals);
export const createAta = (payer, ata, owner, mint, program = TOKEN) => ix(ATA, [acc(payer, WS), acc(ata, W), acc(owner, R), acc(mint, R), acc(SYSTEM, R), acc(program, R)], 1);
export const ataOf = async (owner, mint, program = TOKEN) => (await K.getProgramDerivedAddress({ programAddress: ATA, seeds: [enc.encode(owner), enc.encode(program), enc.encode(mint)] }))[0];
/** The address that moves a lock's vault. Nobody has a key for it: only the program can sign as it. */
export const authorityOf = (programAddress, lock) => K.getProgramDerivedAddress({ programAddress, seeds: ["lock", enc.encode(adr(lock))] });

export const create = (prog, l, bump, date) => ix(prog, [acc(l.lock, WS), acc(adr(l.owner), R), acc(adr(l.mint), R), acc(adr(l.vault), R)], 0, bump, date);
export const withdraw = (prog, l, owner, to) => ix(prog, [acc(adr(l.lock), R), acc(owner, RS), acc(adr(l.mint), R), acc(adr(l.vault), W), acc(to, W), acc(l.authority, R), acc(l.program, R)], 1);
export const extend = (prog, l, owner, date) => ix(prog, [acc(adr(l.lock), W), acc(owner, RS)], 2, date);

/** Why `create` refuses this mint, or null. `mint`: the account's data. The program checks the same and has the last word. */
export function refusal(d) {
  const v = new DataView(d.buffer, d.byteOffset, d.length); if (d.length !== 82 && (d.length < 166 || d.length === 355)) return "not a mint";
  if (d[45] !== 1) return "not in use"; if (v.getUint32(46, true) !== 0) return "somebody can freeze this coin"; if (d.length === 82) return null;
  if (d[165] !== 1) return "not a mint";
  for (let p = 166; d.length - p >= 2; ) { const ty = v.getUint16(p, true); if (ty === 0) return null; if (ty < 18 || ty > 23) return "extension " + ty;
    if (d.length - p < 4) return "a broken extension"; p += 4 + v.getUint16(p + 2, true); if (p > d.length) return "a broken extension"; }
  return null; }

/** A new lock with `amount` coins from `from`, in one transaction. `rent(size)` = the deposit for an account of that size. */
export async function lockAll(prog, { payer, owner, mint, from, amount, date, rent, program = TOKEN, decimals = 6 }) {
  const [lock, vault] = await Promise.all([0, 1].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, lock);
  return { lock: { lock: lock.address, vault: vault.address, mint, owner: owner.address, authority, program }, bump, signers: { lock, vault },
    ixs: [createAccount(payer, vault, rent(165n), 165n, program), initVault(vault, mint, authority, program), createAccount(payer, lock, rent(LOCK_SIZE), LOCK_SIZE, prog),
      create(prog, { lock, owner: owner.address, mint, vault }, bump, date), transfer(from, mint, vault.address, owner, amount, program, decimals)] };
}
export const readLock = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)); return { used: d[0], bump: d[1], mint: a(8), vault: a(40), owner: a(72), date: v.getBigUint64(104, true) }; };
