// Builds the lock's instructions. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const LOCK_SIZE = 112n, MAX_DATE = 2n ** 63n - 1n;
const enc = K.getAddressEncoder(), dec = K.getAddressDecoder(), { READONLY: R, WRITABLE: W, READONLY_SIGNER: RS, WRITABLE_SIGNER: WS } = K.AccountRole;
const acc = (a, role) => (typeof a === "string" ? { address: a, role } : { address: a.address, role, signer: a });
export const adr = (x) => (typeof x === "string" ? x : x.address);
const u64 = (n) => new Uint8Array(new BigUint64Array([n]).buffer), u32 = (n) => new Uint8Array(new Uint32Array([n]).buffer);
const bytes = (...p) => { const b = p.map((x) => (typeof x === "number" ? Uint8Array.of(x) : typeof x === "bigint" ? u64(x) : typeof x === "string" ? enc.encode(x) : x)), o = new Uint8Array(b.reduce((n, x) => n + x.length, 0)); let at = 0; for (const x of b) { o.set(x, at); at += x.length; } return o; };
const ix = (programAddress, accounts, ...d) => ({ programAddress, accounts, data: bytes(...d) });

export const createAccount = (from, to, lamports, size, owner) => ix(SYSTEM, [acc(from, WS), acc(to, WS)], u32(0), lamports, size, owner);
export const initMint = (mint, authority) => ix(TOKEN, [acc(adr(mint), W)], 20, 6, authority, 0);
export const initVault = (vault, mint, owner) => ix(TOKEN, [acc(adr(vault), W), acc(adr(mint), R)], 18, owner);
export const mintTo = (mint, to, authority, n) => ix(TOKEN, [acc(adr(mint), W), acc(adr(to), W), acc(authority, RS)], 7, n);
export const transfer = (from, to, owner, n) => ix(TOKEN, [acc(from, W), acc(to, W), acc(owner, RS)], 3, n);
export const createAta = (payer, ata, owner, mint) => ix(ATA, [acc(payer, WS), acc(ata, W), acc(owner, R), acc(mint, R), acc(SYSTEM, R), acc(TOKEN, R)], 1);
export const ataOf = async (owner, mint) => (await K.getProgramDerivedAddress({ programAddress: ATA, seeds: [enc.encode(owner), enc.encode(TOKEN), enc.encode(mint)] }))[0];
/** The address that moves a lock's vault. Nobody has a key for it: only the program can sign as it. */
export const authorityOf = (programAddress, lock) => K.getProgramDerivedAddress({ programAddress, seeds: ["lock", enc.encode(adr(lock))] });

export const create = (prog, l, bump, date) => ix(prog, [acc(l.lock, WS), acc(adr(l.owner), R), acc(adr(l.mint), R), acc(adr(l.vault), R)], 0, bump, date);
export const withdraw = (prog, l, owner, to) => ix(prog, [acc(adr(l.lock), R), acc(owner, RS), acc(adr(l.mint), R), acc(adr(l.vault), W), acc(to, W), acc(l.authority, R), acc(TOKEN, R)], 1);
export const extend = (prog, l, owner, date) => ix(prog, [acc(adr(l.lock), W), acc(owner, RS)], 2, date);

/** A new lock with `amount` coins from `from`, in one transaction. `rent(size)` = the deposit for an account of that size. */
export async function lockAll(prog, { payer, owner, mint, from, amount, date, rent }) {
  const [lock, vault] = await Promise.all([0, 1].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, lock);
  return { lock: { lock: lock.address, vault: vault.address, mint, owner: owner.address, authority }, bump, signers: { lock, vault },
    ixs: [createAccount(payer, vault, rent(165n), 165n, TOKEN), initVault(vault, mint, authority), createAccount(payer, lock, rent(LOCK_SIZE), LOCK_SIZE, prog),
      create(prog, { lock, owner: owner.address, mint, vault }, bump, date), transfer(from, vault.address, owner, amount)] };
}
export const readLock = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)); return { used: d[0], bump: d[1], mint: a(8), vault: a(40), owner: a(72), date: v.getBigUint64(104, true) }; };
