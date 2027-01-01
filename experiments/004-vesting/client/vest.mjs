// Builds the vesting program's instructions. No keys, no network.
import * as K from "@solana/kit";
export const TOKEN = K.address("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = K.address("11111111111111111111111111111111"),
  ATA = K.address("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const VEST_SIZE = 136n, MAX_DATE = 2n ** 63n - 1n;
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
/** The address that moves a vesting account's vault. Nobody has a key for it: only the program can sign as it. */
export const authorityOf = (programAddress, vest) => K.getProgramDerivedAddress({ programAddress, seeds: ["vest", enc.encode(adr(vest))] });

export const create = (prog, l, bump, start, end) => ix(prog, [acc(l.vest, WS), acc(adr(l.owner), R), acc(adr(l.mint), R), acc(adr(l.vault), R)], 0, bump, start, end);
export const withdraw = (prog, l, owner, to, amount) => ix(prog, [acc(adr(l.vest), W), acc(owner, RS), acc(adr(l.mint), R), acc(adr(l.vault), W), acc(to, W), acc(l.authority, R), acc(TOKEN, R)], 1, amount);

/** What has come free at `now`, the same rule as Rules.lean. */
export const unlocked = ({ start, end, total }, now) => { const t = now < end ? now : end; return t <= start ? 0n : (total * (t - start)) / (end - start); };

/** A new vesting account with `amount` coins from `from`, in one transaction. `rent(size)` = the deposit for an account of that size. */
export async function vestAll(prog, { payer, owner, mint, from, amount, start, end, rent }) {
  const [vest, vault] = await Promise.all([0, 1].map(() => K.generateKeyPairSigner())), [authority, bump] = await authorityOf(prog, vest);
  return { vest: { vest: vest.address, vault: vault.address, mint, owner: owner.address, authority }, bump, signers: { vest, vault },
    ixs: [createAccount(payer, vault, rent(165n), 165n, TOKEN), initVault(vault, mint, authority), transfer(from, vault.address, payer, amount),
      createAccount(payer, vest, rent(VEST_SIZE), VEST_SIZE, prog), create(prog, { vest, owner: owner.address, mint, vault }, bump, start, end)] };
}
export const readVest = (d) => { const v = new DataView(d.buffer, d.byteOffset, d.length), a = (o) => dec.decode(d.subarray(o, o + 32)), n = (o) => v.getBigUint64(o, true); return { used: d[0], bump: d[1], mint: a(8), vault: a(40), owner: a(72), start: n(104), end: n(112), total: n(120), taken: n(128) }; };
