// Builds the vault's instructions. No keys, no network.
import * as K from "@solana/kit"; import { TOKEN, SYSTEM, adr } from "./launch.mjs";
export const VAULT_SIZE = 168n; const enc = K.getAddressEncoder(), dec = K.getAddressDecoder(), { READONLY: R, WRITABLE: W, READONLY_SIGNER: RS, WRITABLE_SIGNER: WS } = K.AccountRole;
const acc = (a, role) => (typeof a === "string" ? { address: a, role } : { address: a.address, role, signer: a }), u64 = (n) => new Uint8Array(new BigUint64Array([BigInt.asUintN(64, n)]).buffer);
const ix = (programAddress, accounts, ...d) => ({ programAddress, accounts, data: Uint8Array.from(d.flatMap((x) => (typeof x === "number" ? [x] : [...u64(x)]))) });
export const tillOf = (programAddress, vault) => K.getProgramDerivedAddress({ programAddress, seeds: ["till", enc.encode(adr(vault))] });
export const create = (p, v, bump, max, gap) => ix(p, [acc(v.vault, WS), acc(adr(v.owner), R), acc(adr(v.trader), R), acc(v.till, R), acc(v.pad, R)], 0, bump, max, gap);
export const withdraw = (p, v, owner, n) => ix(p, [acc(v.vault, W), acc(owner, WS)], 1, n);
export const set = (p, v, owner, trader, max, gap) => ix(p, [acc(v.vault, W), acc(owner, RS), acc(adr(trader), R)], 2, max, gap);
export const draw = (p, v, trader, n) => ix(p, [acc(v.vault, W), acc(v.till, W), acc(trader, RS)], 3, n);
export const bank = (p, v, who, n) => ix(p, [acc(v.vault, W), acc(v.till, W), acc(who, RS), acc(SYSTEM, R)], 4, n);
export const swap = (p, v, trader, c, coins, kind, a, b) => ix(p, [acc(v.vault, R), acc(trader, RS), acc(v.till, W), acc(coins, W), acc(v.pad, R), acc(c.curve, W), acc(c.authority, R), acc(c.mint, R), acc(c.vault, W), acc(TOKEN, R), acc(SYSTEM, R)], 5, kind, a, b);
export const take = (p, v, owner, mint, coins, dest, n) => ix(p, [acc(v.vault, R), acc(owner, RS), acc(mint, R), acc(coins, W), acc(dest, W), acc(v.till, R), acc(TOKEN, R)], 6, n);
export const read = (d) => { const b = Buffer.from(d), a = (o) => dec.decode(b.subarray(o, o + 32)), n = (o) => b.readBigUInt64LE(o); return { used: b[0], owner: a(8), trader: a(40), till: a(72), pad: a(104), max: n(136), gap: n(144), next: n(152), out: n(160) }; };
