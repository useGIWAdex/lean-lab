// Two routines of the ROM on their own: SHA-256 against node's, and the test of a curve point against the definition, with the awkward values too.
import crypto from "node:crypto"; import "../chip/w65c02.js"; import { rom } from "../tools/rom.mjs";
const r = rom(), at = (n) => r.labels.get(n), con = (n) => r.constants.get(n), m = new Uint8Array(0x10000).fill(0x5a), cpu = new W65C02(m, 0x8000); m.set(r.bytes, 0xd800);
const call = (n) => { const s = cpu.cycles; cpu.s = 0xff; m[0x1ff] = 0xff; m[0x1fe] = 0xfe; cpu.s = 0xfd; cpu.pc = at(n); cpu.run(1e8, 0xffff); return cpu.cycles - s; };
let bad = 0, n = 0, most = 0; m[con("ready")] = 0; m[con("tp")] = 0;
for (let len = 0; len < 300; len++) { const d = crypto.randomBytes(len); call("shastart"); for (const x of d) { cpu.a = x; call("shabyte"); } call("shaend"); n++; if (Buffer.compare(Buffer.from(m.subarray(con("HB"), con("HB") + 32)), crypto.createHash("sha256").update(d).digest())) bad++; }
console.log(`SHA-256: ${n} messages of 0 to 299 bytes, ${bad} different`);
const p = 2n ** 255n - 19n, pow = (b, e) => { let v = 1n; for (b %= p; e; e >>= 1n) { if (e & 1n) v = v * b % p; b = b * b % p; } return v; }, d = (p - 121665n) * pow(121666n, p - 2n) % p;
const point = (v) => { const y = v % 2n ** 255n % p, u = (y * y - 1n + p) % p, w = (d * y * y + 1n) % p, t = u * w % p; return t === 0n || pow(t, (p - 1n) / 2n) === 1n; };
const some = [0n, 1n, 2n, p - 1n, p, p + 1n, p + 2n, p + 18n, 2n ** 255n - 1n, 2n ** 255n, 2n ** 255n + 1n, 2n ** 256n - 1n, 2n ** 256n - 38n, 2n ** 255n + p - 1n, pow(2n, (p - 1n) / 4n), 4n * pow(5n, p - 2n) % p]; for (let i = 0n; i < 255n; i += 5n) some.push(2n ** i); while (some.length < 3000) some.push(BigInt("0x" + crypto.randomBytes(32).toString("hex")));
bad = 0; let yes = 0; for (const v of some) { for (let i = 0; i < 32; i++) m[con("HB") + i] = Number((v >> BigInt(8 * i)) & 255n); const c = call("oncurve"); most = Math.max(most, c); const is = point(v); yes += is; if ((cpu.c === 1) !== is) { bad++; if (bad < 5) console.log("  " + v.toString(16)); } }
console.log(`the curve: ${some.length} numbers, ${yes} are points, ${bad} different; at most ${most} cycles`); process.exit(bad ? 1 : 0);
