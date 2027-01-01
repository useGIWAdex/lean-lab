// Random small programs with every v3 instruction, on Solana's interpreter and on the 6502. node test/random.mjs [how many] [seed]
import { compare } from "../tools/jobs.mjs"; import { rom } from "../tools/rom.mjs";
const count = +(process.argv[2] || 20000); let seed = +(process.argv[3] || 1) | 0;
const rnd = (n) => { seed = (seed + 0x6d2b79f5) | 0; let t = Math.imul(seed ^ (seed >>> 15), 1 | seed); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) % n; }, of = (a) => a[rnd(a.length)];
const EDGE = [0n, 1n, 2n, 7n, 127n, 128n, 255n, 256n, 0x7fffn, 0x8000n, 0xffffn, 0x10000n, 0x7fffffffn, 0x80000000n, 0xffffffffn, 0x100000000n, 0x7fffffffffffffffn, 0x8000000000000000n, 0xfffffffffffffffen, 0xffffffffffffffffn];
const big = () => { const k = rnd(4); if (k === 0) return of(EDGE); let v = 0n; for (let i = 0; i < 8; i++) v = (v << 8n) | BigInt(rnd(256)); return k === 1 ? v : v >> BigInt(rnd(64)); };
const ins = (op, d, s, off, imm) => { const b = Buffer.alloc(8); b[0] = op; b[1] = d | (s << 4); b.writeInt16LE(off, 2); b.writeInt32LE(imm | 0, 4); return b; };
const lddw = (d, v) => { const b = Buffer.alloc(16); b[0] = 0x18; b[1] = d; b.writeUInt32LE(Number(v & 0xffffffffn), 4); b.writeUInt32LE(Number(v >> 32n), 12); return b; };
const ALU = [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12], JMP = [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], seen = {};
const imm = () => Number(BigInt.asIntN(32, big()));
/** One instruction; `left` = how many follow it, so that jumps stay inside. */
function one(left) {
  const d = rnd(10), s = rnd(11), k = rnd(20); let b;
  if (k < 9) { const o = of(ALU), reg = rnd(2), wide = rnd(2); let i = imm(); if ((o === 3 || o === 9) && !i) i = 3; if (o === 6 || o === 7 || o === 12) i = rnd(wide ? 64 : 32); b = ins((o << 4) | (reg << 3) | (wide ? 7 : 4), d, reg ? s : 0, 0, reg ? 0 : i); }
  else if (k === 9) b = ins(of([0x87, 0x84]), d, 0, 0, 0);
  else if (k === 10) b = ins(of([0xd4, 0xdc]), d, 0, 0, of([16, 32, 64]));
  else if (k < 15 && left > 1) { const reg = rnd(2), o = of(JMP); b = ins((o << 4) | (reg << 3) | of([5, 6]), d, reg ? s : 0, 1 + rnd(Math.min(4, left - 1)), reg ? 0 : imm()); if (rnd(12) === 0) b = ins(5, 0, 0, 1 + rnd(Math.min(3, left - 1)), 0); }
  else { const z = of([0x61, 0x69, 0x71, 0x79]), cls = of([0, 1, 2]), base = rnd(40) ? 10 : rnd(10), off = rnd(30) ? -1 - rnd(300) : rnd(65536) - 32768; b = cls === 0 ? ins(z, d, base, off, 0) : ins(z + cls, base, cls === 2 ? s : 0, off, cls === 1 ? imm() : 0); }
  seen[b[0]] = (seen[b[0]] || 0) + 1; return b;
}
const clock = new Uint8Array(40).map((_, i) => i * 5 + 1), program = new Uint8Array(32).fill(7), jobs = [];
const job = (code, budget, data = new Uint8Array(rnd(300)).map(() => rnd(256))) => jobs.push({ code: Buffer.concat(code), call: { program, clock, budget, data, accounts: [] } });
const CLOCK = 0xd56b5fe9 | 0, ADDRESS = 0x93773232 & 0xffffff00 | 0x3c | 0, flip = (v) => v ^ (1n << BigInt(rnd(64))), mem = () => of([flip(0x200000000n + BigInt(rnd(0x40000))), flip(0x400000000n + BigInt(rnd(500))), 0x200000000n + BigInt(rnd(0x40000)), 0x300000000n + BigInt(rnd(0x8000)), 0x400000000n + BigInt(rnd(500)), 0x200040000n - BigInt(rnd(50)), 0x300008000n - BigInt(rnd(50)), 0x1ffffffffn, 0x100000000n, big()]);
for (let i = 0; i < count; i++) {
  const code = [], kind = rnd(20), n = 24; for (let r = 0; r < 10; r++) code.push(lddw(r, big()));
  if (kind < 15) { for (let k = 0; k < n; k++) code.push(one(n - k)); code.push(ins(0x95, 0, 0, 0, 0)); job(code, rnd(25) ? 1e5 : rnd(40)); }
  else if (kind < 17) { // memory all over the place
    for (let k = 0; k < 8; k++) { code.push(lddw(k % 9, rnd(4) ? mem() : 0x200000000n + BigInt(rnd(0x3ffff)))); const z = of([0x61, 0x69, 0x71, 0x79]), c = of([0, 1, 2]); code.push(c === 0 ? ins(z, 9, k % 9, rnd(64) - 32, 0) : ins(z + c, k % 9, c === 2 ? 9 : 0, rnd(64) - 32, c === 1 ? imm() : 0)); } code.push(ins(0x95, 0, 0, 0, 0)); job(code, 1e5); }
  else if (kind === 17) { // calls: a function calls itself r1 times, saves and loads its frame, and one of them goes through callx
    const depth = of([1, 2, 5, 9, 17, 62, 63, 64, 70]), x = rnd(3) === 0, f = 20 + 3 + (x ? 2 : 0); code.push(ins(0xb7, 1, 0, 0, depth)); if (x) code.push(lddw(9, 0x100000000n + BigInt(8 * f) + BigInt(rnd(8)))); code.push(x ? ins(0x8d, 9, 0, 0, 0) : ins(0x85, 0, 1, 0, 1), ins(0x95, 0, 0, 0, 0));
    code.push(ins(0x7b, 10, 1, -8, 0), ins(0x07, 1, 0, 0, -1), ins(0x07, 6 + rnd(4), 0, 0, 5), ins(0x15, 1, 0, 1, 0), ins(0x85, 0, 1, 0, -5), ins(0x79, 2, 10, -8, 0), ins(0x0f, 0, 2, 0, 0), ins(0x0f, 0, 6, 0, 0), ins(0x95, 0, 0, 0, 0)); job(code, 1e5); }
  else if (kind === 18) { // callx anywhere, and the clock
    if (rnd(3)) { code.push(lddw(1, rnd(3) ? 0x200000000n + BigInt(rnd(600)) * 8n : mem()), ins(0x85, 0, 0, 0, CLOCK), ins(0x95, 0, 0, 0, 0)); } else code.push(lddw(3, of([0xffffffffn, 0x100000000n + BigInt(rnd(400)), 0x100000000n + 8n * BigInt(20 + rnd(12)), big()])), ins(0x8d, 3, 0, 0, 0), ins(0x95, 0, 0, 0, 0)); job(code, rnd(5) ? 1e5 : 20 + rnd(150)); }
  else { // the address of an account, with seeds in the input
    const k = rnd(20) ? rnd(6) : rnd(20), data = new Uint8Array(16 * k + 100), v = new DataView(data.buffer); data.forEach((_, q) => { data[q] = rnd(256); });
    for (let q = 0; q < k; q++) { v.setBigUint64(16 * q, rnd(25) ? 0x400000010n + BigInt(16 * k + rnd(60)) : mem(), true); v.setBigUint64(16 * q + 8, BigInt(rnd(30) ? rnd(33) : of([33, 40, 300])), true); }
    code.push(lddw(1, 0x400000010n + BigInt(rnd(20) ? 0 : rnd(300))), lddw(2, BigInt(rnd(20) ? k : of([0, 17, 65536, 2 ** 40]))), lddw(3, 0x400000010n + BigInt(16 * k + rnd(60))), lddw(4, rnd(8) ? 0x200000000n + BigInt(rnd(5000)) : mem()), ins(0x85, 0, 0, 0, ADDRESS), ins(0x2f, 6, 7, 0, 0), ins(0x2c, 8, 9, 0, 0), ins(0x95, 0, 0, 0, 0)); job(code, rnd(9) ? 1e5 : 1400 + rnd(200), data); }
}
const ends = {}, bad = compare(jobs, (j, b, r) => { ends[r.how] = (ends[r.how] || 0) + 1; }), all = Object.keys(seen).length;
console.log(`${count} random programs, ${bad.length} different; ${all} kinds of instructions. ${Object.entries(ends).map(([k, v]) => `${v} ${k}`).join(", ")}`); bad.slice(0, 12).forEach((x) => console.log(`  program ${x.i}: ${x.why}`));
// Would the test see a mistake? BREAK=n changes one bit of the ROM's code, n times, and looks whether the first 1,500 programs still agree.
if (process.env.BREAK) {
  const r = rom(), end = r.labels.get("ending") - r.org, alive = []; for (let i = 0; i < +process.env.BREAK; i++) { const code = Uint8Array.from(r.bytes), at = rnd(end), bit = rnd(8); code[at] ^= 1 << bit; let no = 1; try { no = compare(jobs.slice(0, 1500), undefined, code, 5e6).length; } catch {} if (!no) alive.push(at); }
  console.log(`${process.env.BREAK} broken ROMs, ${+process.env.BREAK - alive.length} are noticed`); const names = [...r.labels].filter(([k]) => !/@|^L\d/.test(k)).sort((a, b) => a[1] - b[1]); if (alive.length) console.log("  not noticed: " + alive.map((a) => { const n = names.filter(([, v]) => v <= a + r.org).pop(); return `${n[0]}+${a + r.org - n[1]}`; }).join(" "));
}
process.exit(bad.length ? 1 : 0);
