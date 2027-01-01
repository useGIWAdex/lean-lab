// Gives the same jobs to Solana's interpreter (reference/) and to the 6502, and compares how they end, the units, the registers and all the memory.
import fs from "node:fs"; import os from "node:os"; import path from "node:path"; import { execFileSync } from "node:child_process"; import { fileURLToPath } from "node:url"; import { rom } from "./rom.mjs"; import "./load.mjs";
const here = path.dirname(fileURLToPath(import.meta.url)), bin = process.env.REFERENCE || path.join(here, "../reference/target/release/reference");
const u32 = (n) => { const b = Buffer.alloc(4); b.writeUInt32LE(n); return b; };

/** jobs: { code, call } with a call as Board.load takes it. Returns one line for each job that differs, and the boards' numbers. */
export function compare(jobs, each = () => {}, code = rom().bytes, limit = 3e9) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "jobs-")), bad = [];
  try {
    for (let s = 0; s < jobs.length; s += 2000) {
      const some = jobs.slice(s, s + 2000), parts = [u32(some.length)];
      for (const j of some) { const inp = Board.input(j.call); parts.push(u32(j.code.length), u32(inp.bytes.length), u32(inp.data), u32(j.call.budget), j.call.clock, j.code, inp.bytes); }
      fs.writeFileSync(path.join(dir, "jobs"), Buffer.concat(parts)); const lines = execFileSync(bin, [path.join(dir, "jobs")], { maxBuffer: 1 << 28 }).toString().trim().split("\n");
      some.forEach((j, i) => {
        if (lines[i].startsWith("refused")) { bad.push({ i: s + i, why: lines[i] }); return; }
        const [how, used, regs, sum] = lines[i].split(" "), b = new Board(code, j.code).load(j.call); b.run(limit); const r = b.result, why = [];
        if (r.status !== +how) why.push(`${r.how}, Solana ${Board.ENDS[how] || how}`); else if (r.used !== +used) why.push(`${r.used} units, Solana ${used}`);
        else if (r.status === 1 || r.status === 14) { const mine = Array.from({ length: 11 }, (_, k) => b.reg(k).toString(16)).join(","); if (mine !== regs) why.push(`registers ${mine}, Solana ${regs}`); if (sums(b) !== sum) why.push("the memory differs"); }
        if (b.cpu.bad) why.push("wrote into the ROM"); if (why.length) bad.push({ i: s + i, why: why.join("; ") }); each(j, b, r);
      });
    }
  } finally { fs.rmSync(dir, { recursive: true }); }
  return bad;
}
function sums(b) {
  let x = 0x811c9dc5, y = 0x1234567; const eat = (v) => { x = Math.imul(x ^ v, 0x01000193); y = Math.imul(y ^ v, 0x85ebca6b); y = (y << 13) | (y >>> 19); }, len = b.input.bytes.length;
  for (const [r, n] of [[2, 1024], [3, 128], [4, Math.ceil(len / 256)]]) for (let i = 0; i < n; i++) { const t = b.mem[0xbe0 + r * 4 + (i >> 8)]; if (!t) continue; let p = b.mem[t * 256 + (i & 255)]; if (p === 2) p = b.mem[0xbd4]; if (p < 3) continue; const q = b.mem.subarray(p * 256, p * 256 + (r === 4 ? Math.min(256, len - i * 256) : 256)); if (q.some((v) => v)) { eat((r << 16) | i); for (const v of q) eat(v); } }
  return (x >>> 0).toString(16).padStart(8, "0") + (y >>> 0).toString(16).padStart(8, "0");
}
