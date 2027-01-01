// Reads the files that tools/cases.mjs writes.
import fs from "node:fs"; import path from "node:path"; import crypto from "node:crypto"; import "../chip/w65c02.js"; import "../chip/board.js";
const raw = (s) => Uint8Array.from(Buffer.from(s, "base64"));
export function load(file) {
  const j = JSON.parse(fs.readFileSync(file, "utf8")), blobs = j.blobs.map(raw);
  j.cases.forEach((c) => { c.call = { program: key(c.program), data: raw(c.data), budget: c.of, clock: Uint8Array.from(c.clock.flatMap((x) => [...Board.le(x, 8)])),
    accounts: c.accounts.map((a) => a.dup !== undefined ? a : { ...a, key: raw(a.key), owner: raw(a.owner), lamports: BigInt(a.lamports), data: blobs[a.data] }) };
    if (c.post) c.after = c.post.map((p) => p && { lamports: BigInt(p[0]), data: blobs[p[1]], owner: raw(p[2]) }); });
  return j;
}
const B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export const key = (s) => { let v = 0n; for (const c of s) v = v * 58n + BigInt(B58.indexOf(c)); return Board.le(v, 32).reverse(); };
/** Our programs, by the SHA-256 of the .so file. */
export function programs(dir) { const out = {}; for (const e of fs.readdirSync(dir)) { const p = path.join(dir, e, "build"); if (fs.existsSync(p)) for (const f of fs.readdirSync(p)) if (f.endsWith(".so")) { const b = fs.readFileSync(path.join(p, f)); out[crypto.createHash("sha256").update(b).digest("hex")] = { name: f.slice(0, -3), so: b, code: Board.text(b) }; } } return out; }
