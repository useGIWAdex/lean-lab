// The page has to show what the tests test: the ROM and the programs in data.js are the ones in this repository, and its calls give Solana's result.
import path from "node:path"; import { fileURLToPath } from "node:url"; import "../data.js"; import { rom } from "../tools/rom.mjs"; import { programs } from "../tools/load.mjs";
const D = globalThis.DATA, raw = (s) => Uint8Array.from(Buffer.from(s, "base64")), same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]), prog = Object.values(programs(path.join(path.dirname(fileURLToPath(import.meta.url)), "../.."))), code = raw(D.rom); let bad = 0; const no = (w) => { bad++; console.log("  " + w); };
if (!same(code, rom().bytes)) no("the page has another ROM: node tools/page.mjs"); for (const [k, v] of Object.entries(D.programs)) if (!prog.some((p) => p.name === k && same(p.code, raw(v)))) no("another program: " + k);
for (const c of D.calls) {
  const b = new Board(code, raw(D.programs[c.so])).load({ program: raw(c.program), data: raw(c.data), clock: raw(c.clock), budget: c.budget, accounts: c.accounts.map((a) => ({ ...a, key: raw(a.key), owner: raw(a.owner), lamports: BigInt(a.lamports), data: raw(a.data) })) }); b.run(); const r = b.result, s = c.solana;
  if (r.used !== s.used || (s.stops ? r.status !== 14 : r.status !== 1 || Board.says(r.r0) !== s.err)) no(c.title); if (s.after) b.accounts().forEach((a, i) => { const t = s.after[i]; if (t && !(a.lamports === BigInt(t.lamports) && same(a.data, raw(t.data)) && same(a.owner, raw(t.owner)))) no(`${c.title}: account ${i}`); });
}
console.log(`the page: ${D.calls.length} calls, ${bad} problems`); process.exit(bad ? 1 : 0);
