// Runs every recorded call that stays inside our program on the 6502 and compares with Solana's engine: the answer, the compute units and the accounts.
// node test/solana.mjs <folder from tools/cases.mjs> [only these files]. ONLY=n runs one call; JSON=file writes the numbers.
import fs from "node:fs"; import path from "node:path"; import { fileURLToPath } from "node:url"; import { rom } from "../tools/rom.mjs"; import { load, programs } from "../tools/load.mjs";
const [, , dir, ...only] = process.argv, prog = programs(path.join(path.dirname(fileURLToPath(import.meta.url)), "../..")), code = rom().bytes, same = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
let bad = 0; const all = [], table = [], start = Date.now();
for (const f of fs.readdirSync(dir).filter((f) => f.endsWith(".json") && (!only.length || only.some((o) => f.startsWith(o)))).sort()) {
  const j = load(path.join(dir, f)), cyc = { ok: [], no: [] }; let pages = 0, other = 0, wrong = 0, blind = 0;
  for (const c of j.cases) {
    if (process.env.ONLY && c.n !== +process.env.ONLY) continue; if (c.inner || /Cross-program/.test(c.err)) { other++; continue; }
    const b = new Board(code, prog[c.so].code).load(c.call); b.run(2e9); const r = b.result, no = [];
    if (r.status !== 1) no.push(r.how); else { const err = Board.says(r.r0); if (err !== c.err) no.push(`says ${err}, Solana ${c.err}`); }
    if (r.used !== c.used) no.push(`${r.used} units, Solana ${c.used}`); if (b.cpu.bad) no.push("wrote into the ROM");
    if (c.ok && !c.after) blind++; // the program said yes and the runtime undid the whole transaction: there are no accounts to compare
    if (c.after && r.status === 1) b.accounts().forEach((a, i) => { if (!a) return; const w = c.after[i]; if (a.lamports !== w.lamports || !same(a.data, w.data) || !same(a.owner, w.owner)) no.push(`account ${i} differs`); });
    if (no.length) { bad++; wrong++; if (wrong < 6) console.log(`  ${j.name} call ${c.n} (transaction ${c.tx}): ${no.join("; ")}`); } else (c.ok ? cyc.ok : cyc.no).push(r.cycles); pages = Math.max(pages, r.pages); all.push({ set: j.name, n: c.n, ok: c.ok, used: r.used, cycles: r.cycles, pages: r.pages });
  }
  table.push({ name: prog[j.cases[0].so].name, set: j.name, refused: cyc.no.length, accepted: cyc.ok.length, wrong, other, pages }); console.log(`${j.name}: ${cyc.no.length} refused and ${cyc.ok.length} accepted calls are the same on the 6502, ${wrong} are not; ${other} call another program; at most ${pages} of 97 pages of RAM` + (blind ? `; ${blind} without accounts to compare` : ""));
}
const ms = (c) => [380e3, 1e6, 14e6].map((h) => `${((c / h) * 1000).toFixed(1)} ms`).join(" / ");
for (const q of [...table.map((x) => x.set), ""]) { const c = all.filter((x) => !q || x.set === q).map((x) => x.cycles).sort((a, b) => a - b); if (c.length) console.log(`${q || "together"}: ${[["fastest", c[0]], ["middle", c[c.length >> 1]], ["slowest", c[c.length - 1]]].map(([w, x]) => `${w} ${x} cycles, ${ms(x)}`).join("; ")} at 380 kHz / 1 MHz / 14 MHz`); }
const t = (Date.now() - start) / 1000, total = all.reduce((s, x) => s + x.cycles, 0); console.log(`${all.length} calls, ${total} cycles in ${t.toFixed(0)} s`);
if (process.env.JSON) fs.writeFileSync(process.env.JSON, JSON.stringify(all)); process.exit(bad ? 1 : 0);
