// Every recorded call, also those that call another program: up to that point, or to the end, against Solana's interpreter. node test/engine.mjs <folder from tools/cases.mjs>
import fs from "node:fs"; import path from "node:path"; import { fileURLToPath } from "node:url"; import { load, programs } from "../tools/load.mjs"; import { compare } from "../tools/jobs.mjs";
const [, , dir, ...only] = process.argv, prog = programs(path.join(path.dirname(fileURLToPath(import.meta.url)), "../..")); let bad = 0; const all = [];
for (const f of fs.readdirSync(dir).filter((f) => f.endsWith(".json") && (!only.length || only.some((o) => f.startsWith(o)))).sort()) {
  const j = load(path.join(dir, f)), ends = {}; const no = compare(j.cases.map((c) => ({ code: prog[c.so].code, call: c.call, c })), (x, b, r) => { ends[r.how] = (ends[r.how] || 0) + 1; all.push({ set: j.name, program: prog[x.c.so].name, n: x.c.n, tx: x.c.tx, ok: x.c.ok, how: r.status, used: r.used, cycles: r.cycles, pages: r.pages }); });
  bad += no.length; console.log(`${j.name}: ${j.cases.length} calls, ${no.length} different. ${Object.entries(ends).map(([k, v]) => `${v} ${k}`).join(", ")}`); no.slice(0, 5).forEach((x) => console.log(`  call ${j.cases[x.i]?.n}: ${x.why}`));
}
if (process.env.JSON) fs.writeFileSync(process.env.JSON, JSON.stringify(all)); process.exit(bad ? 1 : 0);
