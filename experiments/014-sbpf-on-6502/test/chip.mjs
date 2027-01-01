// Klaus Dormann's tests for the 6502 and for the added 65C02 opcodes, on our chip. They are GPL, so they are downloaded and not kept here.
import fs from "node:fs"; import crypto from "node:crypto"; import "../chip/w65c02.js";
const base = "https://raw.githubusercontent.com/Klaus2m5/6502_65C02_functional_tests/7954e2dbb49c469ea286070bf46cdd71aeb29e4b/bin_files/", dir = process.argv[2];
const tests = [["6502_functional_test.bin", "fa12bfc761e6f9057e4cc01a665a7b800ff01ae91f598af1e39a1201d01953fd", 0x3469], ["65C02_extended_opcodes_test.bin", "10a2a07fa240666fa610c46accebe8d42b1000feef3aae619da15a8d152869b2", 0x24f1]];
let bad = 0;
for (const [name, sha, success] of tests) {
  const b = dir ? fs.readFileSync(`${dir}/${name}`) : Buffer.from(await (await fetch(base + name)).arrayBuffer());
  if (crypto.createHash("sha256").update(b).digest("hex") !== sha) throw new Error(name + " is another file");
  const c = new W65C02(new Uint8Array(b)); c.pc = 0x400; let at = -1; while (at !== c.pc) { at = c.pc; c.run(1); if (c.halt) break; }
  const ok = c.pc === success; if (!ok) bad++; console.log(`${ok ? "passed" : "FAILED"} ${name}: ends at $${c.pc.toString(16)} after ${c.cycles - 7} cycles`);
}
process.exit(bad ? 1 : 0);
