// Builds the interpreter: node tools/rom.mjs writes build/sbpf.bin ($D800-$FFFF) and says how big it is.
import fs from "node:fs"; import path from "node:path"; import { fileURLToPath } from "node:url"; import { assemble } from "./asm.mjs";
const root = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
export const rom = () => { const r = assemble(fs.readFileSync(path.join(root, "rom/sbpf.s"), "utf8"), "rom/sbpf.s"); if (r.org !== 0xd800 || r.bytes.length !== 0x2800) throw new Error("the code does not fit: " + r.bytes.length); return r; };
if (process.argv[1] === fileURLToPath(import.meta.url)) { const r = rom(), b = path.join(root, "build"); fs.mkdirSync(b, { recursive: true }); fs.writeFileSync(path.join(b, "sbpf.bin"), r.bytes); console.log(`${r.labels.get("ending") - r.org} bytes of the 10,240 are used`); }
