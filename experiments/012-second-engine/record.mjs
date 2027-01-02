// Records what a test does to LiteSVM, so that the same steps can be given to another engine. Use: node --import ./record.mjs test.mjs, with RECORD=<file>.
import fs from "node:fs"; import { createRequire } from "node:module"; import { pathToFileURL } from "node:url"; import path from "node:path";
const need = createRequire(path.resolve(process.argv[1])), { LiteSVM, FailedTransactionMetadata } = await import(pathToFileURL(need.resolve("litesvm"))), K = await import(pathToFileURL(need.resolve("@solana/kit")));
const out = fs.openSync(process.env.RECORD, "w"), key = K.getAddressEncoder(), tx = K.getTransactionEncoder(), P = LiteSVM.prototype, num = (n) => { const b = Buffer.alloc(8); b.writeBigInt64LE(BigInt.asIntN(64, BigInt(n))); return b; };
const put = (op, ...parts) => { const b = Buffer.concat(parts); const h = Buffer.alloc(5); h[0] = op; h.writeUInt32LE(b.length, 1); fs.writeSync(out, Buffer.concat([h, b])); };
const wrap = (name, f) => { const old = P[name]; P[name] = function (...a) { const r = old.apply(this, a); f(a, r, this); return r; }; };
wrap("addProgram", ([id, so]) => put(1, key.encode(id), so)); wrap("airdrop", ([to, n]) => put(2, key.encode(to), num(n)));
wrap("setClock", ([c]) => put(3, num(c.slot), num(c.epochStartTimestamp), num(c.epoch), num(c.leaderScheduleEpoch), num(c.unixTimestamp)));
wrap("sendTransaction", ([t], r) => { const bad = r instanceof FailedTransactionMetadata, m = bad ? r.meta() : r; put(4, Buffer.of(bad ? 0 : 1), num(m.computeUnitsConsumed()), tx.encode(t)); });
// An account that a test writes straight into the engine. Both engines get the same one.
wrap("setAccount", ([a]) => put(5, key.encode(a.address), key.encode(a.programAddress), num(a.lamports), Buffer.of(a.executable ? 1 : 0), Buffer.from(a.data)));
for (const n of ["warpToSlot", "setProgramData", "withSigverify"]) if (P[n]) { const old = P[n]; P[n] = function () { throw new Error("not recorded: " + n); }; void old; }
