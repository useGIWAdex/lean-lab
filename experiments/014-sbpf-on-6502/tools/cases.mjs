// Turns the recordings of experiment 012 into single calls of our programs: what goes in, and what Solana's engine (LiteSVM) makes of it.
// node tools/cases.mjs <folder with the recordings> <output folder>. LiteSVM comes from experiment 002, or from the folder in DEPS.
import fs from "node:fs"; import path from "node:path"; import crypto from "node:crypto"; import { createRequire } from "node:module"; import { fileURLToPath } from "node:url";
const here = path.dirname(fileURLToPath(import.meta.url)), need = createRequire(path.resolve(process.env.DEPS || path.join(here, "../../002-lock"), "x.js"));
const { LiteSVM, FailedTransactionMetadata } = need("litesvm"), K = need("@solana/kit");
const [, , from, to] = process.argv, key = K.getAddressDecoder(), un = K.getAddressEncoder(), b64 = (x) => Buffer.from(x).toString("base64");
const txd = K.getTransactionDecoder(), md = K.getCompiledTransactionMessageDecoder(), me = K.getCompiledTransactionMessageEncoder();

// Nobody may write to these, whatever the message says: the runtime's reserved accounts.
const RESERVED = new Set(("11111111111111111111111111111111 AddressLookupTab1e1111111111111111111111111 BPFLoader2111111111111111111111111111111111 BPFLoader1111111111111111111111111111111111 BPFLoaderUpgradeab1e11111111111111111111111 ComputeBudget111111111111111111111111111111 " +
  "Config1111111111111111111111111111111111111 Ed25519SigVerify111111111111111111111111111 Feature111111111111111111111111111111111111 LoaderV411111111111111111111111111111111111 KeccakSecp256k11111111111111111111111111111 Secp256r1SigVerify1111111111111111111111111 StakeConfig11111111111111111111111111111111 " +
  "Stake11111111111111111111111111111111111111 Vote111111111111111111111111111111111111111 ZkE1Gama1Proof11111111111111111111111111111 ZkTokenProof1111111111111111111111111111111 NativeLoader1111111111111111111111111111111 Sysvar1111111111111111111111111111111111111").split(" "));
/** Is account i of the message a signer, and may it be written to? A program that the message calls may not. */
const rights = (m, i) => {
  const h = m.header, s = h.numSignerAccounts, n = m.staticAccounts.length, k = m.staticAccounts[i], called = m.instructions.some((x) => x.programAddressIndex === i) && !m.staticAccounts.includes("BPFLoaderUpgradeab1e11111111111111111111111");
  return [i < s, (i < s ? i < s - h.numReadonlySignerAccounts : i < n - h.numReadonlyNonSignerAccounts) && !called && !RESERVED.has(k) && !k.startsWith("Sysvar")];
};

/** The runtime's lines about the calls at the top level: the program, whether it worked, the units, and if it called another program. */
function outer(logs) {
  const out = []; let depth = 0, cur;
  for (const l of logs) {
    let m;
    if ((m = /^Program (\w+) invoke \[(\d+)\]$/.exec(l))) { depth = +m[2]; if (depth === 1) out.push(cur = { id: m[1], ok: null, used: null, of: null, err: null, inner: 0, lines: [] }); else cur.inner++; }
    else if ((m = /^Program (\w+) consumed (\d+) of (\d+) compute units$/.exec(l))) { if (depth === 1) { cur.used = +m[2]; cur.of = +m[3]; } }
    else if ((m = /^Program (\w+) success$/.exec(l))) { if (depth === 1) cur.ok = true; depth--; }
    else if ((m = /^Program (\w+) failed: (.*)$/.exec(l))) { if (depth === 1) { cur.ok = false; cur.err = m[2]; } depth--; }
    else if (depth === 1) cur.lines.push(l);
  }
  return out;
}

for (const file of fs.readdirSync(from).filter((f) => !f.endsWith(".log")).sort()) {
  const log = fs.readFileSync(path.join(from, file)), name = file.replace(/\.bin$/, ""), blobs = [], seen = new Map(), cases = [], programs = {};
  const blob = (d) => { const s = b64(d); if (!seen.has(s)) { seen.set(s, blobs.length); blobs.push(s); } return seen.get(s); };
  const svm = new LiteSVM().withSigverify(false).withBlockhashCheck(false);
  const look = (a) => { const x = svm.getAccount(a); return x.exists ? { lamports: x.lamports, data: Buffer.from(x.data), programAddress: x.programAddress, executable: x.executable } : null; };
  const put = (a, x) => svm.setAccount({ address: a, ...(x || { lamports: 0n, data: new Uint8Array(0), programAddress: K.address("11111111111111111111111111111111"), executable: false }) });
  let at = 0, n = 0, clock = null, txs = 0;
  while (at < log.length) {
    const op = log[at], len = log.readUInt32LE(at + 1), b = log.subarray(at + 5, at + 5 + len); at += 5 + len;
    if (op === 1) { const a = key.decode(b.subarray(0, 32)); svm.addProgram(a, b.subarray(32)); programs[a] = crypto.createHash("sha256").update(b.subarray(32)).digest("hex"); }
    else if (op === 2) svm.airdrop(key.decode(b.subarray(0, 32)), K.lamports(b.readBigUInt64LE(32)));
    else if (op === 3) { const c = svm.getClock(); c.slot = b.readBigUInt64LE(0); c.epochStartTimestamp = b.readBigInt64LE(8); c.epoch = b.readBigUInt64LE(16); c.leaderScheduleEpoch = b.readBigUInt64LE(24); c.unixTimestamp = b.readBigInt64LE(32); svm.setClock(c); clock = c; }
    else if (op === 5) svm.setAccount({ address: key.decode(b.subarray(0, 32)), programAddress: key.decode(b.subarray(32, 64)), lamports: K.lamports(b.readBigUInt64LE(64)), executable: b[72] === 1, data: Uint8Array.from(b.subarray(73)), space: BigInt(b.length - 73) });
    else if (op === 4) {
      txs++; const ok = b[0] === 1, units = b.readBigInt64LE(1), tx = txd.decode(b.subarray(9)), msg = md.decode(tx.messageBytes), keys = msg.staticAccounts;
      const ours = msg.instructions.map((x, i) => [x, i]).filter(([x]) => programs[keys[x.programAddressIndex]]);
      const before = keys.map(look), c = clock || svm.getClock();
      // The state after the first n instructions: send only those, look, and put everything back.
      const states = new Map();
      const after = (count) => {
        if (!states.has(count)) {
          const sub = { ...msg, instructions: msg.instructions.slice(0, count) };
          const r = svm.sendTransaction({ ...tx, messageBytes: me.encode(sub), signatures: Object.fromEntries(Object.keys(tx.signatures).map((k) => [k, crypto.randomBytes(64)])) });
          states.set(count, r instanceof FailedTransactionMetadata ? null : keys.map(look)); keys.forEach((k, i) => { if (rights(msg, i)[1]) put(k, before[i]); });
        }
        return states.get(count);
      };
      const pre = ours.map(([, i]) => after(i)), post = ours.map(([, i]) => after(i + 1));
      const r = svm.sendTransaction(tx), bad = r instanceof FailedTransactionMetadata, meta = bad ? r.meta() : r;
      if (bad === ok || meta.computeUnitsConsumed() !== units) throw new Error(`${name} transaction ${txs}: not what was recorded`);
      const said = outer(meta.logs());
      ours.forEach(([x, i], j) => {
        const o = said[i]; if (!o || !pre[j]) return; // an instruction before it was refused
        const inst = [...(x.accountIndices || [])], id = keys[x.programAddressIndex];
        cases.push({
          n: n++, tx: txs, ix: i, program: id, so: programs[id], data: b64(x.data || new Uint8Array(0)),
          clock: [c.slot, c.epochStartTimestamp, c.epoch, c.leaderScheduleEpoch, c.unixTimestamp].map(String), of: o.of,
          accounts: inst.map((a, k) => { const first = inst.indexOf(a); if (first < k) return { dup: first }; const s = pre[j][a] || { lamports: 0n, data: Buffer.alloc(0), programAddress: "11111111111111111111111111111111", executable: false }, [signer, writable] = rights(msg, a);
            return { key: b64(un.encode(keys[a])), owner: b64(un.encode(s.programAddress)), lamports: String(s.lamports), data: blob(s.data), signer: +signer, writable: +writable, exec: +s.executable }; }),
          // What Solana's engine did. `post` is missing when the instruction was refused: then the accounts stay as they were.
          ok: o.ok, used: o.used, err: o.err, inner: o.inner, lines: o.lines,
          post: o.ok && post[j] ? inst.map((a, k) => { if (inst.indexOf(a) < k) return null; const s = post[j][a]; return s ? [String(s.lamports), blob(s.data), b64(un.encode(s.programAddress))] : ["0", blob(Buffer.alloc(0)), b64(new Uint8Array(32))]; }) : null,
        });
      });
    }
  }
  fs.writeFileSync(path.join(to, name + ".json"), JSON.stringify({ name, blobs, cases }));
  const cpi = cases.filter((c) => c.inner).length;
  console.log(`${name}: ${txs} transactions, ${cases.length} calls of our programs (${cases.filter((c) => !c.ok).length} refused), ${cpi} of them called another program`);
}
