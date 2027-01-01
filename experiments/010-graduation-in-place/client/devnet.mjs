// Test network only. Launches a coin, trades it, and tries to graduate it far too early. The right moment is at 85 SOL,
// which is more than the test network gives us, so the graduation itself runs in test/graduate.mjs.
// node client/devnet.mjs <key.json> <program>     (deploy the program with the client of 001)
import fs from "node:fs"; import * as K from "@solana/kit"; import * as L from "./graduate.mjs";
const [, , keyFile, prog] = process.argv, BUY = 50_000_000n;
const key = (f) => { const k = JSON.parse(fs.readFileSync(f)); return K.createKeyPairSignerFromBytes(Uint8Array.from(k)); }, sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function rpc(method, ...params) {
  for (let i = 0; ; i++) {
    const r = await fetch("https://api.devnet.solana.com", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then((x) => x.json()).catch((e) => ({ error: e }));
    if (!r.error) return r.result;
    if (i > 7 || (r.error.code && r.error.code !== 429)) throw new Error(method + " " + JSON.stringify(r.error).slice(0, 400));
    await sleep(1500 * (i + 1));
  }
}
const me = await key(keyFile);
/** Sends the instructions, returns the signature and whether the network accepted them. */
async function send(ixs) {
  const bh = (await rpc("getLatestBlockhash", { commitment: "confirmed" })).value;
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(me, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: bh.blockhash, lastValidBlockHeight: BigInt(bh.lastValidBlockHeight) }, m), (m) => K.appendTransactionMessageInstructions(ixs, m));
  const t = await K.signTransactionMessageWithSigners(m), sig = K.getSignatureFromTransaction(t);
  await rpc("sendTransaction", K.getBase64EncodedWireTransaction(t), { encoding: "base64", skipPreflight: true });
  for (let i = 0; i < 60; i++) { const [x] = (await rpc("getSignatureStatuses", [sig])).value; if (x && (x.err || x.confirmationStatus !== "processed")) return { sig, ok: !x.err }; await sleep(1000); }
  throw new Error("not confirmed " + sig);
}
const out = [], step = async (what, want, ixs) => { const r = await send(ixs); out.push({ what, ...r }); console.log(r.ok ? "accepted" : "refused ", what, r.sig); if (r.ok !== want) throw new Error("expected the other answer: " + what); };
const lam = async (a) => BigInt((await rpc("getBalance", a, { commitment: "confirmed" })).value), raw = async (a) => Buffer.from((await rpc("getAccountInfo", a, { encoding: "base64", commitment: "confirmed" })).value.data[0], "base64"), held = async (a) => (await raw(a)).readBigUInt64LE(64);
const same = (a, b, what) => { if (a !== b) throw new Error(`${what}: ${a}, expected ${b}`); };
const rent = Object.fromEntries(await Promise.all([82, 136, 165].map(async (n) => [n, BigInt(await rpc("getMinimumBalanceForRentExemption", n))])));
const take = (from, n) => ({ programAddress: L.SYSTEM, accounts: [{ address: from.address ?? from, role: from.address ? 3 : 1, ...(from.address ? { signer: from } : {}) }, { address: me.address, role: 3, signer: me }], data: Uint8Array.from([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([n]).buffer)]) });

const { coin: c, signers, ixs } = await L.launchAll(prog, me, (n) => rent[Number(n)]), state = async () => L.readCurve(await raw(c.curve));
await step("a coin is launched", true, ixs); let s = await state(); same(s.vSol, L.V0, "the formula's SOL"); same(s.vTok, L.T0, "the formula's coins"); same(s.pool, false, "the stage");
await step("graduation of a new coin", false, [L.graduate(prog, c)]);
const mine = await L.ataOf(me.address, c.mint), got = L.coinsFor(s, BUY);
await step("a buy of 0.05 SOL", true, [L.createAta(me, mine, me.address, c.mint), L.buy(prog, c, me, mine, BUY, got)]); same(await held(mine), got, "the coins bought");
await step("graduation with 0.0495 SOL on the curve", false, [L.graduate(prog, c)]); same((await state()).pool, false, "the stage");
await step("a buy of more than the curve sells", false, [L.buy(prog, c, me, mine, 90_000_000_000n)]);
await step("the creator takes SOL with the account's own key", false, [take(signers.curve, 1_000_000n)]);
s = await state(); const pays = L.solFor(s, got), before = await lam(c.curve);
await step("every coin outside is sold at once", true, [L.sell(prog, c, me, mine, got, L.net(pays))]); same(before - (await lam(c.curve)), L.net(pays), "what the sale paid"); same(await held(c.vault), L.SUPPLY, "all coins are in the vault");
s = await state(); await step("the creator's fees", true, [L.claimCreator(prog, c)]); same((await state()).creatorFees, 0n, "fees left");
console.log(JSON.stringify({ program: prog, curve: c.curve, mint: c.mint, bought: String(got), paid: String(L.net(pays)), fees: String(s.creatorFees), steps: out }, null, 1));
