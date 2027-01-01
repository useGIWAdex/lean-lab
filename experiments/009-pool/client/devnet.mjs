// Test network only. Opens a pool, trades, sells every coin at once, and tries to take the liquidity.
// node client/devnet.mjs <key.json> <pool program>     (deploy the program with the client of 001)
import fs from "node:fs"; import * as K from "@solana/kit"; import * as L from "./pool.mjs";
const [, , keyFile, prog] = process.argv, INSIDE = 206_873_185_568_035n, PUT = 200_000_000n, BUY = 20_000_000n, OUT = L.SUPPLY - INSIDE;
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
/** Sends the instructions, Returns the signature and whether the network accepted them. */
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

const { coin: c, signers, bump, ixs } = await L.openAll(prog, me, (n) => rent[Number(n)], INSIDE, PUT), state = async () => L.readPool(await raw(c.pool)), floor = (INSIDE * PUT) / L.SUPPLY;
await step("a pool opens with 0.2 SOL and 206,873,185 coins", true, ixs); { const s = await state(); same(s.rSol, PUT, "the pool's SOL"); same(s.rTok, INSIDE, "the pool's coins"); }
const mine = await L.ataOf(me.address, c.mint); let s = await state(); const got = L.coinsFor(s, BUY);
await step("a buy of 0.02 SOL", true, [L.createAta(me, mine, me.address, c.mint), L.buy(prog, c, me, mine, BUY, got)]); same(await held(mine), got, "the coins bought");
await step("the creator takes SOL with the pool's own key", false, [take(signers.pool, 1_000_000n)]);
await step("the creator takes coins out of the vault", false, [L.transfer(c.vault, mine, me, 1_000_000n)]);
await step("the creator opens the pool again with 1 lamport", false, [L.open(prog, { creator: me, pool: signers.pool, mint: c.mint, vault: c.vault, bump, lamports: 1n })]);
await step("all coins in one account", true, [L.transfer(mine, c.rest, me, got)]); const all = OUT + got; same(await held(c.rest), all, "every coin outside the pool");
s = await state(); const pays = L.solFor(s, all), before = await lam(c.pool);
await step("every coin outside is sold at once", true, [L.sell(prog, c, me, c.rest, all, L.net(pays))]); same(before - (await lam(c.pool)), L.net(pays), "what the sale paid"); same(await held(c.vault), L.SUPPLY, "all coins are in the vault");
s = await state(); await step("the creator's fees", true, [L.claimCreator(prog, c)]); const left = (await lam(c.pool)) - rent[136]; same(left, s.rSol + s.padFees, "the pool at the end"); if (left < floor) throw new Error("below the floor");
console.log(JSON.stringify({ program: prog, pool: c.pool, mint: c.mint, paid: String(L.net(pays)), left: String(left), floor: String(floor), steps: out }, null, 1));
