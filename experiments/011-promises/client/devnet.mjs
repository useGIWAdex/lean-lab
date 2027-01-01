// Test network only. Three coins, one of each kind, with the trades that must work and the ones that must not.
// node client/devnet.mjs <key.json> <program>     (deploy the program with the client of 001)
import fs from "node:fs"; import * as K from "@solana/kit"; import * as L from "./promises.mjs";
const [, , keyFile, prog] = process.argv, MILLI = 1_000_000n;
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
const rent = Object.fromEntries(await Promise.all([82, 165, 216].map(async (n) => [n, BigInt(await rpc("getMinimumBalanceForRentExemption", n))])));
const clock = async () => (await raw("SysvarC1ock11111111111111111111111111111111")).readBigInt64LE(32), until = async (t) => { while ((await clock()) < t) await sleep(2000); };
/** Launches a coin with these choices, and gives what the steps below need. */
async function coin(name, k) {
  const { coin: c, signers, ixs } = await L.launchAll(prog, me, (n) => rent[Number(n)], k), ata = await L.ataOf(me.address, c.mint), read = async () => L.readCurve(await raw(c.curve));
  await step(`${name}: launch`, true, ixs); out.push({ curve: c.curve, mint: c.mint });
  await send([L.createAta(me, ata, me.address, c.mint)]);
  const buy = async (what, l, and = []) => { const got = L.coinsFor(await read(), l), had = await held(ata); await step(`${name}: ${what}`, true, [L.buy(prog, c, me, ata, l, got), ...and]); same(await held(ata), had + got, "the coins bought"); return got; };
  const sell = async (what, n) => { const s = await read(), pays = L.pays(s, n), had = await lam(c.curve); await step(`${name}: ${what}`, true, [L.sell(prog, c, me, ata, n, pays)]); same(had - (await lam(c.curve)), pays, "what the sale paid"); return pays; };
  const no = (what, ...x) => step(`${name}: ${what}`, false, x);
  return { c, ata, read, buy, sell, no, signers };
}

// 1. It stays on its curve, with a fee of 0.5 %. The creator's own coins wait
{
  const now = await clock(), cliff = now + 100n, stop = now + 160n, { c, ata, read, buy, sell, no, signers } = await coin("stays", { graduates: L.NEVER, feeBps: 50n, cliff, stop, v0: 30n * MILLI });
  let s = await read(); same(s.feeBps, 50n, "the fee"); same(s.cliff, cliff, "the cliff");
  const mine = L.coinsFor(s, 10n * MILLI); await step("stays: the creator buys coins that wait", true, [L.buyHeld(prog, c, me, 10n * MILLI, mine)]); same((await read()).held, mine, "held coins");
  await no("one of them comes out before its date", L.release(prog, c, me, ata, 1n));
  const got = await buy("a buy of 0.1 SOL", 100n * MILLI);
  await no("graduation", L.graduate(prog, c));
  await no("the creator takes SOL with the account's own key", { programAddress: L.SYSTEM, accounts: [{ address: c.curve, role: 3, signer: signers.curve }, { address: me.address, role: 1 }], data: Uint8Array.from([2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) });
  await sell("everything in wallets is sold at once", got);
  await until(cliff + 3n); await no("all waiting coins right after the first date", L.release(prog, c, me, ata, mine)); await no("the creator buys more of them after the first date", L.buyHeld(prog, c, me, MILLI));
  await until(stop + 3n); await step("stays: all waiting coins after the last date", true, [L.release(prog, c, me, ata, mine)]); same(await held(ata), mine, "the creator's coins");
  await sell("the creator sells them", mine); s = await read(); same(s.vSol, s.v0 + (await lam(c.curve)) - rent[216] - s.creatorFees - s.padFees, "the SOL");
  await step("stays: the creator's fees", true, [L.claimCreator(prog, c)]); same((await read()).creatorFees, 0n, "fees left");
}

// 2. It leaves its curve when the moment comes, and the creator's fees wait for a good day
{
  const { c, ata, read, buy, sell, no } = await coin("leaves its curve", { graduates: L.CURVE, feeBps: 100n, v0: 10n * MILLI, patient: true });
  let got = await buy("a buy of 0.02 SOL", 20n * MILLI); await no("graduation too early", L.graduate(prog, c));
  let s = await read(), lo = 1n, hi = 50n * MILLI; while (lo < hi) { const m = (lo + hi) / 2n, t = L.afterBuy(s, m); if (!t || L.ready(t)) hi = m; else lo = m + 1n; }
  got += await buy(`the buy that reaches the moment (${lo} lamports)`, lo); await step("leaves its curve: graduation", true, [L.graduate(prog, c)]);
  s = await read(); same(s.pool, true, "the stage"); same(s.topSol, s.vSol, "the noted price"); same(s.since > 0n, true, "the day has started");
  await no("a second graduation", L.graduate(prog, c)); await no("the creator's fees on the first day", L.claimCreator(prog, c));
  await sell("everything in wallets is sold at once", got); s = await read(); same(s.since, 0n, "the day"); await no("the creator's fees while the price is low", L.claimCreator(prog, c));
  console.log("left in the pool", s.vSol);
}

// 3. The same price for everybody, or the money back. The goal is 0.02 SOL
{
  const { c, ata, read, buy, sell, no } = await coin("has a goal", { graduates: L.GOAL, feeBps: 100n, v0: 20n * MILLI });
  let got = await buy("a buy of 0.01 SOL", 10n * MILLI); same(await sell("the money back", got), 10n * MILLI, "the refund");
  got = await buy("another buy of 0.01 SOL", 10n * MILLI); await no("graduation before the goal", L.graduate(prog, c)); await no("a sale of less than one lamport's worth", L.sell(prog, c, me, ata, 1n)); await no("a buy of more than what is missing", L.buy(prog, c, me, ata, 10n * MILLI + 1n));
  got += await buy("the last buy and the graduation together", L.missing(await read()), [L.graduate(prog, c)]); let s = await read(); same(s.pool, true, "the stage"); same(s.vSol, 20n * MILLI, "the pool's SOL"); same(s.vTok, L.HALF, "the pool's coins");
  await no("a second graduation", L.graduate(prog, c)); await sell("everything in wallets is sold at once", got);
}

// and a fee above the limit
{ const { ixs } = await L.launchAll(prog, me, (n) => rent[Number(n)], { feeBps: 201n }); await step("a launch with a fee of 2.01 %", false, ixs); }
console.log(JSON.stringify({ program: prog, steps: out }, (k, v) => (typeof v === "bigint" ? String(v) : v), 1));
