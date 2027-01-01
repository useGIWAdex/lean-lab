// Test network only. A bot trades through the vault, and tries what it may not do.
// node client/devnet.mjs <owner-key.json> <trader-key.json> <vault program> <launchpad program>     (deploy the program with the client of 001)
import fs from "node:fs"; import * as K from "@solana/kit"; import * as L from "./launch.mjs"; import * as V from "./vault.mjs";
const [, , ownerFile, traderFile, prog, pad] = process.argv, MAX = 50_000_000n, GAP = 7200n, PUT = 150_000_000n, BUY = 30_000_000n;
const key = (f) => { const k = JSON.parse(fs.readFileSync(f)); return K.createKeyPairSignerFromBytes(Uint8Array.from(k)); }, sleep = (ms) => new Promise((r) => setTimeout(r, ms));
async function rpc(method, ...params) {
  for (let i = 0; ; i++) {
    const r = await fetch("https://api.devnet.solana.com", { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) }).then((x) => x.json()).catch((e) => ({ error: e }));
    if (!r.error) return r.result;
    if (i > 7 || (r.error.code && r.error.code !== 429)) throw new Error(method + " " + JSON.stringify(r.error).slice(0, 400));
    await sleep(1500 * (i + 1));
  }
}
const owner = await key(ownerFile), bot = await key(traderFile);
/** Sends the instructions, paid by the owner. Returns the signature and whether the network accepted them. */
async function send(ixs) {
  const bh = (await rpc("getLatestBlockhash", { commitment: "confirmed" })).value;
  const m = K.pipe(K.createTransactionMessage({ version: 0 }), (m) => K.setTransactionMessageFeePayerSigner(owner, m), (m) => K.setTransactionMessageLifetimeUsingBlockhash({ blockhash: bh.blockhash, lastValidBlockHeight: BigInt(bh.lastValidBlockHeight) }, m), (m) => K.appendTransactionMessageInstructions(ixs, m));
  const t = await K.signTransactionMessageWithSigners(m), sig = K.getSignatureFromTransaction(t);
  await rpc("sendTransaction", K.getBase64EncodedWireTransaction(t), { encoding: "base64", skipPreflight: true });
  for (let i = 0; i < 60; i++) { const [x] = (await rpc("getSignatureStatuses", [sig])).value; if (x && (x.err || x.confirmationStatus !== "processed")) return { sig, ok: !x.err }; await sleep(1000); }
  throw new Error("not confirmed " + sig);
}
const out = [], step = async (what, want, ixs) => { const r = await send(ixs); out.push({ what, ...r }); console.log(r.ok ? "accepted" : "refused ", what, r.sig); if (r.ok !== want) throw new Error("expected the other answer: " + what); };
const lam = async (a) => BigInt((await rpc("getBalance", a, { commitment: "confirmed" })).value), raw = async (a) => Buffer.from((await rpc("getAccountInfo", a, { encoding: "base64", commitment: "confirmed" })).value.data[0], "base64"), held = async (a) => (await raw(a)).readBigUInt64LE(64);
const same = (a, b, what) => { if (a !== b) throw new Error(`${what}: ${a}, expected ${b}`); };
const rent = Object.fromEntries(await Promise.all([0, 82, 136, 165, 168].map(async (n) => [n, BigInt(await rpc("getMinimumBalanceForRentExemption", n))])));
const pay = (to, n) => ({ programAddress: L.SYSTEM, accounts: [{ address: owner.address, role: 3, signer: owner }, { address: to, role: 1 }], data: Uint8Array.from([2, 0, 0, 0, ...new Uint8Array(new BigUint64Array([n]).buffer)]) });

const { ixs, coin } = await L.launchAll(pad, owner, (n) => rent[Number(n)]); await step("a coin is launched", true, ixs);
const acc = await K.generateKeyPairSigner(), [till, bump] = await V.tillOf(prog, acc), v = { vault: acc.address, till, pad, owner: owner.address, trader: bot.address };
await step("the owner makes a vault: 0.05 SOL at most, once in 2 hours", true, [L.createAccount(owner, acc, rent[168], V.VAULT_SIZE, prog), V.create(prog, { ...v, vault: acc }, bump, MAX, GAP)]);
await step("the owner puts SOL in", true, [pay(v.vault, PUT)]);
const coins = await L.ataOf(till, coin.mint); await step("the till gets a coin account", true, [L.createAta(owner, coins, till, coin.mint)]);
await step("the bot moves one lamport more than the limit", false, [V.draw(prog, v, bot, MAX + 1n)]);
await step("the bot moves the limit to the till", true, [V.draw(prog, v, bot, MAX)]); same(await lam(v.vault), rent[168] + PUT - MAX, "the vault"); same(await lam(till), MAX, "the till");
await step("the bot moves more in the same 2 hours", false, [V.draw(prog, v, bot, 1n)]);
const want = L.coinsFor(L.readCurve(await raw(coin.curve)), BUY); await step("the bot buys", true, [V.swap(prog, v, bot, coin, coins, 1, BUY, want)]); same(await held(coins), want, "the coins"); same(await lam(till), MAX - BUY, "the till after the buy");
await step("the bot withdraws from the vault", false, [V.withdraw(prog, v, bot, 1_000_000n)]);
const mine = await L.ataOf(bot.address, coin.mint); await step("a coin account of the bot", true, [L.createAta(owner, mine, bot.address, coin.mint)]);
await step("the bot takes the coins", false, [V.take(prog, v, bot, coin.mint, coins, mine, want)]);
await step("the bot raises its own limit", false, [V.set(prog, v, bot, bot, 10n ** 12n, 0n)]);
const back = L.net(L.solFor(L.readCurve(await raw(coin.curve)), want)); await step("the bot sells everything", true, [V.swap(prog, v, bot, coin, coins, 2, want, back)]); same(await lam(till), MAX - BUY + back, "the till after the sale");
await step("the bot puts the SOL back into the vault", true, [V.bank(prog, v, bot, await lam(till))]); same(await lam(v.vault), rent[168] + PUT - BUY + back, "the vault at the end"); same(await lam(bot.address), 0n, "the bot's own wallet");
console.log(JSON.stringify({ program: prog, launchpad: pad, vault: v.vault, till, trader: bot.address, mint: coin.mint, lost: String(BUY - back), steps: out }, null, 1));
