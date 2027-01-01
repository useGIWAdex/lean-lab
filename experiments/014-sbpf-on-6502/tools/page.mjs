// Writes data.js for index.html: the ROM, three programs and a few recorded calls with Solana's answer. node tools/page.mjs <folder from tools/cases.mjs>
import fs from "node:fs"; import path from "node:path"; import { fileURLToPath } from "node:url"; import { rom } from "./rom.mjs"; import { load, programs } from "./load.mjs";
const root = path.join(path.dirname(fileURLToPath(import.meta.url)), ".."), dir = process.argv[2], prog = programs(path.join(root, "..")), b64 = (b) => Buffer.from(b).toString("base64"), r = rom();
const out = ["the lock", "the owner", "the coin", "the vault", "the receiver", "the vault's authority", "the token program"], PICK = [
  ["002-lock", 32, "A stranger tries to withdraw from the lock", "The date has come, so the lock may be opened, but only by its owner.", out],
  ["002-lock", 1, "The owner wants the coins back on the first day", "The coins are locked for 30 days. The owner asks for them right away.", out],
  ["002-lock", 28, "A thief uses their own open lock to empty another one", "The lock in the call is open and is the thief's, but the vault belongs to somebody else.", out],
  ["002-lock", 5, "The owner sets a date that is far too large", "The new date is 2^64 - 1, which as a signed number would be in the past.", ["the lock", "the owner"]],
  ["002-lock", 13, "The owner moves the date a month further", "This is allowed: the coins stay locked for longer.", ["the lock", "the owner"]],
  ["002-lock", 0, "A new lock", "The program derives the vault's authority: SHA-256 and a test whether the result is a point of the curve 25519, both in 6502 code.", ["the lock", "the owner", "the coin", "the vault"]],
  ["002-lock", 36, "The owner withdraws on the date", "Everything is right, so the program asks the token program to move the coins. That program is not on this board, and the chip stops there.", out],
  ["004-vesting", 26, "One coin more than has been released", "500,000 coins are released second by second over 100 days. One second has passed and its share is already taken.", ["the vesting account", "the owner", "the coin", "the vault", "the receiver", "the vault's authority", "the token program"]],
  ["008-vault", 2, "The trader asks for more than the limit", "The limit is 5 SOL at a time. The call asks for 5 SOL and one billionth.", ["the vault", "the till", "the trader"]],
  ["008-vault", 5, "The trader takes 5 SOL to trade with", "Exactly the limit, so it is allowed: the amount moves from the vault to the till.", ["the vault", "the till", "the trader"]],
  ["008-vault", 7, "The next draw comes one second too early", "Only one draw an hour is allowed, and 59 minutes and 59 seconds have passed.", ["the vault", "the till", "the trader"]],
];
const files = {}, so = {}, calls = PICK.map(([set, n, title, text, names]) => {
  const c = (files[set] ||= load(path.join(dir, set + ".json"))).cases[n], p = prog[c.so]; so[p.name] = b64(p.code); const b = new Board(r.bytes, p.code).load(c.call); b.run();
  return { title, text, names, so: p.name, program: b64(c.call.program), data: b64(c.call.data), clock: b64(c.call.clock), budget: c.of, accounts: c.call.accounts.map((a) => ({ key: b64(a.key), owner: b64(a.owner), lamports: String(a.lamports), data: b64(a.data), signer: a.signer, writable: a.writable, exec: a.exec })),
    // `used` of a call that stops is what Solana's interpreter had used at the same place: test/engine.mjs compares it
    solana: c.inner ? { stops: true, used: b.result.used } : { err: c.err, used: c.used, after: c.after && c.after.map((a) => ({ owner: b64(a.owner), lamports: String(a.lamports), data: b64(a.data) })) } };
});
const names = [...r.labels].filter(([k]) => !/@|^L\d/.test(k)).sort((a, b) => a[1] - b[1]);
fs.writeFileSync(path.join(root, "data.js"), `// Written by tools/page.mjs.\nglobalThis.DATA = ${JSON.stringify({ rom: b64(r.bytes), loop: r.labels.get("loop"), labels: names, programs: so, calls }).replace(/\},\{"title"/g, '},\n{"title"')};\n`);
console.log(`${calls.length} calls, ${fs.statSync(path.join(root, "data.js")).size} bytes`);
