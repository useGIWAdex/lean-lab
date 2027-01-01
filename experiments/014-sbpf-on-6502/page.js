"use strict";
(() => {
  const $ = (id) => document.getElementById(id), raw = (s) => Uint8Array.from(atob(s), (c) => c.charCodeAt(0)), D = globalThis.DATA, rom = raw(D.rom), hex = (n, w) => n.toString(16).toUpperCase().padStart(w, "0"), many = (n) => n.toLocaleString("en-US");
  const calls = D.calls.map((c) => ({ ...c, call: { program: raw(c.program), data: raw(c.data), clock: raw(c.clock), budget: c.budget, accounts: c.accounts.map((a) => ({ ...a, key: raw(a.key), owner: raw(a.owner), lamports: BigInt(a.lamports), data: raw(a.data) })) } }));
  const code = Object.fromEntries(Object.entries(D.programs).map(([k, v]) => [k, raw(v)]));
  let now, board, count, trace, running = 0, last = 0, debt = 0, slow = 1; const heat = new Uint8Array(0x8000), seen = new Uint8Array(0x8000), ctx = $("ram").getContext("2d"), img = ctx.createImageData(256, 128);
  calls.forEach((c, i) => { const o = document.createElement("option"); o.value = i; o.textContent = c.title; $("call").append(o); });

  const ALU = ["add", "sub", "mul", "div", "or", "and", "lsh", "rsh", "neg", "mod", "xor", "mov", "arsh", "endian"], JMP = ["ja", "jeq", "jgt", "jge", "jset", "jne", "jsgt", "jsge", "call", "exit", "jlt", "jle", "jslt", "jsle"];
  /** An sBPF instruction in the usual notation. */
  function words(pc) {
    const m = board.mem, o = m[pc], d = m[pc + 1] & 15, s = m[pc + 1] >> 4, off = ((m[pc + 2] | (m[pc + 3] << 8)) << 16) >> 16, imm = m[pc + 4] | (m[pc + 5] << 8) | (m[pc + 6] << 16) | (m[pc + 7] << 24), k = o & 7, h = o >> 4, src = o & 8 ? "r" + s : String(imm), at = (r) => `[r${r}${off < 0 ? " - " + -off : off ? " + " + off : ""}]`, size = { 0: "w", 8: "h", 16: "b", 24: "dw" }[o & 0x18];
    if (o === 0x18) return `lddw r${d}, 0x${(BigInt(imm >>> 0) | (BigInt((m[pc + 12] | (m[pc + 13] << 8) | (m[pc + 14] << 16) | (m[pc + 15] << 24)) >>> 0) << 32n)).toString(16)}`;
    if (o === 0x85) return s ? `call ${imm + 1 < 0 ? "-" : "+"}${Math.abs(imm + 1)}` : { 0x93: "syscall create_program_address", 0xd5: "syscall get_clock", 0xa2: "syscall invoke_signed" }[m[pc + 7]]; if (o === 0x95) return "exit"; if (o === 5) return `ja ${off < 0 ? off : "+" + off}`;
    if (k === 7 || k === 4) return h === 8 ? `neg r${d}` : `${ALU[h]}${k === 7 ? "64" : "32"} r${d}, ${src}`; if (k === 5 || k === 6) return `${JMP[h]}${k === 6 ? "32" : ""} r${d}, ${src}, ${off < 0 ? off : "+" + off}`;
    return k === 1 ? `ldx${size} r${d}, ${at(s)}` : k === 2 ? `st${size} ${at(d)}, ${imm}` : `stx${size} ${at(d)}, r${s}`;
  }
  const routine = (pc) => { let l = 0, r = D.labels.length - 1; while (l < r) { const i = (l + r + 1) >> 1; if (D.labels[i][1] <= pc) l = i; else r = i - 1; } return D.labels[l][0]; };
  const clock = () => +$("clock").value, sbpf = () => board.mem[0] | (board.mem[1] << 8), ended = () => board.cpu.halt !== 0;
  const span = (s) => s < 0.01 ? (s * 1000).toFixed(2) + " ms" : s < 1 ? (s * 1000).toFixed(0) + " ms" : s.toFixed(2) + " s";

  function reset() {
    stop(); now = calls[+$("call").value]; board = new Board(rom, code[now.so]).load(now.call); count = 0; trace = []; debt = 0; heat.fill(0); seen.set(board.mem.subarray(0, 0x8000)); used.fill(0); for (let p = 0x1e; p < board.loaded; p++) used[p] = 1;
    board.cpu.run(1e9, D.loop); note(); const whole = new Board(rom, code[now.so]).load(now.call); whole.run(); now.total = whole.result; $("text").textContent = now.text; $("verdict").textContent = "It appears here when the call has finished."; $("verdict").className = "soft"; $("result").hidden = true; $("run").textContent = "Run"; $("run").disabled = $("step").disabled = false; draw();
  }
  const used = new Uint8Array(128);
  function note() { const pc = sbpf(); trace.push(pc); if (trace.length > 8) trace.shift(); }
  /** Runs for about so many cycles, and notes each Solana instruction on the way. */
  function go(cycles) { const cpu = board.cpu, end = cpu.cycles + cycles; while (!cpu.halt && cpu.cycles < end) { cpu.run(Math.max(1, end - cpu.cycles), D.loop); if (cpu.pc === D.loop && !cpu.halt) { count++; note(); } } if (cpu.halt && !board.over) { board.over = true; if (board.result.status !== 3) count++; } return cpu.cycles - end; }
  function draw() {
    const m = board.mem, c = board.cpu, r = board.result; $("time").textContent = span(c.cycles / clock()); $("cycles").textContent = many(c.cycles); $("count").textContent = many(count);
    const budget = now.call.budget, units = ended() ? r.used : ((m[2] | (m[3] << 8) | (m[4] << 16)) + budget + 1) % 0x1000000; $("units").textContent = many(units); $("bar").style.width = (ended() ? 100 : Math.min(100, 100 * c.cycles / now.total.cycles)) + "%";
    $("state").textContent = ended() ? "Finished." : `${running ? "Running" : "Waiting"}${running && $("speed").value === "slow" ? `, ${many(Math.round(slow))} times slower than the board` : ""}. In real time this call takes ${span(now.total.cycles / clock())}.`;
    $("trace").innerHTML = trace.map((pc, i) => `<span class="${i === trace.length - 1 ? "now" : ""}">${String((pc - 0x8000) / 8).padStart(5)}  ${words(pc)}</span>`).join("\n");
    $("regs").innerHTML = Array.from({ length: 11 }, (_, i) => `<span>r${i}</span><b>${board.reg(i).toString(16).padStart(16, "0")}</b>`).join("");
    const f = c.p; $("chip").textContent = `A ${hex(c.a, 2)}   X ${hex(c.x, 2)}   Y ${hex(c.y, 2)}   SP ${hex(c.s, 2)}\nPC ${hex(c.pc, 4)}   flags ${"NV-BDIZC".split("").map((l, i) => (i > 1 && i < 4 ? "" : f & (128 >> i) ? l : l.toLowerCase())).join("")}\n${c.halt ? "stopped" : "in " + routine(c.pc)}`;
    for (let i = 0; i < 0x8000; i++) { const v = m[i]; if (v !== seen[i]) { seen[i] = v; heat[i] = 255; used[i >> 8] = 1; } const h = heat[i], on = used[i >> 8] && (i < 0x1e00 || v) ? 1 : 0, o = i * 4, b = on ? [63, 143, 125] : [21, 24, 29]; img.data[o] = b[0] + ((255 - b[0]) * h) / 255; img.data[o + 1] = b[1] + ((209 - b[1]) * h) / 255; img.data[o + 2] = b[2] + ((102 - b[2]) * h) / 255; img.data[o + 3] = 255; if (h) heat[i] = h > 6 ? h - 6 : 0; }
    ctx.putImageData(img, 0, 0);
  }
  const answer = (err) => err ? `refused: ${err}` : "accepted";
  function finish() {
    stop(); $("run").disabled = $("step").disabled = true; const r = board.result, s = now.solana, rows = [["", "On the 6502", "On Solana's engine"]]; let same = true; const put = (w, a, b, eq = a === b) => { rows.push([w, a, b]); same &&= eq; };
    if (s.stops) { put("Answer", r.status === 14 ? "stops: the program calls another program" : r.how, "goes on with the other program", r.status === 14); put("Compute units up to there", many(r.used), many(s.used)); }
    else {
      put("Answer", r.status === 1 ? answer(Board.says(r.r0)) : r.how, answer(s.err)); put("Compute units", many(r.used), many(s.used)); const text = (b, a) => { const d = [...a.data].filter((x, i) => x !== b.data[i]).length, l = a.lamports - b.lamports; return [l ? `${l > 0n ? "+" : "-"}${many(l < 0n ? -l : l)} lamports` : "", d ? `${d} bytes of data changed` : ""].filter(Boolean).join(", ") || "unchanged"; };
      if (s.after) board.accounts().forEach((a, i) => { const t = s.after[i]; if (!a || !t) return; const w = { lamports: BigInt(t.lamports), data: raw(t.data), owner: raw(t.owner) }, eq = a.lamports === w.lamports && a.data.length === w.data.length && a.data.every((x, k) => x === w.data[k]) && a.owner.every((x, k) => x === w.owner[k]), before = now.call.accounts[i]; put("Account: " + now.names[i], text(before, a), text(before, w), eq); });
      else put("Accounts", "unchanged, because the call is refused", "unchanged, because the call is refused");
    }
    rows.push(["Time", ["380 kHz", "1 MHz", "14 MHz"].map((n, i) => `${span(r.cycles / [380e3, 1e6, 14e6][i])} at ${n}`).join(", "), "not measured here"]); $("verdict").textContent = s.stops ? (same ? "The same up to the call of the other program." : "Different.") : same ? "The same result." : "Different."; $("verdict").className = same ? "yes" : "no";
    $("result").replaceChildren(...rows.map((x, i) => { const tr = document.createElement("tr"); x.forEach((v) => { const td = document.createElement(i ? "td" : "th"); td.textContent = v; tr.append(td); }); return tr; })); $("result").hidden = false; draw();
  }
  function stop() { if (running) cancelAnimationFrame(running); running = 0; }
  function frame(t) {
    const dt = Math.min(0.1, (t - last) / 1000); last = t; slow = $("speed").value === "slow" ? Math.max(1, (10 * clock()) / now.total.cycles) : 1; debt += dt * clock() / slow; if (debt >= 1) debt = -go(debt);
    if (ended()) { finish(); return; } running = requestAnimationFrame(frame); draw();
  }
  $("run").onclick = () => { if (running) { stop(); $("run").textContent = "Go on"; draw(); return; } if ($("speed").value === "end") { go(1e12); finish(); return; } $("run").textContent = "Pause"; last = performance.now(); running = requestAnimationFrame(frame); };
  $("step").onclick = () => { if (running) { stop(); $("run").textContent = "Go on"; } const c = count; while (!ended() && count === c) go(1); if (ended()) finish(); else draw(); };
  $("reset").onclick = reset; $("call").onchange = reset; $("clock").onchange = draw; reset();
})();
