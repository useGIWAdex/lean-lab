// The board round the chip: 32 KiB of RAM, 32 KiB of ROM, and what Solana's runtime does before and after a program runs: it writes the
// call (accounts and data) into memory in Solana's own layout, and it reads the answer. This part is JavaScript, not 6502 code.
(() => {
  "use strict";
  const GROW = 10240, POOL = 0x1e, POOLEND = 0x7f, PTINPUT = 0x700, REGION = 0xbe0;
  const le = (v, n) => { const b = new Uint8Array(n); v = BigInt.asUintN(8 * n, BigInt(v)); for (let i = 0; i < n; i++) { b[i] = Number(v & 255n); v >>= 8n; } return b; };
  const num = (b, at, n) => { let v = 0n; for (let i = n - 1; i >= 0; i--) v = (v << 8n) | BigInt(b[at + i]); return v; };

  /** The input of a program, as Solana writes it (ABI v1). `at` tells where each account is. */
  function input(call) {
    const parts = [], at = []; let n = 0; const put = (b) => { parts.push([n, b]); n += b.length; };
    put(le(call.accounts.length, 8));
    for (const a of call.accounts) {
      if (a.dup !== undefined) { at.push(null); put(Uint8Array.of(a.dup, 0, 0, 0, 0, 0, 0, 0)); continue; }
      at.push(n); put(Uint8Array.of(255, a.signer, a.writable, a.exec, 0, 0, 0, 0)); put(a.key); put(a.owner); put(le(a.lamports, 8)); put(le(a.data.length, 8)); put(a.data);
      n += GROW + ((8 - (a.data.length & 7)) & 7); put(le(-1, 8));
    }
    put(le(call.data.length, 8)); const data = n; put(call.data); put(call.program);
    const bytes = new Uint8Array(n); for (const [o, b] of parts) bytes.set(b, o);
    return { bytes, at, data };
  }

  /** The bytecode in a v3 program file: one segment, and it is at 120. */
  function text(so) { const d = new DataView(so.buffer, so.byteOffset), at = Number(d.getBigUint64(32, true)); return so.subarray(Number(d.getBigUint64(at + 8, true)), Number(d.getBigUint64(at + 8, true) + d.getBigUint64(at + 32, true))); }

  class Board {
    /** rom: the interpreter ($D800-$FFFF); code: the sBPF bytecode. */
    constructor(rom, code) {
      if (code.length > 0x57f0) throw new Error("the program does not fit into the ROM: " + code.length);
      this.mem = new Uint8Array(0x10000); this.mem.set(rom, 0xd800); this.mem.set(code, 0x8000); this.mem[0xd7fe] = code.length & 255; this.mem[0xd7ff] = code.length >> 8; this.cpu = new W65C02(this.mem, 0x8000);
    }
    /** Writes the call into RAM. Only pages with something in them take space: the 10 KiB of zeros behind each account do not. */
    load(call) {
      const m = this.mem; for (let i = 0; i < 0x8000; i++) m[i] = (i * 151 + 7) >> 3; // memory is never empty when the power comes on
      const inp = (this.input = input(call)), b = inp.bytes, pages = Math.ceil(b.length / 256); let free = POOL;
      if (pages > 1024) throw new Error("the input is too large for the page table");
      m.fill(1, PTINPUT, PTINPUT + 1024);
      for (let p = 0; p < pages; p++) {
        const part = b.subarray(p * 256, p * 256 + 256), last = p === pages - 1 && part.length < 256;
        if (!last && !part.some((x) => x)) { m[PTINPUT + p] = 0; continue; }
        if (free >= POOLEND) throw new Error("the accounts do not fit into the RAM");
        m.set(part, free * 256); m[PTINPUT + p] = last ? 2 : free; if (last) { m[0xbd3] = part.length; m[0xbd4] = free; } free++;
      }
      m[0xbd5] = this.loaded = free; m.set(le(call.budget, 3), 0xbd0); m.set(le(inp.data, 3), 0xbd8); m.set(call.clock, 0xb80); this.cpu.reset(); return this;
    }
    run(limit = Infinity) { return this.cpu.run(limit); }
    reg(r) { let v = 0n; for (let k = 7; k >= 0; k--) v = (v << 8n) | BigInt(this.mem[0x80 + 16 * k + r]); return v; }
    /** What the program would read at an sBPF address, or null if nothing is there. */
    peek(a) {
      const m = this.mem, reg = Number(a >> 32n), o = Number(a & 0xffffffffn); if (reg < 2 || reg > 4 || o >= [0x40000, 0x8000, this.input.bytes.length][reg - 2]) return null;
      const t = m[REGION + reg * 4 + (o >> 16)]; if (!t) return 0; let p = m[t * 256 + ((o >> 8) & 255)]; if (p === 2) p = m[0xbd4]; return p ? m[p * 256 + (o & 255)] : 0;
    }
    bytes(a, n) { const b = new Uint8Array(n); for (let i = 0; i < n; i++) b[i] = this.peek(a + BigInt(i)); return b; }
    /** How it ended. */
    get result() { const m = this.mem; return { how: Board.ENDS[m[0x20]], status: m[0x20], r0: this.reg(0), used: m[0x21] | (m[0x22] << 8) | (m[0x23] << 16), pages: m[0x10] - POOL, cycles: this.cpu.cycles }; }
    /** The accounts as the program left them. */
    accounts() { return this.input.at.map((o) => { if (o === null) return null; const a = 0x400000000n + BigInt(o), h = this.bytes(a, 88), len = Number(num(h, 80, 8)); return { lamports: num(h, 72, 8), owner: h.slice(40, 72), data: len <= GROW * 2 ? this.bytes(a + 88n, len) : null }; }); }
  }
  Board.ENDS = ["still running", "returned", "access violation", "budget exceeded", "divide by zero", "ran past the end", "unsupported instruction", "calls too deep", "call outside the program", "unaligned pointer", "invalid pointer", "bad seeds", "invalid length", "the board is full", "calls another program"];
  Board.input = input; Board.text = text; Board.le = le; Board.num = num;
  // What a program's answer means: Solana's list of errors, as its log says them.
  const SAYS = { 2: "invalid program argument", 3: "invalid instruction data", 4: "invalid account data for instruction", 5: "account data too small for instruction", 6: "insufficient funds for instruction",
    7: "incorrect program id for instruction", 8: "missing required signature for instruction", 9: "instruction requires an uninitialized account", 10: "instruction requires an initialized account",
    11: "insufficient account keys for instruction", 18: "Provided owner is not allowed", 24: "Program arithmetic overflowed" };
  Board.says = (r0) => r0 === 0n ? null : r0 >> 32n === 0n ? "custom program error: 0x" + r0.toString(16) : (r0 & 0xffffffffn) === 0n && SAYS[r0 >> 32n] || "program returned invalid error code";
  globalThis.Board = Board;
})();
