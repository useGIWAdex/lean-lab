// A small 65C02 assembler, so that the repo needs nothing but node. It takes a subset of ca65's language; CI checks that ca65 makes the same bytes.
import "../chip/w65c02.js";
const MODES = { imp: 1, acc: 1, imm: 2, zp: 2, zpx: 2, zpy: 2, abs: 3, abx: 3, aby: 3, izp: 2, izx: 2, izy: 2, ind: 3, iax: 3, rel: 2, zpr: 3 };
const ops = {}; // ops.lda.imm = 0xa9
W65C02.table.forEach(([nm, md], i) => { let n = nm; if (n === "nop" && i !== 0xea) return; if (n === "biti") n = "bit"; if (n === "ina" || n === "dea") n = n === "ina" ? "inc" : "dec"; if (/^(asl|lsr|rol|ror)a$/.test(n)) n = n.slice(0, 3); if (/^bb[rs]/.test(n)) md = "zpr"; (ops[n] ||= {})[md] = i; });

export function assemble(src, file = "asm") {
  const fail = (l, m) => { throw new Error(`${file}:${l.n}: ${m}\n    ${l.s}`); };
  const clean = (s) => { let q = false; for (let i = 0; i < s.length; i++) { if (s[i] === '"') q = !q; if (s[i] === ";" && !q) return s.slice(0, i); } return s; };
  // macros, repeats and conditions first: afterwards there are only labels, constants, data and instructions
  const macros = {}, con = new Map(); let uniq = 0; const flat = [];
  const evalx = (e, get) => {
    let i = 0; const ws = () => { while (/\s/.test(e[i] || "")) i++; };
    const prim = () => { ws(); let m; const r = e.slice(i);
      if (r[0] === "(") { i++; const v = or(); ws(); if (e[i++] !== ")") throw new Error("missing )"); return v; } if (r[0] === "<") { i++; return prim() & 255; } if (r[0] === ">") { i++; return (prim() >> 8) & 255; } if (r[0] === "-") { i++; return -prim(); } if (r[0] === "~") { i++; return ~prim(); }
      if ((m = /^\$([0-9a-fA-F]+)/.exec(r))) { i += m[0].length; return parseInt(m[1], 16); } if ((m = /^%([01]+)/.exec(r))) { i += m[0].length; return parseInt(m[1], 2); } if ((m = /^\d+/.exec(r))) { i += m[0].length; return +m[0]; }
      if (r[0] === "*") { i++; return get("*"); } if ((m = /^@?[A-Za-z_]\w*/.exec(r))) { i += m[0].length; return get(m[0]); } throw new Error("what is " + r); };
    const bin = (next, t) => () => { let v = next(); for (;;) { ws(); const k = Object.keys(t).find((o) => e.startsWith(o, i)); if (!k) return v; i += k.length; v = t[k](v, next()); } };
    const mul = bin(prim, { "*": (a, b) => a * b, "/": (a, b) => Math.trunc(a / b), ".mod": (a, b) => a % b, "&": (a, b) => a & b, "^": (a, b) => a ^ b, "<<": (a, b) => a << b, ">>": (a, b) => a >> b });
    const sum = bin(mul, { "+": (a, b) => a + b, "-": (a, b) => a - b, "|": (a, b) => a | b }), or = bin(sum, { "=": (a, b) => +(a === b), "<": (a, b) => +(a < b), ">": (a, b) => +(a > b) });
    const v = or(); ws(); if (i < e.length) throw new Error("left over: " + e.slice(i)); return v; };
  const known = (e, l) => { try { return evalx(e, (n) => { if (con.has(n)) return con.get(n); throw new Error("not known here: " + n); }); } catch (x) { fail(l, x.message); } };
  const expand = (ls, depth = 0) => {
    for (let i = 0; i < ls.length; i++) {
      const l = ls[i]; let s = clean(l.s).trim(), m; if (!s) continue; if ((m = /^(@?\w+:)\s*(\S.*)$/.exec(s))) { flat.push({ ...l, s: m[1] }); s = m[2]; } if (depth > 20) fail(l, "too deep");
      const block = (open, close) => { let d = 1, j = i + 1; for (; j < ls.length; j++) { const t = clean(ls[j].s).trim(); if (open.test(t)) d++; else if (close.test(t) && !--d) break; } if (j === ls.length) fail(l, "no end"); const b = ls.slice(i + 1, j); i = j; return b; };
      if ((m = /^\.macro\s+(\w+)\s*(.*)$/.exec(s))) { macros[m[1]] = { args: m[2].split(",").map((x) => x.trim()).filter(Boolean), body: block(/^\.macro\b/, /^\.endmacro$/) }; continue; }
      if ((m = /^\.repeat\s+([^,]+)(?:,\s*(\w+))?$/.exec(s))) { const b = block(/^\.repeat\b/, /^\.endrepeat$/), n = known(m[1], l); for (let k = 0; k < n; k++) expand(b.map((x) => ({ ...x, s: m[2] ? x.s.replace(new RegExp(`\\b${m[2]}\\b`, "g"), String(k)) : x.s })), depth + 1); continue; }
      if ((m = /^\.if\s+(.*)$/.exec(s))) { const b = block(/^\.if\b/, /^\.endif$/); let d = 0, e = b.findIndex((x) => { const t = clean(x.s).trim(); if (/^\.if\b/.test(t)) d++; if (/^\.endif$/.test(t)) d--; return !d && t === ".else"; }); if (e < 0) e = b.length; expand(known(m[1], l) ? b.slice(0, e) : b.slice(e + 1), depth + 1); continue; }
      if ((m = /^(\w+)\s*=\s*(.*)$/.exec(s))) { if (con.has(m[1])) fail(l, "twice: " + m[1]); con.set(m[1], known(m[2], l)); continue; }
      const c = /^(\w+)\b\s*(.*)$/.exec(s);
      if (c && macros[c[1]]) { const M = macros[c[1]], a = c[2] ? c[2].split(",").map((x) => x.trim()) : [], u = ++uniq; let locals = []; const b = M.body.filter((x) => { const q = /^\s*\.local\s+(.*)$/.exec(clean(x.s)); if (q) locals.push(...q[1].split(",").map((y) => y.trim())); return !q; });
        expand(b.map((x) => { let t = x.s; M.args.forEach((p, k) => { t = t.replace(new RegExp(`\\b${p}\\b`, "g"), a[k] ?? ""); }); locals.forEach((p) => { t = t.replace(new RegExp(`\\b${p}\\b`, "g"), `L${u}_${p}`); }); return { ...l, s: t }; }), depth + 1); continue; }
      flat.push({ ...l, s });
    }
  };
  expand(src.split("\n").map((s, i) => ({ s, n: i + 1 })));
  // two passes: sizes, then bytes. An operand is in the zero page only when it is a constant below 256.
  const labels = new Map(); let out, pc, scope, org = null; const lines = [];
  for (const pass of [1, 2]) {
    out = []; pc = 0; scope = "";
    const get = (l) => (n) => { if (n === "*") return pc; if (con.has(n)) return con.get(n); const k = n[0] === "@" ? scope + n : n; if (labels.has(k)) return labels.get(k); if (pass === 1) return 0xffff; fail(l, "unknown: " + n); };
    const val = (e, l) => { try { return evalx(e, get(l)); } catch (x) { fail(l, x.message); } };
    const constant = (e) => { try { return evalx(e, (n) => { if (con.has(n)) return con.get(n); throw 0; }); } catch { return null; } };
    for (const l of flat) {
      let s = clean(l.s).trim(), m;
      if ((m = /^(@?\w+):\s*(.*)$/.exec(s)) && !/^a:/.test(s)) { const k = m[1][0] === "@" ? scope + m[1] : (scope = m[1]); if (pass === 1) { if (labels.has(k)) fail(l, "twice: " + k); labels.set(k, pc); } else if (labels.get(k) !== pc) fail(l, "moved: " + k); s = m[2]; if (!s) continue; }
      const put = (...b) => { for (const x of b) out.push(x & 255); pc += b.length; };
      if (s[0] === ".") {
        const [, d, r] = /^\.(\w+)\s*(.*)$/.exec(s);
        if (d === "org") { pc = val(r, l); org ??= pc; if (out.length && pc !== org + out.length) fail(l, "one piece only"); } else if (d === "byte") r.split(",").forEach((e) => put(val(e, l))); else if (d === "word") r.split(",").forEach((e) => { const v = val(e, l); put(v, v >> 8); });
        else if (d === "res") { const [n, v] = r.split(",").map((e) => val(e, l)); for (let i = 0; i < n; i++) put(v || 0); } else if (d !== "setcpu") fail(l, "unknown ." + d); continue; }
      const q = /^(\w+)\s*(.*)$/.exec(s), o = q && ops[q[1].toLowerCase()]; if (!o) fail(l, "no such instruction"); let r = q[2].trim(), md, e = null, far = false;
      if (!r) md = o.imp !== undefined ? "imp" : "acc"; else if (/^a$/i.test(r)) md = "acc"; else if (o.rel !== undefined) { md = "rel"; e = r; } else if (o.zpr !== undefined) md = "zpr"; else if (r[0] === "#") { md = "imm"; e = r.slice(1); }
      else if ((m = /^\((.*),\s*x\)$/i.exec(r))) { md = o.iax !== undefined ? "iax" : "izx"; e = m[1]; } else if ((m = /^\(([^()]*)\),\s*y$/i.exec(r))) { md = "izy"; e = m[1]; } else if (/^\([^()]*\)$/.test(r)) { md = o.ind !== undefined ? "ind" : "izp"; e = r.slice(1, -1); }
      else { if ((m = /^a:(.*)$/.exec(r))) { far = true; r = m[1]; } let ix = ""; if ((m = /^(.*),\s*([xy])$/i.exec(r))) { ix = m[2].toLowerCase(); r = m[1]; } e = r; const z = constant(e), zm = "zp" + ix; md = !far && z !== null && z >= 0 && z < 256 && o[zm] !== undefined ? zm : ix ? "ab" + ix : "abs"; }
      const code = o[md]; if (code === undefined) fail(l, "not in this way: " + md); if (pass === 2) lines.push([pc, l.n]);
      if (MODES[md] === 1) put(code);
      else if (md === "rel") { const to = val(e, l), d = to - pc - 2; if (pass === 2 && (d < -128 || d > 127)) fail(l, `too far: ${d}`); put(code, d); }
      else if (md === "zpr") { const [z, t] = r.split(","), d = val(t, l) - pc - 3; if (pass === 2 && (d < -128 || d > 127)) fail(l, `too far: ${d}`); put(code, val(z, l), d); }
      else { const v = val(e, l); if (MODES[md] === 2) { if (pass === 2 && (v < -128 || v > 255)) fail(l, "more than a byte"); put(code, v); } else put(code, v, v >> 8); }
    }
  }
  return { org, bytes: Uint8Array.from(out), labels, constants: con, lines };
}
