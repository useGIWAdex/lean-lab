// A W65C02S in plain JavaScript: every opcode of the WDC chip with its cycles, for node and for the browser.
// It is exact to the instruction: after each one the registers, the memory and the cycle count are those of the chip. It has no pins, and the
// extra reads that the real chip makes inside an instruction are counted but not performed.
(() => {
  "use strict";
  // How each addressing mode finds its address `a`. `x` adds the cycle for a crossed page where the chip needs one.
  const W = "m[pc]|m[pc+1&65535]<<8", mode = {
    imp: "", acc: "",
    imm: "a=pc;pc=pc+1&65535;",
    zp: "a=m[pc];pc=pc+1&65535;", zpx: "a=m[pc]+X&255;pc=pc+1&65535;", zpy: "a=m[pc]+Y&255;pc=pc+1&65535;",
    abs: `a=${W};pc=pc+2&65535;`,
    abx: `b=${W};pc=pc+2&65535;a=b+X&65535;`, aby: `b=${W};pc=pc+2&65535;a=b+Y&65535;`,
    izp: "a=m[pc];pc=pc+1&65535;a=m[a]|m[a+1&255]<<8;",
    izx: "a=m[pc]+X&255;pc=pc+1&65535;a=m[a]|m[a+1&255]<<8;",
    izy: "a=m[pc];pc=pc+1&65535;b=m[a]|m[a+1&255]<<8;a=b+Y&65535;",
    ind: `a=${W};a=m[a]|m[a+1&65535]<<8;`, iax: `a=(${W})+X&65535;a=m[a]|m[a+1&65535]<<8;`, rel: "",
  };
  const put = (v) => `if(a<rom)m[a]=${v};else bad++;`;
  const add = (v) => `t=${v};if(d){cyc++;b=(A&15)+(t&15)+c;if(b>9)b=(b+6&15)+16;b+=(A&240)+(t&240);V=(~(A^t)&(A^b)&128)>>7;if(b>159)b+=96;c=b>255?1:0;A=b&255;n=z=A;}else{b=A+t+c;V=(~(A^t)&(A^b)&128)>>7;c=b>>8;A=b&255;n=z=A;}`;
  const sub = `t=m[a];if(d){cyc++;u=(A&15)-(t&15)+c-1;b=A-t+c-1;V=((A^t)&(A^b)&128)>>7;c=b>=0?1:0;if(b<0)b-=96;if(u<0)b-=6;A=b&255;n=z=A;}else{t^=255;b=A+t+c;V=(~(A^t)&(A^b)&128)>>7;c=b>>8;A=b&255;n=z=A;}`;
  const cmp = (r) => `t=m[a];c=${r}>=t?1:0;n=z=${r}-t&255;`, go = (when) => `if(${when}){t=m[pc]<<24>>24;pc=pc+1&65535;b=pc+t&65535;cyc+=(b^pc)&65280?2:1;pc=b;}else pc=pc+1&65535;`;
  const P = "(n&128|V<<6|48|d<<3|I<<2|(z===0?2:0)|c)", unP = "n=t&128;V=t>>6&1;d=t>>3&1;I=t>>2&1;z=t&2?0:1;c=t&1;", push = (v) => `m[256+S]=${v};S=S-1&255;`, pull = "S=S+1&255;t=m[256+S];";
  const rmw = (f) => `t=m[a];${f}${put("t")}`, onA = (f) => `t=A;${f}A=t;`, sh = { asl: "c=t>>7;t=t<<1&255;n=z=t;", lsr: "c=t&1;t>>=1;n=z=t;", rol: "b=c;c=t>>7;t=t<<1&255|b;n=z=t;", ror: "b=c;c=t&1;t=t>>1|b<<7;n=z=t;" };
  const op = {
    lda: "A=n=z=m[a];", ldx: "X=n=z=m[a];", ldy: "Y=n=z=m[a];", sta: put("A"), stx: put("X"), sty: put("Y"), stz: put("0"),
    adc: add("m[a]"), sbc: sub, and: "A&=m[a];n=z=A;", ora: "A|=m[a];n=z=A;", eor: "A^=m[a];n=z=A;", cmp: cmp("A"), cpx: cmp("X"), cpy: cmp("Y"),
    bit: "t=m[a];n=t;V=t>>6&1;z=t&A;", biti: "z=m[a]&A;", trb: "t=m[a];z=t&A;" + put("t&~A"), tsb: "t=m[a];z=t&A;" + put("t|A"),
    inc: rmw("t=t+1&255;n=z=t;"), dec: rmw("t=t-1&255;n=z=t;"), ina: "A=n=z=A+1&255;", dea: "A=n=z=A-1&255;",
    inx: "X=n=z=X+1&255;", iny: "Y=n=z=Y+1&255;", dex: "X=n=z=X-1&255;", dey: "Y=n=z=Y-1&255;",
    tax: "X=n=z=A;", tay: "Y=n=z=A;", txa: "A=n=z=X;", tya: "A=n=z=Y;", tsx: "X=n=z=S;", txs: "S=X;",
    clc: "c=0;", sec: "c=1;", cld: "d=0;", sed: "d=1;", cli: "I=0;", sei: "I=1;", clv: "V=0;", nop: "",
    pha: push("A"), phx: push("X"), phy: push("Y"), php: push(P), pla: pull + "A=n=z=t;", plx: pull + "X=n=z=t;", ply: pull + "Y=n=z=t;", plp: pull + unP,
    jmp: "pc=a;", jsr: "t=pc-1&65535;" + push("t>>8") + push("t&255") + "pc=a;", rts: pull + "b=t;" + pull + "pc=(b|t<<8)+1&65535;",
    brk: "t=pc+1&65535;" + push("t>>8") + push("t&255") + push(P) + "I=1;d=0;pc=m[65534]|m[65535]<<8;", rti: pull + unP + pull + "b=t;" + pull + "pc=b|t<<8;",
    bpl: go("!(n&128)"), bmi: go("n&128"), bvc: go("!V"), bvs: go("V"), bcc: go("!c"), bcs: go("c"), bne: go("z!==0"), beq: go("z===0"), bra: go("true"),
    stp: "halt=1;break run;", wai: "halt=2;break run;",
  };
  for (const k in sh) { op[k] = rmw(sh[k]); op[k + "a"] = onA(sh[k]); }
  // opcode: [name, mode, cycles, 1 if a crossed page costs one more]
  const T = new Array(256), row = (s) => s.trim().split(/\s+/).forEach((e) => { const [h, nm, md, cy, x] = e.split(":"); T[parseInt(h, 16)] = [nm, md, +cy, +(x || 0)]; });
  row(`00:brk:imp:7 01:ora:izx:6 04:tsb:zp:5 05:ora:zp:3 06:asl:zp:5 08:php:imp:3 09:ora:imm:2 0a:asla:acc:2 0c:tsb:abs:6 0d:ora:abs:4 0e:asl:abs:6
    10:bpl:rel:2 11:ora:izy:5:1 12:ora:izp:5 14:trb:zp:5 15:ora:zpx:4 16:asl:zpx:6 18:clc:imp:2 19:ora:aby:4:1 1a:ina:acc:2 1c:trb:abs:6 1d:ora:abx:4:1 1e:asl:abx:6:1
    20:jsr:abs:6 21:and:izx:6 24:bit:zp:3 25:and:zp:3 26:rol:zp:5 28:plp:imp:4 29:and:imm:2 2a:rola:acc:2 2c:bit:abs:4 2d:and:abs:4 2e:rol:abs:6
    30:bmi:rel:2 31:and:izy:5:1 32:and:izp:5 34:bit:zpx:4 35:and:zpx:4 36:rol:zpx:6 38:sec:imp:2 39:and:aby:4:1 3a:dea:acc:2 3c:bit:abx:4:1 3d:and:abx:4:1 3e:rol:abx:6:1
    40:rti:imp:6 41:eor:izx:6 45:eor:zp:3 46:lsr:zp:5 48:pha:imp:3 49:eor:imm:2 4a:lsra:acc:2 4c:jmp:abs:3 4d:eor:abs:4 4e:lsr:abs:6
    50:bvc:rel:2 51:eor:izy:5:1 52:eor:izp:5 55:eor:zpx:4 56:lsr:zpx:6 58:cli:imp:2 59:eor:aby:4:1 5a:phy:imp:3 5d:eor:abx:4:1 5e:lsr:abx:6:1
    60:rts:imp:6 61:adc:izx:6 64:stz:zp:3 65:adc:zp:3 66:ror:zp:5 68:pla:imp:4 69:adc:imm:2 6a:rora:acc:2 6c:jmp:ind:6 6d:adc:abs:4 6e:ror:abs:6
    70:bvs:rel:2 71:adc:izy:5:1 72:adc:izp:5 74:stz:zpx:4 75:adc:zpx:4 76:ror:zpx:6 78:sei:imp:2 79:adc:aby:4:1 7a:ply:imp:4 7c:jmp:iax:6 7d:adc:abx:4:1 7e:ror:abx:6:1
    80:bra:rel:2 81:sta:izx:6 84:sty:zp:3 85:sta:zp:3 86:stx:zp:3 88:dey:imp:2 89:biti:imm:2 8a:txa:imp:2 8c:sty:abs:4 8d:sta:abs:4 8e:stx:abs:4
    90:bcc:rel:2 91:sta:izy:6 92:sta:izp:5 94:sty:zpx:4 95:sta:zpx:4 96:stx:zpy:4 98:tya:imp:2 99:sta:aby:5 9a:txs:imp:2 9c:stz:abs:4 9d:sta:abx:5 9e:stz:abx:5
    a0:ldy:imm:2 a1:lda:izx:6 a2:ldx:imm:2 a4:ldy:zp:3 a5:lda:zp:3 a6:ldx:zp:3 a8:tay:imp:2 a9:lda:imm:2 aa:tax:imp:2 ac:ldy:abs:4 ad:lda:abs:4 ae:ldx:abs:4
    b0:bcs:rel:2 b1:lda:izy:5:1 b2:lda:izp:5 b4:ldy:zpx:4 b5:lda:zpx:4 b6:ldx:zpy:4 b8:clv:imp:2 b9:lda:aby:4:1 ba:tsx:imp:2 bc:ldy:abx:4:1 bd:lda:abx:4:1 be:ldx:aby:4:1
    c0:cpy:imm:2 c1:cmp:izx:6 c4:cpy:zp:3 c5:cmp:zp:3 c6:dec:zp:5 c8:iny:imp:2 c9:cmp:imm:2 ca:dex:imp:2 cb:wai:imp:3 cc:cpy:abs:4 cd:cmp:abs:4 ce:dec:abs:6
    d0:bne:rel:2 d1:cmp:izy:5:1 d2:cmp:izp:5 d5:cmp:zpx:4 d6:dec:zpx:6 d8:cld:imp:2 d9:cmp:aby:4:1 da:phx:imp:3 db:stp:imp:3 dd:cmp:abx:4:1 de:dec:abx:7
    e0:cpx:imm:2 e1:sbc:izx:6 e4:cpx:zp:3 e5:sbc:zp:3 e6:inc:zp:5 e8:inx:imp:2 e9:sbc:imm:2 ea:nop:imp:2 ec:cpx:abs:4 ed:sbc:abs:4 ee:inc:abs:6
    f0:beq:rel:2 f1:sbc:izy:5:1 f2:sbc:izp:5 f5:sbc:zpx:4 f6:inc:zpx:6 f8:sed:imp:2 f9:sbc:aby:4:1 fa:plx:imp:4 fd:sbc:abx:4:1 fe:inc:abx:7
    44:nop:zp:3 54:nop:zpx:4 d4:nop:zpx:4 f4:nop:zpx:4 5c:nop:abs:8 dc:nop:abs:4 fc:nop:abs:4`);
  for (let i = 0; i < 8; i++) { T[i * 16 + 7] = ["rmb" + i, "zp", 5, 0]; op["rmb" + i] = put(`m[a]&${255 ^ (1 << i)}`); T[i * 16 + 0x87] = ["smb" + i, "zp", 5, 0]; op["smb" + i] = put(`m[a]|${1 << i}`);
    T[i * 16 + 15] = ["bbr" + i, "zp", 5, 0]; op["bbr" + i] = "t=m[a];" + go(`!(t&${1 << i})`); T[i * 16 + 0x8f] = ["bbs" + i, "zp", 5, 0]; op["bbs" + i] = "t=m[a];" + go(`t&${1 << i}`); }
  for (let i = 0; i < 256; i++) T[i] ||= (i & 15) === 2 ? ["nop", "imm", 2, 0] : ["nop", "imp", 1, 0]; // the unused ones: no operation
  const body = T.map(([nm, md, cy, x], i) => `case ${i}:cyc+=${cy};${mode[md]}${x ? "if((a^b)&65280)cyc++;" : ""}${op[nm]}break;`).join("\n");
  const make = new Function(`return function(s,limit,stop){const m=s.mem,rom=s.rom;let A=s.a,X=s.x,Y=s.y,S=s.s,pc=s.pc,n=s.n,z=s.z,c=s.c,V=s.v,d=s.d,I=s.i,cyc=0,halt=0,bad=0,a=0,b=0,t=0,u=0;
    run:do{const o=m[pc];pc=pc+1&65535;switch(o){${body}}}while(cyc<limit&&pc!==stop);
    s.a=A;s.x=X;s.y=Y;s.s=S;s.pc=pc;s.n=n;s.z=z;s.c=c;s.v=V;s.d=d;s.i=I;s.cycles+=cyc;s.bad+=bad;s.halt=halt;return cyc;}`);
  class W65C02 {
    /** mem: 64 KiB; rom: writes at or above this address are refused and counted in `bad`. */
    constructor(mem, rom = 0x10000) { this.mem = mem; this.rom = rom; this.run_ = make(); this.reset(); }
    reset() { this.a = this.x = this.y = 0; this.s = 255; this.n = 0; this.z = 1; this.c = this.v = this.d = 0; this.i = 1; this.cycles = 7; this.halt = 0; this.bad = 0; this.pc = this.mem[0xfffc] | (this.mem[0xfffd] << 8); }
    /** Runs until `limit` cycles have passed, STP or WAI, or until the next instruction is at `stop`. At least one instruction. */
    run(limit, stop = -1) { return this.run_(this, limit, stop); }
    get p() { return (this.n & 128) | (this.v << 6) | 48 | (this.d << 3) | (this.i << 2) | (this.z === 0 ? 2 : 0) | this.c; }
  }
  W65C02.table = T; globalThis.W65C02 = W65C02;
})();
