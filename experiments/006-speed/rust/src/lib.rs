//! The launchpad of experiments/001-launchpad written by hand in Rust: the same accounts, the same checks, the same rules, the same order.
//! No framework. Raw pointers into the input, as fast as we can make it while it does the same work.
#![no_std]
#![no_main]
use solana_define_syscall::definitions::{sol_create_program_address, sol_invoke_signed_c};
type P = *mut u8;
const SUPPLY: u64 = 1_000_000_000_000_000;
const V0: u64 = 30_000_000_000;
const T0: u64 = 1_073_000_000_000_000;
const FLOOR: u64 = 73_000_000_000_000;
const TOKEN: [u64; 4] = [0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a];
const PAD: [u64; 4] = [0x621f9cafe0b4eb7c, 0x2cd186b683bc2db3, 0xd9d482e82e6ec593, 0x3f50c370854e737d];
const TAG: u32 = u32::from_le_bytes(*b"curv");
macro_rules! need { ($c:expr, $e:expr) => { if !($c) { return Err($e); } }; }
type R<T = ()> = Result<T, u64>;
#[inline(always)] unsafe fn r8(p: P, o: usize) -> u8 { *p.add(o) }
#[inline(always)] unsafe fn r32(p: P, o: usize) -> u32 { (p.add(o) as *const u32).read_unaligned() }
#[inline(always)] unsafe fn r64(p: P, o: usize) -> u64 { (p.add(o) as *const u64).read_unaligned() }
#[inline(always)] unsafe fn w64(p: P, o: usize, v: u64) { (p.add(o) as *mut u64).write_unaligned(v) }
#[inline(always)] unsafe fn same(a: P, b: P) -> bool { r64(a, 0) == r64(b, 0) && r64(a, 8) == r64(b, 8) && r64(a, 16) == r64(b, 16) && r64(a, 24) == r64(b, 24) }
#[inline(always)] unsafe fn is(a: P, w: [u64; 4]) -> bool { r64(a, 0) == w[0] && r64(a, 8) == w[1] && r64(a, 16) == w[2] && r64(a, 24) == w[3] }
#[inline(always)] unsafe fn copy(to: P, from: P) { let mut i = 0; while i < 32 { w64(to, i, r64(from, i)); i += 8 } }

/// one account of the input: marker, signer, writable, executable, 4 spare bytes, key, owner, lamports, data length, data
#[derive(Clone, Copy)] struct Acc(P);
impl Acc {
    #[inline(always)] unsafe fn next(self) -> Acc { if r8(self.0, 0) != 255 { Acc(self.0.add(8)) } else { Acc(self.0.add(88 + 10240 + 8 + ((self.len() as usize + 7) & !7))) } }
    #[inline(always)] unsafe fn once(self) -> R { need!(r8(self.0, 0) == 255, 1); Ok(()) }
    #[inline(always)] unsafe fn signer(self) -> bool { r8(self.0, 1) != 0 }
    #[inline(always)] unsafe fn writable(self) -> bool { r8(self.0, 2) != 0 }
    #[inline(always)] unsafe fn key(self) -> P { self.0.add(8) }
    #[inline(always)] unsafe fn owner(self) -> P { self.0.add(40) }
    #[inline(always)] unsafe fn lamports(self) -> u64 { r64(self.0, 72) }
    #[inline(always)] unsafe fn len(self) -> u64 { r64(self.0, 80) }
    #[inline(always)] unsafe fn data(self) -> P { self.0.add(88) }
}
#[repr(C)] struct Meta { key: P, writable: bool, signer: bool }
#[repr(C)] struct Info { key: P, lamports: P, len: u64, data: P, owner: P, rent: u64, signer: bool, writable: bool, exec: bool }
#[repr(C)] struct Ix { prog: P, metas: *const Meta, n: u64, data: *const u8, len: u64 }
#[repr(C)] struct Slice { at: *const u8, len: u64 }
#[inline(always)] unsafe fn info(a: Acc) -> Info { Info { key: a.key(), lamports: a.0.add(72), len: a.len(), data: a.data(), owner: a.owner(), rent: 0, signer: a.signer(), writable: a.writable(), exec: r8(a.0, 3) != 0 } }
#[inline(always)] unsafe fn transfer_checked(tok: Acc, from: Acc, mint: Acc, to: Acc, auth: Acc, n: u64, seeds: *const u8, ns: u64) -> R {
    let m = [Meta { key: from.key(), writable: true, signer: false }, Meta { key: mint.key(), writable: false, signer: false }, Meta { key: to.key(), writable: true, signer: false }, Meta { key: auth.key(), writable: false, signer: true }];
    let mut d = [0u8; 10]; d[0] = 12; w64(d.as_mut_ptr(), 1, n); d[9] = 6;
    let ix = Ix { prog: tok.key(), metas: m.as_ptr(), n: 4, data: d.as_ptr(), len: 10 };
    let i = [info(from), info(mint), info(to), info(auth)];
    need!(sol_invoke_signed_c(&ix as *const _ as *const u8, i.as_ptr() as *const u8, 4, seeds, ns) == 0, 2); Ok(())
}
#[inline(always)] fn mul_div(a: u64, b: u64, c: u64) -> R<u64> { let q = (a as u128 * b as u128).checked_div(c as u128).ok_or(3u64)?; need!(q >> 64 == 0, 3); Ok(q as u64) }
struct Quote { sol: u64, tok: u64, out: u64, creator: u64, pad: u64 }
#[inline(always)] unsafe fn require_curve(c: Acc, prog: P) -> R { c.once()?; need!(c.writable(), 4); need!(same(c.owner(), prog), 5); need!(c.len() == 136, 4); need!(r8(c.data(), 0) == 1, 6); Ok(()) }
#[inline(always)] unsafe fn kept(c: Acc, a: Acc, o: usize) -> R { a.once()?; need!(same(c.data().add(o), a.key()), 4); Ok(()) }
#[inline(always)] unsafe fn keep(c: Acc, q: &Quote) -> R { let d = c.data(); let cf = r64(d, 120).checked_add(q.creator).ok_or(3u64)?; let pf = r64(d, 128).checked_add(q.pad).ok_or(3u64)?; w64(d, 104, q.sol); w64(d, 112, q.tok); w64(d, 120, cf); w64(d, 128, pf); Ok(()) }
#[inline(always)] unsafe fn pay(c: Acc, to: Acc, n: u64) -> R { let a = c.lamports().checked_sub(n).ok_or(7u64)?; let b = to.lamports().checked_add(n).ok_or(3u64)?; w64(c.0, 72, a); w64(to.0, 72, b); Ok(()) }

#[inline(never)] unsafe fn launch(creator: Acc, prog: P, ix: P, len: u64) -> R {
    need!(len == 2, 8); let curve = creator.next(); let mint = curve.next(); let vault = mint.next(); curve.once()?; mint.once()?; vault.once()?;
    need!(creator.signer() && curve.signer(), 9); need!(curve.writable(), 4); need!(same(curve.owner(), prog), 5); need!(curve.len() == 136 && r8(curve.data(), 0) == 0, 4);
    let m = mint.data(); need!(is(mint.owner(), TOKEN), 5); need!(mint.len() == 82 && r32(m, 0) == 0 && r64(m, 36) == SUPPLY && r8(m, 44) == 6 && r8(m, 45) == 1 && r32(m, 46) == 0, 4);
    let v = vault.data(); need!(is(vault.owner(), TOKEN), 5); need!(vault.len() == 165 && same(v, mint.key()) && r64(v, 64) == SUPPLY && r32(v, 72) == 0 && r8(v, 108) == 1 && r32(v, 129) == 0, 4);
    let bump = r8(ix, 1); let t = TAG.to_le_bytes(); let s = [Slice { at: t.as_ptr(), len: 4 }, Slice { at: curve.key(), len: 32 }, Slice { at: &bump, len: 1 }]; let mut a = [0u8; 32];
    need!(sol_create_program_address(s.as_ptr() as *const u8, 3, prog, a.as_mut_ptr()) == 0, 10); need!(same(v.add(32), a.as_mut_ptr()), 5);
    let c = curve.data(); *c = 1; *c.add(1) = bump; copy(c.add(8), mint.key()); copy(c.add(40), vault.key()); copy(c.add(72), creator.key()); w64(c, 104, V0); w64(c, 112, T0); w64(c, 120, 0); w64(c, 128, 0); Ok(())
}
#[inline(never)] unsafe fn buy(buyer: Acc, prog: P, ix: P, len: u64) -> R {
    need!(len == 17, 8); let curve = buyer.next(); let auth = curve.next(); let mint = auth.next(); let vault = mint.next(); let coins = vault.next(); let tok = coins.next(); let sys = tok.next();
    need!(buyer.signer(), 9); require_curve(curve, prog)?; kept(curve, mint, 8)?; kept(curve, vault, 40)?; auth.once()?; coins.once()?; tok.once()?; sys.once()?; need!(is(tok.key(), TOKEN), 11); need!(is(sys.key(), [0; 4]), 11);
    let (n, min) = (r64(ix, 1), r64(ix, 9)); let d = curve.data(); let (s, t) = (r64(d, 104), r64(d, 112)); let fee = n / 100; let net = n - fee; let s1 = s.checked_add(net).ok_or(3u64)?; let out = mul_div(net, t, s1)?; let t1 = t.checked_sub(out).ok_or(3u64)?;
    need!(out > 0, 12); need!(t1 >= FLOOR, 7); let q = Quote { sol: s1, tok: t1, out, creator: fee - fee / 5, pad: fee / 5 }; need!(out >= min, 12);
    let m = [Meta { key: buyer.key(), writable: true, signer: true }, Meta { key: curve.key(), writable: true, signer: false }]; let mut b = [0u8; 12]; b[0] = 2; w64(b.as_mut_ptr(), 4, n);
    let x = Ix { prog: sys.key(), metas: m.as_ptr(), n: 2, data: b.as_ptr(), len: 12 }; let i = [info(buyer), info(curve)]; need!(sol_invoke_signed_c(&x as *const _ as *const u8, i.as_ptr() as *const u8, 2, core::ptr::null(), 0) == 0, 2);
    let bump = r8(d, 1); let g = TAG.to_le_bytes(); let sd = [Slice { at: g.as_ptr(), len: 4 }, Slice { at: curve.key(), len: 32 }, Slice { at: &bump, len: 1 }]; let ss = Slice { at: sd.as_ptr() as *const u8, len: 3 };
    transfer_checked(tok, vault, mint, coins, auth, q.out, &ss as *const _ as *const u8, 1)?; keep(curve, &q)
}
#[inline(never)] unsafe fn sell(seller: Acc, prog: P, ix: P, len: u64) -> R {
    need!(len == 17, 8); let curve = seller.next(); let mint = curve.next(); let vault = mint.next(); let coins = vault.next(); let tok = coins.next();
    need!(seller.signer(), 9); need!(seller.writable(), 4); require_curve(curve, prog)?; kept(curve, mint, 8)?; kept(curve, vault, 40)?; coins.once()?; tok.once()?; need!(is(tok.key(), TOKEN), 11);
    let (n, min) = (r64(ix, 1), r64(ix, 9)); need!(n > 0, 12); let d = curve.data(); let (s, t) = (r64(d, 104), r64(d, 112)); let t1 = t.checked_add(n).ok_or(3u64)?; need!(t1 <= T0, 7); let gross = mul_div(n, s, t1)?; let s1 = s.checked_sub(gross).ok_or(3u64)?; let fee = gross / 100;
    let q = Quote { sol: s1, tok: t1, out: gross - fee, creator: fee - fee / 5, pad: fee / 5 }; need!(q.out >= min, 12);
    transfer_checked(tok, coins, mint, vault, seller, n, core::ptr::null(), 0)?; pay(curve, seller, q.out)?; keep(curve, &q)
}
#[inline(always)] unsafe fn claim(c: Acc, to: Acc, o: usize) -> R { need!(to.writable(), 4); let n = r64(c.data(), o); pay(c, to, n)?; w64(c.data(), o, 0); Ok(()) }
#[no_mangle] pub unsafe extern "C" fn entrypoint(input: P) -> u64 { match run(input) { Ok(()) => 0, Err(e) => e } }
#[inline(always)] unsafe fn run(input: P) -> R {
    let n = r64(input, 0); let a = Acc(input.add(8)); let mut e = a; let mut i = 0; while i < n { e = e.next(); i += 1 } let len = r64(e.0, 0); let ix = e.0.add(8); let prog = ix.add(len as usize); need!(len >= 1, 8);
    match r8(ix, 0) { 0 => { need!(n >= 4, 13); launch(a, prog, ix, len) } 1 => { need!(n >= 8, 13); buy(a, prog, ix, len) } 2 => { need!(n >= 6, 13); sell(a, prog, ix, len) }
        3 => { need!(n >= 2, 13); require_curve(a, prog)?; let c = a.next(); kept(a, c, 72)?; claim(a, c, 120) } 4 => { need!(n >= 2, 13); require_curve(a, prog)?; let p = a.next(); p.once()?; need!(is(p.key(), PAD), 4); claim(a, p, 128) } _ => Err(8) }
}
#[panic_handler] fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }
