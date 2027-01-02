// Takes the lines that move the SOL of a round out of ORE's own source files, word for word, and puts them into a small Rust
// program. It makes up calls in any order and prints what every call did to the accounts. Only the accounts are replaced.
import fs from "node:fs";
const [src, out] = process.argv.slice(2);
const [round, check, deploy, reset, close] = ["round", "checkpoint", "deploy", "reset", "close"].map((f) => fs.readFileSync(`${src}/${f}.rs`, "utf8"));
const cut = (text, from, to) => { const a = text.indexOf(from), b = text.indexOf(to, a); if (a < 0 || b < 0) throw new Error(`not found: ${from}`); return text.slice(a, b); };
const fn = (name) => cut(round, `    pub fn ${name}(`, "\n    }\n") + "\n    }\n";
fs.writeFileSync(out, `#![allow(unused, static_mut_refs, clippy::all)]
macro_rules! assert { ($c:expr, $($m:tt)*) => { if !$c { return Err(Refused); } }; }
#[derive(Debug)] struct Refused;
mod ore_api { pub const ID: u8 = 0; }
struct OreError; impl OreError { #[allow(non_upper_case_globals)] const AmountTooSmall: Refused = Refused; }
const ROUND: &[u8] = b"round";
const MIN_DEPLOY_LAMPORTS: u64 = 2;
const ONE_DAY_SLOTS: u64 = 24 * 60 * 200;
const SPLIT_ADDRESS: Pubkey = Pubkey(u32::MAX);
const TOKEN_DECIMALS: u8 = 11;
const RENT: u64 = 5_000_000;
#[derive(Clone, Copy, PartialEq)] struct Pubkey(u32);
fn sol_log(_: &str) {}
fn lamports_to_sol(a: u64) -> f64 { a as f64 }
fn amount_to_ui_amount(a: u64, _: u8) -> f64 { a as f64 }
#[derive(Clone)] struct Round { id: u64, sol: [u64; 25], miners: [u64; 25], rewards: [u64; 25], motherlode: u64, winner: Pubkey, entropy: [u8; 32], closes_at: u64, protocol_fee: u64, total_returned: u64, lamports: u64, empty: bool }
#[derive(Clone)] struct Miner { authority: Pubkey, sol: [u64; 25], sol_cumulative: [u64; 25], round_id: u64, checkpoint_id: u64 }
#[derive(Clone)] struct Board { round_id: u64, start_slot: u64, end_slot: u64 }
struct Clock { slot: u64 }
struct Protocol { round_slots: u64 } struct Config { protocol: Protocol }
// an account of a round. SHORT says that it couldn't pay: then the whole call fails
static mut SHORT: bool = false;
struct Info(*mut Round, u64);
impl Info {
    fn r(&self) -> &'static mut Round { unsafe { &mut *self.0 } }
    fn data_is_empty(&self) -> bool { self.r().empty }
    fn has_seeds(&self, s: &[&[u8]], _: &u8) -> Result<(), Refused> { if s[1] == self.1.to_le_bytes() { Ok(()) } else { Err(Refused) } }
    fn as_account_mut<T>(&self, _: &u8) -> Result<&'static mut Round, Refused> { if self.r().empty { Err(Refused) } else { Ok(self.r()) } }
    fn lamports(&self) -> u64 { self.r().lamports }
    fn send(&self, a: u64, _: &str) { match self.r().lamports.checked_sub(a) { Some(x) => self.r().lamports = x, None => unsafe { SHORT = true } } }
}
trait Check: Sized { fn assert_mut<F: Fn(&Self) -> bool>(self, f: F) -> Result<Self, Refused> { if f(&self) { Ok(self) } else { Err(Refused) } } }
impl Check for &'static mut Round {}
impl Round {
${["total_deployed", "rng", "calculate_fees", "top_miner_sample", "top_miner_reward", "winning_square"].map(fn).join("\n")}}
${reset.slice(reset.indexOf("fn extend_round_closes_at"), reset.indexOf("#[cfg(test)]"))}
fn process_deploy(board: &mut Board, round_info: &Info, miner: &mut Miner, mask: u32, amount: u64, clock: &Clock) -> Result<(), Refused> {
    let config = Config { protocol: Protocol { round_slots: 150 } };
    let round = round_info.r();
    if board.end_slot == u64::MAX {
${cut(deploy, "        board.start_slot = clock.slot;", "\n        // Bump var to the next value.")}
    }
    let mut squares = [false; 25];
${cut(deploy, "        // Convert provided 32-bit mask", "\n    }\n\n    // One lamport")}
${cut(deploy, "    // One lamport loses", "    // Open miner account.")}
${cut(deploy, "    // Reset miner\n", "    // Update total miners for round.\n    let is_first_deploy")}
${cut(deploy, "    // Calculate all deployments.", "    // Update total miners for round.\n    if is_first_deploy && total_amount")}
    round.lamports += total_amount; // round_info.collect(total_amount, &signer_info)
    Ok(())
}
fn process_reset(board: &mut Board, round_info: &Info, entropy: [u8; 32], clock: &Clock) -> Result<(), Refused> {
    let (fee_collector_info, treasury_info) = ("", "");
    let round = round_info.r();
    round.entropy = entropy;
${cut(reset, "    round.closes_at = extend_round_closes_at(", "\n")}
    let Some(r) = round.rng() else {
${cut(reset, "        round.protocol_fee = 0;\n", "\n        // Emit event.")}
        board.round_id += 1; board.start_slot = clock.slot + 1; board.end_slot = u64::MAX;
        return Ok(());
    };
${cut(reset, "    // Get the winning square.", "    // Calculate mint amounts")}
    board.round_id += 1; board.start_slot = clock.slot + 1; board.end_slot = u64::MAX;
${cut(reset, "    round_info.send(admin_fee", "\n    Ok(())")}
    Ok(())
}
fn process_checkpoint(board: &Board, round_info: &Info, miner: &mut Miner, clock: &Clock, paid: &mut Option<u64>) -> Result<(), Refused> {
${cut(check, "    // If miner has already checkpointed this round, return.", "    // Calculate bot fee.")}
${cut(check, "    // Calculate miner rewards.", "    // Checkpoint rewards.")}
${cut(check, "    miner.checkpoint_id = round.id;", "\n")}
    *paid = Some(rewards_sol);
    if rewards_sol > 0 { round_info.send(rewards_sol, ""); }
    Ok(())
}
fn process_close(board: &Board, round_info: &Info, clock: &Clock) -> Result<(), Refused> {
    let (treasury_info, min_rent) = ("", RENT);
    round_info
        .as_account_mut::<Round>(&ore_api::ID)?
${cut(close, "        .assert_mut(|r| r.id < board.round_id)?", "        .assert_mut(|r| r.rent_payer")}
        ;
${cut(close, "    let unclaimed_sol", "    // Close the account.")}
    let r = round_info.r(); r.lamports = 0; r.empty = true;
    Ok(())
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn of(&mut self, n: u64) -> u64 { (self.next() >> 11) % n } }
const PLAYERS: u64 = 4;
const ROUNDS: u64 = 12;
fn fresh(id: u64) -> Round { Round { id, sol: [0; 25], miners: [0; 25], rewards: [0; 25], motherlode: 0, winner: SPLIT_ADDRESS, entropy: [0; 32], closes_at: u64::MAX, protocol_fee: 0, total_returned: 0, lamports: if id == 0 { 0 } else { RENT }, empty: id == 0 } }
fn main() {
    let arg = |n: usize| std::env::args().nth(n).unwrap().parse::<u64>().unwrap();
    let mut shorts = 0;
    let mut g = Rng(0x016_0f10_4567_89ab);
    for _ in 0..arg(1) {
        println!("new");
        let mut clock = Clock { slot: 1 };
        let mut board = Board { round_id: 1, start_slot: 1, end_slot: u64::MAX };
        let mut rounds: Vec<Round> = (0..ROUNDS + 2).map(fresh).collect();
        let mut miners: Vec<Miner> = (0..PLAYERS).map(|m| Miner { authority: Pubkey(m as u32 + 1), sol: [0; 25], sol_cumulative: [0; 25], round_id: 0, checkpoint_id: 0 }).collect();
        for _ in 0..arg(2) {
            let cur = board.round_id;
            let m = g.of(PLAYERS) as usize;
            let mut k = match g.of(4) { 0 => g.of(cur + 1), 1 => cur.saturating_sub(1), _ => miners[m].round_id };
            let mut paid = None;
            let (rounds0, miners0, board0) = (rounds.clone(), miners.clone(), board.clone());
            let mut done = Ok(());
            let what = g.of(20);
            if what < 2 {
                let n = match g.of(4) { 0 => 150, 1 => ONE_DAY_SLOTS - 1 + g.of(3), 2 => ONE_DAY_SLOTS / 2, _ => g.of(40) };
                clock.slot += n;
                print!("w {n}"); k = cur;
            } else if what == 2 {
                if k == 0 || rounds[k as usize].empty { continue; }
                let a = g.of(1000); rounds[k as usize].lamports += a;
                print!("g {k} {a}");
            } else if what < 10 {
                if clock.slot >= board.end_slot { continue; }
                k = cur;
                let mask = (g.next() >> 20) as u32 & (g.next() >> 20) as u32 & 0x1ff_ffff;
                let a = match g.of(6) { 0 => g.of(3), 1 => 2 + g.of(300), 2 => 50_000_000, _ => 2 + g.of(1 << 40) };
                let i = Info(&mut rounds[k as usize], k);
                done = process_deploy(&mut board, &i, &mut miners[m], mask, a, &clock);
                print!("d {m} {mask} {a}");
            } else if what < 13 {
                if board.end_slot == u64::MAX || cur >= ROUNDS { continue; }
                if clock.slot < board.end_slot { let n = board.end_slot - clock.slot; clock.slot += n; print!("w {n}"); show(&rounds, &miners, cur, 0, None); }
                k = cur;
                let mut e = [0u8; 32];
                let r = g.next();
                if r % 4 == 0 { e = [u8::MAX; 32]; print!("r"); } else { e[..8].copy_from_slice(&r.to_le_bytes()); print!("x {}", r % 25); }
                let i = Info(&mut rounds[k as usize], k);
                done = process_reset(&mut board, &i, e, &clock);
            } else if what < 19 {
                let i = Info(&mut rounds[k as usize], k);
                done = process_checkpoint(&board, &i, &mut miners[m], &clock, &mut paid);
                print!("c {m} {k}");
            } else {
                let i = Info(&mut rounds[k as usize], k);
                done = process_close(&board, &i, &clock);
                print!("z {k}");
            }
            // a call that fails changes nothing
            let short = unsafe { std::mem::replace(&mut SHORT, false) };
            if short { shorts += 1; }
            if short || done.is_err() { rounds = rounds0; miners = miners0; board = board0; paid = None; }
            show(&rounds, &miners, k, m, paid);
        }
    }
    eprintln!("{shorts} calls failed because an account couldn't pay");
}
fn show(rounds: &[Round], miners: &[Miner], k: u64, m: usize, paid: Option<u64>) {
    let (r, p) = (&rounds[k as usize], &miners[m]);
    print!(" | {k} {m} {} {} {} {} {} {}", if r.empty { r.lamports } else { r.lamports - RENT }, r.empty as u8, r.closes_at, p.round_id, p.checkpoint_id, paid.map_or(0, |x| x + 1));
    for i in 0..25 { print!(" {} {}", r.sol[i], p.sol[i]); }
    println!();
}
`);
