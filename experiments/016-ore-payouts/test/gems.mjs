// Takes the lines that mint, share and pay out ORE from ORE's own source files and from the number type of the crate steel,
// word for word, and puts them into a small Rust program. It makes up calls in any order and prints what each did to the books.
import fs from "node:fs";
const [src, out] = process.argv.slice(2);
const [round, check, deploy, reset, close, miner, bury, emissions, numeric] = ["round", "checkpoint", "deploy", "reset", "close", "miner", "bury", "emissions", "numeric"].map((f) => fs.readFileSync(`${src}/${f}.rs`, "utf8"));
const cut = (text, from, to) => { const a = text.indexOf(from), b = text.indexOf(to, a); if (a < 0 || b < 0) throw new Error(`not found: ${from}`); return text.slice(a, b); };
const fn = (text) => (name) => cut(text, `    pub fn ${name}(`, "\n    }\n") + "\n    }\n";
const numbers = cut(numeric, "use std::{", "#[cfg(test)]").replace("use serde::{Deserialize, Serialize};", "").replace("use crate::{Pod, Zeroable};", "")
  .replace("#[derive(Clone, Copy, Debug, Pod, Zeroable, Serialize, Deserialize)]", "#[derive(Clone, Copy, Debug)]").replace(cut(numeric, "    pub fn sqrt(", "    /// Returns true if"), "");
fs.writeFileSync(out, `#![allow(unused, clippy::all)]
macro_rules! assert { ($c:expr, $($m:tt)*) => { if !$c { return Err(Refused); } }; }
#[derive(Debug)] struct Refused;
mod ore_api { pub const ID: u8 = 0; }
struct OreError; impl OreError { #[allow(non_upper_case_globals)] const AmountTooSmall: Refused = Refused; }
const ROUND: &[u8] = b"round";
const MIN_DEPLOY_LAMPORTS: u64 = 2;
const ONE_DAY_SLOTS: u64 = 24 * 60 * 200;
const SPLIT_ADDRESS: Pubkey = Pubkey(u32::MAX);
const TOKEN_DECIMALS: u8 = 11;
const ONE_ORE: u64 = 100_000_000_000;
const MAX_SUPPLY: u64 = 5_000_000 * ONE_ORE;
const DENOMINATOR_BPS: u64 = 10_000;
#[derive(Clone, Copy, PartialEq)] struct Pubkey(u32);
fn sol_log(_: &str) {}
fn lamports_to_sol(a: u64) -> f64 { a as f64 }
fn amount_to_ui_amount(a: u64, _: u8) -> f64 { a as f64 }
#[derive(Clone)] struct Round { id: u64, sol: [u64; 25], miners: [u64; 25], rewards: [u64; 25], motherlode: u64, winner: Pubkey, entropy: [u8; 32], closes_at: u64, protocol_fee: u64, total_returned: u64, empty: bool, mask: u32 }
#[derive(Clone)] struct Miner { authority: Pubkey, sol: [u64; 25], sol_cumulative: [u64; 25], round_id: u64, checkpoint_id: u64, rewards_factor: Numeric, sol_returned: u64, ore_refined: u64, ore_unrefined: u64, last_claim_ore_at: i64, lifetime_rewards_ore: u64, lifetime_returned_sol: u64 }
#[derive(Clone)] struct Treasury { motherlode: u64, rewards_factor: Numeric, total_refined: u64, total_unrefined: u64, tokens: u64 }
#[derive(Clone)] struct Board { round_id: u64, start_slot: u64, end_slot: u64 }
struct Clock { slot: u64, unix_timestamp: i64 }
struct Protocol { round_slots: u64 } struct Config { protocol: Protocol }
struct Mint { supply: u64 } impl Mint { fn supply(&self) -> u64 { self.supply } }
struct Info(*mut Round, u64);
impl Info {
    fn r(&self) -> &'static mut Round { unsafe { &mut *self.0 } }
    fn data_is_empty(&self) -> bool { self.r().empty }
    fn has_seeds(&self, s: &[&[u8]], _: &u8) -> Result<(), Refused> { if s[1] == self.1.to_le_bytes() { Ok(()) } else { Err(Refused) } }
    fn as_account_mut<T>(&self, _: &u8) -> Result<&'static mut Round, Refused> { if self.r().empty { Err(Refused) } else { Ok(self.r()) } }
}
trait Check: Sized { fn assert_mut<F: Fn(&Self) -> bool>(self, f: F) -> Result<Self, Refused> { if f(&self) { Ok(self) } else { Err(Refused) } } }
impl Check for &'static mut Round {}
impl Round {
    fn distribution_mask(&self) -> u32 { self.mask } // ORE mixes it from the round's number
${["total_deployed", "rng", "calculate_fees", "top_miner_sample", "top_miner_reward", "winning_square", "is_split_reward", "did_hit_motherlode"].map(fn(round)).join("\n")}}
impl Miner {
${["claim_ore", "update_rewards"].map(fn(miner)).join("\n")}}
mod numeric { ${numbers} }
use numeric::Numeric;
${cut(emissions, "pub fn emission_amounts(", "#[cfg(test)]")}
${reset.slice(reset.indexOf("fn extend_round_closes_at"), reset.indexOf("#[cfg(test)]"))}
fn process_deploy(board: &mut Board, round: &mut Round, miner: &mut Miner, mask: u32, amount: u64, clock: &Clock) -> Result<(), Refused> {
    let config = Config { protocol: Protocol { round_slots: 150 } };
    if board.end_slot == u64::MAX {
${cut(deploy, "        board.start_slot = clock.slot;", "\n        // Bump var to the next value.")}
    }
    let mut squares = [false; 25];
${cut(deploy, "        // Convert provided 32-bit mask", "\n    }\n\n    // One lamport")}
${cut(deploy, "    // One lamport loses", "    // Open miner account.")}
${cut(deploy, "    // Reset miner\n", "    // Update total miners for round.\n    let is_first_deploy")}
${cut(deploy, "    // Calculate all deployments.", "    // Update total miners for round.\n    if is_first_deploy && total_amount")}
    Ok(())
}
// RICH makes a round mint 100,000 times as much, so that claims get too big for 64 bits
fn process_reset(board: &mut Board, round: &mut Round, treasury: &mut Treasury, mint: &mut Mint, entropy: [u8; 32], clock: &Clock, rich: u64) -> Result<(), Refused> {
    round.entropy = entropy;
${cut(reset, "    round.closes_at = extend_round_closes_at(", "\n")}
    let Some(r) = round.rng() else {
${cut(reset, "        round.protocol_fee = 0;\n", "\n        // Emit event.")}
        board.round_id += 1; board.start_slot = clock.slot + 1; board.end_slot = u64::MAX;
        print!("r");
        return Ok(());
    };
    let emission_amounts = |supply| { let (a, b, c) = emission_amounts(supply); (a * rich, b * rich, c * rich) };
${cut(reset, "    // Get the winning square.", "    // Mint ORE to the treasury.")}
    treasury.tokens += total_mint_amount; // mint_ore(total_mint_amount)
    if rich == 1 { mint.supply += total_mint_amount; }
    print!("x {winning_square} {} {} {} {mint_amount} {motherlode_mint_amount}", (round.winner == SPLIT_ADDRESS) as u8, round.did_hit_motherlode(r) as u8, r.reverse_bits());
    board.round_id += 1; board.start_slot = clock.slot + 1; board.end_slot = u64::MAX;
    Ok(())
}
fn process_checkpoint(board: &Board, round_info: &Info, miner: &mut Miner, treasury: &mut Treasury, clock: &Clock, got: &mut u64) -> Result<(), Refused> {
${cut(check, "    // If miner has already checkpointed this round, return.", "    // Calculate bot fee.")}
${cut(check, "    // Calculate miner rewards.", "    // Load the automation account")}
    *got = rewards_ore;
    Ok(())
}
fn process_claim(miner: &mut Miner, treasury: &mut Treasury, clock: &Clock, bps: u64) -> Result<(), Refused> {
    let (amount, fee) = miner.claim_ore(&clock, treasury, bps);
    treasury.tokens = match treasury.tokens.checked_sub(amount) { Some(x) => x, None => { unsafe { SHORT += 1 }; return Err(Refused) } };
    Ok(())
}
fn process_bury(treasury: &mut Treasury, amount: u64) -> Result<(), Refused> {
    treasury.tokens += amount;
${cut(bury, "    let shared_amount", "\n")}
    treasury.tokens -= shared_amount; // distribute(shared_amount)
${cut(bury, "    let burn_amount", "\n")}
    treasury.tokens -= burn_amount; // burn_signed(burn_amount)
    Ok(())
}
fn process_close(board: &Board, round_info: &Info, clock: &Clock) -> Result<(), Refused> {
    round_info
        .as_account_mut::<Round>(&ore_api::ID)?
${cut(close, "        .assert_mut(|r| r.id < board.round_id)?", "        .assert_mut(|r| r.rent_payer")}
        ;
    round_info.r().empty = true;
    Ok(())
}
static mut SHORT: u64 = 0;
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } fn of(&mut self, n: u64) -> u64 { (self.next() >> 11) % n } }
const PLAYERS: u64 = 4;
const ROUNDS: u64 = 12;
fn fresh(id: u64) -> Round { Round { id, sol: [0; 25], miners: [0; 25], rewards: [0; 25], motherlode: 0, winner: Pubkey(0), entropy: [0; 32], closes_at: u64::MAX, protocol_fee: 0, total_returned: 0, empty: id == 0, mask: 0 } }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let arg = |n: usize| std::env::args().nth(n).unwrap().parse::<u64>().unwrap();
    let (mut claims, mut big, mut hits) = (0, 0, 0);
    let mut g = Rng(0x016_0e70_4567_89ab);
    for game in 0..arg(1) {
        println!("new");
        let rich = if game % 4 == 0 { 100_000 } else { 1 };
        let mut mint = Mint { supply: match g.of(4) { 0 => MAX_SUPPLY - g.of(4 * ONE_ORE), 1 => 600_000 * ONE_ORE - g.of(3 * ONE_ORE), _ => g.of(MAX_SUPPLY) } };
        let mut clock = Clock { slot: 1, unix_timestamp: 0 };
        let mut board = Board { round_id: 1, start_slot: 1, end_slot: u64::MAX };
        let mut treasury = Treasury { motherlode: 0, rewards_factor: Numeric::ZERO, total_refined: 0, total_unrefined: 0, tokens: 0 };
        let mut rounds: Vec<Round> = (0..ROUNDS + 2).map(fresh).collect();
        let mut miners: Vec<Miner> = (0..PLAYERS).map(|m| Miner { authority: Pubkey(m as u32 + 1), sol: [0; 25], sol_cumulative: [0; 25], round_id: 0, checkpoint_id: 0, rewards_factor: Numeric::ZERO, sol_returned: 0, ore_refined: 0, ore_unrefined: 0, last_claim_ore_at: 0, lifetime_rewards_ore: 0, lifetime_returned_sol: 0 }).collect();
        for _ in 0..arg(2) {
            let cur = board.round_id;
            let m = g.of(PLAYERS) as usize;
            let mut k = match g.of(5) { 0 => g.of(cur + 1), _ => miners[m].round_id };
            let mut got = 0;
            let (rounds0, miners0, board0, treasury0, supply0) = (rounds.clone(), miners.clone(), board.clone(), treasury.clone(), mint.supply);
            let mut done = Ok(Ok(()));
            let what = g.of(24);
            if what == 0 {
                let n = match g.of(6) { 0 => ONE_DAY_SLOTS - 1 + g.of(3), 1 => 150, _ => g.of(40) };
                clock.slot += n; print!("w {n}"); k = cur;
            } else if what < 9 {
                if clock.slot >= board.end_slot { continue; }
                k = cur;
                // few squares, so that players meet on them
                let mask = ((g.next() >> 20) as u32 | (g.next() >> 20) as u32) & 0x1ff_ffff;
                let a = match g.of(5) { 0 => g.of(3), 1 => 2 + g.of(300), 2 => 50_000_000, _ => 2 + g.of(1 << 40) };
                print!("d {m} {mask} {a}");
                done = Ok(process_deploy(&mut board, &mut rounds[k as usize], &mut miners[m], mask, a, &clock));
            } else if what < 12 {
                if board.end_slot == u64::MAX || cur >= ROUNDS { continue; }
                if clock.slot < board.end_slot { let n = board.end_slot - clock.slot; clock.slot += n; print!("w {n}"); show(&rounds, &miners, &treasury, cur, 0, 0); }
                k = cur;
                let mut e = [0u8; 32];
                let mut r = g.next();
                if r % 8 == 0 { e = [u8::MAX; 32]; } else {
                    if r % 8 < 3 { r = (r.reverse_bits() / 500 * 500).reverse_bits(); hits += 1; } // the motherlode
                    e[..8].copy_from_slice(&r.to_le_bytes());
                }
                rounds[k as usize].mask = (g.next() >> 20) as u32;
                done = Ok(process_reset(&mut board, &mut rounds[k as usize], &mut treasury, &mut mint, e, &clock, rich));
            } else if what < 18 {
                let i = Info(&mut rounds[k as usize], k);
                print!("c {m} {k}");
                done = Ok(process_checkpoint(&board, &i, &mut miners[m], &mut treasury, &clock, &mut got));
            } else if what == 18 {
                let i = Info(&mut rounds[k as usize], k);
                print!("z {k}");
                done = Ok(process_close(&board, &i, &clock));
            } else if what == 19 {
                let a = g.of(3 * ONE_ORE);
                if g.of(2) == 0 { print!("o {a}"); treasury.tokens += a; } else { print!("b {a}"); done = Ok(process_bury(&mut treasury, a)); }
            } else {
                let bps = match g.of(4) { 0 => g.of(10_000), 1 => g.of(40), 2 => 10_000 + g.of(5), _ => 10_000 };
                print!("k {m} {bps}");
                claims += 1;
                let mut pair = (miners[m].clone(), treasury.clone());
                done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| process_claim(&mut pair.0, &mut pair.1, &clock, bps)));
                if done.is_err() { big += 1; }
                (miners[m], treasury) = pair;
            }
            // a call that fails changes nothing
            if !matches!(done, Ok(Ok(()))) { rounds = rounds0; miners = miners0; board = board0; treasury = treasury0; mint.supply = supply0; got = 0; }
            show(&rounds, &miners, &treasury, k, m, got);
        }
    }
    eprintln!("{} claims that the treasury couldn't pay", unsafe { SHORT });
    eprintln!("{claims} claims, {big} of them too big for 64 bits, {hits} times the motherlode");
}
fn show(rounds: &[Round], miners: &[Miner], t: &Treasury, k: u64, m: usize, got: u64) {
    let (r, p) = (&rounds[k as usize], &miners[m]);
    print!(" | {k} {m} {} {} {} {} {}", t.motherlode, t.total_refined, t.total_unrefined, t.rewards_factor.to_i80f48().to_bits(), t.tokens);
    print!(" {} {} {} {} {}", p.ore_refined, p.ore_unrefined, p.rewards_factor.to_i80f48().to_bits(), p.checkpoint_id, got);
    print!(" {} {} {}", r.rewards[0], r.motherlode, r.empty as u8);
    for i in 0..25 { print!(" {} {}", p.sol[i], if p.sol[i] == 0 { 0 } else { p.sol_cumulative[i] }); }
    println!();
}
`);
