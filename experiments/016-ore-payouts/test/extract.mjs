// Takes the payout code out of ORE's own source files, word for word, and puts it into a small Rust program that plays
// made-up rounds and prints every number. Only the accounts and the log are replaced, by plain structs and an empty function.
import fs from "node:fs";
const [src, out] = process.argv.slice(2);
const round = fs.readFileSync(`${src}/round.rs`, "utf8"), check = fs.readFileSync(`${src}/checkpoint.rs`, "utf8");
const cut = (text, from, to) => { const a = text.indexOf(from), b = text.indexOf(to, a); if (a < 0 || b < 0) throw new Error(`not found: ${from}`); return text.slice(a, b); };
const fn = (name) => cut(round, `    pub fn ${name}(`, "\n    }\n") + "\n    }\n";
const loop = cut(check, "        // Iterate over all squares.", "\n    } else {\n        // Sanity check.\n        // If there is no rng");
fs.writeFileSync(out, `#![allow(unused, clippy::all)]
#[derive(Clone, Copy, PartialEq)] struct Pubkey(u32);
const SPLIT_ADDRESS: Pubkey = Pubkey(u32::MAX);
const TOKEN_DECIMALS: u8 = 11;
fn sol_log(_: &str) {}
fn amount_to_ui_amount(a: u64, _: u8) -> f64 { a as f64 }
struct Round { sol: [u64; 25], rewards: [u64; 25], motherlode: u64, winner: Pubkey }
struct Miner { authority: Pubkey, sol: [u64; 25], sol_cumulative: [u64; 25] }
impl Round {
${["calculate_fees", "top_miner_sample", "top_miner_reward", "winning_square"].map(fn).join("\n")}}
fn checkpoint(round: &mut Round, miner: &Miner, r: u64) -> (u64, u64) {
    let winning_square = round.winning_square(r) as usize;
    let mut rewards_sol = 0;
    let mut rewards_ore = 0;
${loop}
    (rewards_sol, rewards_ore)
}
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 } }
fn main() {
    let rounds: u64 = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut g = Rng(0x016_0123_4567_89ab);
    for k in 0..rounds {
        let n = 1 + (g.next() % 6) as usize;
        // small deposits, everyday ones, and rounds that nearly fill a u64
        let most = match k % 4 { 0 => 10, 1 => 1_000, 2 => 5_000_000_000, _ => u64::MAX / (25 * 6) };
        let mut round = Round { sol: [0; 25], rewards: [0; 25], motherlode: 0, winner: Pubkey(0) };
        let mut miners = vec![];
        for m in 0..n {
            let mut miner = Miner { authority: Pubkey(m as u32 + 1), sol: [0; 25], sol_cumulative: round.sol };
            for i in 0..25 {
                if g.next() % 3 == 0 { continue; }
                let amount = 2 + g.next() % (most - 1);
                miner.sol_cumulative[i] = round.sol[i];
                miner.sol[i] = amount;
                round.sol[i] += amount;
            }
            miners.push(miner);
        }
        let r = g.next();
        let w = round.winning_square(r);
        if k % 2 == 0 { round.winner = SPLIT_ADDRESS; }
        round.rewards[0] = g.next() % 200_000_000_000;
        if k % 5 == 0 { round.motherlode = g.next() % 100_000_000_000_000; }
        let (admin, protocol) = round.calculate_fees(w);
        let split = round.winner == SPLIT_ADDRESS;
        let (reward, lode, sample) = (round.rewards[0], round.motherlode, round.top_miner_sample(r, w));
        print!("{} {} {} {} {} {} {} {}", n, w, split as u8, reward, lode, sample, admin, protocol);
        for m in &miners { let (s, o) = checkpoint(&mut round, m, r); print!(" {} {}", s, o); for i in 0..25 { print!(" {}", m.sol[i]); } }
        println!();
    }
}
`);
