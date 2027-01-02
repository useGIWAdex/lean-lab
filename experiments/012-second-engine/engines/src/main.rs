//! Gives the recorded steps of a test to LiteSVM (Agave's engine) and to lean-svm-jit, and compares everything after every transaction.
use lean_svm_jit::{JitMode, LiteSVM as Jit};
use litesvm::LiteSVM as Agave;
use solana_address::Address;
use solana_clock::Clock;
use solana_transaction::versioned::VersionedTransaction;

fn main() {
    let mut wrong = 0;
    for file in std::env::args().skip(1) {
        for (mode, name) in [(JitMode::Eager, "eager"), (JitMode::OnTheFly, "on the fly")] {
            wrong += run(&file, mode, name);
        }
    }
    if wrong > 0 { std::process::exit(1) }
}

/// What the programs themselves wrote: lean-svm-jit leaves out the lines that the runtime adds.
fn said(logs: &[String]) -> Vec<&String> { logs.iter().filter(|l| ["Program log: ", "Program data: ", "Program return: "].iter().any(|p| l.starts_with(p))).collect() }

fn run(file: &str, mode: JitMode, name: &str) -> usize {
    let log = std::fs::read(file).expect("record");
    let mut a = Agave::new().with_sigverify(false).with_blockhash_check(false);
    let mut j = Jit::new().with_sigverify(false).with_blockhash_check(false).with_jit_mode(mode);
    // The real network asks for 2,575 lamports a byte today; the two engines start with other numbers.
    a.set_sysvar(&solana_rent::Rent::with_lamports_per_byte(2_575));
    j.engine.set_rent(lean_svm_jit::syscalls::RentData { lamports_per_byte_year: 2_575, ..Default::default() });
    let (mut at, mut n, mut refused, mut wrong, mut dearer, mut cu, mut accounts) = (0, 0usize, 0usize, 0usize, 0usize, 0u64, 0usize);
    let num = |b: &[u8], i: usize| u64::from_le_bytes(b[i * 8..i * 8 + 8].try_into().unwrap());
    let key = |b: &[u8]| Address::new_from_array(b[..32].try_into().unwrap());
    while at < log.len() {
        let (op, len) = (log[at], u32::from_le_bytes(log[at + 1..at + 5].try_into().unwrap()) as usize);
        let b = &log[at + 5..at + 5 + len];
        at += 5 + len;
        match op {
            1 => { a.add_program(key(b), &b[32..]).expect("agave takes the program"); j.add_program(key(b), &b[32..]).expect("the jit takes the program"); }
            2 => { a.airdrop(&key(b), num(&b[32..], 0)).expect("airdrop"); j.airdrop(&key(b), num(&b[32..], 0)).expect("airdrop"); }
            3 => {
                let c = Clock { slot: num(b, 0), epoch_start_timestamp: num(b, 1) as i64, epoch: num(b, 2), leader_schedule_epoch: num(b, 3), unix_timestamp: num(b, 4) as i64 };
                a.set_sysvar(&c); j.set_sysvar(&c);
            }
            4 => {
                let (ok, units) = (b[0] == 1, num(&b[1..], 0));
                let tx: VersionedTransaction = wincode::deserialize(&b[9..]).expect("transaction");
                let keys = tx.message.static_account_keys().to_vec();
                let ra = a.send_transaction(tx.clone());
                let rj = j.send_transaction(tx);
                let (oa, ma) = match &ra { Ok(m) => (true, m), Err(e) => (false, &e.meta) };
                let (oj, mj) = match &rj { Ok(m) => (true, m), Err(e) => (false, &e.meta) };
                n += 1; refused += usize::from(!ok); cu += units;
                let mut say = |what: &str, x: String| { wrong += 1; if wrong <= 12 { println!("DIFFERENT {file} ({name}) transaction {n}: {what} {x}"); } };
                if (oa, oj) != (ok, ok) { say("accepted", format!("recorded {ok}, agave {oa}, jit {oj} {:?} {:?}", ra.as_ref().err().map(|e| &e.err), rj.as_ref().err().map(|e| &e.err))); }
                if (ma.compute_units_consumed, mj.compute_units_consumed) != (units, units) {
                    let x = format!("recorded {units}, agave {}, jit {}", ma.compute_units_consumed, mj.compute_units_consumed);
                    // Known, see the note: a call refused for its privileges is charged for its account infos.
                    if !ok && ma.compute_units_consumed == units && matches!(&rj, Err(e) if format!("{:?}", e.err).contains("PrivilegeEscalation")) { dearer += 1; println!("KNOWN {file} ({name}) transaction {n}: compute units of a refused call, {x}"); } else { say("compute units", x); }
                }
                if said(&ma.logs) != said(&mj.logs) { say("logs", format!("\n  {:?}\n  {:?}", ma.logs, mj.logs)); }
                if ma.return_data.data != mj.return_data.data { say("return data", String::new()); }
                for k in &keys {
                    let (x, y) = (a.get_account(k), j.get_account(k));
                    accounts += 1;
                    let same = match (&x, &y) { (None, None) => true, (Some(x), Some(y)) => x.lamports == y.lamports && x.data == y.data && x.owner == y.owner && x.executable == y.executable, _ => false };
                    if !same && !x.as_ref().is_some_and(|x| x.executable) && !k.to_string().starts_with("Sysvar") { say("account", format!("{k} {:?} {:?}", x.map(|x| (x.lamports, x.data.len(), x.owner)), y.map(|y| (y.lamports, y.data.len(), y.owner)))); }
                }
            }
            5 => {
                let x = solana_account::Account { lamports: num(&b[64..], 0), data: b[73..].to_vec(), owner: key(&b[32..]), executable: b[72] == 1, rent_epoch: u64::MAX };
                a.set_account(key(b), x.clone().into()).expect("agave takes the account"); j.set_account(key(b), x.into()).expect("the jit takes the account");
            }
            _ => panic!("step {op}"),
        }
    }
    println!("{file} ({name}): {n} transactions ({refused} refused), {accounts} accounts compared, {cu} compute units, {wrong} different, {dearer} refused with another cost");
    wrong
}
