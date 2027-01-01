//! Solana's own sBPF interpreter (the crate solana-sbpf) for the same calls: it stops where our chip stops, and tells the registers, the units and the memory.
//! reference <file of jobs>: one line of text for every job. The format of a job is in tools/jobs.mjs.
use curve25519_dalek::edwards::CompressedEdwardsY;
use sha2::{Digest, Sha256};
use solana_sbpf::{aligned_memory::AlignedMemory, declare_builtin_function, ebpf, elf::Executable, error::{EbpfError, ProgramResult}, memory_region::{AccessType, MemoryMapping, MemoryRegion}, program::{BuiltinProgram, FunctionRegistry, SBPFVersion}, verifier::RequisiteVerifier, vm::{CallFrame, Config, ContextObject, EbpfVm, ExecutionMode}};
use std::{fmt, ptr::NonNull, sync::Arc};

struct Context { left: u64, map: MemoryMapping, clock: [u8; 40] }
impl ContextObject for Context {
    fn consume(&mut self, n: u64) { self.left = self.left.saturating_sub(n); }
    fn get_remaining(&self) -> u64 { self.left }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> { NonNull::from(&mut self.map) }
}

/// The numbers are those of our chip, see rom/sbpf.s.
#[derive(Debug)]
struct Stop(u8);
impl fmt::Display for Stop { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "{}", self.0) } }
impl std::error::Error for Stop {}
type Answer = Result<u64, Box<dyn std::error::Error>>;
fn stop<T>(n: u8) -> Result<T, Box<dyn std::error::Error>> { Err(Box::new(Stop(n))) }

impl Context {
    fn charge(&mut self, n: u64) -> Result<(), Box<dyn std::error::Error>> { if self.left < n { self.left = 0; return stop(3); } self.left -= n; Ok(()) }
    fn at(&mut self, kind: AccessType, a: u64, n: u64) -> Result<*mut u8, Box<dyn std::error::Error>> { match self.map.map(kind, a, n) { ProgramResultOf::Ok(b) => Ok(b.ptr().cast_mut().cast::<u8>()), ProgramResultOf::Err(_) => stop(2) } }
    fn read(&mut self, a: u64, n: u64) -> Result<Vec<u8>, Box<dyn std::error::Error>> { if n == 0 { return Ok(vec![]); } let p = self.at(AccessType::Load, a, n)?; Ok(unsafe { std::slice::from_raw_parts(p, n as usize) }.to_vec()) }
    fn write(&mut self, a: u64, b: &[u8]) -> Result<(), Box<dyn std::error::Error>> { let p = self.at(AccessType::Store, a, b.len() as u64)?; unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), p, b.len()) }; Ok(()) }
}
use solana_sbpf::error::StableResult as ProgramResultOf;

declare_builtin_function!(Clock, fn rust(c: &mut Context, a: u64, _b: u64, _c: u64, _d: u64, _e: u64,) -> Result<u64, Box<dyn std::error::Error>> {
    c.charge(140)?; if a >= ebpf::MM_INPUT_START { return stop(10); } c.at(AccessType::Store, a, 40)?; if a % 8 != 0 { return stop(9); } let k = c.clock; c.write(a, &k)?; Ok(0)
});
declare_builtin_function!(Address, fn rust(c: &mut Context, seeds: u64, count: u64, program: u64, out: u64, _e: u64,) -> Result<u64, Box<dyn std::error::Error>> {
    c.charge(1500)?; let mut h = Sha256::new();
    if count > 0 {
        let size = count.saturating_mul(16); if size > i64::MAX as u64 { return stop(12); } let list = c.read(seeds, size)?; if seeds % 8 != 0 { return stop(9); } if count > 16 { return stop(11); }
        for s in list.chunks(16) { let (a, n) = (u64::from_le_bytes(s[..8].try_into()?), u64::from_le_bytes(s[8..].try_into()?)); if n > 32 { return stop(11); } h.update(c.read(a, n)?); }
    }
    h.update(c.read(program, 32)?); h.update(b"ProgramDerivedAddress"); let h: [u8; 32] = h.finalize().into();
    if CompressedEdwardsY(h).decompress().is_some() { return Ok(1); } c.write(out, &h)?; Ok(0)
});
declare_builtin_function!(Invoke, fn rust(_x: &mut Context, _a: u64, _b: u64, _c: u64, _d: u64, _e: u64,) -> Result<u64, Box<dyn std::error::Error>> { stop(14) });

/// Two small sums over every page of memory that is not all zero.
fn sums(parts: [(u32, &[u8]); 3]) -> (u32, u32) {
    let (mut a, mut b) = (0x811c9dc5u32, 0x1234567u32);
    let mut eat = |x: u32| { a = (a ^ x).wrapping_mul(0x01000193); b = (b ^ x).wrapping_mul(0x85ebca6b).rotate_left(13); };
    for (r, m) in parts { for (i, p) in m.chunks(256).enumerate() { if p.iter().any(|x| *x != 0) { eat(r << 16 | i as u32); for x in p { eat(*x as u32); } } } } (a, b)
}

fn main() {
    let file = std::fs::read(std::env::args().nth(1).expect("the file with the jobs")).unwrap(); let mut at = 0; let mut take = |n: usize| { at += n; &file[at - n..at] };
    let n = u32::from_le_bytes(take(4).try_into().unwrap());
    let config = Config { enable_register_tracing: true, enable_stack_frame_gaps: false, aligned_memory_mapping: false, ..Config::default() };
    let mut loader = BuiltinProgram::new_loader(config); loader.register_definition::<Clock>("sol_get_clock_sysvar").unwrap(); loader.register_definition::<Address>("sol_create_program_address").unwrap(); loader.register_definition::<Invoke>("sol_invoke_signed_c").unwrap(); let loader = Arc::new(loader);
    for _ in 0..n {
        let mut word = || u32::from_le_bytes(take(4).try_into().unwrap()) as usize; let (code, input, data, budget) = (word(), word(), word(), word());
        let clock: [u8; 40] = take(40).try_into().unwrap(); let code = take(code); let mut input = AlignedMemory::<16>::from_slice(take(input));
        let exe = Executable::<Context>::from_text_bytes(code, loader.clone(), SBPFVersion::V3, FunctionRegistry::default()).unwrap();
        if let Err(e) = exe.verify::<RequisiteVerifier>() { println!("refused {e}"); continue; }
        let (mut stack, mut heap) = (AlignedMemory::<16>::zero_filled(0x40000), AlignedMemory::<16>::zero_filled(0x8000));
        let regions = vec![MemoryRegion::new(&raw mut *stack.as_slice_mut(), ebpf::MM_STACK_START), MemoryRegion::new(&raw mut *heap.as_slice_mut(), ebpf::MM_HEAP_START), MemoryRegion::new(&raw mut *input.as_slice_mut(), ebpf::MM_INPUT_START)];
        let map = unsafe { MemoryMapping::new(regions, exe.get_config(), SBPFVersion::V3) }.unwrap(); let mut ctx = Context { left: budget as u64, map, clock };
        let mut frames = vec![CallFrame::default(); 64]; let (r, used) = {
            let mut vm = EbpfVm::new(loader.clone(), SBPFVersion::V3, &mut ctx, 0x40000); vm.registers[1] = ebpf::MM_INPUT_START; vm.registers[2] = ebpf::MM_INPUT_START + data as u64;
            let (used, r) = vm.execute_program(&exe, &mut ExecutionMode::Interpreted, &mut frames); let regs = vm.register_trace.last().copied().unwrap_or_default();
            let how = match &r { ProgramResult::Ok(_) => 1, ProgramResult::Err(e) => match e { EbpfError::AccessViolation(..) | EbpfError::StackAccessViolation(..) => 2, EbpfError::ExceededMaxInstructions => 3, EbpfError::DivideByZero => 4, EbpfError::ExecutionOverrun => 5, EbpfError::UnsupportedInstruction => 6, EbpfError::CallDepthExceeded => 7, EbpfError::CallOutsideTextSegment => 8, EbpfError::SyscallError(e) => e.downcast_ref::<Stop>().map_or(99, |s| s.0), _ => 98 } };
            ((how, regs), used)
        };
        let (a, b) = sums([(2, stack.as_slice()), (3, heap.as_slice()), (4, input.as_slice())]);
        println!("{} {} {} {:08x}{:08x}", r.0, used, r.1[..11].iter().map(|x| format!("{x:x}")).collect::<Vec<_>>().join(","), a, b);
    }
}
#[allow(dead_code)] fn unused(_: Answer) {}
