"""The same program for a network without SBPF v3, such as Solana Classic: every instruction stays, only the calls into the network are linked by name and one place on the stack moves.
python3 build.py in.so out.so"""
import struct, subprocess, sys, os, tempfile
T = os.environ.get("TOOLS", os.path.expanduser("~/.cache/solana/v1.58/platform-tools")) + "/llvm/bin/"
M = (1 << 32) - 1
def mm3(d, h=0):
    r = lambda x, n: (x << n | x >> 32 - n) & M
    for i in range(0, len(d) - 3, 4): h = (r(h ^ r(int.from_bytes(d[i:i+4], "little") * 0xcc9e2d51 & M, 15) * 0x1b873593 & M, 13) * 5 + 0xe6546b64) & M
    t = d[len(d) & ~3:]
    if t: h ^= r(int.from_bytes(t, "little") * 0xcc9e2d51 & M, 15) * 0x1b873593 & M
    h ^= len(d); h ^= h >> 16; h = h * 0x85ebca6b & M; h ^= h >> 13; h = h * 0xc2b2ae35 & M; return h ^ h >> 16
NAMES = {mm3(n.encode()): n for n in "abort sol_panic_ sol_log_ sol_invoke_signed_c sol_create_program_address sol_try_find_program_address sol_get_clock_sysvar sol_get_rent_sysvar sol_memcpy_ sol_memcmp_ sol_memset_ sol_memmove_ sol_sha256 sol_get_sysvar sol_log_64_ sol_set_return_data".split()}
# lean-svm keeps how much of the stack is in use in the stack's last 8 bytes. Without v3 every second 4 KB page of the stack can be missing, that one too; this place is there either way.
SLOT = struct.pack("<I", 0x3fff8), struct.pack("<I", 0x3eff8)
def text(b):
    o, n = struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
    p = [struct.unpack_from("<IIQQQQQQ", b, o + 56 * i) for i in range(n)]; x = [q for q in p if q[1] & 1]
    assert len(p) == len(x) == 1, "one code segment, no data"; return b[x[0][2]:x[0][2] + x[0][5]]
def build(src, out):
    t = text(open(src, "rb").read()); calls = []; slots = []; L = [".text", ".globl entrypoint", ".type entrypoint,@function", "entrypoint:"]; i = 0
    while i < len(t):
        w, op, src_ = t[i:i+8], t[i], t[i+1] >> 4; imm = struct.unpack_from("<I", w, 4)[0]
        if op == 0x18:
            if t[i+4:i+8] == SLOT[0] and t[i+12:i+16] == b"\2\0\0\0": w = w[:4] + SLOT[1]; slots.append(i // 8)
            L.append(".quad 0x%x, 0x%x" % struct.unpack("<QQ", w + t[i+8:i+16])); i += 16; continue
        if op == 0x85 and src_ == 0: calls.append((i // 8, NAMES[imm])); L.append("call " + NAMES[imm])
        else: L.append(".quad 0x%x" % struct.unpack("<Q", w))
        assert op not in (0x8d,) and not (op & 7 in (4, 7) and op != 0x18 and t[i+1] & 15 == 10), "moves the stack by hand"
        i += 8
    d = tempfile.mkdtemp(); open(d + "/a.s", "w").write("\n".join(L) + "\n")
    subprocess.run([T + "clang", "-target", "sbpf-solana-solana", "-c", d + "/a.s", "-o", d + "/a.o"], check=True)
    subprocess.run([T + "ld.lld", "-z", "notext", "-shared", "--Bdynamic", "--entry", "entrypoint", "--strip-all", d + "/a.o", "-o", out], check=True)
    subprocess.run([T + "llvm-objcopy", "--only-section=.text", "-O", "binary", out, d + "/t"], check=True); u = open(d + "/t", "rb").read(); at = {n for n, _ in calls}
    diff = {j // 8 for j in range(len(t)) if t[j] != u[j]}; assert len(u) == len(t) and diff <= at | set(slots), "nothing else may change"
    print(os.path.basename(out), len(t) // 8, "instructions,", len(calls), "of them calls into the network:", ", ".join(n for _, n in calls), "·", len(slots), "stack marks moved ·", os.path.getsize(out), "bytes")
if __name__ == "__main__": build(*sys.argv[1:3])
