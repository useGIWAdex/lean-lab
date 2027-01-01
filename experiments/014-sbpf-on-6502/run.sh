#!/usr/bin/env bash
# Tests the chip, builds the ROM, records the tests of our seven programs and runs every call on the 6502. Needs Node 22 and Rust 1.97.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
node test/chip.mjs
node tools/rom.mjs
if command -v ca65 > /dev/null; then ca65 rom/sbpf.s -o "$out/rom.o"; ld65 -C rom/ca65.cfg "$out/rom.o" -o "$out/rom.bin"; cmp "$out/rom.bin" build/sbpf.bin; echo "ca65 makes the same bytes"; fi
node test/parts.mjs
node test/page.mjs
mkdir "$out/rec" "$out/cases"
for t in 001-launchpad:launch 002-lock:lock 004-vesting:vest 008-vault:vault 009-pool:pool 010-graduation-in-place:graduate 011-promises:promises; do
  dir=../${t%%:*}; [ -d "$dir/node_modules" ] || npm ci --silent --prefix "$dir"; RECORD="$out/rec/${t%%:*}.bin" node --import ../012-second-engine/record.mjs "$dir/test/${t##*:}.mjs" > /dev/null
done
node tools/cases.mjs "$out/rec" "$out/cases"
echo; echo "The calls that stay inside our program, against LiteSVM:"; node test/solana.mjs "$out/cases"
cargo build --release --locked --quiet --manifest-path reference/Cargo.toml
echo; echo "All calls, up to the first call of another program, against solana-sbpf:"; node test/engine.mjs "$out/cases"
echo; node test/random.mjs "${RANDOM_PROGRAMS:-20000}"
