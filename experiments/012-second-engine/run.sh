#!/usr/bin/env bash
# Records the tests of our seven programs, then gives every recorded step to both engines. Needs Node 22 and Rust 1.97.1.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
for t in 001-launchpad:launch 002-lock:lock 004-vesting:vest 008-vault:vault 009-pool:pool 010-graduation-in-place:graduate 011-promises:promises; do
  dir=../${t%%:*}; [ -d "$dir/node_modules" ] || npm ci --silent --prefix "$dir"; RECORD="$out/${t%%:*}" node --import ./record.mjs "$dir/test/${t##*:}.mjs" > /dev/null; echo "recorded ${t%%:*}"
done
cd engines && cargo run --release --locked --quiet -- "$out"/*
