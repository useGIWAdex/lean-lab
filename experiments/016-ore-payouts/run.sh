#!/usr/bin/env bash
# Checks the proofs, then plays made-up rounds and calls in any order with ORE's own code and compares every number with ours.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
commit=bb6cad010572a99b411322a43b2a75c614d2339a
rounds=${1:-20000}
games=${2:-1000}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

cd "$here/lean"
lake build
if grep -rnE '\b(sorry|axiom|native_decide)\b' --include='*.lean' Ore | grep -v 'print axioms'; then echo "not a full proof"; exit 1; fi
lake env lean Ore/Axioms.lean | tee "$work/axioms"
if grep -o '\[.*\]' "$work/axioms" | tr -d '[],' | tr ' ' '\n' | grep -vE '^(propext|Classical.choice|Quot.sound|)$'; then
  echo "an assumption that we didn't expect"; exit 1
fi

mkdir "$work/src"
for f in api/src/state/round.rs program/src/{checkpoint,deploy,reset,close}.rs; do
  curl -sSfL "https://raw.githubusercontent.com/regolith-labs/ore/$commit/$f" -o "$work/src/$(basename $f)"
done
node "$here/test/extract.mjs" "$work/src" "$work/ore.rs"
rustc -O -C overflow-checks=on -o "$work/ore" "$work/ore.rs"
"$work/ore" "$rounds" > "$work/rounds"
lake exe compare "$work/rounds"

# The comparison has to notice a wrong number: the same rounds with a fee of one in eleven instead of one in ten.
sed 's|/ 10)|/ 11)|' "$work/ore.rs" > "$work/wrong.rs"
if cmp -s "$work/ore.rs" "$work/wrong.rs"; then echo "nothing was changed"; exit 1; fi
rustc -O -o "$work/wrong" "$work/wrong.rs"
"$work/wrong" 50 > "$work/wrong-rounds"
if lake exe compare "$work/wrong-rounds" 2> "$work/said"; then echo "the comparison missed a changed fee"; exit 1; fi
echo "with a changed fee it stops: $(cat "$work/said")"

# The way of the SOL: deposits, draws, payments and closings in any order, 200 calls a game.
node "$here/test/flow.mjs" "$work/src" "$work/flow.rs"
rustc --edition 2021 -O -C overflow-checks=on -o "$work/flow" "$work/flow.rs"
"$work/flow" "$games" 200 > "$work/calls" 2> "$work/short"
grep -x "0 calls failed because an account couldn't pay" "$work/short"
lake exe compareflow "$work/calls"

# The same calls without the line that stops a second payment. The comparison has to notice.
sed 's/if miner.checkpoint_id == miner.round_id {/if false {/' "$work/flow.rs" > "$work/twice.rs"
if cmp -s "$work/flow.rs" "$work/twice.rs"; then echo "nothing was changed"; exit 1; fi
rustc --edition 2021 -O -o "$work/twice" "$work/twice.rs"
"$work/twice" 50 200 > "$work/twice-calls"
if lake exe compareflow "$work/twice-calls" 2> "$work/said"; then echo "the comparison missed a second payment"; exit 1; fi
echo "with a second payment it stops: $(cat "$work/said")"
