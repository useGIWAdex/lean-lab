#!/usr/bin/env bash
# The whole road for one program: prove.sh Lock | Vest | Pool | Launch | Graduate
# 1 its source theorems, 2 the file in ../build is proved by the Lean kernel, 3 the two together in one theorem.
set -euo pipefail
cd "$(dirname "$0")/changed"
m=$1; so=../../build/$(tr 'A-Z' 'a-z' <<< "$m").so
case $m in Lock) t=never_early;; Vest) t=always_the_rest;; *) t=whole_history;; esac
if grep -rnE '\b(sorry|admit|native_decide|unsafe)\b|^axiom ' $m $m.lean Seen.lean FileRuns.lean; then
  echo "A proof has a gap or a shortcut." >&2; exit 1
fi
lake build $m $m.Calls $m.File
sha256sum "$so"
rm -rf cert-$m
code=0; lake exe lean-svm certify $m.Calls $m.Program.entrypoint --so "$so" --kernel-proof --jobs 1 --write-only cert-$m || code=$?
[ $code -le 3 ]
lake exe lean-svm certify $m.Calls $m.Program.entrypoint --so "$so" --kernel-proof --jobs 1 --written cert-$m
cert=$(cd cert-$m && ls LsvmKernelCert_*.olean | sed 's/\.olean//' | grep -vE '_[A-Za-z]*[0-9]*_' | tail -1)
cat > cert-$m/Together.lean <<L
import $cert
import $m.File
open $cert
/-- The promise, for the very bytes of the file. -/
theorem together := @$m.File.$t suppliedElf certifiedElf_so
#check @together
#check @so_sha256
#print axioms together
L
LEAN_PATH=cert-$m:$(lake env printenv LEAN_PATH) lean cert-$m/Together.lean | tee cert-$m/together.txt
grep -q "axioms: \[propext, Classical.choice, Quot.sound\]" cert-$m/together.txt
grep -q "$(sha256sum < "$so" | cut -d' ' -f1)" cert-$m/together.txt
