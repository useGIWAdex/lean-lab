#!/usr/bin/env bash
# Checks every proof of this experiment, then that the theorems rest on Lean's three standard axioms only.
set -euo pipefail
cd "$(dirname "$0")"

if grep -rnE '\b(sorry|admit|native_decide|unsafe)\b|^axiom ' Graduation Graduation.lean; then
  echo "A proof has a gap or a shortcut." >&2; exit 1
fi

lake build
lake env lean Check.lean | tee /tmp/axioms.txt
out=$(tr '\n' ' ' < /tmp/axioms.txt)

want=$(grep -c '^#print axioms' Check.lean)
got=$(grep -oE "depends on axioms|does not depend on any axioms" <<< "$out" | wc -l)
[ "$want" = "$got" ] || { echo "Expected $want theorems, saw $got." >&2; exit 1; }

left=$(grep -oE '\[[^]]*\]' <<< "$out" | tr -d '[] ' | tr ',' '\n' | sort -u | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
[ -z "$left" ] || { echo "Unexpected axioms: $left" >&2; exit 1; }
echo "$got theorems checked."
