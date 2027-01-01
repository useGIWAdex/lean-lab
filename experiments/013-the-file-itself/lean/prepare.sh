#!/usr/bin/env bash
# Makes the two folders that the checks run in, next to this script:
#   published/  our seven programs as they are in the experiments 001, 002, 004, 008, 009, 010 and 011
#   changed/    six of them with the small changes of patches/, their proofs, and the new files of this experiment
set -euo pipefail
cd "$(dirname "$0")"
all="001-launchpad:Launch 002-lock:Lock 004-vesting:Vest 008-vault:Vault 009-pool:Pool 010-graduation-in-place:Graduate 011-promises:Promises"
mkdir -p .packages published changed
for d in published changed; do
  for x in $all; do
    [ $d = changed ] && [[ $x =~ Vault ]] && continue
    cp -r "../../${x%:*}/lean/${x#*:}" "../../${x%:*}/lean/${x#*:}.lean" $d/
  done
  { echo 'packagesDir = "../.packages"'; cat lakefile.toml; } > $d/lakefile.toml
  cp lean-toolchain $d/
done
for m in Lock Vest Pool Launch Graduate Promises; do
  [ ! -s patches/$m.patch ] || patch -s -p1 -d changed < patches/$m.patch
  cp $m/*.lean changed/$m/
done
cp Seen.lean FileRuns.lean changed/
