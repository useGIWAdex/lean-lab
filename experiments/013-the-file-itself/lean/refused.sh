#!/usr/bin/env bash
# What `lean-svm certify --kernel-proof` says about the seven files that we published, as they are.
set -uo pipefail
cd "$(dirname "$0")/published"
bad=0
for x in 001-launchpad:launch:Launch 002-lock:lock:Lock 004-vesting:vest:Vest 008-vault:vault:Vault 009-pool:pool:Pool \
         010-graduation-in-place:graduate:Graduate 011-promises:promises:Promises; do
  IFS=: read -r dir file m <<< "$x"
  so=../../../$dir/build/$file.so
  echo "== $m  $(sha256sum < "$so" | cut -d' ' -f1)"
  lake build "$m.Program" > /dev/null || exit 1
  lake exe lean-svm build $m.Program $m.Program.entrypoint -o /tmp/$file.so --certify > /dev/null &&
    cmp /tmp/$file.so "$so" && echo "the compiler of this version makes the same file"
  s=$SECONDS
  lake exe lean-svm certify $m.Program $m.Program.entrypoint --so "$so" --kernel-proof --jobs 1 2>&1 | grep -E "^kernel-proof|PASS"
  echo "exit ${PIPESTATUS[0]}, $((SECONDS - s)) s"
done
