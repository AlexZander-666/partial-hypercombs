#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd "$(dirname "$0")" && pwd -P)
cd "$root"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export TMPDIR="$root/scratch"
dep="${MATHLIB_PACKAGES:?}"
export LEAN_PATH="$root/src"
for path in "$dep"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$path"; done
test "$#" -gt 0
for module in "$@"; do
 [[ "$module" =~ ^Comb[A-Za-z0-9]+$ ]] && test -f "src/$module.olean" || exit 2
 id=$(date -u +%H%M%S%N)
 out="evidence/${id}_${module}_kernel"
 sha256sum "src/$module.lean" "src/$module.olean" > "$out.sha"
 status=0
 /usr/bin/time -f 'rc=%x user=%U sys=%S elapsed=%e peakKiB=%M' -o "$out.time" nice -n 8 leanchecker -v "$module" > "$out.log" 2>&1 || status=$?
 printf '%s %s %s\n' "$out" "$status" "$module" >> evidence/replays
 cat "$out.log" "$out.time"
 test "$status" = 0 || exit "$status"
 grep -Fxq "replaying $module" "$out.log" || exit 3
done
