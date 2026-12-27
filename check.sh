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
file=$1
shift
test -f "$file.lean"
id=$(date -u +%H%M%S%N)
out="evidence/${id}_${file##*/}"
sha256sum "$file.lean" > "$out.sha"
status=0
(
 cd "${file%/*}"
 module=${file##*/}
 /usr/bin/time -f 'rc=%x user=%U sys=%S elapsed=%e peakKiB=%M' -o "$root/$out.time" nice -n 8 lean -j1 -o "$module.olean" "$@" "$module.lean"
) > "$out.log" 2>&1 || status=$?
printf '%s %s %s\n' "$out" "$status" "$file" >> evidence/runs
if ((status!=0)); then cp "$file.lean" "$out.lean"; fi
sed -n '1,115p' "$out.log"
printf '%s ' "$out"
cat "$out.time"
exit "$status"
