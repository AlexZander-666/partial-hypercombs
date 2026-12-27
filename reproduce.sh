#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd "$(dirname "$0")" && pwd -P)
cd "$root"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
# Put the locked Lean toolchain on PATH before starting.
export MATHLIB_PACKAGES="${MATHLIB_PACKAGES:?set MATHLIB_PACKAGES to the absolute directory containing the nine built packages}"
mkdir -p evidence scratch
export TMPDIR="$root/scratch"
if compgen -G 'src/*.olean*' >/dev/null; then
  echo 'Use a fresh extraction, without local oleans.' >&2
  exit 2
fi
sha256sum -c SOURCE.sha256
python3 -IB verify_deps.py "$MATHLIB_PACKAGES"
python3 -IB exact.py > evidence/recomputed.json
cmp exact.json evidence/recomputed.json
echo 'All six original tests reproduced byte for byte.'
modules=(CombOrder CombSigns CombFamilies CombGraph CombModel CombSolution CombSupport CombAudit CombContract)
for module in "${modules[@]}"; do
 bash check.sh "src/$module" -DwarningAsError=true > "evidence/$module.stdout" || {
  cat "evidence/$module.stdout"; exit 1; }
 tail -1 "evidence/$module.stdout"
done
log=$(awk '$3=="src/CombAudit" && $2=="0" {print $1}' evidence/runs)
test -n "$log"
python3 -IB audit_source.py "$log.log"
cmp "$log.log" expected-types.txt
cmp "$(awk '$3=="src/CombContract" && $2=="0" {print $1}' evidence/runs).log" expected-contract.txt
bash replay.sh "${modules[@]}"
sha256sum -c --quiet SOURCE.sha256
echo 'Source hashes unchanged after all checks.'
