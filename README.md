# Log-concavity for uniform linear hypercombs with missing teeth

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

Take a uniform loose path with n ≥ 1 edges of size ℓ ≥ 3. Fix its n+1 joints, including the two endpoints. Attach a fresh edge of size ℓ at each joint in any chosen subset S. The number of strong independent sets of size j is positive exactly for 0 ≤ j ≤ n+|S|. Its square dominates the product of the two neighboring counts at every interior index. The proof also separates the two endpoint rows and the mixed term. It assumes no real-rootedness.

## Reproduce from a clean extraction

Use Linux, Bash, GNU coreutils, GNU time, Git, Python 3.12 and Lean 4.33.1 on PATH. Supply the absolute path of a directory with the nine built packages pinned in src/lake-manifest.json. For a new environment with elan, the usual way to populate it is to run `(cd src && lake exe cache get)`, then `export MATHLIB_PACKAGES="$PWD/src/.lake/packages"`. The tested build uses a prebuilt cache with clean tracked files at the pinned commits. It does not rebuild the dependencies. Use a dedicated package directory without extra packages.

Run from the root after setting MATHLIB_PACKAGES and putting the pinned Lean binaries on PATH.

```sh
bash reproduce.sh
```

The script checks the source manifest, dependency revisions and six exact finite tests. It compiles nine modules serially, checks the complete output against expected-types.txt and expected-contract.txt and replays each module with leanchecker. Inspect evidence/runs, evidence/replays and the corresponding logs. Use a new clean extraction for every run. A separate optional check after a successful run is

```sh
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD/src"
for lib in "$MATHLIB_PACKAGES"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$lib"; done
leanchecker --fresh -v CombContract
```

## Proof map

All names are in PartialComb. CombModel defines count directly by filtering a powerset. Joint labels run from 0 through n. Spine k+1 contains joints k and k+1. The three constructors separate all labels. CombFamilies and CombGraph justify the disjoint choices of a fresh vertex and their multiplicities. The prefix_pts, prefix_edges and resume_count lemmas identify the iterative and explicit constructions. CombSolution derives base_rows and next_rows for the same S. CombOrder proves Good.step, including the signed linear coefficient in tooth_term. CombSigns proves Separate.signs. CombSolution proves all_signs and task26. CombSupport proves count_support and interior_iff. CombAudit exposes the full types and transitive axioms of 107 named theorems. CombContract imports that public entry, spells out the vertex and edge sets again, and type-checks task26, count_support and all_signs directly against Original, Support and Signs. Auxiliary types are recorded and compared bytewise, without a second independent specification for each. The external enumeration is illustrative and is never used as a proof premise.

Bowen Zuo provided the ideas, decisions and methods. AI assisted with writing code and related work. The original software is licensed under Apache-2.0. The paper is separate from the software license.
