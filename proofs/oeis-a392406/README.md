# OEIS A392406 · Every runs-resistance extension reaches Faye’s stopping rule

**jarik1999 · 1 December 2026 · Left to Solve problem `oeis-a392406`**

Replace each run of equal entries in a finite list by its length. The number of repetitions of this operation needed to reach a one-entry list is its *runs-resistance*. For example, $(1,0,0)$ becomes $(1,2)$, then $(1,1)$, then $(2)$, so its runs-resistance is three. Frederik G. Faye asked what happens when we append the resistance to the original list and repeat on the longer list. [Original OEIS entry](https://oeis.org/A392406) · [Left to Solve listing](https://lefttosolve.com/p/oeis-a392406)

**Theorem.** Every nonempty finite list of integers eventually reaches Faye’s stopping rule. At that point the list has at least two entries, its last entry equals its runs-resistance, and either there is just one run or the final run is longer than the preceding one. Every further extension appends that same integer. In particular, every eventual cycle has least period one. [Three-page paper](run-resistance.pdf) · [LaTeX source](run-resistance.tex) · [Lean theorems](RunResistance.lean)

## The proof in brief

When a new run starts, let $P$ be the list of preceding run lengths. The new run ends at the first positive length $i$ for which appending $i$ to $P$ changes the resistance of $P$, if such an $i$ exists. Every completed run longer than two must therefore copy the previous run length. Four successive copies of a length above two are impossible. After a completed length of one or two, all later completed lengths also lie in that pair.

Fifteen short patterns of ones and twos are impossible after *any* prefix. Every binary word of length twelve contains one of them. This excludes sixteen successive completed new runs and forces a constant tail, which eventually satisfies the stopping rule. The paper proves that a finite test covers prefixes of every length and every integer alphabet. The independent Python verifier checks all 131 comparisons associated with the fifteen patterns. The Lean certificate needs just 41 of them. [Finite test and soundness proof](RunResistance/Checker.lean) · [Lean certificate](RunResistance/Patterns.lean) · [Python verifier](verify_patterns.py)

## Credit and priority

GitHub records **jarik1999** publishing the complete paper and Lean proof on **1 December 2026 at 17:54:32 UTC** (23:24:32 India time). The public branch-creation event identifies the original commit `52dd04a503a747629a87b70ac3d306c6fec0cc2d`. The PDF, the main Lean file, the audit and the verification record were downloaded without authentication and matched that commit byte for byte. [Original public version](https://github.com/jarik1999/math-proofs/tree/52dd04a503a747629a87b70ac3d306c6fec0cc2d/proofs/oeis-a392406) · [GitHub activity record](https://api.github.com/repos/jarik1999/math-proofs/activity?ref=refs%2Fheads%2Fresearch%2Fa392406-run-resistance&per_page=100) · [Publication PR 6](https://github.com/jarik1999/math-proofs/pull/6)

Faye proposed the rule and reported computations through seed length 32. Sean A. Irvine extended the table through length 35. On 29 November 2026, i-kacba proposed the Lean statement and reported proving that the rule persists once reached. Eventual attainment for every seed was still open in those notes. Our search on 1 December 2026 located no earlier public proof of universal attainment. The search record identifies the original edits, all directly linked OEIS entries, papers, GitHub results and Left to Solve notes. This research and formalization used OpenAI Codex. [Dated source audit](PRIOR-WORK.md) · [i-kacba’s proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/110823) · [Upstream discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a392406&since=0)

## Reproducing the verification

From the root of this repository, with Lean’s `elan` toolchain manager and Python 3.9 or later installed, run the following commands. Lake uses the pinned Lean and Mathlib versions. The cache download supplies Mathlib’s compiled dependencies.

```sh
cd proofs/oeis-a392406
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v RunResistance
lake env leanchecker -v --fresh RunResistance
python3 verify_patterns.py
```

Lean checks the exact proposed conclusion against the original definitions. The termination and constant-tail theorems depend on `propext`, `Classical.choice` and `Quot.sound`. The computation certifying the fifteen patterns depends only on `propext`. After a clean build, `leanchecker` replayed all seven project modules. A separate `--fresh` run replayed the proof and its imported environment from an empty kernel environment. That run took 18 minutes 52 seconds on the verification machine. The Python program independently prints the number of survivors at lengths zero through twelve as `1 2 4 8 13 17 20 18 15 12 8 3 0`. [Exact statement and axiom audit](Audit.lean) · [Machine-readable verification record](verification.json) · [Dated kernel replay receipt](https://github.com/jarik1999/math-proofs/releases/download/oeis-a392406-2026-12-01/fresh-kernel-replay.json)

For a shorter check after building, run `LEAN_NUM_THREADS=1 lake env lean --run tools/ReplayTheorems.lean`. This replay starts with the three final theorems, follows their dependencies, and checks all 6,231 declarations in an empty kernel environment. It rejects any axiom outside the three listed above and checks that each target is present as a theorem of its original type. The recorded run took 1 minute 50 seconds. [Replay driver](tools/ReplayTheorems.lean)
