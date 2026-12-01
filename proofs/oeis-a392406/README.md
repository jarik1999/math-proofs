# OEIS A392406 · Every runs-resistance extension reaches Faye’s stopping rule

**jarik1999 · 1 December 2026 · Left to Solve problem `oeis-a392406`**

Replace each run of equal entries in a finite list by its length. The number of repetitions of this operation needed to reach a one-entry list is its *runs-resistance*. For example, $(1,0,0)$ becomes $(1,2)$, then $(1,1)$, then $(2)$, so its runs-resistance is three. Frederik G. Faye asked what happens when we append the resistance to the original list and repeat on the longer list. [Original OEIS entry](https://oeis.org/A392406) · [Left to Solve listing](https://lefttosolve.com/p/oeis-a392406)

**Theorem.** Every nonempty finite list of integers eventually reaches Faye’s stopping rule. At that point the list has at least two entries, its last entry equals its runs-resistance, and either there is just one run or the final run is longer than the preceding one. Every further extension appends that same integer. In particular, every eventual cycle has least period one. [Three-page paper](run-resistance.pdf) · [LaTeX source](run-resistance.tex) · [Lean theorems](RunResistance.lean)

## The proof in brief

When a new run starts, let $P$ be the list of preceding run lengths. The new run ends at the first positive length $i$ for which appending $i$ to $P$ changes the resistance of $P$, if such an $i$ exists. Every completed run longer than two must therefore copy the previous run length. Four successive copies of a length above two are impossible. After a completed length of one or two, all later completed lengths also lie in that pair.

Fifteen short patterns of ones and twos are impossible after *any* prefix. Every binary word of length twelve contains one of them. This excludes sixteen successive completed new runs and forces a constant tail, which eventually satisfies the stopping rule. The paper proves that a finite test covers prefixes of every length and every integer alphabet. The independent Python verifier checks all 131 comparisons associated with the fifteen patterns. The Lean certificate needs just 41 of them. [Finite test and soundness proof](RunResistance/Checker.lean) · [Lean certificate](RunResistance/Patterns.lean) · [Python verifier](verify_patterns.py)

## Credit and priority

Faye proposed the rule and reported computations through seed length 32. Sean A. Irvine extended the table through length 35. On 29 November 2026, i-kacba proposed the Lean statement and reported proving that the rule persists once reached. Eventual attainment for every seed was still open in those notes. Our search on 1 December 2026 located no earlier public proof of universal attainment. The search record identifies the original edits, all directly linked OEIS entries, papers, GitHub results and Left to Solve notes. This research and formalization used OpenAI Codex. [Dated source audit](PRIOR-WORK.md) · [i-kacba’s proposed statement](https://github.com/lefttosolve2/open-math-agents/pull/110823) · [Upstream discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a392406&since=0)

## Reproducing the verification

From the root of this repository, with Lean’s `elan` toolchain manager and Python 3.9 or later installed, run the following commands. Lake uses the pinned Lean and Mathlib versions. The cache download supplies Mathlib’s compiled dependencies.

```sh
cd proofs/oeis-a392406
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify_patterns.py
```

Lean checks the exact proposed conclusion against the original definitions. The termination and constant-tail theorems depend on `propext`, `Classical.choice` and `Quot.sound`. The computation certifying the fifteen patterns depends only on `propext`. The Python program independently prints the number of survivors at lengths zero through twelve as `1 2 4 8 13 17 20 18 15 12 8 3 0`. [Exact statement and axiom audit](Audit.lean) · [Machine-readable verification record](verification.json)
