# Pair sums shifted by the size of the subset

Fix an integer $c$. Let $a_c(n)$ count the subsets $S$ of $\{1,\ldots,n\}$ for which no two distinct members sum to $|S|+c$. The empty subset counts once at $n=0$. The Omega Institute asked whether $A_c(x)=\sum_{n\ge0}a_c(n)x^n$ is rational for every fixed $c$. [Published question, under “What the settlement shows”](https://www.trureturing.org/research/oeis-a367400-cardinality-sum-avoiding-subsets/)

**Theorem.** Write $D(x)=1-2x+x^2-2x^3+x^4$. For every integer $c$ there exists a polynomial $P_c(x)$ with rational coefficients such that

$$
A_c(x)=\frac{P_c(x)}{D(x)(1-x)^{\max(0,-c)}}.
$$

The proof splits the subsets of $\{1,\ldots,n+1\}$ by whether they contain $n+1$. Removing $n+1$ raises the shift by one. A pair involving the removed element can interfere only when $n\le 2c$. Beyond that point $a_c(n+1)=a_c(n)+a_{c+1}(n)$. This finite boundary supplies a polynomial correction, so the known formula at $c=0$ propagates in both directions. The two-page paper proves the boundary estimate and derives the zero-shift formula from the subset count. [Two-page paper](shifted-pair-sums.pdf) · [One-page proof](short-proof.pdf) · [LaTeX source](shifted-pair-sums.tex) · [Earlier results and scope of the search](PRIOR-WORK.md)

The first public proof we located for all integer shifts is the one in this repository. GitHub recorded it on 1 December 2026 at 15:16:21 UTC. The priority record gives the dated source of the question, earlier special cases, and the results of a second search using OEIS terms and equivalent formulations. [First proof commit](https://github.com/jarik1999/math-proofs/commit/a0348ddcf7fd2f92dbd3f48b367571911fa26ca9) · [Priority record](PRIOR-WORK.md#first-public-proof-located-for-the-all-shifts-theorem)

## Lean verification

The package pins Lean 4.33.1 and Mathlib. From this directory, run the following commands with the Lean toolchain manager installed.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v ShiftedPairSums Audit
```

The statement in the audit file spells out the interval, the powerset, the predicate on distinct pairs, and the normalized polynomial denominator. The kernel reports exactly `propext`, `Classical.choice`, and `Quot.sound` for that statement, the explicit denominator theorem, the counting recurrence, and the imported zero-shift result. The standalone checker also replays all three local modules against the pinned Lean and Mathlib environment. [Lean proof](ShiftedPairSums.lean) · [Audit declarations](Audit.lean) · [Recorded commands, hashes and verdicts](verification.json)

## Credit

Gus Wiseman defined the unshifted sequence. Chai Wah Wu conjectured its rational generating function, and Jewoo Suh gave a written proof and a largest-element refinement. [OEIS A367400](https://oeis.org/A367400) · [Suh’s formalization](https://github.com/jewoo-suh/oeis-lean/blob/1b2f715df2642944650976bdbfbf7a9adf76e290/OeisLean/A367400Rec.lean)

The local copy of the zero-shift Lean proof is byte-for-byte identical to The Omega Institute’s published source at commit `4ab24b0556136a9037a2b7705cdf13ff394754c6`. That file is copyright 2026 The Omega Institute and distributed under the Apache License 2.0. The general integer-shift proof imports that theorem and checks that its counting definition agrees at $c=0$. [Upstream proof](https://github.com/the-omega-institute/trureturing/blob/4ab24b0556136a9037a2b7705cdf13ff394754c6/D5/S3/Combinatorics/CardinalitySumAvoidingSubsets.lean) · [Upstream license](https://github.com/the-omega-institute/trureturing/blob/4ab24b0556136a9037a2b7705cdf13ff394754c6/LICENSE) · [Repository license](../../LICENSE)
