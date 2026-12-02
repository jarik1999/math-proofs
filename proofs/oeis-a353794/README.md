# OEIS A353794 · Two-prime indices, a sharp gap and a density-one theorem

Antti Karttunen asked whether A353793(n) divides A353794(n) only at n = 1. We prove the conjecture for every n > 1 with at most two distinct prime factors, and for every squarefree n > 1. The set of exceptional indices has natural density zero. The universal conjecture remains open. [Original OEIS entry](https://oeis.org/A353794) · [Left to Solve listing](https://lefttosolve.com/p/oeis-a353794)

The four-page paper proves the two-prime result with unrestricted exponents. It constructs a rational multiplicative weight that recovers an odd input from its A353791 value. If the value at an odd a properly divides the value at an odd b, then b/a ≥ 5/3. The pair (3,5) attains equality. This also proves the conjecture whenever the shifted input m has σ(m)/m < 5/3. [Read the two-prime paper](abundancy-gap.pdf) · [LaTeX source](abundancy-gap.tex) · [Lean proof](Abundancy.lean)

The three-page density paper starts with the sequences at n = 10. It proves the squarefree and density results and explains why the universal conjecture would rule out odd perfect numbers. [Read the density paper](density.pdf) · [LaTeX source](density.tex)

The Lean project verifies the density in the original indices. For every positive integer K it also gives a finite bound B such that E(X) ≤ B + X/K for every X. A separate search excludes all 799,137 nontrivial repeated parts of the shifted input through 10¹², including every squarefree completion of each. [Lean proof](PrimeSupport.lean) · [Verification and computation](VERIFICATION.md) · [Prior work and dated sources](PRIOR-WORK.md)

Jarik Karsten, 2 December 2026. Prepared with OpenAI Codex. The research branch records a partial answer to the listed question.
