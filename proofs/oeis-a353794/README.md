# OEIS A353794 · Four-prime indices, exact ratios and a density-one theorem

Antti Karttunen asked whether A353793(n) divides A353794(n) only at n = 1. We prove the conjecture for every n > 1 with at most four distinct prime factors, for every odd n > 1 with at most eleven distinct prime factors, and for every squarefree n > 1. The set of exceptional indices has natural density zero. The universal conjecture remains open. [Original OEIS entry](https://oeis.org/A353794) · [Left to Solve listing](https://lefttosolve.com/p/oeis-a353794)

The one-page supplement proves the four-prime and odd-index results by combining our exact ratio theorem with published theorems of Sun and He and of Nielsen. Lean checks the divisor-sum reduction and the implication from the classifications. The cited classifications are external inputs to the paper. An independent exact interval computation also excludes the three candidate abundancies at four-prime inputs. [Four-prime paper](four-primes.pdf) · [LaTeX source](four-primes.tex) · [Lean reduction](Deficiency.lean) · [Independent checker](check_four.py)

The four-page three-prime paper classifies the ratios b/a < 3 for which A353791(a) divides A353791(b), for positive odd a,b. Exactly six occur. For any odd shifted input m > 1 of ordinary abundancy below 13/5, the divisibility in Karttunen's question is equivalent to σ(m)/m being one of 5/3, 17/9 or 2. An interval argument excludes all three at three-prime indices for every choice of exponents. [Read the three-prime paper](three-primes.pdf) · [LaTeX source](three-primes.tex) · [Lean proofs](Abundancy.lean) · [Independent interval counts](check_three.py)

The four-page companion constructs the rational multiplicative weight behind the classification. It proves the optimal gap b/a ≥ 5/3 for proper divisibility and gives a separate two-prime proof using congruences modulo 10. The pair (3,5) attains equality. [Read the sharp-gap paper](abundancy-gap.pdf) · [LaTeX source](abundancy-gap.tex)

The three-page density paper starts with the sequences at n = 10. It proves the squarefree and density results and explains why the universal conjecture would rule out odd perfect numbers. [Read the density paper](density.pdf) · [LaTeX source](density.tex)

The Lean project verifies the density in the original indices. For every positive integer K it also gives a finite bound B such that E(X) ≤ B + X/K for every X. A separate search excludes all 799,137 nontrivial repeated parts of the shifted input through 10¹², including every squarefree completion of each. [Lean proof](PrimeSupport.lean) · [Verification and computation](VERIFICATION.md) · [Prior work and dated sources](PRIOR-WORK.md)

Jarik Karsten, 2 December 2026. Prepared with OpenAI Codex. The research branch records a partial answer to the listed question.
