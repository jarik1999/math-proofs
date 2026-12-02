# A density-one theorem for OEIS A353794

Antti Karttunen asked whether A353793(n) divides A353794(n) only at n = 1. We prove the conjecture for every squarefree n > 1. If E(X) counts exceptions among the positive indices at most X, then E(X)/X tends to zero. The exact conjecture remains open. [Original OEIS entry](https://oeis.org/A353794) · [Left to Solve listing](https://lefttosolve.com/p/oeis-a353794)

The three-page paper begins with the two sequences evaluated at n = 10. It gives an elementary proof of both results and explains why the universal conjecture would rule out odd perfect numbers. [Read the paper](density.pdf) · [LaTeX source](density.tex)

The Lean project verifies the density in the original indices. For every positive integer K it also gives a finite bound B such that E(X) ≤ B + X/K for every X. A separate search excludes all 799,137 nontrivial repeated parts of the shifted input through 10¹², including every squarefree completion of each. [Lean proof](PrimeSupport.lean) · [Verification and computation](VERIFICATION.md) · [Prior work and dated sources](PRIOR-WORK.md)

Jarik Karsten, 2 December 2026. Prepared with OpenAI Codex. The research branch records a partial answer to the listed question.
