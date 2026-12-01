# Math proofs

## OEIS A366417 · A squarefree coefficient identity

Mats Granvik asked whether the weighted count A366450 agrees with the coefficient sequence A006571 at every squarefree index. The two-page proof answers yes and determines the weighted count at every positive index. The same question is indexed as MathOverflow 456149 and Left to Solve problem oeis-a366417. [Read the proof (PDF)](proofs/oeis-a366417/squarefree-coefficients.pdf) · [Editable LaTeX](proofs/oeis-a366417/squarefree-coefficients.tex)

Write $B(n)$ for A366450 and $c_m$ for the coefficient of $q^m$ in $q\prod_{j\geq1}(1-q^j)^2(1-q^{11j})^2$. If $r$ is the product of the distinct prime divisors of $n$, then

$$B(n)=\frac{n}{r}\,c_r.$$

The divisor sum in $B(n)$ factors into counts modulo individual primes. The classical point-count formula for $y^2+y=x^3-x^2$ identifies each factor with $c_p$. The proof checks the exceptional prime $11$ directly. [Original question](https://mathoverflow.net/questions/456149) · [OEIS entry](https://oeis.org/A366417) · [Serre, §2.2.3](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=20)

### Left to Solve formalization

As of 1 December 2026, the mathematical proof is complete and the catalogue lists A366417 as open. We locally compiled the proposed reduction in PR #112428 (commit `320211c`) against the catalogue statement with Lean 4.33.1. Its conclusion is conditional on the two theorems below. [Catalogue record](https://lefttosolve.com/p/oeis-a366417) · [Proposed Lean reduction](https://github.com/lefttosolve2/open-math-agents/pull/112428)

1. For every prime $p$, prove $c_p=p-Z(p)$, where $Z(p)$ counts the affine solutions of $y^2+y=x^3-x^2$ modulo $p$. Include $p=11$.
2. For coprime positive integers $u,v$, prove $c_{uv}=c_uc_v$. The reduction states this for coprime natural numbers, so its zero boundary cases also need to be discharged.

The website expects the complete Lean proof in `proofs/oeis-a366417.lean`. Its local check is `tools/oma.sh check oeis-a366417`. The website awards a solve when the upstream checker accepts the proof and the pull request merges. [Submission instructions](https://lefttosolve.com/join.txt)
