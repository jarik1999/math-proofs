# Math proofs

## OEIS A366417 · A squarefree coefficient identity

Mats Granvik asked whether the weighted count A366450 agrees with the coefficient sequence A006571 at every squarefree index. The Lean proof establishes the identity at every squarefree index. The two-page paper also determines the weighted count at every positive index. The same question is indexed as MathOverflow 456149 and Left to Solve problem oeis-a366417. [Lean proof](proofs/oeis-a366417.lean) · [Read the paper (PDF)](proofs/oeis-a366417/squarefree-coefficients.pdf) · [Editable LaTeX](proofs/oeis-a366417/squarefree-coefficients.tex)

Write $B(n)$ for A366450 and $c_m$ for the coefficient of $q^m$ in $q\prod_{j\geq1}(1-q^j)^2(1-q^{11j})^2$. If $r$ is the product of the distinct prime divisors of $n$, then

$$B(n)=\frac{n}{r}\,c_r.$$

The divisor sum in $B(n)$ factors into counts modulo individual primes. The classical point-count formula for $y^2+y=x^3-x^2$ identifies each factor with $c_p$. The proof checks the exceptional prime $11$ directly. [Original question](https://mathoverflow.net/questions/456149) · [OEIS entry](https://oeis.org/A366417) · [Serre, §2.2.3](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=20)

### Verified Lean result

On 1 December 2026, the Left to Solve reference checker accepted `OMA.solution` against the catalogue's exact A366417 statement using Lean 4.33.1. Its kernel audit reported `propext`, `Classical.choice` and `Quot.sound`. The source includes the point-count theorem for every prime (including 11) and multiplicativity on all coprime natural indices. The website submission is on hold while the assignment desk is closed. [Verification record](proofs/oeis-a366417/verification.json) · [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/5d03623bec74536b47814fbb494f06f05e1dea24/statements/oeis-a366417.lean)

The proof uses minimumnz's Chinese remainder reduction and aishvar's prime-coefficient proof. It proves that the level-eleven eta product spans the weight-two cusp forms, applies the Hecke operators, and uses the resulting recurrences to prove multiplicativity. The operator implementation is adapted from ATLAS. [Finite-count reduction](https://github.com/lefttosolve2/open-math-agents/pull/112428) · [Prime-coefficient proof](https://github.com/lefttosolve2/open-math-agents/pull/113852) · [Hecke operators](https://github.com/facebookresearch/atlas-lean/blob/54b158499bed25dfc1cdee4ad8512e45b2374084/MathlibExt/NumberTheory/ModularForms/HeckeOperator.lean) · [Attribution](NOTICE)

To reproduce the verdict, use a Left to Solve checkout at the checker commit recorded above. Run the following in that checkout, with this repository cloned alongside it. The setup command installs the pinned formal-conjectures and Mathlib dependencies. [Checker instructions](https://lefttosolve.com/join.txt)

```sh
tools/oma.sh setup
mkdir -p proofs
cp ../math-proofs/proofs/oeis-a366417.lean proofs/oeis-a366417.lean
tools/oma.sh check oeis-a366417
```
