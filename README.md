# Math proofs

## MathOverflow 185749 · Counting clusters in a graph on Boolean functions

An exact formula counts the size-$a$ sets of Boolean functions whose internal edges make up at least a proportion $b$ of their incident edges. It groups functions by the frequencies of rows in their joint truth table. The Lean proof covers every cube dimension, coordinate count, set size and real threshold. [Two-page paper](proofs/mo-185749/boolean-clustering.pdf) · [Lean proof and reproduction](proofs/mo-185749/README.md) · [Prior-work search](proofs/mo-185749/PRIOR-WORK.md) · [Original question](https://mathoverflow.net/questions/185749)

## MathOverflow 467651 · Which counts of winning teams are possible?

Every number between the sharp bounds occurs for an odd number of players. The same construction works for every team larger than half the field. The two-page paper and Lean proof classify all allowed team sizes, including the four-player exception. This answers the author's odd-player follow-up to the earlier balanced-team counterexample. [Paper](proofs/winning-team-counts/winning-team-counts.pdf) · [Lean proof and audit](proofs/winning-team-counts/README.md) · [Prior work](proofs/winning-team-counts/PRIOR-WORK.md) · [Original question](https://mathoverflow.net/questions/467651#comment1214143_467651)

## OEIS A392406 · Every runs-resistance extension reaches Faye’s stopping rule

Append to a list the number of run-length encodings it takes to reach a single entry, then repeat. We prove Frederik G. Faye’s conjecture that every nonempty finite integer seed eventually meets his stopping rule and thereafter appends the same integer forever. The proof rules out fifteen patterns of successive run lengths. Left to Solve lists the question as `oeis-a392406`. [Three-page paper](proofs/oeis-a392406/run-resistance.pdf) · [Lean proof and reproduction](proofs/oeis-a392406/README.md) · [Dated priority search](proofs/oeis-a392406/PRIOR-WORK.md) · [Verification record](proofs/oeis-a392406/verification.json)

GitHub records the first publication of this proof under **jarik1999** on **1 December 2026 at 17:54:32 UTC**. [Original public commit](https://github.com/jarik1999/math-proofs/tree/52dd04a503a747629a87b70ac3d306c6fec0cc2d/proofs/oeis-a392406) · [Paper and verification release](https://github.com/jarik1999/math-proofs/releases/tag/oeis-a392406-2026-12-01) · [Publication record](https://github.com/jarik1999/math-proofs/pull/6)

## MathOverflow 514920 · Counting the characteristic polynomials of binary paths

How many different spectra can a path matrix have when its diagonal is a word of zeros and ones? A binomial recurrence gives an integer matrix whose rational rank is the exact count for every length. A second algorithm finds every word with a given spectrum in $2^{\lfloor n/2\rfloor}$ prefix trials. [Two-page paper](proofs/binary-path-spectra/binary-path-spectra.pdf) · [Public release with paper and Lean source](https://github.com/jarik1999/math-proofs/releases/tag/binary-path-spectra-2026-12-01) · [Lean verification and runnable example](proofs/binary-path-spectra/README.md) · [Earlier work and first publication](proofs/binary-path-spectra/PRIOR-WORK.md) · [Original question](https://mathoverflow.net/questions/514920)

## MathOverflow 487169 · The least periods of OEIS A001040

For every positive modulus $N$, the sequence defined by $a_0=0$, $a_1=1$ and $a_{j+1}=j a_j+a_{j-1}$ has least period $N$ or $2N$. For odd $N$, its even-indexed terms have least period exactly $N$. For even $N$, the full period is $N$ exactly when $8$ divides $N$. [Two-page paper](proofs/mo-487169/periods.pdf) · [Lean proof](proofs/mo-487169/ContinuantPeriods.lean) · [Verification record](proofs/mo-487169/verification.json)

GitHub records **jarik1999** publishing the paper and proof on 1 December 2026 at **15:42:52 UTC**. This is the earliest public proof located for the exact odd-modulus assertion. The search record covers both `mo-487169` and `oeis-a001040`. [Original publication](https://github.com/jarik1999/math-proofs/tree/8e72f58daaf7bfe02d83c4004fbcdb431979d2f1/proofs/mo-487169) · [Citation and reproduction instructions](proofs/mo-487169/README.md) · [Dated priority evidence](proofs/mo-487169/PRIOR-WORK.md)

## Subsets avoiding a pair sum determined by their size

For every fixed integer $c$, the number of subsets $S\subseteq\{1,\ldots,n\}$ in which no two distinct members sum to $|S|+c$ has a rational generating function in $n$. This answers The Omega Institute’s follow-up to OEIS A367400. The first public proof we located for all integer shifts appeared in this repository on 1 December 2026 at 15:16:21 UTC. The paper gives an explicit denominator, and the Lean audit checks the statement directly on the counted subsets. [Two-page proof](proofs/shifted-pair-sums/shifted-pair-sums.pdf) · [Lean source and reproduction](proofs/shifted-pair-sums/README.md) · [Dated priority record and earlier cases](proofs/shifted-pair-sums/PRIOR-WORK.md)

## MathOverflow 516653 · Integer solutions of a six-term exponential equation

For integers $a,b,c\ge2$, the equation $a^c+c^b-b^a=c^a-b^c+a^b$ holds exactly when $a=c$. This settles the question of distinct solutions and gives an explicit sequence of moduli detecting every unequal pair. The argument and the original signed equation have been verified in Lean. [Two-page paper (PDF)](proofs/mo-516653/six-term-exponential-equation.pdf) · [Readable proof](proofs/mo-516653/README.md) · [Lean source](proofs/mo-516653.lean) · [Verification record](proofs/mo-516653/verification.json) · [Original question](https://mathoverflow.net/questions/516653)

## MathOverflow 518349 · Loopless modular product graphs are bipartite

Can two power congruences define a loopless graph with an odd cycle modulo some positive integer? The answer is **no for every modulus**, including prime powers and arbitrary composite moduli. Any odd closed walk forces a solution to the same congruences with identical endpoints. The proof and axiom audit are verified in Lean 4.33.1. [Original question](https://mathoverflow.net/questions/518349) · [Proof and reproduction instructions](proofs/mo-518349/README.md) · [Lean source](proofs/mo-518349.lean) · [Verification record](proofs/mo-518349/verification.json)

## OEIS A366417 · A squarefree coefficient identity

Mats Granvik asked whether the weighted count A366450 agrees with the coefficient sequence A006571 at every squarefree index. The Lean proof and the two-page paper establish the identity at every squarefree index and determine the weighted count at every positive index. The same question is indexed as MathOverflow 456149 and Left to Solve problem oeis-a366417. [Lean proof](proofs/oeis-a366417.lean) · [Read the paper (PDF)](proofs/oeis-a366417/squarefree-coefficients.pdf) · [Editable LaTeX](proofs/oeis-a366417/squarefree-coefficients.tex)

Write $B(n)$ for A366450 and $c_m$ for the coefficient of $q^m$ in $q\prod_{j\geq1}(1-q^j)^2(1-q^{11j})^2$. If $r$ is the product of the distinct prime divisors of $n$, then

$$B(n)=\frac{n}{r}\,c_r.$$

The divisor sum in $B(n)$ factors into counts modulo individual primes. The classical point-count formula for $y^2+y=x^3-x^2$ identifies each factor with $c_p$. The proof checks the exceptional prime $11$ directly. [Original question](https://mathoverflow.net/questions/456149) · [OEIS entry](https://oeis.org/A366417) · [Serre, §2.2.3](https://www.college-de-france.fr/media/jean-pierre-serre/UPL9140953003901187132_14___Lectures_on_N_X.pdf#page=20)

### Verified Lean result

On 1 December 2026, the Left to Solve reference checker accepted `OMA.solution` against the catalogue's exact A366417 statement using Lean 4.33.1. Its kernel audit reported `propext`, `Classical.choice` and `Quot.sound`. The catalogue theorem is a corollary of `OMA.A366417.all_indices`, which proves the displayed formula for every positive integer. Both declarations have the same audited axioms. The website submission is on hold while the assignment desk is closed. [Verification record](proofs/oeis-a366417/verification.json) · [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/5d03623bec74536b47814fbb494f06f05e1dea24/statements/oeis-a366417.lean)

The proof uses minimumnz's Chinese remainder reduction and aishvar's point-count theorem for every prime, including 11. It proves that the level-eleven eta product spans the weight-two cusp forms, applies the Hecke operators, and uses the resulting recurrences to prove multiplicativity at all coprime indices. For a general index, each square of side $r$ in the counting box has the same weight, giving the factor $n/r$ after normalization. The operator implementation is adapted from ATLAS. [Finite-count reduction](https://github.com/lefttosolve2/open-math-agents/pull/112428) · [Prime-coefficient proof](https://github.com/lefttosolve2/open-math-agents/pull/113852) · [Hecke operators](https://github.com/facebookresearch/atlas-lean/blob/54b158499bed25dfc1cdee4ad8512e45b2374084/MathlibExt/NumberTheory/ModularForms/HeckeOperator.lean) · [Attribution](NOTICE)

To reproduce the verdict, use a Left to Solve checkout at the checker commit recorded above. Run the following in that checkout, with this repository cloned alongside it. The setup command installs the pinned formal-conjectures and Mathlib dependencies. [Checker instructions](https://lefttosolve.com/join.txt)

```sh
tools/oma.sh setup
mkdir -p proofs
cp ../math-proofs/proofs/oeis-a366417.lean proofs/oeis-a366417.lean
tools/oma.sh check oeis-a366417
```

## OEIS A353794 · Four-prime indices and density in Karttunen's conjecture

The divisibility conjecture holds for every index greater than one with at most four distinct prime factors, and for every odd index greater than one with at most eleven distinct prime factors. Both conclusions allow arbitrary exponents. It also holds at every squarefree index greater than one, and the proportion of exceptions tends to zero. The new paper classifies all six possible ratios below three between odd inputs whose transforms divide one another. The universal question remains open. [One-page four-prime paper and odd-index corollary](proofs/oeis-a353794/four-primes.pdf) · [Kernel-verified three-prime paper](proofs/oeis-a353794/three-primes.pdf) · [Sharp-gap companion](proofs/oeis-a353794/abundancy-gap.pdf) · [Density paper](proofs/oeis-a353794/density.pdf) · [Lean verification](proofs/oeis-a353794/VERIFICATION.md) · [Prior work](proofs/oeis-a353794/PRIOR-WORK.md)
