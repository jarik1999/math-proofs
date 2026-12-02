# Verification of the density, ratio, three-prime and deficiency theorems

Verified on 2 December 2026 with Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, on arm64 macOS. The project pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The build used the pinned package sources and cached mathlib objects. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

## Reproduce the formal proof

From this directory, with the pinned Lean toolchain installed, run the following commands. The first command obtains precompiled mathlib dependencies for a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v PrimeSupport
lake env leanchecker -v Abundancy
lake env leanchecker -v Deficiency
lake env lean --run Replay.lean
```

`lake build` compiled all three proof modules. The axiom audit reported exactly `propext`, `Classical.choice`, and `Quot.sound` for each of the 23 theorems below. Lean's `leanchecker` replayed each module against its imports. A separate run collected all 32,466 declarations in the 23 theorems' dependency closure, checked the axiom allowlist, replayed them into an empty Lean kernel environment, and compared each resulting theorem type with its original. All 23 passed. Both replay checks use Lean's own kernel. Earlier replays covered 14,155, 32,273 and 32,448 declarations. [Axiom audit](Audit.lean) · [Dependency replay](Replay.lean) · [Density-only record](https://github.com/jarik1999/math-proofs/blob/bb010f90d726f1aa2c90acb72c84b00c11ab8629/proofs/oeis-a353794/VERIFICATION.md) · [Two-prime record](https://github.com/jarik1999/math-proofs/blob/f5bdc5174d67dc148b0c8ac694512ad368df4c9a/proofs/oeis-a353794/VERIFICATION.md)

| Declaration in `PrimeSupport` | What it checks |
| --- | --- |
| `support_obstruction` | A prime dividing the first input whose size exceeds every prime factor of the second input prevents divisibility of their transformed values, provided it is odd. |
| `A353794_squarefree` | Nondivisibility for every squarefree original index n > 1. |
| `repeated_prime_bound` | Bounding the divisor sums from repeated factors in an exceptional index bounds every input prime. |
| `large_square_divisor` | For every K, sufficiently large exceptions have a divisor d² with d > K. |
| `count_bound` | For every K ≥ 1 there is a B with E(X) ≤ B + X/K for all X. |
| `density_zero` | The real sequence E(X)/X converges to zero as X tends to infinity. |
| `mass_F` | The rational weight of F(m) equals m² for every odd m. |
| `divisibility_gap` | If F(a) divides F(b) for odd a,b, then a=b or 5a ≤ 3b. |
| `gap_attained` | F(3)=4 and F(5)=12, attaining the gap. |
| `sigma_gap` | The odd part b of the divisor sum of an exceptional shifted input m equals m or satisfies 5m ≤ 3b. |
| `low_abundancy` | Nondivisibility for odd m > 1 with 3σ(m) < 5m. |
| `A353794_prime_power` | Nondivisibility at every prime power with positive exponent in the original indices. |
| `A353794_two_prime_powers` | Nondivisibility at original indices of the form pᵃqᵇ with p < q prime, a > 0 and b ≥ 0. |
| `A353794_at_most_two` | Nondivisibility for every original n > 1 with n.primeFactors.card ≤ 2. |
| `mass_le_nine_iff` | Classifies all positive integer quotients of weight at most 9, without a bound on the quotient. |
| `divisibility_below_three` | Gives both directions of the six-ratio characterization for all odd inputs a,b with b < 3a. |
| `sigma_divisibility_below_three` | Applies the characterization to the odd part of the divisor sum in the exact conjecture. |
| `A353794_three_prime_powers` | Nondivisibility at original indices pᵃqᵇrᶜ for all ordered distinct primes and all positive exponents. |
| `A353794_at_most_three` | Nondivisibility for every original n > 1 with n.primeFactors.card ≤ 3. |
| `abundancy_below_thirteen_fifths` | If m > 1 is odd and σ(m)/m < 13/5, the exact divisibility holds if and only if σ(m)/m equals 5/3, 17/9 or 2. |
| `deficiency_criterion` | Below 13/5, exceptions are precisely perfect inputs or deficient-perfect inputs whose omitted divisor is m/3 or m/9. |
| `exception_iff_perfect_of_three_not_dvd` | Below 13/5, divisibility is equivalent to perfection for an odd input coprime to 3. |
| `exclude_from_classifications` | Nondivisibility follows from two explicit premises excluding perfection and fixing the deficient-perfect pair. |

`shift` sends the prime at each position to the next one and preserves exponents. `F` is the prime-factor product in A353791. `σ 1` is mathlib's sum of positive divisors. `Exception` compares `F (shift n)` with `F (σ 1 (shift n))` at n > 1. `exceptionCount` counts this predicate on the integers from 1 through X. All three theorem modules are free of `sorry`, `admit`, `native_decide`, `unsafe`, and added axioms. [Definitions and density proof](PrimeSupport.lean) · [Weight and two-prime proof](Abundancy.lean)

## Scope of the four-prime and odd-index proofs

The one-page paper proves the conjecture at all indices with at most four distinct prime factors and at odd indices with at most eleven. Lean verifies the new deficiency criterion in both directions and its use given the classical classifications. The four-prime and eleven-prime corollaries rely on published theorems of Sun and He and of Nielsen. This project has no end-to-end Lean proof of those two corollaries. The unconditional result for up to three primes is fully kernel-checked. [Paper](four-primes.pdf) · [Lean proof](Deficiency.lean) · [Earlier work](PRIOR-WORK.md)

As an independent computational check of the four-prime case, run `python check_four.py`. Write the shifted input as m = pᵃqᵇrᶜsᵈ with increasing odd prime bases. At target 2, p ≥ 5 gives an upper bound (5/4)(7/6)³ < 2. The other two targets force 3 to divide m. Thus p = 3. The smallest possible target is 5/3, while q ≥ 30 would give an upper bound (3/2)(30/29)³ < 5/3. For either deficient target, σ(m) is odd, so none of the four exponents can be one. At target 5/3, q = 5 or 7 would already give I(m) ≥ (13/9)(57/49) > 5/3. Finally r ≥ 272 would give I(m) < (3/2)(5/4)(272/271)² < 17/9. The sole remaining target 5/3 has q ≥ 11 and hence I(m) < (3/2)(11/10)(272/271)² < 5/3. This bounds only the first three primes.

The checker starts s in the entire interval [r+1, ∞). It splits a finite prime interval at its midpoint, and an infinite interval at twice its lower endpoint. It splits an exponent tail into its first integer and the remaining tail. The local factor 1+1/p+⋯+1/pᵉ increases with e and decreases with p. The upper endpoint p/(p−1) is strict whenever the exponent is free. A surviving interval at depth 52 raises an error. The independent run excluded 5/3 in 14,333 intervals, 17/9 in 19,096, and 2 in 4,240, with maximum depths of 40, 52 and 31. The 37,669 intervals cover arbitrary fourth primes and all allowed exponents. This computation uses exact rational arithmetic in Python. [Independent checker](check_four.py)

## Searching by quotient and by abundancy

The five proper ratios found in the initial experiment below now have a proof of exhaustiveness for every quotient. Simultaneous induction reduces both weight inequalities to explicit lists. Each finite table in that proof is checked by the Lean kernel. The three-prime proof tests 435 prime pairs against three rational targets. For each exponent it covers both the exact lower endpoint and the entire infinite tail above it. The soundness theorem `checkBox_sound` proves that this covers every exponent. The finite certificate uses `decide +kernel`. [Three-prime paper](three-primes.pdf) · [Lean proof](Abundancy.lean)

An independent evaluation using `python check_three.py` reproduced 877 intervals for 5/3, 839 for 17/9 and 467 for 2, with respective maximum split depths of 11, 13 and 7. The Python program evaluates a closed geometric-series formula. Lean uses a recurrence and proves its connection to the divisor sum. [Independent checker](check_three.py)

The new Python experiment uses exact fractions and independently checks F(a)=kF(b) for each reduced ratio a/b it reports. For 1 ≤ k ≤ 10,000 the rational square roots of H(k) strictly between 1 and 3 occurred at (k, a/b) = (3, 5/3), (7, 55/21), (9, 25/9), (11, 13/5) and (13, 17/9). Each pair concerns two odd inputs. It gives an exceptional index only if the odd part of a divisor sum actually realizes the required ratio. [Reproducible checker](check_quotients.py)

We also tested every odd entry greater than one in three published OEIS b-files. From A153501 the count was 1 of 200 rows, from A171929 it was 65 of 66, and from A388269 it was 51 of 52. Some inputs occur in more than one table. Each failed the exact divisibility test. For instance m=173369889 has σ(m)/m=127/63 and F(σ(m))/F(m)=2373/80. [A153501 table](https://oeis.org/A153501/b153501.txt) · [A171929 table](https://oeis.org/A171929/b171929.txt) · [A388269 table](https://oeis.org/A388269/b388269.txt)

For a listed even multiperfect number N=2ᵃm with m odd and σ(N)=kN, multiplicativity gives oddpart(σ(m))/m = oddpart(k)/(2ᵃ⁺¹−1). In Flammenkamp's archive dated 31 December 2022, all 5,931 even records have this ratio at most 1/3, with equality at N=6. By the gap theorem none of their odd parts is exceptional. The 5,932nd record is the unit. The test uses the factorizations and multiplicities supplied by the archive. The SHA-256 of the downloaded gzip file was `acd1e1e65ff070ef74c5a4ca1ee261c00eb9dc90e614ff1f25943f6e5a47bc4f`. [Archive and file format](https://wwwhomes.uni-bielefeld.de/achim/mpn.html)

With SymPy 1.14.0 installed, run `python check_quotients.py` for the quotient scan. The following commands also reproduce both source-table experiments.

```sh
for s in 153501 171929 388269; do
  curl -fLO "https://oeis.org/A${s}/b${s}.txt"
done
curl -fLO https://wwwhomes.uni-bielefeld.de/achim/mpn.gz
python check_quotients.py --table b153501.txt --table b171929.txt --table b388269.txt --multiperfect mpn.gz
```

## Independent finite computation

Write m = S(n) = C u, where C contains the entire power pᵉ for each repeated prime, and u is squarefree and coprime to C. At C = 1 the squarefree theorem applies. The Python checker treated every odd C with 1 < C ≤ 10¹² and all its squarefree completions. Its output was

```text
bound=1000000000000 nontrivial_odd_cores=799137 exceptional_completions=0
```

For a small run use `python check_cores.py 100000`. The full command below used Python and SymPy 1.14.0 with integer arithmetic. A separate implementation using Z3's Boolean linear inequalities returned the same count and no timeouts. The Lean theorems above are independent of both runs. [Reproducible checker](check_cores.py)

```sh
python -m pip install sympy==1.14.0
python check_cores.py 1000000000000
```

### Why a search with unbounded squarefree completions terminates

For an integer a > 0 write vᵣ(a) for the exponent of r in a. Track the vector of exponents in the rational number F(σ(C))/F(C), keeping negative entries. Including an optional prime p changes this vector by the exponents in F(p + 1)/F(p). These changes add because σ is multiplicative on coprime inputs and F is completely multiplicative. All final exponents must be nonnegative.

The greatest nonzero coordinate in the change for p is its predecessor prime r, and the change there is negative. Indeed, F(p) has the factor r, and every prime factor of F(p + 1) is strictly smaller than r. This last fact follows because each prime dividing p + 1 is at most r, and its weight has only smaller prime factors. A change with no positive coordinate can be discarded from any successful completion.

Start with the positive coordinates of the vector for C. For each such r, consider the optional prime immediately after r. If it is allowed and has positive changes, add those coordinates and repeat. Each step goes to smaller primes, so the resulting list is finite. It contains every useful prime in any successful completion after discarding changes with no gains. To see this, consider the largest omitted prime p of such a completion. Its loss at r must be supplied either by C or by another optional prime with a positive change at r. Any such supplier is larger than p and has already been included in the list. Either possibility would have put p on the list, a contradiction.

The checker branches on inclusion and exclusion of the resulting primes. It discards a branch whenever a negative coordinate would stay negative even after adding every positive contribution still available. Every odd C with no prime of exponent one has a unique representation a²b³ with b squarefree. For an odd exponent at least three, put one copy of the prime in b and halve the remaining even exponent for a. This gives an exact enumeration using integer square and cube roots.
