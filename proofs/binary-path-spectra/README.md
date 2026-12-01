# Counting the characteristic polynomials of binary paths

Philip Weiss asked “When do two binary strings have the same characteristic polynomial?” His path matrices have a binary word on the diagonal and ones immediately above and below it. They are finite discrete Schrödinger operators with binary potential. Reversing the word always preserves the polynomial. Other coincidences first occur at length eight. [Original question](https://mathoverflow.net/questions/514920) · [Left to Solve problem](https://lefttosolve.com/p/mo-514920)

The paper gives an exact formula for every $n$. Its second page recovers all words with a prescribed polynomial by trying each possible first half. [Two-page paper](binary-path-spectra.pdf) · [LaTeX source](binary-path-spectra.tex) · [Earlier results and priority search](PRIOR-WORK.md)

The paper and verification were public by **16:43:59 UTC on 1 December 2026**. Left to Solve subsequently recorded the result in its problem notes. Its formal target covers six earlier structural conclusions. [First published version](https://github.com/jarik1999/math-proofs/tree/324d35da8faac9313c7d3425e3beb98d12886120/proofs/binary-path-spectra) · [Timestamped record](https://github.com/jarik1999/math-proofs/pull/4) · [Catalogue note](https://lefttosolve.com/api/desk/board?problem=mo-514920&since=901310)

## The formula

Set $B=2\cdot 3^n+1$ and $D=2^n$. Start with $M_0(i,j)=1$ when $j=0$ and $M_0(i,j)=0$ otherwise. For $r=0,\ldots,n-1$, compute

$$
M_{r+1}(i,j)=\sum_{h=0}^i(-1)^h\binom ih
\bigl(B^{i-h}+(B-1)^{i-h}\bigr)M_r(i-h+j,h).
$$

Then the number of distinct characteristic polynomials is the ordinary rational rank of the following integer matrix.

$$
a_n=\operatorname{rank}_{\mathbb Q}\bigl[M_n(i+j,0)\bigr]_{0\le i,j<D}.
$$

Each entry uses only $n$ and integer arithmetic. The matrix has exponential dimension. Its role is to give an exact enumeration for all lengths. A simpler expression for $a_n$, or a sharp asymptotic equivalent, remains open in the sources we located.

## Why this works

Start with $(p,q)=(1,0)$ and read a word from right to left. A bit $b$ changes the pair to $((B-b)p-q,p)$. The final $p$ is the word's characteristic polynomial evaluated at $B$. A bound on its coefficients makes this one evaluation distinguish any two different polynomials at the given length.

For length two the four words give $360,341,341,323$. There are three distinct values. In general the moment matrix tests whether a polynomial vanishes at all the values. Its null space consists of the polynomial multiples of the product of their distinct linear factors. This gives the rank by counting dimensions. The Lean proof also establishes the rank over integral domains by a Vandermonde determinant. [One-page counting argument in the paper](binary-path-spectra.pdf)

## Recover all words for one spectrum

For length $n$ the algorithm tests exactly $2^{\lfloor n/2\rfloor}$ prefixes. Each prefix determines at most one word with the target polynomial. The executable uses polynomial long division to recover the characteristic polynomial after deleting the first bit, evaluates both polynomials at three, and reads off the candidate word. It checks the full polynomial and the prefix before returning the word. [Reconstruction proof](BinaryPathSpectra/HalfPrefix.lean) · [Python implementation](recover.py)

With Python 3 and SymPy installed, run the example from this directory.

```sh
python3 recover.py 00011011
```

It returns `00011011`, `00100111`, `11011000` and `11100100`, in 16 prefix trials. The first edition's denominator loop had 879291006871326870242564772000227 candidates for the same input. The module also accepts an arbitrary target through `matching_words(n, target)`, with `target` a SymPy polynomial in `X` over the integers. It yields an empty sequence when the target cannot occur.

## Lean verification

The counted object in Lean is the cardinality of the image of the actual integer matrix characteristic-polynomial map. The counting theorem states ordinary rational rank explicitly. [Matrix and determinant recurrence](BinaryPathSpectra/Continuant.lean) · [Counting theorem and decoder](BinaryPathSpectra.lean)

| Declaration in the BinaryPathSpectra namespace | Conclusion |
| --- | --- |
| `rational_count` | The rational matrix rank equals the distinct-polynomial count for every natural number $n$. |
| `integer_count` | The same formula holds using the integer matrix rank. |
| `exact_count` | A polynomial-valued version holds before choosing the evaluation point. |
| `collision_iff` | Two equal-length words have the same spectrum exactly when their first integer coordinates agree. |
| `fibre_iff` | The original denominator search returns precisely all matching words. |
| `tryPrefix_eq_some_iff` | One prefix returns a word exactly when its length, prefix and characteristic polynomial match. |
| `mem_recover_iff` | The half-prefix search returns exactly the full class for any target polynomial. |
| `card_recover_le` | At most $2^{\lfloor n/2\rfloor}$ length-$n$ words can share a polynomial. |

With Lean 4.33.1 installed, run these commands from this directory. The manifest pins Mathlib and its dependencies.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v BinaryPathSpectra.Continuant BinaryPathSpectra BinaryPathSpectra.HalfPrefix Audit
~~~

The axiom audit for each declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`. The separate kernel replay was run on all four local modules. [Audit source](Audit.lean) · [Commands, outputs, pinned versions and artifact hashes](verification.json)
