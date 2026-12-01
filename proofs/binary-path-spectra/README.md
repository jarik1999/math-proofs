# Counting the characteristic polynomials of binary paths

Philip Weiss asked how many different characteristic polynomials occur when a binary word of length $n$ is placed on the diagonal of a path matrix, with ones immediately above and below it. Reversing the word always preserves the polynomial. Other coincidences first occur at length eight. [Original question](https://mathoverflow.net/questions/514920) · [Left to Solve problem](https://lefttosolve.com/p/mo-514920)

The paper gives an exact formula for every $n$, and an integer algorithm that recovers every word with the same polynomial as a given input. [Two-page paper](binary-path-spectra.pdf) · [LaTeX source](binary-path-spectra.tex) · [Earlier results and priority search](PRIOR-WORK.md)

The paper and verification were public by **16:43:59 UTC on 1 December 2026**. Left to Solve subsequently recorded the result in its problem notes. Its formal target covers six earlier structural conclusions. [Publication record](https://github.com/jarik1999/math-proofs/pull/4) · [Catalogue note](https://lefttosolve.com/api/desk/board?problem=mo-514920&since=901310)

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

For length two the four words give $360,341,341,323$. There are three distinct values. More generally, the recurrence computes sums of powers of these values by expanding the update for the two possible bits. A Vandermonde determinant proves that the rank of the resulting matrix counts exactly how many different values occur.

The second coordinate makes the update reversible. Given the final $p$, try integers $0\le q<p$. At each step read $b=1$ if $p\le (B-1)q$, or $b=0$ otherwise, and replace $(p,q)$ by $(q,(B-b)q-p)$. Keep the decoded word if $n$ steps end at $(1,0)$. This lists the entire class, including partners other than the word and its reversal.

For the example in the original question, the entire class at length eight consists of `00011011`, `00100111`, `11011000` and `11100100`. At $B=13123$ all four give $p=879291006871326870242564772000227$. The four words form two reversal pairs. A direct check of the 256 words gives this particular list.

## Lean verification

The counted object in Lean is the cardinality of the image of the actual integer matrix characteristic-polynomial map. The measure of rank in the paper is stated explicitly over the rationals. [Matrix and determinant recurrence](BinaryPathSpectra/Continuant.lean) · [Counting theorem and decoder](BinaryPathSpectra.lean)

| Declaration in the BinaryPathSpectra namespace | Conclusion |
| --- | --- |
| `rational_count` | The rational matrix rank equals the distinct-polynomial count for every natural number $n$. |
| `integer_count` | The same formula holds using the integer matrix rank. |
| `exact_count` | A polynomial-valued version holds before choosing the evaluation point. |
| `collision_iff` | Two equal-length words have the same spectrum exactly when their first integer coordinates agree. |
| `fibre_iff` | The finite denominator search returns precisely all words of the prescribed length and spectrum. |

With Lean 4.33.1 installed, run these commands from this directory. The manifest pins Mathlib and its dependencies.

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v BinaryPathSpectra.Continuant BinaryPathSpectra Audit
~~~

The axiom audit for each declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`. The separate kernel replay was run on all three local modules. [Audit source](Audit.lean) · [Commands, outputs, pinned versions and artifact hashes](verification.json)
