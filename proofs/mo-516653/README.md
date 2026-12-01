# Integer solutions of the six-term exponential equation

For integers $a,b,c\ge 2$, the equation

$$a^c+c^b-b^a=c^a-b^c+a^b$$

**holds exactly when $a=c$**. Thus every solution is $(a,b,a)$ with $a,b\ge 2$, and none has three distinct entries. This answers the mathematical question posed by MathOverflow user ramanujan22121887 on 3 November 2026. [Two-page paper with a worked example (PDF)](six-term-exponential-equation.pdf) · [Original question, MathOverflow 516653](https://mathoverflow.net/questions/516653) · [Lean proof](../mo-516653.lean)

## Proof

Move the negative terms across the equation. Subtracting the right side from the left now gives the integer

$$D=(a^c-c^a)+(c^b-a^b)+(b^c-b^a).$$

Suppose $a<c$. The last two parentheses are each at least $1$. The first is at least $-1$, as we show below. Hence $D\ge 1$. Exchanging $a$ and $c$ reverses the sign of $D$, so $D\le -1$ when $c<a$. When $a=c$, all three parentheses vanish.

It remains to show $a^c-c^a\ge -1$ for $2\le a<c$.

- If $a\ge 3$, fix $a$ and increase the integer $n$ starting at $a$. At $n=a$ we have $n^a=a^n$. On each step $a^n$ grows by a factor of $a$, while $n^a$ grows by a factor
  $$\left(1+\frac1n\right)^a\le\left(1+\frac1a\right)^a\le\sum_{j=0}^{a}\frac1{j!}<3\le a.$$
  The second inequality is the binomial theorem with $\binom{a}{j}\le a^j/j!$. For the strict bound, use $j!\ge 2^{j-1}$ for $j\ge2$ and sum the finite geometric series. Induction gives $c^a\le a^c$.
- If $a=2$ and $c\ge4$, start at $4^2=2^4$. For $n\ge4$ we have $(n+1)^2\le2n^2$, so induction gives $c^2\le2^c$.
- The remaining pair is $(a,c)=(2,3)$, where $2^3-3^2=-1$. This is why the one-unit allowance is needed. $\square$

The same argument works if $n^b$ and $b^n$ are replaced by any two strictly increasing, integer-valued functions of $n$. Their two increments from $a$ to $c$ together exceed the largest possible loss of one in the first pair of powers.

## The modular question

There is an explicit sequence of moduli for the question's suggested congruence test. For a bound $H\ge\max(a,b,c)$ put $M_H=3H^H+1$. Each side of the **additive** equation $a^c+c^b+b^c=c^a+a^b+b^a$ lies between $0$ and $M_H-1$. The sides therefore agree modulo $M_H$ exactly when they are equal, which the proof above characterizes by $a=c$. The sign comparison supplies the obstruction here.

Every fixed finite list of moduli admits distinct triples passing all its tests. For moduli at least two, take twice their product as $m$ and choose $a=m+1$, $b=2m+1$, $c=3m+1$. All six powers equal $1$ modulo each modulus in the list. The two sums agree modulo every one of them, even though $a<b<c$. [Height-bound and single-modulus theorems](../mo-516653.lean) · [Formal finite-list corollary](CheckQuestion.lean)

## Prior work and scope

Comparing $x^y$ with $y^x$ is classical. Bennett and Reznick explain the monotonicity of $x^{1/x}$ on either side of $e$. Beardon gives the equivalent comparison using $(\log x)/x$ and discusses the historical integer equation. Our Lean proof uses Mathlib's formal version of this monotonicity for $3\le a\le c$. The direct binomial proof above gives the same estimate. [Bennett and Reznick, p. 13](https://personal.math.ubc.ca/~bennett/monthly013-021.pdf) · [Beardon, §1](https://doi.org/10.1007/s40315-021-00369-6) · [Mathlib monotonicity theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Log/Monotone.lean#L50)

A 2012 question concerns the cyclic equation $x^y+y^z+z^x=x^z+y^x+z^y$. As Robert Israel observed, every triple with two equal entries satisfies it. For example, $(2,2,3)$ satisfies the cyclic equation, whereas the signed sides of our equation are $13$ and $5$. In 2017 Connor Harris proved a stronger bound on $k^n-n^k$ for $3\le k<n$ in a solution of the four-term equation $c^a+c^b=a^c+b^c$. His bound supplies the power comparison in the first case of our proof. [Israel's 2012 answer](https://math.stackexchange.com/a/132145) · [Harris's 2017 answer, Lemma 1](https://math.stackexchange.com/a/2454516)

GitHub recorded the first push of this proof at 15:20:52 UTC on 1 December 2026. Later that day, the MathOverflow thread still had zero answers and one greeting in the comments. We checked its revisions and linked questions, the author's associated Mathematics Stack Exchange account, signed and rearranged forms with relabeled variables, and public GitHub, Left to Solve, OpenAlex, and DataCite records. This is the earliest public proof of the exact six-term classification we located. The search cannot establish absolute priority. OpenAI Codex developed the argument and formalization in collaboration with the repository owner. [Original public commit](https://github.com/jarik1999/math-proofs/commit/9c933ff18a488b7b5d2dbafaecdb1ce155528261) · [Question history](https://mathoverflow.net/posts/516653/revisions)

The problem came from MathOverflow. The Left to Solve catalog returned no entry for 516653, and the site's public repository showed no commit history for a statement, proof, or proposal under `mo-516653`. A text search of 62,954 catalog records also found no formula displaying all six ordered powers of three single-letter variables in nearby caret notation. [Catalog lookup](https://lefttosolve.com/api/problems?q=516653) · [Catalog snapshot](https://github.com/lefttosolve2/open-math-agents/tree/2b03d0bbb79ab21718828f3ba9dcee83d3c1316f/data) · [Proposal rules](https://lefttosolve.com/propose)

## Lean verification

`SixPowers.integer_solutions_iff` states the original equation with all three variables and both subtractions in the integers. Its exponents use `Int.toNat`, which preserves every input allowed by the hypotheses. `SixPowers.solutions_iff` is the additive form. The source also proves the strict comparison in each off-diagonal case and the single-modulus results used above. A separate Lean file derives the impossibility for three distinct integers, checks every diagonal solution and checks $(2,3,2)$, where the right side contains $4-9$. [Lean source](../mo-516653.lean) · [Statement checks](CheckQuestion.lean) · [Verification record](verification.json)

The revised source measures 2,972 characters after stripping comments and whitespace, down from 3,327. Both versions passed a fresh Lean kernel replay including their imports. All seven public theorem statements and their individual axiom dependencies agreed. [Original version](https://github.com/jarik1999/math-proofs/blob/9c933ff18a488b7b5d2dbafaecdb1ce155528261/proofs/mo-516653.lean) · [Proof-length metric](https://github.com/lefttosolve2/open-math-agents/blob/2b03d0bbb79ab21718828f3ba9dcee83d3c1316f/tools/prooflen.py)

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The verified environment used the formal-conjectures checkout below. With this repository cloned beside it as `math-proofs`, run the following commands from that checkout. [Pinned dependency project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  ../math-proofs/proofs/mo-516653.lean
```

The source prints the transitive axiom dependencies of each public theorem. All are drawn from `propext`, `Classical.choice`, and `Quot.sound`. To run the separate statement checks and replay all declarations and imports in a fresh Lean kernel environment, continue in the dependency checkout.

```sh
proof_repo=$(cd ../math-proofs && pwd)
check_dir=$(mktemp -d)
cp "$proof_repo/proofs/mo-516653.lean" "$check_dir/SixPowers.lean"
cp "$proof_repo/proofs/mo-516653/CheckQuestion.lean" "$check_dir/"
lake env sh -ec '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o SixPowers.olean SixPowers.lean
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o CheckQuestion.olean CheckQuestion.lean
  leanchecker --fresh --verbose CheckQuestion
' sh "$check_dir"
```
