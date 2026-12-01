# Integer solutions of the six-term exponential equation

For integers $a,b,c\ge 2$, the equation

$$a^c+c^b-b^a=c^a-b^c+a^b$$

**holds exactly when $a=c$**. Thus every solution is $(a,b,a)$ with $a,b\ge 2$, and none has three distinct entries. This answers the mathematical question posed by MathOverflow user ramanujan22121887 on 3 November 2026. [Original question, MathOverflow 516653](https://mathoverflow.net/questions/516653) · [Lean proof](../mo-516653.lean)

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

Every fixed finite list of moduli admits distinct triples passing all its tests. For moduli at least two, take their product $m$ and choose $a=m+1$, $b=2m+1$, $c=3m+1$. All six powers equal $1$ modulo each modulus in the list. The two sums agree modulo every one of them, even though $a<b<c$. [Lean verification of both modular statements](../mo-516653.lean)

## Prior work and scope

Comparing $x^y$ with $y^x$ is classical. Bennett and Reznick explain the monotonicity of $x^{1/x}$ on either side of $e$. Beardon gives the equivalent comparison using $(\log x)/x$ and discusses the historical integer equation. Our Lean proof uses Mathlib's formal version of this monotonicity for $3\le a\le c$. The direct binomial proof above gives the same estimate. [Bennett and Reznick, p. 13](https://personal.math.ubc.ca/~bennett/monthly013-021.pdf) · [Beardon, §1](https://doi.org/10.1007/s40315-021-00369-6) · [Mathlib monotonicity theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/Log/Monotone.lean#L50)

At 15:20 UTC on 1 December 2026 the original thread had zero answers and one greeting in the comments. We checked its revisions, linked questions, the author's associated Mathematics Stack Exchange account, searches for signed and rearranged forms of the equation, and public GitHub, Left to Solve, OpenAlex, and DataCite records. We found no earlier public solution of this exact six-term equation. The contribution recorded here is its elementary classification and Lean verification. OpenAI Codex developed the argument and formalization in collaboration with the repository owner. [Question history](https://mathoverflow.net/posts/516653/revisions) · [Left to Solve catalog lookup](https://lefttosolve.com/api/problems?q=516653)

## Lean verification

`SixPowers.integer_solutions_iff` states the original equation with all three variables and both subtractions in the integers. `SixPowers.solutions_iff` is the additive form. The source also proves the strict comparison in each off-diagonal case and the modular statements above. [Lean source](../mo-516653.lean) · [Verification record](verification.json)

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The verified environment used the formal-conjectures checkout below. With this repository cloned beside it as `math-proofs`, run the following commands from that checkout. [Pinned dependency project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

```sh
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  ../math-proofs/proofs/mo-516653.lean
```

The source prints the transitive axiom dependencies of each public theorem. All are drawn from `propext`, `Classical.choice`, and `Quot.sound`. The compiled declarations were also replayed by `leanchecker`.
