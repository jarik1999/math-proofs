# Loopless modular product graphs are bipartite

Joro asked whether positive integers $N,D,D_2,A$ can give a loopless graph on the residues modulo $N$ that contains an odd cycle. The answer is **no for every positive $N$**, including nonsquarefree moduli and moduli that share factors with $A$. [Original question, MathOverflow 518349](https://mathoverflow.net/questions/518349) · [Lean proof](../mo-518349.lean)

Two residues $u,v$ are joined when there is a residue $w$ satisfying $(uv)^D=w$ and $w^{D_2}+A=0$ modulo $N$. The hypothesis says that no residue $z$ satisfies these equations with $u=v=z$. Put $e=DD_2$ and $s=-A$. Eliminating $w$ gives the single edge equation $(uv)^e=s$. We prove a stronger statement for every residue $s$ and every positive exponent $e$.

> If an odd closed walk has $(uv)^e=s$ on every edge modulo $N$, then some residue $z$ satisfies $(z^2)^e=s$ modulo $N$.

## Proof

Write the successive vertices as $x_0,\ldots,x_{L-1}$ with indices taken modulo the odd length $L$. Fix a prime power $q=p^k$ exactly dividing $N$. We will find a residue $z_q$ with $(z_q^2)^e=s$ modulo $q$.

If $s=0$ modulo $q$, take $z_q=0$. Otherwise choose the representative $s_q$ with $0<s_q<q$. Let $t$ be the exponent of $p$ in $s_q$, so $t<k$. Every vertex on the walk is nonzero modulo $q$, since an incident edge has nonzero product to the power $e$. Choose its representative $X_i$ between $1$ and $q-1$, and let $v_i$ be the exponent of $p$ in $X_i$.

Since $(X_iX_{i+1})^e$ agrees with $s_q$ modulo $p^k$ and $t<k$, it has exactly $t$ factors of $p$, counted with multiplicity. Thus on each edge

$$e(v_i+v_{i+1})=t.$$

Comparing two successive equations gives $v_i=v_{i+2}$. Stepping by two visits all positions on an odd closed walk. All $v_i$ therefore have the same value $v$, and $t=2ev$.

Write $X_i=p^v U_i$ and $s_q=p^t S$, with $p$ dividing none of the $U_i$. Dividing each edge congruence by $p^t$ gives

$$U_i^e U_{i+1}^e\equiv S\pmod{p^{k-t}}.$$

Successive congruences now have a common factor $U_{i+1}^e$ that is invertible modulo $p^{k-t}$. Cancelling it gives $U_i^e\equiv U_{i+2}^e$. Oddness again makes all these powers agree. In particular $U_0^{2e}\equiv S$ modulo $p^{k-t}$. Multiplying by $p^t$ yields $(X_0^2)^e\equiv s_q$ modulo $p^k$. Take $z_q=x_0$ in this case.

The Chinese remainder theorem combines the chosen residues $z_q$ into a single $z$ modulo $N$. The equation $(z^2)^e=s$ holds modulo every prime-power factor, so it holds modulo $N$. For $N=1$ the unique residue already satisfies the equation. An odd closed walk would therefore force a loop. Every graph in the question is bipartite because its hypothesis excludes loops and a graph with no odd cycle is bipartite. $\square$

## Lean verification

`ModularProductGraph.Joined` is the original relation with the intermediate residue $w$. The theorem `ModularProductGraph.bipartite` uses that exact relation for the graph's adjacency and assumes that it has no self-pair. The helper theorem `ModularProductGraph.diagonal_of_odd_walk` establishes the stronger statement above. [Lean source](../mo-518349.lean) · [Verification record](verification.json)

The Lean proof uses the same prime-power decomposition with a different local argument. For a nonzero fixed product $s$ modulo $p^k$, three consecutive product equations $ab=bc=cd=s$ imply $ad=s$. Indeed, $a$ and $c$ are comparable under divisibility. If $a=ct$, then $ts=s$ and $ad=tcd=s$. If $c=at$, we again have $ts=s$. Here $t$ must be a unit since a multiple of $p$ is nilpotent and could not fix a nonzero $s$. Cancelling $t$ gives $ad=s$. Applying this to the labels $x_i^e$ collapses an odd walk to a single edge between its endpoints. For local target zero, the diagonal solution is $0$.

To reproduce the check, use a Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474` with its pinned Lean 4.33.1 toolchain. In that checkout, with this repository cloned beside it, run

```sh
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  ../math-proofs/proofs/mo-518349.lean
```

The source ends with axiom reports for both theorems. Each lists `propext`, `Classical.choice`, and `Quot.sound`.

## Prior public work checked on 1 December 2026

The question was posted at 14:15 UTC. Its author mentioned a proposed argument in the prime or coprime case and an unsuccessful finite search. At 14:52 UTC, the public question had zero answers and zero comments. The author's previous question has a proof by Wojowu for the additive equation $u^D+v^D=0$ on units. The present theorem covers a fixed product on all residues. [Original post](https://mathoverflow.net/questions/518349) · [Wojowu's earlier answer](https://mathoverflow.net/a/518329)

Searches included the question ID, equivalent fixed-product congruences, modular hyperbola graphs, square-element graphs, and zero-divisor graphs. The square-element graph literature includes a construction joining two vertices when their product belongs to a set of squares. The zero-divisor graph literature typically uses distinct nonzero zero divisors and product zero. These edge conditions differ from the fixed-target equation here. We found no earlier public proof of the full statement in the sources checked. This is a dated search result. [Square-element graphs](https://doi.org/10.1016/j.akcej.2019.02.001) · [Zero-divisor graphs of finite commutative rings](https://doi.org/10.1007/s10801-020-00989-6)
