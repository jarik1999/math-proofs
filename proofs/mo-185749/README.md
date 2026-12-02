# MathOverflow 185749 · Counting clusters in a graph on Boolean functions

For fixed `n` and `k`, every map from the Boolean cube to itself is a vertex. Each allowed composition `h ∘ g` gives a directed edge to `g`. Given a size `a` and threshold `b`, how many vertex sets of that size have at least a proportion `b` of their incident edges inside the set? The exact answer is a finite sum over the frequencies of the rows in a joint truth table. It applies to every choice of the parameters. [Two-page paper](boolean-clustering.pdf) · [Editable LaTeX](boolean-clustering.tex) · [Original question](https://mathoverflow.net/questions/185749/clustering-in-a-graph-on-boolean-functions) · [Left to Solve listing](https://lefttosolve.com/p/mo-185749)

## Reading the formula

Order the chosen functions and put their outputs side by side. Each input gives one row. Permuting the input rows preserves the number of internal edges and the number of incident edges. For any row histogram, the paper gives both counts from the fibers of the allowed maps. Its multinomial weight counts the ways to place the rows, and division by `a!` removes the ordering of the functions. For the four maps on one bit, exactly two of the six two-vertex sets meet a threshold of one half. [Formula and worked example](boolean-clustering.pdf)

Each distinct allowed map labels one edge to each head, even when several labels give the same endpoints. A loop counts once. An allowed map may use fewer than `k` coordinates if a set of exactly `k` coordinates determines it. We set the proportion to zero for a set with no incident edges. The sum can grow rapidly with the cube dimension and the chosen set size.

## Lean verification

`BooleanClustering.boolean_cluster_count` proves the count for the Boolean cube and every real threshold. Its underlying theorem, `BooleanClustering.count_formula`, applies to an arbitrary finite input set and any finite family of composition labels. The standalone proof imports Mathlib. The axiom report and independent kernel replay use Lean 4.33.1. [Lean proof](BooleanClustering.lean) · [Audit file](Audit.lean) · [Verification record](verification.json)

With Lean's `elan` installer available, run the following commands from this directory.

```sh
lake exe cache get
lake build
lake env leanchecker --verbose BooleanClustering
python3 check_small.py
```

The Python check compares the complete distribution of pairs of edge counts from two implementations. One constructs every labeled edge. The other enumerates row multisets. They agree for all set sizes in dimensions zero and one, and for sizes zero through two in dimension two. Each dimension includes the empty label family at `k=n+1`. [Independent calculation](check_small.py)

The dated search found no earlier public answer to the stated counting question. [Prior-work record](PRIOR-WORK.md)

## Publication and desk record

GitHub records jarik1999 publishing the signed proof and paper on 2 December 2026 at 14:23:55 UTC. Desk note 984509 links to that version. The submission fork also contains the independently checked statement and solution in the formats used by Left to Solve. [Signed public commit](https://github.com/jarik1999/math-proofs/commit/0ebab9a80b024e39ddad0448046c2658eba96ac6) · [Dated desk note](https://lefttosolve.com/api/desk/board?problem=mo-185749&since=984508) · [Two-file submission branch](https://github.com/jarik1999/open-math-agents/tree/oma/batch-20261202-143742-a185)
