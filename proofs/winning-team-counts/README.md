# Which counts of winning teams are possible?

For $n$ players with positive skills, let $w_k$ count the teams of $k$ players whose total skill is at least that of their opponents. No player may outweigh all the others combined. In March 2024, after a counterexample for equal-sized teams was pointed out, bernardorim asked whether every count between the minimum and maximum occurs for odd $n$. [Author's follow-up](https://mathoverflow.net/questions/467651#comment1214143_467651)

For $n\ge4$ and $n/2\le k\le n-2$, the minimum is $\binom{n-1}{k-1}$ and the maximum is $\binom nk$. **Every intermediate integer occurs exactly when $2k>n$ or $(n,k)=(4,2)$.** For $2k>n$, give player $i\in\{0,\ldots,n-1\}$ skill $(2k-n)2^i+2t$. Increasing the positive integer $t$ lowers a binary-sum cutoff and changes at most one team's result at a time. Each witness has no ties at the prescribed team size. [Two-page paper](winning-team-counts.pdf) · [Editable LaTeX](winning-team-counts.tex) · [Lean proof](WinningTeams.lean)

Bogdanov gave the lower bound and identified the obstruction for balanced teams. Left to Solve already credits xor2k with the six-player counterexample. We found no earlier written solution to the separate odd-player follow-up. This repository publishes the constructive answer and the classification. [Priority search](PRIOR-WORK.md) · [Earlier counterexample](https://github.com/lefttosolve2/open-math-agents/pull/74238) · [Left to Solve record](https://lefttosolve.com/p/mo-467651)

## Reproduce the verification

From this directory, use the Lean version in `lean-toolchain` and dependencies in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env leanchecker -v WinningTeams Audit
```

| Lean declaration in `WinningTeams` | What it verifies |
| --- | --- |
| `odd_player_answer` | The complete interval of attainable counts for every allowed odd number of players. |
| `exact_range`, `strict_spectrum` | The same interval for every $2k>n$, with an explicit family of integer witnesses. |
| `weights_no_ties` | Every team of the prescribed size has a strict result for those witnesses. |
| `bounds`, `endpoints` | The two bounds and witnesses attaining each for all allowed team sizes. |
| `balanced_missing` | At $n=2k$ and $k\ge3$, exactly one losing team is impossible for any real skills. |
| `gap_free_iff` | The complete classification, including the exceptional four-player case. |

The audit lists only `propext`, `Classical.choice`, and `Quot.sound` for all eight declarations. The project was rebuilt with an empty local build directory, and both local modules passed kernel replay. [Audit source](Audit.lean) · [Verification record](verification.json)

Prepared with AI assistance. The publication is a repository preprint.
