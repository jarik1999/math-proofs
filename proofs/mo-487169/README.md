# The least periods of A001040 modulo an integer

On 4 February 2025, joro asked how often the residues of the sequence $0,1,1,3,10,43,225,\ldots$ repeat. Its initial values are $a_0=0$, $a_1=1$, and its rule is $a_{j+1}=j a_j+a_{j-1}$. A period must work at every index starting at zero. [MathOverflow 487169](https://mathoverflow.net/questions/487169/on-the-period-of-an-n-1an-1an-2-modulo-n) · [OEIS A001040](https://oeis.org/A001040)

For every positive modulus $N$ the least period is **either $N$ or $2N$**. For odd $N$, the sequence of even-indexed terms $a_0,a_2,a_4,\ldots$ has **least period exactly $N$**. These are the two conjectures in the question. For even $N$ the full sequence has least period $N$ exactly when $8$ divides $N$.

The proof extends the recurrence backwards. Reflection around index $N$ gives the period $2N$. For the shorter sequence, any period $t$ must reproduce the three even-indexed residues $1,0,1$ around index $2t$. The two adjacent odd-indexed terms then give two equations with the same unknown. Eliminating it forces $N\mid 4t$. [Read the two-page proof](periods.pdf) · [LaTeX source](periods.tex)

The paper also answers the computation question in the usual binary bit model. For a fixed $N$, a table of $2N$ residues gives a query bound of $O_N(\log(m+2))$. When $N$ varies without a size bound, the output alone can have at least $m-1$ bits.

## Lean verification

The public statements are in the namespace `ContinuantPeriods`. The definitions quantify over all indices and all candidate positive periods. Every proof uses the recurrence directly. [Lean source](ContinuantPeriods.lean) · [Axiom audit](Audit.lean) · [Verification record](verification.json)

| Declaration | Conclusion |
| --- | --- |
| `full_least_period` | For $N>0$, the least full period is $N$ or $2N$. |
| `even_least_period` | For odd $N$, the least period of $a_{2j}$ is $N$. |
| `modulus_dvd_four_mul_even_period` | Every even-subsequence period $t$ satisfies $N\mid 4t$ for $N>0$. |
| `even_modulus_period_iff` | For $k>0$, the shift $2k$ is a full period modulo $2k$ exactly when $4\mid k$. |
| `index_reduction` | The indices $m$ and $m\bmod (2N)$ give equal remainders modulo $N$. |
| `large_output` | With $m=n+2$ and $N=a_m+1$, the residue is at least $2^n$. |

To reproduce the audit, use an installation of elan and run the following commands from this directory. The project pins Lean 4.33.1, Mathlib and all transitive packages. The last command replays the module and its imported constants in a fresh Lean kernel environment.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v --fresh ContinuantPeriods
```

## Sources and status

The signed-index symmetry and the parity pattern have earlier OEIS attributions. Lehmer studied modular returns of convergents in 1918, and Elsner and Komatsu computed periods for a family containing the full recurrence in 2008. The prior-work search found no earlier written proof of the exact least period of the even-indexed terms for every odd modulus. The dated record details the sources examined and the limits of that conclusion. [Prior work and candidate selection](PRIOR-WORK.md)

On 1 December 2026, the official Left to Solve brief and catalogue API returned HTTP 404 for both `mo-487169` and `oeis-a001040`. A request to the desk for the exact MO problem returned HTTP 429 with `queue_full`. There was no lease, submission or website acceptance. [Catalogue lookup](https://lefttosolve.com/api/problems/mo-487169) · [Desk protocol](https://lefttosolve.com/join.txt) · [Catalogue proposal rules](https://lefttosolve.com/propose)
