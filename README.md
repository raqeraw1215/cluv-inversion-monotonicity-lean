# Inversion monotonicity at growing extension depth

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean endpoints](CLUV.lean) · [Prior work](research/github.md) · [Finite counts](logs/counts.csv)

**Partial result, 11 December 2026.** The all-depth conjecture is open in this project. We obtained low- and high-inversion theorems for varying depth and verified several of the structural results in Lean. There is no proof here of the full inequality for every depth, length and degree.

## Question

Let $c_i(n,k)$ count length-$n$ permutations avoiding 1324 with $k$ inversions, whose suffix after the first $i$ positions avoids 213. We compare $c_i(n,k)$ to $c_i(n+1,k)$ at the **same** $i,k$. This is [CLUV, Conjecture 4.4](https://arxiv.org/pdf/2604.01143v2#page=14). The earlier depth-two project concerns [Problem 8.2](https://arxiv.org/pdf/2604.01143v2#page=36). Its proof modules are included here. The definitions use zero-based positions and values, so the first retained position is $i$. At depth at least $n-1$ both suffix tests are vacuous.

## Results in the manuscript

Let $D=k-n+1$ and $d=\binom n2-k$. The logarithm is natural.

* **Theorem 1, page 1.** There is equality at every depth for $k\le n-2$. At $i\ge2$ an explicit nonnegative series gives the difference through $k=2n-5-i$, with strict growth if $k\ge n-1$ in that range. For $n$ sufficiently large and $2\le i<n-10$ the inequality holds through $((n-i-10)/(2000\log(n+1)))^2$. This includes every fixed linear range eventually at any fixed depth.
* **Theorem 10, page 9.** For absolute constants $D_0,n_0$, every $n\ge n_0$ and every $i\ge1$, strict growth holds for $n-1+D_0\le k\le (n/(5000\log(n+1)))^2$. The proof uses a marked-partition estimate uniform in the suffix length. It gives no numerical $D_0$ or $n_0$.
* **Theorem 15, page 13.** For all sufficiently large $n$ there is strict growth at every depth when $0\le d\le3.12n$. For each fixed $0<\delta\le1$, at $i\le(1-\delta)n$ we can take $0\le d\le c_\delta n^{7/6}$ for a positive constant $c_\delta$.
* **Supplementary result.** At $k\le2n-7$ the [partition calculation](research/partition-boundary.md) includes every depth when $D\le1300$. This last bound uses finite integer calculations. The all-depth asymptotic threshold $D_0$ has not been shown to be at most 1301.

The central region is unresolved, for instance at depth three and $k=\lfloor n^2/4\rfloor$ for unbounded $n$. The signed residual difference in equation (8) of the paper lacks a general positive comparison. The high-inversion proof requires a separate bound on increasing pairs. The results above have not received independent human peer review.

## Formal verification

The Lean project proves the full inequality at $i\le2$, the all-depth basis correspondence, the exact first-rank fiber sum for all $i,n,k$, and the reduction of the general conjecture to $3\le i<n$ and $k+2\le\binom n2$. It also proves the implication to unrestricted 1324-avoidance. The three manuscript theorems about ranges remain paper proofs.

| File | Content |
| --- | --- |
| [Depth](CLUV/Depth.lean) | Tail restrictions, fiber counts, short tails and the unrestricted implication |
| [RankBasis](CLUV/RankBasis.lean) | Explicit standardization and left extension by all possible ranks |
| [SmallDepth](CLUV/SmallDepth.lean) and [B2](CLUV/B2.lean) | Unconditional monotonicity at depths zero, one and two |
| [Joint](CLUV/Joint.lean) | Joint position and value restrictions, first-letter characterization and exact count formula |
| [Ceiling](CLUV/Ceiling.lean) | Every depth when the source has at most one increasing pair |
| [Root](CLUV.lean) | The equivalence with the remaining range |
| [Axiom audit](Audit.lean) | Endpoint signatures, definitions and axiom dependencies |

Use Git, Python 3.9 or later and Lean 4.24.0 with Lake. Mathlib is pinned to [f897ebcf72cd16f89ab4577d0c826cd14afaafc7](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The lock file records all transitive revisions. From the project root, with the toolchain on the path, run

~~~sh
lake exe cache get
python scripts/verify.py
~~~

The verification script runs `lake build`, checks all nine dependency revisions and tracked files, runs `lake env lean Audit.lean`, and executes `lake env lean --run scripts/Replay.lean`. The [clean project build](logs/build.log) used already cached external packages. This workspace links the local dependency directory to the pinned depth-two cache. The archive contains the lock file and omits both the cache and the link. A fresh checkout needs no other local project.

The [audit](logs/axioms.log) checked 28 declarations. The [kernel replay](logs/replay.log) checked the logical declarations in all 16 project modules against external imports. Six recursive compiler companions were excluded from replay. Mathlib and Lean are trusted dependencies. Representative audit output follows.

~~~text
'CLUV.monotonicity_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'CLUV.first_rank_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'CLUV.monotonicity_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'CLUV.remainingInterior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Computational evidence

The [rank transition](research/profiles.md) generates avoiders through length 16 and groups the final extensions. It compared all distinct depth restrictions for the steps from $n=0$ through $15$ and all $0\le k\le\binom n2$. Of 6,701 inequalities, 1,136 were equalities and none failed. The independent Python generator agreed at all 1,762 stored counts through length 11. The CSV records 7,942 counts. The [run log](logs/profiles.log) and [cross-check](logs/crosscheck.log) give totals.

Run with PowerShell 7 and standard Python, with assertions enabled. The checked CSV is included for readers without PowerShell.

~~~sh
pwsh -NoProfile -File scripts/check_profiles.ps1
python scripts/crosscheck.py
python scripts/verify_two.py
python scripts/check_partition_boundary.py
python scripts/check_gaussian_boundary.py
~~~

See the [joint recurrence checks](logs/verify_two.log), [marked partition checks](logs/partition-boundary.log) and [Gaussian checks](logs/gaussian-boundary.log). These tests use exact integers. The finite results do not establish the general conjecture.

## Reading and rebuilding

The main PDF is self-contained. [Two thresholds](research/two-parameters.md) includes the exact reduction through $2n-7$. The [tree argument](research/tree-boundary.md) gives the first changing diagonal. [Fixed-depth estimates](research/asymptotic.md), [tilting](research/tilting.md), and [increasing pairs](research/high.md) give additional details and variants. The [prior-work report](research/github.md) describes the searched sources, claims and limitations. No claim of priority is made.

Rebuild the paper with `tectonic --outdir paper paper/main.tex` from the project root. The [TeX log](logs/latex.log) gives the tested Windows font configuration. Keep all files in the paper directory together. Authors and affiliations were left unspecified. The provenance paragraph describes the AI-assisted work.
