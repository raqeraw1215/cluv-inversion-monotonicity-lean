# A first-rank recursion for exact finite counts

[Program](../scripts/check_profiles.ps1) · [Counts](../logs/counts.csv) · [Run log](../logs/profiles.log) · [Independent check](../logs/crosscheck.log)

For a word on the alphabet $\{0,\ldots,m-1\}$ let $f$ be one more than the largest value of the bottom of any 213, or zero if none occurs. Define $d$ to be one more than the largest position starting any 213, again zero for an empty set. Thus the word meets the suffix condition at every depth $i\ge d$.

When we prepend rank $r$, all old values at least $r$ rise by one. A new 1324 must start with this letter, so it exists precisely when an old 213 has bottom of rank at least $r$. It follows that the legal ranks for a 1324-avoider are $f,\ldots,m$. This is the generator principle in the [existing finite case](https://github.com/andyst-dev/conjecture-hunting/blob/17eb3bfe97e745208e5a7bf6795242b000c577a3/cases/cluv-inversion-4-4/CASE.md).

## Keeping the value threshold for every next insertion

For each legal $r$ put
$$
 p(r)=\max\left(\{f\}\cup\{x+1:x<r,\ x\text{ precedes some old }y\ge r\}\right).
$$
This is the new value threshold. Indeed existing 213 bottoms do not move in value, and any new occurrence starts at $r$. In particular $f\le p(r)\le r$. If $b=p(r)$, the depth becomes zero for $b=0$ and $d+1$ otherwise. The inversion count goes up by $r$.

The next vector is obtained without retaining the permutation. For $b\le s\le m+1$,
$$
 p'(s)=
 \begin{cases}
 \max(b,p(s))&s\le r,\\
 1+\max(r,p(s-1))&r<s\le m,\\
 b&s=m+1 .
 \end{cases}
$$
For $s\le r$ the old small ranks stay fixed and the test on a following larger letter stays the same. The newly inserted rank cannot follow an old letter. At $s>r$ the threshold on old ranks is $s-1$. For $s\le m$ the new first rank $r$ is itself a possible bottom for the next insertion, as some old rank is at least $s-1$. It dominates all old candidates below $r$, and the remaining candidates move up by one. At $s=m+1$ there is no following large letter.

The empty state has $p(0)=f=d=0$. Every admissible permutation has a unique parent given by deleting its first letter. The transitions therefore enumerate the class exactly by induction. The program accumulates counts at the least possible depth, then sums over depths. At the last insertion, a positive threshold permits an interval of ranks with a common resulting depth. The program adds the count using the first and one-past-last indices of this interval. A zero threshold uses the displayed vector rule directly. Integer counts fit signed 64-bit words since even $16!$ is below $2^{63}$.

## What was checked

The program covers every length through 16 and every distinct tail restriction. Its [CSV table](../logs/counts.csv) stores one count for each length $m$, depth $0\le i\le\max(0,m-2)$ and inversion count $0\le k\le\binom m2$. Use the last depth for larger $i$ at that length. When comparing consecutive lengths the last depth to check is $\max(0,n-1)$.

There were 121 consecutive-length comparisons, 6,701 scalar inequalities, 1,136 equalities and no violations. The final row length represents 62,300,851,632 avoiders. The algorithm counts the final insertions in groups. No storage of that many permutations is needed.

The [second implementation](../scripts/crosscheck.py) compared all 1,762 stored counts through length 11 with a generator that retains actual words. It also verified 1,092 leading coefficients and 1,456 coefficients of the corrected formula in [the two-parameter note](two-parameters.md) for depths $2\le i\le n-1$ and source lengths through 15. Python's arbitrary precision integers are used for the formulas. These checks provide finite evidence only.
