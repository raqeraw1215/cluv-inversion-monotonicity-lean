# The first nonconstant inversion diagonal at every depth

Let $c_i(n,k)$ count the permutations of $[n]$ avoiding $1324$ whose suffix after deleting the first $i$ entries avoids $213$, with exactly $k$ inversions. Deleting at least the whole length leaves the empty word. Define
$$
\Delta_i(n,k)=c_i(n+1,k)-c_i(n,k).
$$

**Proposition.** For every $i\ge 0$ and $n\ge 1$, the difference vanishes for $0\le k\le n-2$. For $n\ge4$,
$$
\Delta_i(n,n-1)=
\begin{cases}
0 & i=0,\\
2 & 1\le i\le n-3,\\
3 & i=n-2,\\
4 & i\ge n-1.
\end{cases}
$$
At $n=1$ the diagonal difference is zero. At $n=2$ it is $0$ for $i=0$ and $1$ otherwise. At $n=3$ the values are $0,2,3$ for $i=0$, $i=1$ and $i\ge2$, respectively.

The unrestricted value $4$ follows in the range $n\ge6$ from [Linusson and Verkama](https://arxiv.org/abs/2408.15075). The unrefined tree count $4n-12$ also appears in [Meng, proof of Theorem C](https://github.com/lsmeng/1324-inversion-monotonicity/blob/c818d55a88489ae8e6e5e2b4a030742492e1c699/papers/two_ends.tex). The proof below obtains the differences by tracking the last possible starting position of a $213$.

## Cancellation and the two-component targets

A direct sum concatenates the two words with all entries of the second above all entries of the first. The components of a permutation are the factors in its unique expression as a direct sum of nonempty indecomposable permutations. Equivalently, they are the connected components of its inversion graph, whose edges are inversion pairs. Indeed, a position between the endpoints of an edge must be adjacent to at least one endpoint. Taking paths shows that every component occupies an interval of positions. Distinct components have no inversion between them and therefore occur in increasing value order.

A decomposable $1324$-avoider has unique form
$$
\alpha\oplus \mathrm{id}_t\oplus\beta,\qquad t\ge0,
$$
with $\alpha$ an indecomposable $132$-avoider and $\beta$ an indecomposable $213$-avoider. An internal inversion in a middle component could be bracketed by a point on either side. A $132$ in the first or a $213$ in the last would also extend to $1324$. Conversely the middle two entries of a $1324$ must be an inversion inside one component, so the displayed restrictions suffice.

Membership at depth $i$ requires exactly that the part of $\alpha$ surviving the prefix deletion be increasing. A surviving inversion there extends to a $213$ using an entry of $\beta$. Conversely any $213$ must start with an inversion inside a single component, and $\beta$ avoids $213$. The condition is therefore independent of $t$. Increasing $t$ by one matches all decomposable sources to precisely the targets with at least three components, without changing the number of inversions.

A connected graph on $m$ vertices has at least $m-1$ edges, with equality just for a tree. Thus a permutation of size $n$ with at most $n-2$ inversions is decomposable, and one of size $n+1$ with that same count has at least three components. This proves the first assertion. For $k=n-1$, the unmatched sources have inversion graph a tree, and the unmatched targets have precisely two components, each a tree. In what follows a tree word means a permutation whose inversion graph is a tree. Singletons are allowed.

For $m\ge2$, a $132$-avoiding tree word is either
$$
2,3,\ldots,m,1\qquad\text{or}\qquad m,1,2,\ldots,m-1.
$$
Indeed, the maximum has at least one entry to its right by connectedness. Every entry before it is larger than every entry after it by $132$-avoidance. This gives a complete bipartite graph across the cut immediately after the maximum. One side must have size one, since otherwise there is a four-cycle. The cross edges alone then give a spanning tree, so both sides are increasing. The two words coincide for $m=2$. Reverse-complement gives the same counts for $213$-avoiding tree words.

Write $T_i(n)$ for the number of unmatched targets. For $i=0$ the first component must be a singleton, so $T_0(n)=2$ for $n\ge4$. For $i\ge1$, the first component of length $m$ always has one choice, with an extra choice just when $3\le m\le i+1$. The last component of length $s=n+1-m$ has $b_s=1$ choice for $s=1,2$ and $b_s=2$ thereafter. Hence
$$
T_i(n)=2n-2+\sum_{m=3}^{\min(n,i+1)}b_{n+1-m} \quad(i\ge1,\ n\ge4).
$$

## Tree words avoiding 1324

For a word $\pi$ let $d(\pi)$ be the largest one-based position starting a $213$, or zero if none occurs. The suffix at depth $i$ is admissible exactly when $d(\pi)\le i$. Write $[u:v]$ for the increasing sequence of integers from $u$ through $v$, empty if $u>v$. The following table is disjoint and exhaustive for $n\ge4$.

| Word | Parameter | $d$ |
| --- | --- | --- |
| $[2:n],1$ | | $0$ |
| $[2:m],n,1,[m+1:n-1]$ | $1\le m\le n-2$ | $m-1$ |
| $m,[1:m-2],n,m-1,[m+1:n-1]$ | $3\le m\le n-2$ | $1$ |
| $b,[1:b-2],[b+1:n],b-1$ | $3\le b\le n-1$ | $1$ |
| $[2:m],m+2,1,[m+3:n],m+1$ | $2\le m\le n-3$ | $m$ |

To prove the classification, let $t$ be the number of entries following $n$. This is the degree of the maximum, so $t\ge1$. Deleting the maximum from a tree gives $t$ components, each containing exactly one former neighbor of the maximum. Those neighbors occupy the last $t$ positions in the shortened permutation. Therefore all components after the first are singletons and the original word has the form
$$
\sigma_1,\ldots,\sigma_{m-1},n,\sigma_m,[m+1:n-1],\qquad m=n-t,
$$
where $\sigma$ is a tree word on $[m]$. Conversely this construction joins the maximum to one vertex in each component and yields a tree.

If $t\ge2$, the final singleton in the shortened permutation would extend any $132$ in $\sigma$ to a $1324$. Thus $\sigma$ must avoid $132$. This suffices, since its direct sum with increasing singletons still avoids $132$, and a new $1324$ using $n$ would need a $132$ before $n$. The two possible shapes of $\sigma$ give rows two and three, allowing the singleton in row two and using row two for the duplicate at $m=2$.

If $t=1$, the step inserts a new maximum immediately before the last entry. It preserves $1324$-avoidance exactly when the shorter word avoids $1324$ and its prefix omitting the final entry avoids $132$. After one such legal insertion this shorter-prefix condition remains true, since the prefix now ends in a new maximum. Strip off these steps until a singleton or a word with $t\ge2$ is reached. A singleton produces row one. For a base word with $t\ge2$, write $b$ for its length. In row two its prefix omitting the last entry avoids $132$ exactly for $m=1$ or $b=m+2$. Otherwise $2,b,m+1$ witnesses a $132$ there. In row three the entries $1,b,m-1$ always witness a $132$ in that prefix. Thus the remaining possibilities are precisely row four and row five, respectively, with row four taking the overlap $m=1$. Each stripping step is forced, which proves uniqueness.

For the indicated $d$ values, in row two the entry $n$ cannot start a $213$ and the rest from $1$ onward increases. When $m\ge2$, the triple $m,1,m+1$ reaches position $m-1$. In rows three and four the initial entry starts a $213$, while removal of that entry leaves only inversions beginning at the maximum or ending at the final entry, respectively. In row five $m+2,1,m+3$ is a $213$, and after $m+2$ the only inversions end at the final entry. Row one avoids $213$.

There are consequently two words with $d=0$, exactly $2(n-3)$ with $d=1$, and two with each $2\le d\le n-3$. The number $S_i(n)$ of unmatched sources is
$$
S_0(n)=2,\qquad S_i(n)=2n-6+2\min(i,n-3)\quad(i\ge1).
$$
Subtracting $S_i(n)$ from $T_i(n)$ gives the stated differences. For $n\le3$ the same cancellation counts the unmatched sources and targets directly. At $n=1$ both counts equal one. At $n=2$ the source is $21$ and the two possible targets are $1\oplus21$ and $21\oplus1$, the latter requiring $i\ge1$. At $n=3$ the sources $231,312$ both avoid $213$. The targets contribute two for $m=1$, one for $m=2$ if $i\ge1$, and one each for $m=3$ at thresholds $i\ge1$ and $i\ge2$. This completes the proof.

## Independent finite check

A separate enumeration started with the empty word and inserted each new maximum in every gap whose preceding prefix avoids $132$. Deletion of the maximum is the unique inverse step. Direct tests of sum cuts and $213$ triples agreed with all five rows, including the recorded value of $d$, for lengths 4 through 10. The adjacent differences were checked for $1\le n\le9$ and $0\le i\le10$, covering all distinct depths at those lengths. The scan reached 591,950 avoiders at length 10. The proof above is independent of these checks.
