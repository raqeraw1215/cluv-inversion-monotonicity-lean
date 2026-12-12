# Strict monotonicity near the maximum inversion count

Use $c_i(n,k)$ for the number of length-$n$ permutations avoiding 1324 whose suffix after the first $i$ positions avoids 213, with exactly $k$ inversions. Write $d(\pi)$ for the number of increasing pairs, so $d(\pi)=\binom n2-\operatorname{inv}(\pi)$. A count at the same inversion number at length $n+1$ has $d+n$ increasing pairs.

**Theorem.** Fix $C\ge0$ and $0<\delta\le1$. For all sufficiently large $n$, uniformly over $0\le i\le(1-\delta)n$ and $0\le d\le Cn$, one has
$$
 c_i\left(n+1,\binom n2-d\right)> c_i\left(n,\binom n2-d\right).
$$
For all $i\ge0$, the same conclusion holds whenever
$$
 \Gamma(C)=\frac{(1+C)^{1+C}}{C^C}<9.81,\qquad \Gamma(0)=1.
$$
In particular this covers $d\le 3n$ even for unrestricted 1324-avoidance. For both statements the ratio of target count to source count is bounded below by $\exp(\eta n)$ for some $\eta>0$ depending only on the fixed constants. The proof does not require numerical estimates for the conjectured growth constant of the 1324-avoiders.

## 1. Two estimates at bounded density

For a class $\mathcal A$ and a real $D\ge0$ let $b_m(\mathcal A,D)$ count its length-$m$ members with at most $Dm$ increasing pairs. We will use fixed block lengths $h$ for which
$$
 |\mathcal A_h|^{1/h}>\limsup_{m\to\infty} b_m(\mathcal A,D)^{1/m}. \tag{1}
$$

**The 213 class.** For $\mathcal A=\operatorname{Av}(213)$, (1) holds for every finite $D$. To see this, number values from zero and let $e_x$ be the number of smaller letters to the right of value $x$. Such words correspond to the weakly increasing codes $0\le e_x\le x$. Indeed, inserting each successive maximum with the prescribed number of letters to its right decodes the word. For $x<y$, if $y$ precedes $x$, then all smaller letters after $x$ occur after $y$. If $x$ precedes $y$, a letter smaller than $x$ between them would create a 213. Conversely, given a 213, choose the last letter greater than its first letter occurring after its middle letter. Every letter following this choice is smaller than the first, and the middle letter makes the first digit strictly greater than the digit at the chosen letter.

The heights $z_x=x-e_x$ satisfy
$$
 z_0=0,\qquad 0\le z_{x+1}\le z_x+1,\qquad d(\pi)=\sum_x z_x.
$$
There are $\binom{2m}{m}/(m+1)$ such height sequences of length $m$. They give the heights immediately before the up steps of a Dyck path, with the intervening down steps and final descent uniquely prescribed. Reflection at the first step below height zero subtracts $\binom{2m}{m-1}$ bad paths from $\binom{2m}{m}$. The $m$th roots of the counts tend to $4$, as follows by bounding the central binomial coefficient between $4^m/(2m+1)$ and $4^m$.

Start a random walk at $Z_0=0$ and set $Z_{a+1}=Z_a+1-G_a$, where the independent variables satisfy $\Pr(G_a=g)=2^{-g-1}$ for $g\ge0$. The probability of a particular valid height sequence is
$$
 2^{-2(m-1)+z_{m-1}}\ge 4^{-(m-1)}.
$$
Put $H=\lceil2D\rceil$, $p_0=2^{-(H+2)}$. From a nonnegative height at most $H$, the conditional probability of dropping below zero at the next step is at least $p_0$. On a valid path with total height at most $Dm$, at least $m/2-1$ of the first $m-1$ starting heights are at most $H$.

For a precise bound, let $V_t$ count the indices $0\le a<t$ with $0\le Z_a\le H$ and let $S_t$ be the event that all heights up to and including $t$ are nonnegative. The conditional expectation of $\mathbf1_{S_{t+1}}(1-p_0)^{-V_{t+1}}$ given the walk through time $t$ is at most $\mathbf1_{S_t}(1-p_0)^{-V_t}$. Iteration from time zero bounds the probability of a valid low-area sequence by $(1-p_0)^{m/2-1}$. Consequently
$$
 b_m(\operatorname{Av}(213),D)\le 4^{m-1}(1-p_0)^{m/2-1}.
$$
The resulting exponential rate is strictly below four. This proves (1).

**The 1324 class.** For any permutation the counts $z_x$ of smaller letters to the left sum to $d(\pi)$ and determine it uniquely. For $0<t<1$ the number with sum at most $Dm$ is bounded by $t^{-Dm}(1-t)^{-m}$, allowing arbitrary nonnegative digits. Taking $t=D/(1+D)$ gives the rate bound $\Gamma(D)$ for $D>0$. For $D=0$ only the decreasing word occurs. By [David Bevan, *Permutations avoiding 1324 and patterns in Łukasiewicz paths*, Theorem 1.1](https://arxiv.org/pdf/1406.2890v2#page=19), the growth rate of $\operatorname{Av}(1324)$ exceeds $9.81$. Thus (1) holds here whenever $\Gamma(D)<9.81$. This is the only use of that growth theorem.

## 2. Selecting a segment

A skew sum puts every letter of an earlier block above every letter of a later block, preserving relative order in each block. Increasing pairs then lie entirely inside blocks. Neither 1324 nor 213 can cross a skew boundary, since each pattern ends in its largest letter.

It suffices to treat $i\le n$ because both restrictions are vacuous for $i\ge n$. Consider a region of at least $\alpha n$ consecutive positions, either the entire suffix of length $n-i$ or the entire prefix of length $i$, where $0<\alpha\le1$ is fixed. In the suffix case use $\mathcal A=\operatorname{Av}(213)$, and in the prefix case use $\mathcal A=\operatorname{Av}(1324)$. Suppose a constant $D>C/\alpha$ satisfies (1) for this class. Choose $h$ as in (1), and numbers $1<\beta<\gamma=|\mathcal A_h|^{1/h}$ with $b_m(\mathcal A,D)\le\beta^m$ for all sufficiently large $m$.

Fix a small $\varepsilon>0$ such that $\varepsilon<\alpha$, $D(\alpha-\varepsilon)>C$ and $\varepsilon h<1$. Put $m=\lfloor\varepsilon n\rfloor$. Starting at its left end, divide the region into disjoint segments of length $m$ and discard any shorter remainder. Their total length is greater than $(\alpha-\varepsilon)n$. At least one segment has at most $Dm$ internal increasing pairs, since otherwise the total would exceed $Cn$. Select the first such segment. The number of possible segment locations is at most $n$.

Delete this segment and standardize the remainder to a word $w$. Its length is $n-m$ and its number $d_w$ of increasing pairs is at most $d$. In the suffix case $w$ belongs to the class at depth $i$. In the prefix case its depth bound is $i-m$. Let $\mathcal W$ be the set of all distinct remainders obtained from the source words at the specified $n,i,d$.

For fixed $w$, segment location and standardized segment, the value allocation has at most $\exp(o(n))$ choices, uniformly in all the parameters under consideration. To prove this, list the removed values in increasing order. For each, record the number of smaller values in the part of the remainder before the segment, and the number of larger values in the part after it. The first list is weakly increasing and the second weakly decreasing. The two sums count disjoint sets of increasing pairs, hence their sum is at most $d$. The two lists recover the ranks of the removed values by adding the number of smaller removed values to the number of smaller retained values. The latter is the first recorded number plus the size of the following part minus the second recorded number.

Each list, after reversal if needed and omission of zeros, is a partition of weight at most $d\le Cn$. For example, partitions of weight at most $b=\lfloor Cn\rfloor$ have at most $\sqrt b$ parts larger than $\sqrt b$, and the multiplicities of the smaller parts are specified by at most $\sqrt b$ integers in $[0,b]$. This gives $\exp(O(\sqrt n\log(n+1)))$ possibilities, also valid for $b=0$. Thus the source cardinality is at most
$$
 |\mathcal W|\,\beta^m\exp(o(n)). \tag{2}
$$
The constants in the error bound can be taken independent of $i,d$.

## 3. Filling the exact deficit

Choose $r=\lceil\sqrt{2(C+1)n}\rceil+2$, so $\binom r2\ge(C+1)n$. For large $n$ we have $r<m$. Put $b=\lfloor(m-r)/h\rfloor$. Make a replacement word $v$ of length $m$ as a skew sum of $b$ arbitrary blocks in $\mathcal A_h$, a decreasing filler of length $m-r-bh$, and a final block of length $r$ to be specified. The first $b$ blocks have total increasing-pair count $z\le b\binom h2\le mh/2<n/2$.

Take any $w\in\mathcal W$. The required last block of $v$ must have exactly
$$
 d+n-d_w-z
$$
increasing pairs. This integer lies between zero and $(C+1)n$. Every integer from zero through $\binom r2$ occurs for a 213-avoider of length $r$. Indeed, take heights $0,1,\ldots,u$ with $u$ maximal such that $u(u+1)/2$ does not exceed the desired integer, then use the unspent amount, at most $u$, as the next height if a slot remains, and complete by zeros. When $u=r-1$ the remainder is zero. This deterministic block belongs to both classes since a 1324 contains a 213.

In the suffix case take the skew sum of $w$, $v$ and a singleton, in that order. In the prefix case take the skew sum of $v$, $w$ and a singleton. Both have length $n+1$ and exactly $d+n$ increasing pairs. They avoid 1324 by skew closure. In the first case the suffix consists of the old restricted suffix followed by skew blocks avoiding 213. In the second case the first $m$ letters lie in the allowed prefix, and the restricted suffix is the suffix of $w$ at depth $i-m$ followed by the singleton. Hence all outputs are admissible.

The lengths and order of the blocks are fixed. Reading them back recovers $w$ and all $b$ free choices, so the target cardinality is at least
$$
 |\mathcal W|\,|\mathcal A_h|^b
 =|\mathcal W|\,\gamma^{m-O(\sqrt n)}. \tag{3}
$$
For sufficiently large $n$ the source is nonempty, since $d\le Cn\le\binom n2$ and the same height construction at length $n$ realizes $d$. Comparing (3) to (2), and using $\gamma>\beta$, yields the asserted exponential factor. There is no need to recover a deleted source segment in this counting argument.

## 4. Uniform choices of the region

When $i\le(1-\delta)n$, the suffix supplies $\alpha=\delta$ and any $D>C/\delta$ works. If $\Gamma(C)<9.81$, continuity permits $D>C$ with $\Gamma(D)<9.81$. Choose $\alpha<1$ with $\alpha D>C$. For $i\ge\alpha n$ apply the prefix argument with these constants. For $i<\alpha n$ use the suffix argument with $\delta=1-\alpha$. Taking the larger of the two lower thresholds for $n$ and the smaller of the two exponential constants gives uniformity over all depths.

For the concrete value $C=3$, $\Gamma(3)=256/27<9.81$. One may also take $C=78/25=3.12$, since $103^{103}100^{25}<25^{25}78^{78}981^{25}$ by integer arithmetic. These results concern high inversion counts and leave a range of intermediate densities open.

## 5. A superlinear range when a sufficiently long suffix is available

The suffix argument admits a quantitative strengthening. There is an absolute constant $A>0$ such that, writing $s=n-i>0$ and $D=1+4d/s$, strict growth holds for all sufficiently large $n$ whenever
$$
 \frac{s}{D^3}\ge A\sqrt n,\qquad 0\le d\le\binom n2. \tag{4}
$$
In particular, for each $0<\delta\le1$ there is a $c_\delta>0$ such that $s\ge\delta n$ and $d\le c_\delta n^{7/6}$ suffice. We give the details, since uniformity in the varying density $D$ is important here.

### A walk estimate uniform in the density

With the geometric variables from Section 1, write $X=1-G$. Its mean is zero, variance two and fourth moment 38, by differentiating $\mathbb E t^G=(2-t)^{-1}$ at one. A sum $S$ of $B$ independent copies has $\mathbb E S^2=2B$ and $\mathbb E S^4=12B^2+26B\le38B^2$. Hölder's inequality gives
$$
 \mathbb E|S|\ge \frac{(\mathbb E S^2)^{3/2}}{(\mathbb E S^4)^{1/2}},
 \qquad \mathbb E(-S)_+=\tfrac12\mathbb E|S|\ge\sqrt{B/19}.
$$
Let $H=\lceil4D\rceil$ and $B=76H^2$. Then $\mathbb E(-S)_+\ge2H$, whereas splitting at $S=-H$ and applying Cauchy–Schwarz bounds this expectation by $H+\sqrt{2B\Pr(S<-H)}$. Hence $\Pr(S<-H)\ge1/152$. A window of $B$ steps starting from height at most $H$ therefore has probability at least $1/152$ of violating nonnegativity.

Suppose $m\ge4B$ and the sum of the $m$ heights is at most $Dm$ on a valid path. At most $m/4$ heights exceed $H$. After excluding the last $B$ starting indices, at least $m/2$ indices of height at most $H$ are available. Select greedily the earliest such index, test the next $B$ increments, and resume the search at the resulting endpoint. Each test consumes at most $B$ potential starting indices, so at least $\lceil m/(2B)\rceil$ tests must succeed. The choice of a starting index depends only on increments already read. Conditioning on this index and the history, the next $B$ increments are independent of that history. Iterating the conditional survival bound, allowing that some paths never start the next test, gives probability at most $(1-1/152)^{m/(2B)}$. Since $B\le1900D^2$, Section 1 now gives
$$
 b_m(\operatorname{Av}(213),D)
 \le 4^m\exp(-c m/D^2),\qquad c=1/577600. \tag{5}
$$

### Bounded-height replacements

Choose a fixed $K\ge4$ so large that $2\pi^2/K^2\le c/2$, and put $J=\lceil K D\rceil$. The number of Dyck paths with $u$ up steps and maximum height at most $J$ is at least
$$
 \frac{4}{(J+2)^3}\,4^u\exp\!\left(-\frac{c u}{2D^2}\right). \tag{6}
$$
Indeed the number is the entry $(0,0)$ in the $2u$th power of the adjacency matrix of the path graph on $0,\dots,J$. With $\theta=\pi/(J+2)$, the vector with coordinates $\sin((x+1)\theta)$ is an eigenvector of eigenvalue $2\cos\theta$. Since the power is even, the spectral contribution of this one eigenvector is a lower bound. Its squared norm is at most $J+1$, and $\sin\theta\ge2/(J+2)$. Finally $\log\cos\theta\ge-\theta^2$ for $0\le\theta\le\pi/4$, by integrating $\tan t\le2t$ there. This proves (6). Each associated word has at most $Ju$ increasing pairs.

### Charging all pairs incident to a segment

In the suffix choose disjoint consecutive segments of length $m=\lfloor s/(4J)\rfloor$, omitting the last incomplete piece. Their total length is at least $3s/4$. For each segment count every increasing pair with at least one endpoint in the segment. The sum of these counts is at most $2d$. Thus some segment has incident count at most $8dm/(3s)\le Dm$. Delete the first such segment as in Section 2. Its internal count is at most $Dm$, and now also
$$
 0\le d-d_w\le Dm\le n/4.
$$
The two lists encoding the allocation of values have weights at most $n$. The number of partitions of weight at most $n$ is at most $\exp(3\sqrt n)$. Indeed for $v=n^{-1/2}$ it is bounded by $e^{vn}P(e^{-v})$, and
$$
 \log P(e^{-v})=\sum_{j\ge1}\frac{1}{j(e^{jv}-1)}
 \le v^{-1}\sum_{j\ge1}j^{-2}\le 2v^{-1}.
$$
Consequently the source count is at most
$$
 |\mathcal W|\, n\exp(6\sqrt n)\,4^m\exp(-c m/D^2).
$$

Take $r=\lceil2\sqrt n\rceil+2$ and $u=m-r$. For each remainder choose any bounded-height word counted in (6) as the first $u$ letters of the replacement. Its increasing-pair count $z$ is at most $Jm\le n/4$. Use the remaining $r$ slots for a 213-avoiding word of increasing-pair count $d+n-d_w-z$, which lies between zero and $5n/4$ and so is at most $\binom r2$. Form the skew sum with the remainder and the final singleton exactly as in the suffix case of Section 3. The target count is at least $|\mathcal W|$ times (6).

For completeness, (4) gives
$$
 \frac{m}{D^2}\ge\frac{s}{4(K+1)D^3}-1
 \ge\frac{A}{4(K+1)}\sqrt n-1.
$$
For sufficiently large $A,n$ this implies $m\ge4B$ and $m>r$. It also gives $D^3\le\sqrt n/A$, so $\log(J+2)=O(\log n)$. Taking logarithms, the target-to-source ratio has logarithm at least
$$
 \frac{c m}{2D^2}-r\log 4-6\sqrt n-O(\log n),
$$
which is positive for all sufficiently large $n$ upon fixing, for example, $A=200(K+1)/c$. This proves (4). If $s\ge\delta n$ and $d\le c_\delta n^{7/6}$, then $D\le (8c_\delta/\delta)n^{1/6}$ for all sufficiently large $n$. Any positive $c_\delta$ with $512A c_\delta^3\le\delta^4$ therefore suffices.
