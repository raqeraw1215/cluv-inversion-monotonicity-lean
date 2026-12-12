# Two simultaneous 213 restrictions and a uniform low-inversion formula

This note concerns [Claesson, Linusson, Ulfarsson and Verkama, Conjecture 4.4, v2](https://arxiv.org/pdf/2604.01143v2#page=14). All positions and values below start at zero. Write $H_n(i,j)$ for the inversion polynomial of permutations of $0,\dots,n-1$ avoiding 1324 with both of the following restrictions.

* The suffix starting at position $i$ avoids 213.
* The subword on values at least $j$ avoids 213.

A threshold at least $n$ gives an empty subword. An infinite threshold is always allowed and makes the corresponding condition vacuous. Inversion of permutations interchanges $i$ and $j$, preserving both patterns and inversion number. Put $C_{n,i}=H_n(i,\infty)$ and $D_n(i,j)=H_n(i,j)-H_{n-1}(i,j)$ for $n\ge1$. The $C_{n,i}$ are the polynomials in the conjecture. Indeed, an occurrence of 213 after the first $i$ letters extends to one of the forbidden patterns by selecting those first $i$ letters, and deleting the first $i$ selected letters proves the converse.

Let $P(q)=\prod_{r\ge1}(1-q^r)^{-1}$ and $P_{\le h}(q)=\prod_{r=1}^h(1-q^r)^{-1}$. Write $G(h,w)$ for the partition polynomial of a rectangle of height $h$ and width $w$, by which we mean $\sum_{\lambda\subseteq (w^h)}q^{|\lambda|}$. A negative dimension gives zero. The ordinary Gaussian polynomial is $G(h,w)={h+w\brack h}_q$. Define
$$
B(i,j)=
\begin{cases}
1 & ij=0,\\
G(i-1,j)+G(i,j-1) & i,j\ge1.
\end{cases}
$$
Here and below congruence modulo $q^d$ means coefficient agreement in all nonnegative degrees strictly less than $d$, with the condition empty when $d\le0$.

**Theorem.** For $n\ge1$ and finite $i,j\ge1$,
$$
D_n(i,j)\equiv 2q^{n-1}P(q)B(i,j)\pmod{q^{2n-6-\max(i,j)}}. \tag{1}
$$
If $ij=0$, the same leading series is valid modulo $q^{2n-4}$.

**Corollary.** For $i\ge2$ and $n\ge1$,
$$
 C_{n+1,i}-C_{n,i}\equiv
 q^{n-1}P(q)\big((2+q)P_{\le i-1}(q)+2qP_{\le i}(q)\big)
 \pmod{q^{2n-4-i}}. \tag{2}
$$
This gives the desired inequality for all $0\le k\le 2n-5-i$. For all depths it also holds, with equality, when $0\le k\le n-2$. At $n=0$ the two polynomials are both $1$. These bounds leave infinitely many coefficients outside the proof.

## The Catalan boundary and stabilization

Use $A_m$ for the inversion polynomial of 213-avoiders, with $A_0=1$. Reverse complement interchanges 132 and 213 and preserves inversion number. The Lehmer digits of a 132-avoider, counting smaller letters to the right of each position, form a weakly decreasing partition in the staircase $(m-1,m-2,\ldots,0)$. To see this, a descent gives a strict drop, and an ascent gives equal digits unless an intermediate value occurs later. Every 132 contains such a witness with its first two positions adjacent, by taking an adjacent crossing of the last value between the first two selected positions. All staircase codes decode uniquely by selecting successive ranks among unused letters. In particular $A_m\equiv P\pmod{q^m}$, since any partition leaving the staircase has at least $m$ cells. Indeed, offending in row $r$ requires at least $r(m+1-r)\ge m$ cells for $1\le r\le m$.

Every 1324 contains a 213. Hence $H_n(0,j)=H_n(i,0)=A_n$. The staircase model gives
$$
 A_{m+1}-A_m= q^m \sum_{a=1}^m q^{(a-1)(m-a)} A_a A_{m-a}\quad(m\ge1). \tag{3}
$$
In a code read in reverse order, $0\le e_r\le r$ and the digits are weakly increasing. The complement of the codes obtained by prepending zero to a length-$m$ code consists of those with some $e_a=a$ for $a>0$. Take the greatest such $a$. The prefix of length $a$ is free, the digit $a$ is fixed, and subtracting $a$ from the remaining $m-a$ digits gives a free code of that length. The removed weight is $a(m-a+1)=m+(a-1)(m-a)$, as claimed. For $m\ge2$ the terms $a=1,m$ give $A_{m-1}+A_m$, and other terms have exponent at least $m-2$ inside the sum. Thus
$$
 A_n-A_{n-1}\equiv 2q^{n-1}P\pmod{q^{2n-4}}. \tag{4}
$$
For $n=1,2$ the congruence imposes no condition. Formula (3) also proves full monotonicity at depth zero. At depth one the first letter has arbitrary rank and the remaining word avoids 213, so $C_{n,1}=(1+\cdots+q^{n-1})A_{n-1}$ for $n\ge1$, giving full monotonicity there too.

We record the stabilization needed to avoid any dependence on large parameter conventions. If $k\le m-2$, a permutation of length $m$ with $k$ inversions is decomposable as a direct sum. In fact an indecomposable word of length $r$ has at least $r-1$ inversions. Its inversion graph is connected, since an edge joining two positions forces every intervening position to be adjacent to at least one of them. Components are therefore intervals, and distinct components occur in increasing order of their values, giving the direct-sum factors.

In a decomposable 1324-avoider every nonfinal component avoids 132, every noninitial one avoids 213, and any inversion in an interior component is forbidden by adjoining earlier and later letters. Consequently the word is uniquely
$$
 L\oplus\mathrm{id}_d\oplus R,
$$
where $L$ is empty or a nontrivial indecomposable 132-avoider and $R$ is empty or a nontrivial indecomposable 213-avoider. Conversely this shape avoids 1324, since its middle inversion would belong to a component and would force a 132 on the left or a 213 on the right. The two extra restrictions say exactly that every inversion of $L$ starts before position $i$ and has its smaller letter below $j$. Indeed, every such inversion can be followed by a larger letter in a later component, and all 213 occurrences have their inversion in $L$.

The total length of $L,R$ is at most $k+2$, or at most $k+1$ if one is empty. Thus for $k\le m-2$ there is exactly one possible filling by the middle identity for each permissible pair of total weight $k$, and the component argument continues to apply even with a single nontrivial block. This proves
$$
 [q^k]D_n(i,j)=0\quad(0\le k\le n-3). \tag{5}
$$
For $j=\infty$, the possibilities for $L$ correspond to partitions with at most $i$ nonzero parts by the Lehmer code. More precisely, pad any partition by zeros to fit a sufficiently large staircase, decode, and discard trailing fixed points. Every decomposable 132-avoider has all its inversions in its first component, so this gives a unique $L$ independent of the padding. A further trailing zero in the code appends a new largest letter. The analogous unrestricted argument for $R$ follows by reverse complement. We have proved
$$
 H_m(i,\infty)\equiv P_{\le i}P\pmod{q^{m-1}}. \tag{6}
$$

## Deleting the first letter and the minimum

Suppose $1\le i,j\le n-1$. Let $E_n(i,j)$ count the members of $H_n(i,j)$ with first value $a>j$ and minimum at position $b>i$. A decomposition by the other two events gives
$$
\begin{aligned}
H_n(i,j)={}&A_{n-1}
 +\sum_{a=1}^j q^a H_{n-1}(i-1,a)
 +\sum_{b=1}^i q^b H_{n-1}(b,j-1)\\
&-\sum_{a=1}^j\sum_{b=1}^i q^{a+b-1}H_{n-2}(b-1,a-1)+E_n(i,j).
\end{aligned}\tag{7}
$$

For a first letter $a\le j$, deleting it and relabeling leaves position threshold $i-1$. The remaining letters originally greater than $a$ must avoid 213 to exclude a 1324 starting at $a$. This condition is exactly value threshold $a$ after deletion, and it implies the original value restriction. When $a=j$, the first letter is the smallest in that value subword, so cannot start a 213 there. This proves both directions of the first deletion, adding $a$ inversions on restoration. Inversion of permutations gives the second deletion. At $a=b=0$ the shared term is $A_{n-1}$.

In the intersection with $1\le a\le j$ and $1\le b\le i$, delete both letters. They cannot occur together in a 1324 since its first letter must be the smallest. The first-letter condition on the rest is value threshold $a-1$ after both deletions. The minimum condition is position threshold $b-1$ by symmetry. Neither deleted letter affects the other condition. Both original restrictions follow on restoration just as in the single deletions. The inversion between the two letters is counted twice in $a+b$, giving weight $a+b-1$.

For the residual term, put $p=a-j$, $s=b-i$, $h=n-1-a$, $l=n-1-b$. In addition to the $a+b-1$ inversions just counted, every value greater than $a$ precedes every value in $[j,a)$, or the first letter would start a 213 in the value subword. These are $ph$ inversions. Similarly, every letter at positions in $[i,b)$ exceeds every letter after position $b$, giving $sl$ inversions. Neither rectangle involves the first letter or the minimum. Their intersection has size at most $uv$, with $u=\min(h,s)$ and $v=\min(l,p)$. For $u,v\ge1$,
$$
 (p-1)h+(s-1)l+1\ge (v-1)u+(u-1)v+1\ge uv.
$$
When $uv=0$ the required bound is immediate. Thus the union contributes at least $h+l-1$ and
$$
 E_n(i,j)\equiv0\pmod{q^{2n-4}}. \tag{8}
$$

For clarity, a one-sided form of the recursion is also useful. Write $R_n(i,j)$ for the contribution with first value $>j$. For $1\le i,j\le n-1$,
$$
R_n(i,j)=\sum_{b=1}^i q^b R_{n-1}(b,j-1)+E_n(i,j).
$$
The boundary is $R_m(i,0)=A_m-A_{m-1}$ for $m\ge1$, since the first value must be positive and the whole word avoids 213. On iterating $t$ deletions of the minimum, the chosen positions $i\ge b_1\ge\cdots\ge b_t\ge1$ carry weight $q^{\sum b_r}$. For $i+j\le n$ all such positions are available until the value threshold reaches zero. The terminal contribution is $q^j G(i-1,j)(A_{n-j}-A_{n-j-1})$. A branch stopping earlier at $E_{n-t}(b_t,j-t)$ has lowest degree at least $2n-4+t(b_t-2)$ for $t>0$ by (8).

## Gaussian calculation and induction

The rectangular generating function satisfies $G(h,w)=\sum_{a=0}^w q^a G(h-1,a)$ for $h\ge1$, by stripping the largest part. Transposition gives the corresponding formula for the other dimension. For $i\ge1$,
$$
 S(i,j):=\sum_{a=0}^j q^a B(i-1,a)=G(i-1,j)+q G(i,j-1).
$$
For $i=1$ this is a finite geometric series, and for $i>1$ the two summands follow separately from the rectangular formula. In particular for $i,j\ge1$,
$$
 \sum_{b=1}^i\sum_{a=1}^j q^{a+b-2} B(b-1,a-1)
 =\sum_{b=1}^i q^{b-1} S(b,j-1)=B(i,j)-1.
$$
In the last step the first sum is $G(i-1,j)$ and the second is $G(i,j-1)-1$, also valid at $j=1$ where the second sum vanishes. Since $S(i,j)+S(j,i)=(1+q)B(i,j)$, it follows that
$$
 q B(i,j)=1+\sum_{a=1}^j q^a B(i-1,a)+\sum_{b=1}^i q^b B(b,j-1)
 -\sum_{a=1}^j\sum_{b=1}^i q^{a+b-2} B(b-1,a-1). \tag{9}
$$

Write $\epsilon_n(i,j)=D_n(i,j)-2q^{n-1}P B(i,j)$. Equation (4) proves the boundary estimate. For positive parameters put $M=\max(i,j)$ and induct on $n$. If $M\ge n-4$, the required order $2n-6-M$ is at most $n-2$. Both terms defining the error vanish below that order by (5) and the explicit monomial. This also covers all small $n$. Otherwise $n\ge6$ and $M\le n-5$. Subtract (7) at successive lengths, then cancel its leading series by (9). This gives
$$
\begin{aligned}
\epsilon_n(i,j)={}&\epsilon_{n-1}(0,0)
 +\sum_{a=1}^j q^a\epsilon_{n-1}(i-1,a)
 +\sum_{b=1}^i q^b\epsilon_{n-1}(b,j-1)\\
&-\sum_{a=1}^j\sum_{b=1}^i q^{a+b-1}\epsilon_{n-2}(b-1,a-1)
 + E_n(i,j)-E_{n-1}(i,j).
\end{aligned}
$$

The first term and residual difference have order at least $2n-6$ by (4) and (8). In the first single sum the case $i=1$ is a boundary term of order at least $2n-6+a$. Otherwise, $a=1$ leaves maximum parameter at most $M-1$ and has order at least $1+2(n-1)-6-(M-1)=2n-6-M$. When $a\ge2$, the maximum parameter is at most $M$, so the same bound holds. Symmetry handles the second single sum. In the double sum, a zero parameter gives order at least $2(n-2)-4+a+b-1\ge2n-7$. For $a,b\ge2$ the inductive bound gives order at least
$$
 2(n-2)-6-\max(a-1,b-1)+a+b-1
 =2n-10+\min(a,b)\ge 2n-8.
$$
In this case $M\ge2$, as required. This proves (1).

## Summation over the first value

For $i\ge1$, deleting the first letter of every possible rank gives
$$
 C_{n+1,i}-C_{n,i}
 =\sum_{a=0}^{n-1}q^a D_n(i-1,a)+q^n H_n(i-1,\infty).
$$
Take $i\ge2$. The $a=0$ error has order at least $2n-4$. For $a\ge1$ the order is at least $2n-6+a-\max(i-1,a)\ge 2n-4-i$. By (6) the last term agrees with $q^n P_{\le i-1}P$ through all degrees below $2n-1$. Extending the leading sum to infinity affects only degrees at least $2n-1$. Summing by the largest part gives
$$
 \sum_{a=0}^\infty q^a B(i-1,a)
 =P_{\le i-1}+qP_{\le i}.
$$
Indeed the first summand counts partitions with at most $i-1$ parts by the leading part $a$, and the second counts those with at most $i$ parts by leading part $a-1$, with one additional factor $q$. The partition generating function with a bounded number of parts is the displayed finite reciprocal product by transposition. Combining the three contributions proves (2).

## Finite checks

The independent check in [verify_two.py](../scripts/verify_two.py) generated avoiders through length 11 and compared the entire set of words, inversion counts, and required thresholds with direct enumeration of all permutations through length 8. The generator prepends a rank $r$ exceeding every existing 213 bottom. Existing 213 bottoms keep their ranks. New 213 occurrences start at $r$ and use a smaller letter preceding a letter of old rank at least $r$. This gives a unique-parent enumeration. Thresholds are one more than the largest starting position and largest bottom value of any 213, or both zero if none occurs.

The run checked (1) in 5,127 coefficient cases for lengths 1 through 11 and thresholds 0 through 12, including the boundary estimate. It checked (2) in 301 cases at source lengths 1 through 10 and depths 2 through 12. Both counts include only the degrees specified by their congruences. It also checked all 14,564 coefficients of (7) for $2\le n\le11$, $1\le i,j\le n-1$ and $0\le k\le\binom n2$, along with the lower bound (8) and stability (5). All checks passed. Run the standard-library script with Python 3.9 or later.

## A reduction independent of the depth in the range through $2n-7$

We now retain the first exceptional summands of the preceding induction. The resulting identity reduces the sign question in a larger range to a statistic of ordinary partitions. This section proves the identity independently of any estimate for that statistic.

For $L\ge0$ define
$$
 U_L(q)=\sum_{\lambda}q^{|\lambda|}
 \#\{h:1\le h\le L,\ 
 \lambda_h+h+1\ge \lambda_v+v\ \text{for all }h<v\le L+1\},
$$
where the sum includes the empty partition and all parts beyond the length are zero. In particular $U_0=0$. Set $U_{-1}=-P$ for a boundary convention. For $n\ge3$ and $2\le i\le n-1$ put $L=n-i-2$. Then
$$
\begin{aligned}
 C_{n+1,i}-C_{n,i}\equiv q^{n-1}\Big(&
 P\big((2+q)P_{\le i-1}+2qP_{\le i}\big)\\
 &+P_{\le i-2}\big((1-q)P+qU_{L+1}-U_L\big)\Big)
 \pmod{q^{2n-6}}. \tag{10}
\end{aligned}
$$
At $i\ge n-1$ use $i=n-1$ in this formula, because both suffixes then have length at most two. In particular, a sufficient condition for monotonicity through degree $2n-7$ is the coefficientwise bound $U_L-qU_{L+1}\le(3+2q)P$ for $L\ge0$. In fact one may replace both $P_{\le i-1}$ and $P_{\le i}$ multiplying the nonnegative terms by $P_{\le i-2}$ to get this lower bound. The case $L=-1$ is already nonnegative.

### A uniform estimate for the one-sided error

For $N\ge2$, $u\ge1$ and $v\ge0$ define
$$
 \rho_N(u,v)=\epsilon_N(u,v)-
 \sum_{a=0}^v q^a\epsilon_{N-1}(u-1,a).
$$
We claim
$$
 \operatorname{ord}_q \rho_N(u,v)\ge 2N-6-v. \tag{11}
$$
The order of the zero series is infinite. If $v\ge N-1$, (5) gives order at least $N-3$ in the definition, which suffices. If $v=0$, (4) gives the claim immediately. These arguments and the vacuous ranges cover $N\le3$.

Suppose $1\le v\le N-2$. The first-letter deletion and the calculation of $S$ give
$$
 \rho_N(u,v)=R_N(u,v)-R_{N-1}(u,v)
       -2q^{N-2}(q-1)P G(u-1,v). \tag{12}
$$
This holds also for $v=0$ and all $u\ge1$. We may reduce $u$ to $\min(u,N-2)$ in proving (11). Both $R$ terms are unchanged because both position conditions are vacuous once $u\ge N-2$. The change in the rectangle is supported in degrees at least $N-2$, the first possible size of a partition with more than $N-3$ rows. After multiplication by $q^{N-2}$ it does not affect (11).

Thus take $u\le N-2$. The recursion for $R$ applies at both lengths. Since $G(u-1,v)=\sum_{b=1}^u q^{b-1}G(b-1,v-1)$, subtraction gives
$$
 \rho_N(u,v)=\sum_{b=1}^u q^b\rho_{N-1}(b,v-1)
                     +E_N(u,v)-E_{N-1}(u,v).
$$
Every summand has order at least $1+2(N-1)-6-(v-1)=2N-6-v$ by induction on $N$. The last difference has order at least $2N-6$ by (8). This proves (11).

### Expanding the error through the first small rank

Subtract the leading series in (2) from $C_{n+1,i}-C_{n,i}$. The first-value summation gives the remainder
$$
 \sum_{a\ge0} q^a\epsilon_n(i-1,a)\pmod{q^{2n-6}}.
$$
Indeed (6) gives order $2n-1$ for the final-rank error, the missing leading tail starts at $2n-1$, and by (5) the extension of the error sum to ranks $a\ge n$ has order at least $2n-2$.

Repeatedly use the definition of $\rho$ to expand this sum. At a node reached after $t$ previous ranks $a_1\ge\dots\ge a_t\ge2$, the summand is
$$
 q^{a_1+\dots+a_t+a}\epsilon_{n-t}(i-1-t,a),
 \qquad 0\le a\le a_t
$$
with no upper bound at $t=0$. Its prefactor has order at least $2t+a$. Stop when $i-1-t=0$ or $a=0$, since (4) then gives total order at least $2n-4$. Stop also for $a=1$, this time retaining the term when $i-1-t>0$. In every other case the $\rho$ term has total order at least $2t+a+2(n-t)-6-a=2n-6$ by (11), so only its children remain. This expansion is finite in depth and coefficientwise finite in width. Each retained term with given $t$ is weighted by $q^{2t+1}P_{\le t}$, since subtracting two from each previous rank gives an arbitrary partition with at most $t$ parts. The entire correction is therefore
$$
 \sum_{t=0}^{i-2} q^{2t+1}P_{\le t}\,\epsilon_{n-t}(1,i-1-t)
       \pmod{q^{2n-6}}, \tag{13}
$$
using symmetry of $\epsilon$.

### The boundary with one unrestricted position

For $1\le j\le N-2$ put $m=N-2$ and $L=m-j-1$. We claim
$$
 R_{N-1}(1,j)\equiv q^m(P+U_L)\pmod{q^{2m-1}}. \tag{14}
$$
If $j=m$, both sides vanish by the convention for $U_{-1}$. Otherwise each word counted on the left has a first value $s>j$ and a standardized 213-avoiding tail of length $m$. Such a tail automatically excludes 1324 in the whole word. The value restriction asks that all tail letters of ranks $j,\ldots,s-1$ follow every tail letter of rank at least $s$.

For each zero-based tail rank $x$, let $e_x$ count the smaller letters after $x$. This is the complete inversion code by value. One recovers the word by inserting successive maxima $x$ with $e_x$ letters to the right. Exactly the weakly increasing codes with $0\le e_x\le x$ correspond to 213-avoiding tails. Indeed for $x<y$, if $y$ precedes $x$, every smaller letter after $x$ is counted at $y$. If $x$ precedes $y$, none of the letters smaller than $x$ can intervene, giving the same inequality. Conversely, in a 213 occurrence choose the last letter greater than its first letter after its middle letter. All subsequent letters are smaller than the first, and the middle letter makes the first digit strictly greater than the digit of that last chosen letter.

For $s<m$ the condition on the two ranges is precisely
$$
 e_s\ge e_x+s-x\quad (j\le x<s).
$$
To see this, $x-e_x$ counts smaller letters before $x$. Under the required ordering all smaller letters before $s$ are below $j$ and precede each such $x$. Conversely, if one of these $x$ precedes a letter of rank at least $s$, it precedes $s$ itself, since otherwise those three letters would make a 213. Now the smaller letters before $x$, and $x$ itself, precede $s$, contradicting the displayed inequalities.

Subtract one from every $e_x$ with $x\ge s$. The new digits $d_x$ are weakly increasing, since $e_s\ge e_{s-1}+1$. The total inversion weight, including the first letter, is $s+\sum e_x=m+\sum d_x$. At residual degree below $m-1$, reversing $d$ gives an arbitrary partition $\lambda$ subject only to the transformed inequalities. Indeed any such partition fits the staircase and has $d_x<x$ for every $x>0$, since $d_x\ge x$ costs at least $x(m-x)\ge m-1$ for $1\le x<m$. Thus adding back the ones respects every digit bound, including the last digit. With $h=m-s$ the inequalities become exactly those counted by $U_L$. For $s=m$ there are no inequalities or digit changes and the contribution is $q^m A_m$. This proves (14).

Apply (14) also at length $N$, which replaces $L$ by $L+1$. As $H_N(1,j)=(1+q+\dots+q^j)A_{N-1}+R_N(1,j)$ for these parameters, (4) and $B(1,j)=1+(1+q+\dots+q^{j-1})$ give
$$
 \epsilon_N(1,j)\equiv
 q^{N-2}\big((1-q)P+qU_{L+1}-U_L\big)
 \pmod{q^{2N-6}}. \tag{15}
$$
In (13), $N=n-t$ and $j=i-1-t$, so $N-j-3=n-i-2$ is independent of $t$. Every error in (15) is multiplied by at least $q^{2t+1}$ and has final order at least $2n-5$. Finally $\sum_{t=0}^{i-2}q^tP_{\le t}=P_{\le i-2}$ by removing a largest part or by telescoping the finite products. Equations (13) and (15) yield (10).

A further run of [the verifier](../scripts/verify_two.py) evaluated $U_L$ directly by enumerating integer partitions. Equation (10) passed all 616 comparisons in its stated range for $3\le n\le10$ and $2\le i\le12$, including the saturated depths and both $L=-1,0$ conventions.
