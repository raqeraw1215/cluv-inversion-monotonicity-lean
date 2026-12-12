# Bounding the partition correction

We use identity (10) of [Two simultaneous 213 restrictions](two-parameters.md). This note proves bounds on its signed correction. The estimates in Sections 1 and 2 are analytic. Sections 3 and 4 use finite, reproducible calculations with integer coefficients.

**Theorem.** Let $n\ge3$, $2\le i\le n-1$ and $0\le k\le2n-7$. Set
$$
 L=n-i-2,\qquad D=k-n+1.
$$
Then $[q^k]C_{n,i}\le [q^k]C_{n+1,i}$ if **any one** of the following holds.

* $L\ge2$ and $D\le w(w+1)/4$, where $w=\lfloor (L-1)/\lceil\log_2 L\rceil\rfloor$.
* There exists an integer $r\ge2$ with $L\ge4r(r-1)+1$ and $D<r(L-r)$.
* $D<16(L-16)$.
* $D\le1300$.
* $L\le101$.
* $L\ge1$ and $D\ge320L^2+1$.

The first two assertions and the last one have no computational dependency. The first threshold is asymptotic to $L^2/(4\log_2^2 L)$. Thus for any fixed $\varepsilon>0$, the entire range $k\le2n-7$ is covered for all sufficiently large $n$ when $n-i\ge(1+\varepsilon)\sqrt{n}\log_2 n$. Indeed $x/\log_2 x$ is eventually increasing, and at the proposed lower bound on $n-i$ we have $w\sim 2(1+\varepsilon)\sqrt n$. For $i\ge n-1$ one may replace $i$ by $n-1$ since both suffix conditions are vacuous.

## 1. The error and a boundary statistic

Write $P=\prod_{j\ge1}(1-q^j)^{-1}$, $p(t)=[q^t]P$ and $P_{\le b}=\prod_{j=1}^b(1-q^j)^{-1}$, with all negative-degree coefficients set to zero. Comparisons of series are coefficientwise. Recall that $U_L$ counts ordinary partitions $\lambda$ with a marked integer $1\le h\le L$ satisfying
$$
 \lambda_h+h+1\ \ge\ \lambda_v+v\qquad(h<v\le L+1).
$$
Missing rows have length zero. By (10), the coefficient in the theorem's difference is
$$
 [q^D]\left(P\big((2+q)P_{\le i-1}+2qP_{\le i}\big)
       +P_{\le i-2}\big((1-q)P+qU_{L+1}-U_L\big)\right).
$$
It is bounded below by
$$
 [q^D]P_{\le i-2}\big((3+2q)P-U_L+qU_{L+1}\big). \tag{B1}
$$
Indeed $P_{\le i-1}$ and $P_{\le i}$ both dominate $P_{\le i-2}$. Negative $D$ gives zero. The convention $U_{-1}=-P$ and $U_0=0$ settles $L=-1$ directly. Assume henceforth that $L\ge0$.

Let $c_j=\lambda_j-\lambda_{j+1}$ be the number of columns of height $j$. The mark condition is
$$
 \sum_{j=h}^b c_j \ \ge\ b-h\qquad(h\le b\le L).
$$
Define $B_L$ to count successful marks with $c_{L+1}=0$ and $\sum_{j=h}^L c_j=L-h$. These are exactly the old marks lost when $L$ is increased by one. The new mark $L+1$ always succeeds. Thus
$$
 U_{L+1}=U_L+P-B_L,\qquad
 U_L-qU_{L+1}=(1-q)U_L+q(B_L-P). \tag{B2}
$$
In particular $B_0=0$. The symbol $B_L$ here denotes a series of marked partitions and is unrelated to the pattern bases in Conjecture 4.4.

**Lemma.** For every $L\ge0$ we have $(1-q)U_L\le3P$.

**Proof.** For each mark, subtract the configurations obtained by adding one column of height one to a smaller successful partition. This operation preserves success. All remaining configurations with $c_1>0$ therefore have $h=1$, since $h>1$ is independent of $c_1$. These configurations and the ones with $c_1=0,\ h=L$ together contribute at most $P$, by disjointness.

In the remaining cases $c_1=0$ and $h<L$. Taking $b=h+1$ shows $c_h+c_{h+1}\ge1$. If $c_h>0$ replace one column of height $h$ by $h$ columns of height one. Otherwise replace a column of height $h+1$ by $h+1$ such columns. The new number of columns of height one determines the removed height $j$. The original partition is recovered by undoing the replacement, and the two possible marks are $j$ and $j-1$. Thus this part contributes at most $2P$. The empty mark set for $L=0$ is harmless. $\square$

It follows from (B2) that $B_L\le3P$ through degree $D$ suffices for (B1). When $i\ge3$ we can also use the weaker condition
$$
 \frac{B_L}{1-q}\ \le\ \frac{3P}{1-q}\tag{B3}
$$
through degree $D$, since $P_{\le i-2}$ then contains $(1-q)^{-1}$ and the remaining factors have nonnegative coefficients.

## 2. Deleting a row

Fix a mark counted by $B_L$ and set $d=L-h$. In the partition of column heights, temporarily set aside all parts greater than $L+1$. There are no parts equal to $L+1$. Exactly $d$ parts have size at least $h$. For $h\le v\le L$ the number of parts at least $v$ is at most $L+1-v$, by subtracting the mark inequality through $v-1$ from the total $d$. At $v=h$ the bound follows from the total alone. Equivalently the $d$ largest remaining parts $\alpha_1,\ldots,\alpha_d$ satisfy
$$
 h\le \alpha_j\le L+1-j \qquad(1\le j\le d).
$$
This equivalence works in both directions since the inequalities on the parts recover the suffix counts and hence all the mark inequalities.

For $d>0$ delete $\alpha_d$, which equals $h$ or $h+1$, and subtract one from each of the preceding $d-1$ parts. The last of the shortened parts, if present, is at least $h-1$, and the untouched parts are at most $h-1$. Restore the set-aside parts. This yields a partition with either $L-1$ or $L$ fewer cells. Given $h$ and the deleted value the procedure is reversible, since we may take out the large parts again and pad with zeros. Moreover, the original partition has at least $h(L-h)$ cells.

Let $r\ge2$ be integral. In a degree $0\le t<r(L-r)$ the last observation permits at most $2(r-1)$ distinct marks with $d>0$. They have $h<r$ or $L-h<r$, by concavity of $h(L-h)$. Including the upper bound $P$ for $d=0$ and using $p(s-1)\le p(s)$ gives
$$
 [q^t] B_L \ \le\ p(t)+4(r-1)p(t-L+1). \tag{B4}
$$
Here $t\ge0$ and $t<r(L-r)$ imply $L>r$. No estimate at negative $L$ is needed.

The logarithmic derivative of the Euler product gives
$$
 t p(t)=\sum_{j=1}^t \left(\sum_{u\mid j}u\right)p(t-j)
 \ \ge\ \frac{L(L-1)}2 p(t-L+1).
$$
For $t\ge L-1$ retain $1\le j\le L-1$ and the divisor $u=j$. For smaller $t$ the right side vanishes. If $L\ge4r(r-1)+1$, then $4(r-1)t\le L(L-1)$ in the range of (B4). Hence $[q^t]B_L\le3p(t)$, proving the second assertion.

A repeated application of the same derivative estimate gives the first assertion. Take $s=\lceil\log_2 L\rceil$ and $w=\lfloor(L-1)/s\rfloor$ for $L\ge2$. Without any restriction on the marks, the deletion above shows that
$$
 [q^t]B_L\le p(t)+2(L-1)p(t-L+1).
$$
For $0\le t\le w(w+1)/4$, retaining the first $w$ terms in the divisor sum gives $p(t-w)\le p(t)/2$. This remains true if $t<w$ or $t<0$ by the convention on negative arguments. Iterating and using $sw\le L-1$ yields
$$
 p(t-L+1)\le p(t-sw)\le 2^{-s}p(t)\le p(t)/L.
$$
Thus $[q^t]B_L\le3p(t)$ throughout the claimed range.

## 3. Extending the coefficient bound at small parameters

Let $A_m$ denote the inversion polynomial of 213-avoiders, equivalently the generating polynomial for partitions inside the staircase $(m-1,m-2,\ldots,1)$. Subtracting $h$ from the $d$ distinguished parts in Section 2 gives a partition in the staircase $(d,d-1,\ldots,1)$. All other parts are independent. Thus, writing $P_{>a}=\prod_{j>a}(1-q^j)^{-1}$,
$$
 B_L=P_{>L+1}\sum_{h=1}^L q^{h(L-h)} A_{L-h+1} P_{\le h-1}. \tag{B5}
$$

The standard-library [boundary script](../scripts/check_partition_boundary.py) evaluated (B5) and then (B2) from $U_0=0$. The [execution log](../logs/partition-boundary.log) reports all 261,501 pairs of $0\le L\le200$ and $0\le t\le1300$. The two inequalities $B_L\le3P$ and $U_L-qU_{L+1}\le(3+2q)P$ passed at every pair. Independent direct enumeration checked the computed $U_L$ for $0\le L\le9$ and $0\le t\le14$.

For $r=16$, Section 2 covers $L\ge961$. For $L\le960$ and $0\le t<16(L-16)$ outside the direct check, the same script verified
$$
 30p(t-L+1)\le p(t)
$$
in all 6,949,501 remaining cases. This is precisely the ratio needed by (B4). It proves the third assertion. For $L>200$ the bound $16(L-16)$ exceeds 1300, so we also obtain the fourth assertion.

The script computes ordinary partitions by multiplication with geometric series. It computes the staircase polynomials by extending each weakly increasing digit sequence by a digit no smaller than its predecessor and at most its new zero-based index. Truncated polynomials are stored as integers in a radix larger than $(200+10)p(1300)$. Every intermediate coefficient in a geometric product counts a subset of configurations with at most 200 choices of a mark per partition. Every intermediate staircase count is bounded by $p(1300)$. These bounds also cover the partial sums in the digit recurrence. Consequently the coefficient additions are carry-free. The subtraction in (B2) is exact digit by digit since $B_L$ counts a subset of the marks of $U_L$.

## 4. A finite reduction for all degrees at short suffix lengths

For $L\ge1$ omit the term $h=L$ of (B5) and first omit all parts greater than $L+1$. Let $M_{L,R}$ be the polynomial for the remaining marked configurations with exactly $R$ positive parts. Let $X_{L,R}$ count **all** partitions with exactly $R$ positive parts of size at most $L+1$. In the notation $G(a,b)$ for the generating polynomial in an $a$ by $b$ rectangle we have $X_{L,R}=q^R G(R,L)$, by subtracting one from each part.

We prove
$$
 M_{L,R}/(1-q)\ \le\ 2X_{L,R}/(1-q) \tag{B6}
$$
for every $R\ge0$ and $1\le L\le101$. At $L=1$ the marked class is empty. For larger $L$, if $R\ne L-1$, a mark at $h=1$ is impossible since it would have $d=L-1$ positive parts. Subtract one from every part and drop zeros. Marks $h\ge2$ correspond exactly to marks $h-1$ at the preceding $L-1$, since all the ranges of column heights used in the tests shift down by one. Conversely pad to $R$ with zeros and add one to each part. Therefore
$$
 M_{L,R}=q^R\sum_{u=0}^R M_{L-1,u},\qquad
 X_{L,R}=q^R\sum_{u=0}^R X_{L-1,u}.
$$
These equations propagate (B6) by induction on $L$.

At $R=L-1\ge1$, subtract one from every part before counting. For a mark with $d=L-h>0$, the upper $d$ parts contain a rectangle of area $d(R-d)$ and the staircase of Section 3 is available above it. The lower $R-d$ parts fit in a rectangle of width $R-d-1$ when $R>d$ and are absent when $R=d$. Put $Y_0=1$ and $Y_s=G(s,s-1)$ for $s\ge1$. We obtain
$$
 q^{-R}M_{R+1,R}=\sum_{d=1}^R q^{d(R-d)} A_{d+1}Y_{R-d},
 \qquad q^{-R}X_{R+1,R}=G(R,R+1).
$$
The [Gaussian script](../scripts/check_gaussian_boundary.py) checked all cumulative coefficient inequalities in (B6) at these exceptional indices for $1\le R\le100$. The [execution log](../logs/gaussian-boundary.log) records 343,500 comparisons, including the full mass in each degree range. Nothing changes beyond degree $R(R+1)$ after the common shift is removed, since both polynomials count partitions in that rectangle.

For reproducibility, the script uses $G(a,b)=G(a,b-1)+q^bG(a-1,b)$ with value one on the axes, by distinguishing whether a part equals $b$. It uses
$$
 A_{m+1}=\sum_{j=0}^m q^{j(m+1-j)} A_j A_{m-j}
$$
by adding the omitted term $A_m$ to both sides of (3) of the companion note. The radix exceeds the bound $R\,4^{R+1}$ for the total marked mass, since $A_{d+1}(1)\le4^{d+1}$ and $Y_{R-d}(1)\le4^{R-d}$. The unweighted masses are cross-checked with integer binomial coefficients.

Summing (B6) over $R$ and restoring $P_{>L+1}$ bounds the proper marks by $2P/(1-q)$. The omitted $h=L$ term contributes at most $P/(1-q)$ after the same smoothing. This proves (B3) at every $L\le101$. For $i\ge3$ the factor in (B1) supplies the smoothing. If $i=2$ and $0\le L\le101$, then $D\le n-6=L-2$ and Section 3 applies. This proves the short-suffix assertion.

## 5. An estimate at large residual degrees

Assume $L\ge1$. Scan the column counts from $c_L$ downwards, starting at zero and adding $1-c_j$ at step $j$. For a mark counted by $B_L$ the running sum is nonnegative through step $h+1$, by the suffix counts in Section 2, and equals one at step $h$. Add two columns of height $h$. The first negative running sum now occurs at $h$, so we can recover the mark and delete the new columns. In a separate factor $(1-q)^{-1}$ add $2(L-h)$ ones. This gives the coefficientwise bound
$$
 q^{2L}\frac{B_L}{1-q}\ \le\ \frac{P}{1-q}.\tag{B7}
$$

Put $p_2(t)=[q^t]P^2$, $s=2L$ and $t=D-1\ge80s^2$. For integers $x\ge0$ write $S(x)=\sum_{j=1}^x\sigma(j)$, where $\sigma$ is the sum of positive divisors. We have
$$
 \frac{x(x+1)}2\le S(x)\le x(x+1).
$$
For the upper bound use $S(x)=\frac12\sum_{u=1}^x \lfloor x/u\rfloor(\lfloor x/u\rfloor+1)$. The sum of $u^{-2}$ is at most $7/4$ by the integral test after $u=2$, and $\sum_{u=1}^x 1/u\le2+x/4$ by treating the first three terms separately. Since $(x+s)^2\le5x^2/4+5s^2$, we get
$$
 S(x+s)\le\tfrac52 S(x)+6s^2.
$$
The logarithmic derivative for $P^2$ gives $b p_2(b)=2\sum_{j=1}^b\sigma(j)p_2(b-j)$. Equivalently, with $\delta(u)=p_2(u)-p_2(u-1)\ge0$, the right hand side is $2\sum_{u=0}^b\delta(u)S(b-u)$. Taking $b=t+s$ and applying the preceding estimate with $x=\max(t-u,0)$ yields
$$
 (t+s-12s^2)p_2(t+s)\le\tfrac52 t p_2(t),
 \qquad p_2(t+s)\le\frac{50}{17}p_2(t).
$$

Since $D\le n-6$, we have $i-2\ge D-L+2$. The loss from replacing the second factor in $P^2$ by $P_{\le i-2}$ at degree $t$ is at most $L p_2(L)$, by deleting the largest part if it exceeds $i-2$ and recording its value. Retaining $j\le t-L$ in the derivative formula gives $t p_2(t)\ge(t-L)(t-L+1)p_2(L)$. Consequently the loss is at most $4L p_2(t)/t\le p_2(t)/80$. Since $i\ge3$, (B7) and nonnegativity give
$$
 [q^t]P_{\le i-2} B_L
 \le [q^t]P B_L
 \le p_2(t+s)
 \le \tfrac{50}{17}p_2(t)
 \le 3[q^t]P_{\le i-2}P.
$$
By (B2) and the lemma in Section 1, the lower bound (B1) is at least $[q^{D-1}]P_{\le i-2}(3P-B_L)$. This proves the final assertion.

## 6. Remaining question

A sufficient open estimate for the whole range of (10) is
$$
 U_L-qU_{L+1}\le(3+2q)P\qquad(L\ge0)
$$
in every degree. By (B2) one may instead prove $B_L\le3P$, or prove (B6) at every exceptional index and use smoothing when $i\ge3$. The finite checks do not provide those universal estimates. The identity (10) itself concerns only $k\le2n-7$, so a proof of any of these estimates alone would still leave higher inversion counts outside its scope.


