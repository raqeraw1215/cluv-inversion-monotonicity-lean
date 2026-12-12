# Inversion monotonicity in a growing range at every fixed depth

This note uses the notation and elementary recurrences in [Two simultaneous 213 restrictions](two-parameters.md). In particular $C_{n,i}$ counts 1324-avoiders with a 213-avoiding suffix after the first $i$ positions. For $q$ a formal variable write $p(s)=[q^s]P(q)$ for the ordinary partition number, setting $p(s)=0$ at negative integers. This function is weakly increasing since a part of size one can be appended. Define
$$
 M_{n,i}(q)=q^{n-1}P(q)\big((2+q)P_{\le i-1}(q)+2qP_{\le i}(q)\big).
$$

**Theorem.** If $2\le i\le n$ and $0\le k\le n^2$, then
$$
 \left|[q^k]\big(C_{n+1,i}-C_{n,i}-M_{n,i}\big)\right|
 \le (n+1)^{12i+40} p(k-2n+4+i). \tag{A}
$$
The exponent is a convenient overestimate. In particular, with $K=\pi\sqrt{2/3}$, for all sufficiently large $n$, simultaneously for $2\le i\le n-4$, the desired inequality holds whenever
$$
 0\le k\le
 \left(\frac{K(n-i-3)}{2(12i+44)\log(n+1)}\right)^2. \tag{B}
$$
It is strict in this range for $k\ge n-1$. Thus at every fixed depth $i\ge2$, including $i=3$, one obtains a range of order $n^2/\log^2 n$. Every fixed linear bound $k\le cn$ is covered for sufficiently large $n$. Depths zero and one already have full monotonicity. The argument does not settle the full range at depth three or the unrestricted conjecture.

## 1. Size estimates at the boundary

All coefficient estimates in Sections 1 through 3 use a common integer budget $m\ge2$, an upper bound $1\le I\le m$ on the position threshold, $g=m+1$, lengths $N\le m$, and degrees $0\le d\le m^2$. The budget can exceed the length. For $0\le r\le I$,
$$
 [q^d]H_N(r,s)\le g^I p(d). \tag{C}
$$
Indeed, fix the first $\min(r,N)$ letters. There are at most $g^I$ choices, all pairs meeting the prefix contribute a fixed total, and the remaining standardized 213-avoiding suffix is counted by staircase partitions. The same argument allows $s=\infty$.

Write $A_b$ for the 213-avoider polynomial. For $1\le b\le m$ the missing partitions satisfy
$$
 [q^d](P-A_b)\le g^4 p(d-b). \tag{D}
$$
A partition outside the staircase has some row $t$ of length $v\ge b+1-t$ with $1\le t\le b$. Choose the first such row and let $u$ be the last row of length $v$. Delete row $u$ and subtract one from each of the preceding $u-1$ rows. The result is a partition, since the next row after $u$ had length at most $v-1$. The operation removes $v+u-1\ge b$ cells and is reversible given $u,v$ and the result, padding with zeros as necessary. Both indices are at most $d$, proving (D).

Recall $D_N(r,s)=H_N(r,s)-H_{N-1}(r,s)$ and
$$
 \epsilon_N(r,s)=D_N(r,s)-2q^{N-1}P B(r,s).
$$
If $rs=0$, we have
$$
 |[q^d]\epsilon_N(r,s)|\le g^6 p(d-2N+4). \tag{E}
$$
For $N=1,2$ this follows directly. For $N=b+1\ge3$ the endpoint terms in (3) of the preceding note, after factoring out $q^b$, are $A_b+A_{b-1}$. Their errors against $2P$ obey (D), giving at most $2g^4 p(d-2b+2)$ after the shift.

For $2\le a\le b-1$ the remaining summand of (3) is
$$
 q^{a(b-a+1)}A_a A_{b-a}.
$$
Use two weakly increasing staircase codes of lengths $a,b-a$, with the digit at zero-based index $v$ bounded by $v$. Delete the last digit $w$ of the first code and the initial zero of the second. Add $a-2$ to every remaining digit of the second and concatenate. The result is weakly increasing, since the last digit of the shortened first code is at most $a-2$. For a source of degree $d$ the new sum is
$$
 d-a(b-a+1)-w+(a-2)(b-a-1)=d-2b+2-w.
$$
Reversing gives a partition and the operation is reversible given $a,b,w$. Summing over $a,w$ costs at most $g^2$ choices. Together with the endpoint terms this proves (E).

## 2. A bound for the residual class

Suppose $1\le r,s\le N-1$ and $r\le I$. In the residual class $E_N(r,s)$ of (7), the first letter $a$ exceeds $s$ and the minimum has position $b>r$. Delete the first letter, the minimum, the letter of value $s$ and the letter at position $r$. The last two may coincide. These three or four deletions remove at least $2N-4$ inversions. Indeed the first letter and the minimum meet $a+b-1$ inversions. Every letter greater than $a$ precedes $s$ by the value restriction, giving $N-1-a$ more. Every letter after $b$ is smaller than the letter at $r$ by the position restriction, giving $N-1-b$ more. These last sets can overlap only in the pair from position $r$ to the position of value $s$, so the displayed lower bound follows.

The standardized remainder avoids 1324. Its suffix after the first $r-1$ positions is a subword, up to relabeling, of the old restricted suffix, since at least one of the original first $r$ positions was deleted. Record all deleted positions and values in the four specified slots, repeating a pair in case of coincidence. These data and the standardized remainder recover the word uniquely. They cost at most $g^8$ possibilities. Allowing all possible degrees of the remainder costs at most $d+1\le g^2$ choices. Applying (C) to the remainder gives
$$
 [q^d]E_N(r,s)\le g^{I+10}p(d-2N+4). \tag{F}
$$
This estimate avoids a second, independent partition factor for the two sides of a cut.

## 3. Accumulating errors along decreasing thresholds

For $1\le N\le m$, $0\le r\le I$ and $0\le s\le m$ put
$$
 T_N(r,s)=
 \begin{cases}
  2N-4 & rs=0,\\
  2N-6-\max(r,s) & rs>0.
 \end{cases}
$$
We will show
$$
 |[q^d]\epsilon_N(r,s)|\le g^{6I+14}p(d-T_N(r,s)). \tag{G}
$$
At each step of the recursion below a child with monomial factor $q^w$ satisfies
$$
 w+T_{N'}(r',s')\ge T_N(r,s). \tag{H}
$$
All local terms at a node, excluding its children, are bounded together in absolute value at degree $d$ by $g^{I+12}p(d-T_N(r,s))$. We verify these statements including the endpoints.

* If $rs=0$, stop and use (E).
* If $rs>0$ and $r\ge N-1$, stop. Then $N\le I+1$, so the two counts in $D_N$ are individually bounded by $N!\le g^{I+1}$. Both the difference and its main series vanish in degrees below $T_N(r,s)\le N-5$ by (5) and the monomial in the main series. In larger degrees the partition number in (G) is at least one. The main series contributes at most $4g^I p(d-N+1)$, because $B(r,s)$ contains at most $2g^I$ partitions, counting multiplicity, by recording at most $I$ row lengths in either rectangle. This proves the local estimate.
* Suppose $1\le r\le N-2$ and $s\ge N-1$. Both value restrictions are vacuous. First-letter deletion gives
$$
 D_N(r,s)=\sum_{a=0}^{N-2}q^a D_{N-1}(r-1,a)
                  +q^{N-1} H_{N-1}(r-1,\infty).
$$
Replace each difference by its main series and its error. The children are the $q^a\epsilon_{N-1}(r-1,a)$. For $a=0$ the child threshold is $2N-6$, and for $a\ge1$ a positive-parameter child has threshold at least $2N-8-(N-2)=N-6$, with the additional factor $q^a$. Thus (H) holds because $T_N(r,s)\le N-5$. The local terms are the last summand, the shifted main series of the children, and the negative of the parent main series. They all start in degrees at least $N-2$. Their total bound follows from (C), the same rectangle estimate, and at most $g$ children.
* In the remaining case $1\le r,s\le N-2$, use the error recurrence following (9). The two single sums and the double sum are the children. The inequalities proving (1) verify (H) term by term and apply for the full parameter range here. The local contributions are $\epsilon_{N-1}(0,0)$ and $E_N(r,s)-E_{N-1}(r,s)$. Estimates (E) and (F) bound their total by $(g^6+2g^{I+10})p(d-2N+6)$, as required.

The recursion terminates since length decreases. Crucially, a path has at most $I$ steps that strictly decrease $r$. The only other possible step is the unique term in the second single sum with $b=r$, taking $(N,r,s)$ to $(N-1,r,s-1)$. To encode a path ending at any node, record the number of strict steps, the lengths of all intervening runs of these unique steps, including the initial and final runs, and for each strict step its type and at most two indices. The data require at most $g^{5I+2}$ possibilities. Indeed the count of strict steps has at most $g$ choices, each of at most $I+1$ runs has at most $g$ choices, and each of at most $I$ strict steps has at most $4g^2\le g^4$ choices. The local error contributions along all paths therefore sum to the bound (G), using (H) and monotonicity of $p$ to account for every monomial shift. No sign assumption on the differences is needed.

## 4. Summing over all first ranks

Set $m=n$, $I=i$ and $g=n+1$. In the first-value summation used in (2), the contribution of all $n$ errors is bounded by
$$
 g^{6i+15}p(k-2n+4+i).
$$
Indeed $T_n(i-1,a)+a\ge2n-4-i$ for every $0\le a<n$, as in (2). Extending the leading sum to all $a\ge n$ introduces an additional absolute error at most $g^{2i+4}p(k-2n+1)$. Each term starts at degree at least $2n-1$, there are at most $k+1\le g^2$ relevant ranks, and each rectangle has at most $(k+1)^i$ partitions.

The last term is $q^n H_n(i-1,\infty)$. To compare it with $q^n P_{\le i-1}P$, put $d=k-n$. If $d<0$ both coefficients vanish. Otherwise telescope the differences $D_N(i-1,N-1)$ from $N=n+1$ to $N=\max(n,d+2)$, using (6) for the endpoint. Take this last length as a new budget $m'$ so that $m'+1\le g^2$. Its square bounds the degree $d$. For all these differences $T_N(i-1,N-1)=N-5$. By (G) and the main-series bound, each contributes at most
$$
 (m'+1)^{6i+15}p(d-N+5)\le g^{12i+30}p(k-2n+4).
$$
There are at most $g^2$ terms. Combining the three estimates proves (A).

## 5. From the coefficient estimate to strict growth

For integers $x\ge0$, the [Hardy–Ramanujan partition asymptotic, DLMF (27.14.8)](https://dlmf.nist.gov/27.14.E8) gives absolute positive constants $c,C$ such that
$$
 c\,\frac{\exp(K\sqrt x)}{x+1}\le p(x)\le
 C\,\frac{\exp(K\sqrt x)}{x+1}.
$$
The constants can accommodate the finitely many small arguments. If $k<n-1$, (5) gives equality. Otherwise put $x=k-n+1$ and $d=n-i-3\ge1$. The main term has coefficient at least $2p(x)$. If $x<d$ the error vanishes. For $x\ge d$,
$$
 \frac{p(x-d)}{p(x)}
 \le \frac Cc (x+1)\exp\!\left(-\frac{Kd}{2\sqrt x}\right),
$$
since $\sqrt x-\sqrt{x-d}\ge d/(2\sqrt x)$. In (B), $k\le n^2$ and the exponential is at most $(n+1)^{-12i-44}$. Hence (A) bounds the ratio of the absolute error to $p(x)$ by $(C/c)(n+1)^{-2}$, uniformly in the indicated $i,k$. This proves strict growth for sufficiently large $n$ and completes the proof.
