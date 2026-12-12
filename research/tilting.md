# A uniform coefficient bound for two partition factors

Let $P(z)=\prod_{j\ge1}(1-z^j)^{-1}$ and $P_{\le i}(z)=\prod_{j=1}^i(1-z^j)^{-1}$, with $P_{\le0}=1$. These count unrestricted partitions and partitions with at most $i$ parts, respectively, by [DLMF (27.14.2)–(27.14.3)](https://dlmf.nist.gov/27.14.ii) and [DLMF (26.9.5)](https://dlmf.nist.gov/26.9.E5). Write $F_i=P P_{\le i}$ and $A=\zeta(2)=\pi^2/6$ as in [DLMF (25.6.1)](https://dlmf.nist.gov/25.6.E1).

**Lemma.** For every sufficiently large integer $d$ and every integer $i\ge0$ there is a real $t$ with
$$
 \frac{\pi}{\sqrt{6d}}\le t\le\frac{\pi}{\sqrt{3d}}
 \quad\text{and}\quad
 q^d[z^d]F_i(z)\ge c_* d^{-3/4} F_i(q), \qquad q=e^{-t},
$$
where $c_*=3e^{-3}\sqrt{2e}/(32\sqrt3\,(2A)^{1/4})$. The lower threshold for $d$ is absolute. In particular the same estimate holds with $d^{-3/4}$ replaced by $(d+1)^{-2}$.

**Proof.** For $t>0$ let $Y=\sum_{j=1}^i jG_j$, with independent variables satisfying $\Pr(G_j=h)=(1-q^j)q^{jh}$ for $h=0,1,\ldots$. Thus $\Pr(Y=b)=q^b[z^b]P_{\le i}(z)/P_{\le i}(q)$. Its mean and variance satisfy
$$
 \mu_i(t)=\sum_{j=1}^i\frac{j}{e^{jt}-1}\le \frac A{t^2},
 \qquad
 \operatorname{Var}(Y)=\sum_{j=1}^i\frac{j^2e^{jt}}{(e^{jt}-1)^2}
 \le\frac{2A}{t^3}.
$$
Indeed, $x/(e^x-1)$ and $(x/(2\sinh(x/2)))^2$ decrease on $(0,\infty)$ by convexity of the denominators before squaring, each of which vanishes at zero. Their integrals over this half-line are $A$ and $2A$, by integrating the nonnegative series $\sum_{h\ge1}xe^{-hx}$ and $\sum_{h\ge1}hx^2e^{-hx}$. Right endpoint sums of mesh $t$ give the bounds.

Choose $t$ by $A/t^2+\mu_i(t)=d$. The left side decreases continuously from infinity to zero, and the mean bound gives the asserted interval for $t$. Put $s=A/t^2$, so $d/2\le s\le d$. With probability at least $3/4$, Chebyshev's inequality gives
$$
 |m-s|\le 2\sqrt{2A}\,t^{-3/2},\qquad m=d-Y.
$$
This includes $i=0$, when $Y=0$. The right side divided by $s$ is $2\sqrt{2t/A}$, tending to zero uniformly in $i$. On this event $d/4\le s/2\le m\le d$ for all sufficiently large $d$, and
$$
 tm+A/t-2\sqrt{Am}
 =\frac{t(m-s)^2}{(\sqrt m+\sqrt s)^2}
 \le \frac{8}{(1+1/\sqrt2)^2}<3.
$$

To bound the normalizing factor, use the convex function $f(x)=-\log(1-e^{-x})$, whose integral on $(0,\infty)$ is $A$ by termwise integration. Integrating over intervals of length $t$ centered at $jt$, $j\ge1$, and using $f(x)\ge-\log x$ on the missing interval gives
$$
 \log P(q)=\sum_{j\ge1}f(jt)
 \le \frac At-\frac1t\int_0^{t/2}f(x)\,dx
 \le \frac At+\frac12\log\frac{t}{2e}.
$$
By the [Hardy–Ramanujan asymptotic, DLMF (27.14.8)](https://dlmf.nist.gov/27.14.E8), $p(m)=[z^m]P(z)\ge e^{2\sqrt{Am}}/(8\sqrt3\,m)$ for all sufficiently large $m$. Consequently, throughout the event above,
$$
 \frac{q^m p(m)}{P(q)}
 \ge \frac{e^{-3}}{8\sqrt3\,d}\sqrt{\frac{2e}{t}}
 \ge \frac{4c_*}{3}\,d^{-3/4}.
$$
Taking $p(m)=0$ for negative integers, convolution identifies $q^d[z^d]F_i(z)/F_i(q)$ with the expectation of the left side. Restricting that expectation to the event proves the lemma.

**Shifted coefficients.** For a pure shift one can avoid the polynomial loss altogether. For all integers $d\ge1$, $h\ge0$ and every series $G$ with nonnegative coefficients,
$$
 [z^{d-h}](PG)
 \le C e^{-\pi h/\sqrt{6d}}[z^d](PG)
$$
for some absolute $C$, taking negative-degree coefficients to be zero. Indeed, for $1\le m\le d$ and $0\le h\le m$, Hardy–Ramanujan gives
$$
 \frac{p(m-h)}{p(m)}
 \le C_0\frac{m+1}{m-h+1}
 \exp\!\left(-\sqrt{\frac Am}\left(h+(\sqrt m-\sqrt{m-h})^2\right)\right),
$$
with $C_0$ enlarged to handle small arguments. The prefactor ratio is at most two if $h\le m/2$. Otherwise the extra square in the exponent yields a factor at most $\exp(-\sqrt{Am}(1-1/\sqrt2)^2)$, absorbing $m+1$ uniformly. Convolving with $G$ proves the claim, with the case $h=0$ immediate.
