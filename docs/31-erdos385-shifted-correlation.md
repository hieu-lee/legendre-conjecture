# Two separated windows for Erdős 385

The [whole-cell result](30-erdos385-common-endpoint.md) allows a polylogarithmic
number of exceptional cells per dyadic scale. The proof below removes every
repeated prime label from a sufficient moment estimate for eliminating those
exceptions. A one-sided estimate on **four distinct primes** remains open.
The later sections test how much information is supplied by bounds on
individual prime sums.

## The matching at one grid start

Use the [reference profile](29-erdos385-exceptional-windows.md#localization-under-rh).
Write $N=\lfloor\sqrt X\rfloor$, $r=\lfloor N/10\rfloor$, and take
$a=X+jr$ with $j\ge0$ and $a+r\le 2X$. For **every** integer $a\le b\le a+r$
the prime products under consideration satisfy
$$
 0.6N<p<0.7N,\qquad p\le q,\qquad b-N/20<pq<b.
$$
Thus $0<a+r-pq<3N/20<p\le q$. Dividing the *same* integer $a+r$
by either factor recovers the other. The union of all these pairs is a
matching, with a repeated pair counted just once. At $b=a$ and $b=a+s$
for $N/20<s\le r$ the two product intervals are disjoint, so the two
windows cannot even share a single prime label.
[Lean proof](../LegendreConjecture/Erdos385PrimeRows.lean)

## Signed discrepancies and the fourth moment

Let $I_b=(\log(b/N^2)-1/(400N),\log(b/N^2)]$.
For each prime $q\le4N$, write $S_q$ for its summand in the product
convolution $S$, and $S_{0,q}$ for its contribution to the main term
$S_0$ obtained by replacing the smaller prime by the smooth density. Put
$$
 x_q(b)=\int_{I_b}(S_{0,q}-S_q)\,du,\qquad U(b)=\sum_q x_q(b).
$$
This integral retains the sign of the discrepancy. The matching gives at
most one smaller prime for each $q$ in the entire window. Consequently
$0\le S_q\le\log^2(4N)$. The formula for the smooth density gives
$0\le S_{0,q}\le\log(4N)$ by $tA(t)\le1$ on the support. Writing
$L=1+\log(4N)$, we get
$$
 |x_q(b)|\le L^2/(400N),\qquad \sum_q x_q(b)^2\le B=L^4/N.
$$
Cauchy–Schwarz, disjointness within a translated grid, and the
[Fourier energy estimate](../LegendreConjecture/Erdos385ProductProfile.lean)
give, uniformly for $0\le t\le r$,
$$
 \sum_a U(a+t)^2\le\frac1{400N}\int_{\mathbb R}(S_0-S)^2\,du\ll L^3.
$$
There are at most $40N$ grid starts. If $b$ has at most
$N/(60000\log^2(4N))$ smaller prime labels, then $S\le N/60000$
throughout $I_b$. Since $S_0\ge N/30000$ there for all sufficiently
large $X$, we have $U(b)\ge c_0=1/24000000$.
[Lean proof](../LegendreConjecture/Erdos385RowEnergy.lean)

Define the ordered sum
$$
 D_s(a)=\sum_{i,j,k,l\ \mathrm{pairwise\ distinct}}
 x_i(a)x_j(a)x_k(a+s)x_l(a+s).
$$
All four indices are primes at most $4N$. For two real vectors $x,y$
write $U=\sum x_i$, $V=\sum y_i$ and $M_{jk}=\sum_i x_i^j y_i^k$.
The ordered sum $D$ satisfies
$$
\begin{aligned}
 D={}& U^2V^2-M_{20}V^2-M_{02}U^2-4M_{11}UV\\
     &+M_{20}M_{02}+2M_{11}^2+4M_{21}V+4M_{12}U-6M_{22}.
\end{aligned}
$$
For $M_{20},M_{02}\le B$, Cauchy–Schwarz gives $|M_{11}|\le B$.
Also $M_{22}\le B^2$ and $2|M_{21}V|\le B(B+V^2)$, with the
corresponding bound for $M_{12}U$. Thus
$$
 |U^2V^2-D|\le5B(U^2+V^2)+13B^2.
$$
[Finite identity and error bound](../LegendreConjecture/Erdos385Distinct.lean)

In particular the following estimate holds **uniformly in the shift**.
$$
 \sum_a |U(a)^2U(a+s)^2-D_s(a)|\ll L^8/N=o(1).
$$
This takes the absolute value *after* summing the repeated-label terms
at each anchor. It uses no cancellation between different anchors.
The [Lean theorem](../LegendreConjecture/Erdos385Correlation.lean)
takes RH as an argument. The [source check](../scripts/verify_erdos385_grid_rh.lean)
applies the pinned proof.

It now suffices to find a fixed $\delta>0$ and, at each sufficiently
large $X$, **one** $N/20<s\le r$ with
$$
                 \sum_a D_s(a)\le c_0^4-\delta.
$$
Indeed if both anchors at even one grid start are thin, their mixed
loss is at least $c_0^4$. The other mixed losses are nonnegative.
This contradicts the estimate for large $X$. A supplied anchor covers
the two blocks starting at $a+r$ with margin $\lfloor N/4\rfloor$.
The resulting implication in Lean gives
$F(n)>n+\lfloor(\lfloor\sqrt n\rfloor-1)/4\rfloor$ eventually.

This is a different sufficient test from the earlier capped loss.
Squaring after integration discards sign changes within a window.
No upper bound of the required size on the distinct sum is known here.

## How many actual prime pairs can enter the windows?

The following elementary upper
bound, proved here on paper, is uniform in $X$ and $a$. It will let us perturb only a small
fraction of the primes. There are
$$
             O\big(N/\log^2 N\big)
$$
pairs in the union at a grid start. It suffices to count primes $p,q$
with $0.6N<p<0.7N$ and $q=\lfloor A/p\rfloor$, where $A=a+r$.

Let $R=\lfloor N^{1/12}\rfloor$ and $H=R^4$. Split the $p$ interval
into blocks of $H$ consecutive integers, extending the last block if
necessary. At the left edge $b$ of each block, choose coprime integers
$u,v$, $1\le v\le R^3$, with
$$
              |A/b^2-u/v|\le 1/(vR^3)
$$
by Dirichlet approximation. For $v<R$ and a fixed fraction $u/v$, all
eligible left edges lie in an interval of length $O(N/(vR^3))$ since
the absolute derivative of $A/t^2$ is bounded below by a constant
times $1/N$. There are $O(v)$ possible numerators. Even counting every
integer in these blocks costs at most
$$
     O\left(\sum_{v<R}v\left(\frac{N}{vR^3}+H\right)\right)
      =O(N/R^2+HR^2).
$$

For $v\ge R$ the difference between $A/p$ and the affine function
$A/b-(u/v)(p-b)$ is bounded by
$H/(vR^3)+O(H^2/N)\le 1+o(1)$ on the block.
Hence all the pairs are among the lattice points
$$
              b\le p<b+H,\qquad z=up+vq\in J,
$$
where $J$ consists of $8v$ consecutive integers. Include every lattice
point in this enlarged strip. There are $8H$ of them, since each $p$
admits precisely eight $z$ in its residue class modulo $v$.

For each pair of prescribed residues $p\equiv i$, $q\equiv j\pmod m$,
the point count in the strip is
$$
       \frac{8H}{m^2}\left(1+O(m/R)\right)\qquad(1\le m\le R).
$$
Indeed there are $8v/m+O(1)$ choices of $z\equiv ui+vj\pmod m$.
For each such $z$ write $p=i+mP$, $q=j+mQ$. Then
$uP+vQ=(z-ui-vj)/m$ fixes $P$ modulo $v$, hence there are
$H/(mv)+O(1)$ choices of $P$. Here $v\ge R$ and $H/v\ge R$.

For squarefree $d$ put
$$
 R_d(t)=\prod_{\ell\mid d,\ \ell\ \mathrm{prime}}
   (1-\ell\,\mathbf1_{\ell\mid t}),\qquad
 W(t)=\sum_{d\le D}^{\mathrm{sf}} R_d(t)/d,\qquad
 G=\sum_{d\le D}^{\mathrm{sf}}1/d,\qquad D=\lfloor R^{1/10}\rfloor.
$$
Here $G\gg\log D$, since deleting all multiples of squares $k^2$, $k\ge2$,
from the harmonic sum costs at most the fraction
$\sum_{k\ge2} k^{-2}\le 1/4+\int_2^\infty t^{-2}dt=3/4$.
A prime larger than $D$ has $W(t)=G$. In complete residue classes modulo
$\mathrm{lcm}(d,e)$ the mean of $R_dR_e$ is zero unless $d=e$, in
which case it is $\varphi(d)$. This follows one prime at a time by the
Chinese remainder theorem.

Expand $W(p)^2W(q)^2$. Each summand has absolute value at most one
and modulus $m\le D^4$ in both arguments. Replacing the actual mean over
the enlarged strip by the independent complete residue means therefore
costs $O(D^8/R)$ in total. The latter average after summing the expansion
is $(\sum_{d\le D}^{\mathrm{sf}}\varphi(d)/d^2)^2\le G^2$.
The nonnegative weight is $G^4$ at each prime pair in question. The count
is at most $8H(G^2+O(D^8/R))/G^4$ per good block. Summing and adding the
discarded blocks proves the assertion.

## Complementary changes with small linear discrepancies

The [finite sign lemma](../LegendreConjecture/Erdos385Signs.lean) works
with a possibly infinite family of real tests $v_i$ on a finite ordered
set of labels $P$. Take $V_i,L_i>0$ with $\sum_{p\in P}v_i(p)^2\le V_i$
and $\sum_{i\in T}e^{-L_i}\le1/4$ for every finite set of tests $T$.
There are signs $\sigma_p$ with
$$
 \left|\sum_{p\in P,\ p\le k}\sigma_p\right|\le1
 \quad\text{for every }k,\qquad
 \left|\sum_{p\in P}\sigma_p v_i(p)\right|<2\sqrt{L_i V_i}
 \quad\text{for every }i.
$$
Pair consecutive labels and give the two entries opposite signs. For
each test use the two exponential bounds with parameters
$\pm\sqrt{L_i/V_i}$ and initial exponent $-2L_i$. Charge the remaining
entries the sum of squares of their scaled coefficients. A pair with
scaled coefficients $x,y$ costs at most
$\cosh(x-y)\le e^{(x-y)^2/2}\le e^{x^2+y^2}$ in the average over the
two orientations. Some orientation keeps every finite sum of exponential
bounds at most $1/2$. Otherwise the union of two finite violating sets
contradicts the average bound. A final singleton works with $y=0$.

Take $P$ to be the set of participating smaller primes, $Q(p)=\lfloor
(a+r)/p\rfloor$ and $v_i(p)=f_i(p)-f_i(Q(p))$. Put $e(p)=\sigma_p$,
$e(Q(p))=-\sigma_p$ and $e=0$ elsewhere. Once a cutoff $k$ passes $N$,
the uncancelled terms have $Q(p)>k$, equivalent to $p\le(a+r)/(k+1)$.
Thus $|\sum_{p\le k}e(p)|\le1$ for **every cutoff**. On all the windows
the weights $1+t e(p)$ multiply every active term by $1-t^2$.
[Lean construction](../LegendreConjecture/Erdos385PairWeights.lean)

For complex tests $|f_i(p)|\le\log p$ split into real and imaginary parts,
using $1/8$ in the cost condition. Since $Q(p)\le p^2$ and $p\le N$,
Chebyshev's estimate gives $V_i=9N\log4\log(4N)$.
[Linear estimate](../LegendreConjecture/Erdos385LinearTests.lean)
In particular for any fixed coefficients $|c_p|\le\log p$ one perturbation
works for **every real frequency** with
$$
 \left|\sum_{p\le4N}e(p)c_p p^{it}\right|
 \le 4+4\sqrt{10\log(4N+|t|)}\sqrt{9N\log 4\log(4N)}.
$$
The [Lean proof](../LegendreConjecture/Erdos385PerturbedFourier.lean)
uses the mesh $\pm k/(4N)^3$ with cost $1/(16(k+1)(k+2))$ on each
side. The mesh error is bounded by four, independently of $t$.

## A limitation of tests on individual prime sums

Combining the sign argument with the upper sieve gives the following
stronger version on paper.

There are two bounded nonnegative weight systems $w_+,w_-$ on the
**ordinary primes**, with $w_+(p)+w_-(p)=2$ for every prime. Both destroy
all products in all the shifted windows at $a=X=N^2$ for infinitely many
$N$. Yet, for each sign, every $Y\ge2$, every real frequency $t$ and
every Dirichlet character $\chi$ of modulus $d\ge1$,
$$
 \left|\sum_{p\le Y}(w_\pm(p)-1)(\log p)\chi(p)p^{it}\right|
 \ll \sqrt{Y\log(2Y+d+|t|)}.
$$
In particular the perturbation is little-oh of the single-logarithm
Fourier bound $\sqrt Y\log(2Y+d+|t|)$, uniformly in $t,d$ as $Y\to\infty$.

Take the scales $N=16^j$ for large integers $j$. All participating primes
lie between $0.6N$ and $4N$, disjoint across scales. Also $p<q$ since
$p<0.7N$ and $pq>N^2-N/20$. Order the matched pairs by the smaller
prime. Group them in successive twos, with a singleton at the end if
necessary. Give the first pair of each group an independent fair sign
$\sigma$ and the second pair the opposite sign. For a pair with sign
$\sigma$ put $e(p)=\sigma$, $e(q)=-\sigma$, and set $e=0$ on unused primes. Set $w_\pm=1\pm e$. Each product has a zero factor for
each weight system. This uses the matching across all shifts, including
the recovery of the smaller prime from the larger. Every completed scale has zero total change, so the cumulative count of primes changes by at most one globally.

Here is the uniform choice of signs at one scale. For one frequency,
one character and one partial sum in the block, the perturbation is a
sum $\sum_j \sigma_j c_j$ with one term per group and $|c_j|\le4\log(4N)$. The pair bound
just proved gives $\sum_j |c_j|^2\ll N$. For real coefficients,
$\prod_j\cosh(\lambda c_j)\le\exp(\lambda^2\sum c_j^2/2)$.
Applying the exponential bound with both signs to the real and imaginary
parts shows that the probability of an error exceeding
$K\sqrt{N\log(2N+d+|k|)}$ at $t=k/N^2$ is at most
$4(2N+d+|k|)^{-8}$ for an absolute $K$. There are at most $4N+1$
cutoffs and at most $d$ characters of modulus $d$. The sum of these
probabilities over all cutoffs, $d\ge1$ and $k\in\mathbb Z$ is less
than one for large $N$. Fix a successful choice.

The derivative in $t$ has size $O(N)$ by the same pair bound, so
rounding $t$ to the mesh costs $O(1/N)$. For the nearest mesh point,
$\log(2N+d+|k|)\ll\log(2N+d+|t|)$. Summing over the geometric sequence
of scales up to $N\le 5Y/3$ proves the displayed estimate. Partial
summation allows any fixed smooth cutoff in $p/Y$.

### Preserving the entire zero set in the critical strip

There is a stronger consequence of balancing every prefix. Define
$$
 Z_\pm(s)=\prod_p (1-p^{-s})^{-1\mp e(p)}\qquad(\Re s>1).
$$
The local exponents are $0,1,2$, so the Dirichlet coefficients are
nonnegative integers. Their product is $Z_+(s)Z_-(s)=\zeta(s)^2$.
Both functions extend meromorphically to $\Re s>0$ and there they have
**exactly the same zeros and poles as $\zeta$, with multiplicities**.

Indeed the function
$$
 B(s)=\sum_p e(p)\sum_{k\ge1}\frac{p^{-ks}}{k}
$$
is holomorphic on that half-plane. On compact subsets with $\Re s\ge
\sigma_0>0$, the derivative in $x$ of $\sum_{k\ge1}x^{-ks}/k$ is
$-s x^{-s-1}/(1-x^{-s})=O(x^{-1-\sigma_0})$ for $x\ge2$.
Partial summation with the bounded prefixes proves locally uniform
convergence. The continuation is $Z_\pm(s)=\zeta(s)\exp(\pm B(s))$.

Even the growth of the multiplying factors on $1/2\le\Re s\le2$ is
subpolynomial in $2+|\Im s|$, as is that of their reciprocals. Write
$T=2+|\Im s|$. The terms with $k\ge2$ are absolutely bounded, since
the active primes at a scale contribute $O(1/\log^2 N)$ to the sum of
reciprocals. In the linear term, summing by parts the uniform estimate
for the log-weighted sums on one block gives
$O(\sqrt{\log(2N+T)}/\log N)$ there. Summing up to $N\le T^4$
costs $O(\sqrt{\log T}\log(2+\log T))=o(\log T)$.
For the remaining blocks the prefix estimate gives $O(T/\sqrt N)$
per block, which is summable with total $O(1/T)$. This proves the
growth assertion. No functional equation is claimed for $Z_\pm$.

The two modified main terms still have the same positive lower bound
for sufficiently large $N$, by the prime number theorem and the partial
sum estimate at frequency zero. The usual Dirichlet-polynomial mean
value bound still applies because the weights are bounded by two.
Both modified convolutions vanish on the whole set of shifts, so their
capped losses saturate simultaneously. This is an obstruction to inferring
the desired comparison from these separate estimates. It says nothing
against the conjecture for the actual unit weights. The [two-sided Vaughan decomposition](32-erdos385-composite-pairing.md) uses the divisor identity satisfied by the actual weights.
