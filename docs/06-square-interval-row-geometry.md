# Overlapping factor rows near the square root

Write $I_n=(n^2,(n+1)^2)\cap\mathbb N$. Rows $p$ and $p+1$ overlap if some $q$ has both $pq$ and $(p+1)q$ in $I_n$. The following result concerns actual integer factors. For every fixed $0<\eta<1/6$, for all sufficiently large $n$, at most **three** overlaps fail among the rows
$$
p=n-t,\qquad 1\le t\le\sqrt n(\log n)^\eta .
$$
The constant three is attained infinitely often, already for $t\le2\sqrt n$. The reduction to three nearby square multiples and the infinite family are in Lean. The upper bound for the inputs of Turk's theorem is an application on paper. [RowGeometry.lean](../LegendreConjecture/RowGeometry.lean) · [Turk's bound, stated in Chan, Theorem 6](https://arxiv.org/pdf/1406.2230#page=2)

## How a missing edge gives an integral point

Put $t^2=sp+r$, $0\le r<p$. Then $n^2=p(n+t+s)+r$. The least $q$ for which $pq>n^2$ is $q=n+t+s+1$, and
$$
 (p+1)q+r=n^2+2n+s+1 .
$$
Thus overlap fails precisely when $r\le s$. For $t>0$ a failure has $s\ge1$ and
$$
 u^2=4sn+s^2+4r,\qquad u=2t+s .
$$
For $1\le t\le T<n$, we have $s\le S=\lfloor T^2/(n-T)\rfloor$. The rational shift of this linear expression, scaled by four, is $\ell=(s^2+4r)/s$.

For fixed $n,s$, increasing $t$ by one increases $(2t+s)^2$ by more than $4s$. Hence there is at most one failure per $s$. If two different quotients $a<b$ give the same shift, then $b u^2=a v^2$ for positive integers $u,v$, so $ab$ is a square. Both shifts lie between their quotient and that quotient plus four, giving $b\le a+4$. For $a>1$, the only possible square in this range of products is $(a+1)^2$, which is $1$ modulo $a$. For $a=1$ the square forces $b=4$. Equating the shifts gives remainders $1,1$. Removing the single possible row with quotient four leaves distinct shifts. Four failures thus force three distinct shifts.

Three such rows also give $y^2=\prod_i(4s_i n+s_i^2+4r_i)$ by multiplying the squares. Distinct shifts give a separable cubic. An effective height theorem for integral points already suffices for any fixed strip parameter. The following stronger exponent comes from using all three squares individually. [Bérczes, Evertse and Győry, Theorem 2.2](https://arxiv.org/pdf/1301.7168#page=4)

## Applying the height bound

Let $L=s_1s_2s_3$. The three **distinct positive integers**
$$
 Y_i=s_i\big((L/s_i)u_i\big)^2=4L^2n+L^2\ell_i
$$
lie in $[N,N+K]$, with $N=4L^2 n$, $K=L^2(S+4)\le(S+4)^7$, and all three square multipliers at most $S$. The Lean statement constructs the integers, their square factors, the common interval and the injection that proves distinctness.

Turk's theorem for three distinct square multiples in one interval gives
$$
 \log N\ll H^2(\log H)^3(H\log H+\log K)(\log H+\log\log K),
 \qquad H=\max(3,s_1,s_2,s_3).
$$
Take $T=\lfloor C\sqrt n\rfloor$, $C=(\log n)^\eta$. Eventually $T\le n/2$, so $S\le2C^2$. Since $K\le(S+4)^7$, the right side is $O(C^6(\log(2C))^5)$. For $\eta<1/6$ this is $o(\log n)$, whereas $N\ge n$. This contradiction rules out four failures. [Chan, Theorem 6 and its hypotheses](https://arxiv.org/pdf/1406.2230#page=2)

## The Pell examples and both Liouville signs

Start with $t=8,v=12$ and iterate
$$
 (t,v)\longmapsto(3t+2v+1,\,4t+3v+2).
$$
This preserves $v^2=2t(t+1)$, equivalently $(2t+1)^2-2v^2=1$. Put $n=t(t+1)-1$. At the three offsets $t,v-1,2t-1$, dividing the offset squared by the corresponding row gives quotients $1,2,4$ respectively and remainder one in every case. They are distinct and the largest offset squared is at most $4n$. For example, $n=71$ has failing offsets $8,11,15$. This proves sharpness without a computational search. [Lean recurrence and infinite family](../LegendreConjecture/RowGeometry.lean)

Removing at most three failed edges divides the strip into at most four runs. One has length at least $(T-3)/4$ in edges. Since $C\to\infty$, it contains both a square and twice a square. Indeed, near $n$ consecutive squares differ by at most $2\sqrt n+1$, and consecutive doubled squares by at most $2\sqrt{2n}+2$. The Liouville function takes values $+1$ and $-1$ on those rows. Somewhere in between, two adjacent row factors have opposite signs. Multiplication by their common $q$ preserves that difference. Each sufficiently large square interval consequently contains two **balanced composites** with opposite Liouville signs and row factors within $\sqrt n(\log n)^\eta$ of $n$. The paper argument supplies the run and Lean checks the deduction from the run. Matomäki and Radziwiłł also obtain sign changes in all intervals of length $C\sqrt x$ for a sufficiently large constant by analytic methods. [Lean sign argument](../LegendreConjecture/RowGeometry.lean) · [Matomäki and Radziwiłł, Corollary 5](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf#page=5)

The common-cofactor mechanism has a precise limit when sieving. Each right cofactor in these balanced products is $q>n$. Two different odd row factors differ by at least two, so their products with $q$ differ by more than $2n$. Every right cofactor has degree at most one after even products are removed. The preceding sign change therefore supplies no sign change on the integers free of all small prime factors. [Lean uniqueness result](../LegendreConjecture/RowGeometry.lean)

The IAS announcement concerns resolution of singularities and semistable reduction in positive and mixed characteristic. The useful geometric step here was to construct the integral points forced by a failed overlap and bound their heights. The published height theorem supplies the arithmetic inequality in this argument. [Bhatt and Kollár's announcement](https://www.math.ias.edu/~bhatt/resolutions/index.html)

## Long runs of square intervals containing primes

There is an independent way to produce consecutive *prime-containing* cells. For a prime $p$ write $g(p)$ for the distance to the next prime, and put $E_N=\{N\le n<2N:I_n\text{ contains no prime}\}$. A cell in $E_N$ lies strictly between the endpoints of a prime gap, since its bounding squares are composite for $N\ge2$. Its left prime belongs to $(N^2/2,4N^2)$ by Bertrand's postulate, and $g(p)\ge2N+3$. The half-open integer cells $[n^2,(n+1)^2)$ are disjoint, giving

$$
(2N+1)|E_N|\le\sum_{\substack{N^2/2<p<4N^2\\g(p)\ge2N+3}}(g(p)-2).
$$

Järviniemi bounds the sum of gaps of length at least $\sqrt X$ starting in $[X,2X]$ by $O_\epsilon(X^{0.57+\epsilon})$. Three dyadic blocks cover our starting primes and each has $\sqrt X\le2N$. Thus $|E_N|\ll_\epsilon N^{0.14+\epsilon}$ after renaming $\epsilon$. Split $[N,2N)$ into $|E_N|+1$ disjoint blocks of length $\lfloor N/(|E_N|+1)\rfloor$. One block contains no exceptional index. Hence for every fixed $\epsilon>0$ and sufficiently large $N$ there is a run of $\gg_\epsilon N^{0.86-\epsilon}$ consecutive $n$ with a prime in every $I_n$ in that run. The packing and pigeonhole steps are formalized. [GapPacking.lean](../LegendreConjecture/GapPacking.lean) · [Järviniemi, Theorem 1.1](https://arxiv.org/html/2212.10965v2#S1.Thmtheorem1)

As an example on a sparse set of roots, take $n=k^7$, $K\le k<2K$. The values of $k^7$ meet only a fixed number of dyadic blocks of size comparable to $K^7$. Injectivity bounds the number of failures by $O_\epsilon(K^{0.98+\epsilon})$. In particular, every sufficiently large $[K,2K)$ contains a run of $\gg_\epsilon K^{0.02-\epsilon}$ consecutive $k$ such that each interval $(k^{14},(k^7+1)^2)$ contains a prime. A bound on the number of failures still permits isolated empty cells.

## Congruences at an actual square

Lean certifies a positive integer $u$ whose 298 successors $u^2+1,\ldots,u^2+298$ each have a prime divisor at most 149. Adding multiples of the primorial of 149 to $u$ gives arbitrarily large examples with the same 298 offsets covered. This realizes a complete cover for that fixed sieve cutoff at actual square starts. The interval for Legendre's conjecture would contain $2u$ offsets. [Finite certificate](../LegendreConjecture/IntervalFourier.lean)

A height constraint is available on any proposed cover. If for each prime $p$ in a set $P$ one has $n^2\equiv r^2\bmod p$ for some $r$ in a prescribed set $R\subset[0,n)$, then
$\prod_{p\in P}p\le n^{2|R|}$.
Indeed the product divides the positive integer $\prod_{r\in R}(n^2-r^2)$ by pairwise coprimality. This quantifies how many different smaller representatives are necessary for primes to share phases with a small square start. [Kernel-checked product inequality](../LegendreConjecture/IntervalFourier.lean)
