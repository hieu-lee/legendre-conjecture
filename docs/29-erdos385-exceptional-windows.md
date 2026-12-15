# Erdős #385 and the windows with small reach

[JSP-000318](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0301-0400.md#JSP-000318) asks about
$$
F(n)=\max_{1<m<n,\ m\ {\rm composite}}\bigl(m+P^-(m)\bigr),
$$
where $P^-$ is the least prime factor. The two original questions ask whether $F(n)>n$ eventually and whether $F(n)-n\to\infty$.
[The Lean module](../LegendreConjecture/Erdos385.lean) states both. Both remain open here.
[Tao's analysis](https://terrytao.wordpress.com/2024/08/19/erdos-problem-385-the-parity-problem-and-siegel-zeroes/) explains the sieve parity obstruction.
[Tong's almost-all estimate](https://hexagonmath.org/2611.01517v2) gives an excess of $(1-o(1))\sqrt n$ outside a set of size $O_A(X(\log X)^{-A})$ up to $X$.

## Exact structure of a deficient window

For a requested strict margin $h\ge0$, Lean proves $F(n)>n+h$ exactly when some prime $p\le\lfloor\sqrt{n-1}\rfloor$ passes
$$
0<r=n\bmod p,\qquad h+r<p,\qquad p\le P^-(\lfloor n/p\rfloor).
$$
The candidate is $p\lfloor n/p\rfloor$. The remainder condition puts it strictly below $n$. Any earlier multiple with least prime factor $p$ reaches at most $n$. If $p^3>n$, the quotient condition is equivalent to primality. At margin zero, every exceptional $n\ge6$ is even, follows a prime, and has $F(n)=n$.

For each fixed window length $B$, Dirichlet's theorem supplies arbitrarily large $n\equiv0\bmod B\#$ with $n-1$ prime. For $2\le j\le B$, every prime factor of $j$ divides $n-j$ as well. Thus every composite among $n-B,\ldots,n-1$ reaches at most $n$. A more distant composite can still give a strict overshoot.

For $h>0$ the [shifted primorial obstruction](../LegendreConjecture/Erdos385Obstruction.lean) applies even at distance one. If $(B+h)\#\mid n+h$ and $1\le j\le B$, then the least prime factor of $h+j$ divides $n-j$. Thus $(n-j)+P^-(n-j)\le n+h$ whenever $n-j>1$. Taking $n=k\#-h$ and $B=k-h$ gives arbitrarily large endpoints with $B\ge(1-\varepsilon)\log n$ for every fixed $\varepsilon>0$.

A deficient endpoint forces a whole block of weaker deficiencies. If $F(n)\le n+h$, then $F(m)\le m+h+L$ for every $m\in[n-L,n]$, by monotonicity. Lean proves that a count of at most $\lfloor\sqrt X/8\rfloor$ deficient endpoints at margin $\lfloor\sqrt X/4\rfloor$ in each sufficiently large block $[X,2X]$ would imply both answers are yes. The margin leaves room below the natural cap $F(n)\le n-1+\lfloor\sqrt{n-1}\rfloor$ near the start of the block. The published almost-all estimate leaves this smaller count open.

For an analytic version, put $H=\lfloor\sqrt X/4\rfloor$ and let $S_H(n)$ count composite $m\in[n-H,n)$ with $P^-(m)>2H$. When $F(n)\le n+H$, this count vanishes. Lean proves that for any reference count $A=A(X)$, the bound
$$
\sum_{X\le n\le 2X} (A-S_H(n))_+^4
< (\lfloor\sqrt X/8\rfloor+1)A^4
$$
for all sufficiently large $X$ would settle both questions. Each exceptional endpoint contributes $A^4$ to this fourth moment. The inequality is an open input, at an interval length of order $\sqrt X$.

## Goldbach pairs associated with a square interval

For a least prime factor above the cube-root cutoff and at least three, every possible witness is $(t-d)(t+d)=t^2-d^2$ for two odd primes with sum $2t$. Lean gives the exact conditions on these coordinates
$$
t^2<n+d^2,\qquad n+h+d+d^2<t^2+t.
$$
This allows the search to use several sums $2t$ for a given endpoint.

A sufficient test uses just the sum $2t$ for the entire cell $[(t-1)^2,t^2)$. Set $L=\lceil 2t/3\rceil$ and $w=\lfloor t/16\rfloor$. For each $i=1,2,3$, seek primes $t-d,t+d$ with
$$
iL<d^2\le iL+w.
$$
For $t\ge1024$, three such pairs imply $F(n)>n+2w$ throughout the cell. If $u=t^2-n$, take $i=1+\lfloor u/L\rfloor$. The corresponding product lies just below $n$ and its least prime factor $t-d$ reaches beyond $n+2w$. Conversely, one endpoint with $F(n)\le n+2w$ rules out every pair in that specified band. Two products with least prime factors at most $t$ can cover at most $2t-2$ endpoints with strict overshoots in a cell of $2t-1$ integers.

The missing analytic step is to produce a witness at every large exceptional endpoint. The exact quotient criterion allows rough cofactors below the cube-root cutoff. The Goldbach criterion above the cutoff requires both primes in prescribed ranges. The available uniform balanced-semiprime theorem under RH uses windows of order $\sqrt X(\log X)^2$, while the deficit criterion uses windows of length $\lfloor\sqrt X/4\rfloor$. [Henriksson, Theorem 1.1](https://hexagonmath.org/2611.00808v1)

## The first prime that does not divide the endpoint

Let $p$ be the first prime that does not divide $n$. If $n>p+1$, the search restricted to $[n-p,n)$ has no strict witness exactly when both $n-1$ and $n-p$ are prime. For $2\le j<p$, the least prime factor of $j$ divides $n$ and $n-j$. At $j=p$, any prime divisor of $n-p$ at most $p$ would divide both $n$ and $p$, or would equal $p$ and divide $n$. Thus if $n-p$ is composite, it gives a strict witness. Lean also proves $p<n/2$ for even $n\ge8$ by taking a prime divisor of an odd integer just below $n/2$ that is coprime to $n$. Consequently $p$ is the least Goldbach summand of any true exceptional $n\ge8$.

The primorial $(p-1)\#$ divides $n$. Its logarithm is asymptotic to $p-1$ by the prime number theorem. Lean combines these facts to show that for every $\varepsilon>0$, any sufficiently large exception has a Goldbach summand at most $1+(1+\varepsilon)\log n$.

For a larger test, take the prime offsets $q\in[p,2p)$ that do not divide $n$. A composite $n-q$ at a true exception has a smallest prime divisor $r<q$ in that same band. Since $q<2r$, the divisibility forces
$$
q=r+(n\bmod r).
$$
Each $r$ can cover at most one prime offset $q$. Lean proves that the number of primes in this band whose successor $r+(n\bmod r)$ falls outside the band of prime offsets is a lower bound for the number of Goldbach representations using an offset in the band. At an even endpoint every odd quotient $\lfloor n/r\rfloor$ gives such a successor because the successor is even and exceeds two. To use this as an all-endpoints argument, one still needs a uniform estimate that forces more such primes than Goldbach representations.

## Counting exceptions at fixed margin

Write $E_h=\{n:F(n)\le n+h\}$. The [count theorems](../LegendreConjecture/Erdos385Bounds.lean) give two bounds for each fixed nonnegative integer $h$ and real $\varepsilon>0$.

* **Unconditionally**, `interval_exception_bound` gives a constant $C(h,\varepsilon)$ such that for all integers $a\ge Y\ge0$,
  $$|E_h\cap[a,a+Y)|\le C(h,\varepsilon)Y^{4/5+\varepsilon}.$$
* **Assuming the Riemann hypothesis**, `dyadic_exception_bound_of_rh` proves that for all sufficiently large integers $X$,
  $$|E_h\cap[X,2X]|\le X^{2/5+\varepsilon}.$$
  The threshold may depend on both $h$ and $\varepsilon$. RH is an explicit argument of this Lean theorem. The [separate upstream replay](16-checked-inputs.md) uses another Lean toolchain.

### Lower weights on composites

Fix $2<s<3$ and an integer $H$ large in terms of $s$. Put $z=4H$, $D=\lfloor z^s\rfloor$ and $P(z)=\prod_{p<z}p$ over primes. [The Rosser construction](../LegendreConjecture/Erdos385Rosser.lean) gives weights $|\lambda_d|\le1$ supported on $d\le D$, $d\mid P(z)$ with
$$
\sum_{d\mid m}\lambda_d\le {\bf1}_{(m,P(z))=1},
\qquad \sum_d\lambda_d/d\gg_s 1/\log H.
$$
For the second inequality, apply [Iwaniec's Theorem 4](../vendor/iwaniec/README.md) at $y=z^s$ and at a recursion depth greater than the number of primes below $z$. After multiplying by $\log z$, the Mertens product tends to $c>0$ and the deficit is at most $c\,\mathrm{fSieve}(s)/s+o(1)$. Lemma 5 gives $1-\mathrm{fSieve}(s)/s\ge3\log(s-1)/s>0$.

[Multiply the lower weight](../LegendreConjecture/Erdos385Weights.lean) by the number of prime factors in $(4H,8H]$, counting each prime once. The result has the form $w(m)=\sum_{r\mid m}c_r$ with $r\le R=8HD$ and $|c_r|\le1$, since $r=pd$ determines the unique prime $p$ from this band. The prime number theorem gives $M=\sum_r c_r/r\gg_s(\log H)^{-2}$.
If $m>8H$ and $w(m)>0$, this prime makes $m$ composite and the lower sieve forces $P^-(m)\ge4H$. Hence $B(t)=\sum_{j=1}^H w(t-j)\le0$ for $t\in E_{2H}$ above $9H$. Negative weights cause no problem because each such $t$ costs at least $(HM)^2$ in the variance.

### Variance and the exponent $4/5$

[Expand the divisor tests](../LegendreConjecture/Erdos385Variance.lean) at reduced fractions $a/b$. The nonconstant coefficients are products of $\sum_{b\mid r}c_r/r$, bounded in absolute value by $(1+\log R)/b$, and $K_H(a/b)=\sum_{j=1}^H e^{-2\pi ija/b}$. For $v=H\bmod b$ orthogonality gives $\sum_{a=1}^{b-1}|K_H(a/b)|^2=v(b-v)\le bH$. The [finite large sieve](../LegendreConjecture/Erdos385LargeSieve.lean) now yields, on any interval $J$ of $L$ integers above $9H$,
$$
\sum_{t\in J}|B(t)-HM|^2\ll (L+R^2(1+\log R))H(1+\log R)^3.
$$

Take $0<\beta<1/(2s+2)$ and $H=\lfloor Y^\beta\rfloor$. For $L\le2Y$ and large enough $Y$, [the variance bound](../LegendreConjecture/Erdos385Count.lean) gives $|E_{2H}\cap J|\ll_s Y(1+\log Y)^7/H$. Let $A_h(Y)$ be the supremum of the counts in intervals $[a,a+Y)$ with $a\ge Y$. For $h\le H$, [greedily cover](../LegendreConjecture/Erdos385Packing.lean) the exceptional endpoints by blocks of $H$ integers starting at selected endpoints $n_i$. Each $[n_i-H+1,n_i]$ lies in $E_{2H}$ by monotonicity, and these left intervals are disjoint. They fit in a common interval of length at most $2Y$ above $9H$ when $Y$ is large. Thus
$$
 A_h(Y)\ll_s Y(1+\log Y)^7 H^{-2} A_h(H).
$$
[Strong induction](../LegendreConjecture/Erdos385Iteration.lean) closes when $1+\beta\alpha<\alpha+2\beta$. For every $4/5<\alpha<1$ one can choose $\beta$ strictly between $(1-\alpha)/(2-\alpha)$ and $1/6$, then take $s$ sufficiently close to $2$. The resulting bound is uniform in $h$,
$$
 A_h(Y)\ll_{\alpha,\beta,s} (1+h)^{(1-\alpha)/\beta}Y^\alpha.
$$
The margin factor pays for the range $H<h$ where one uses $A_h(Y)\le Y$.

### Localization under RH

Following the log-coordinate approach of [Tong](https://hexagonmath.org/pdf/2611.01517v2), set $N=\lfloor\sqrt X\rfloor$ and $u=\log(t/N^2)$. Use log-weighted prime measures at $\log(p/N)$ and $\log(q/N)$ with smooth cutoffs supported where $0.6<p/N<0.7$ and $1<q/N<3.8$. Convolve both measures with a smooth one-sided window $W(Nu)$ supported in $0<Nu<1/100$. Write $S$ for the result and $S_0$ for the same convolution with the first measure replaced by the density $Ne^v A(e^v)\,dv$, where $A$ is the first cutoff.

* [The explicit formula under RH](../LegendreConjecture/Erdos385PrimeFourier.lean) bounds the Fourier transform of the first measure minus its density by $O(\sqrt N\log^2(2N+|\xi|))$. The proof uses [decay against the zero count](../LegendreConjecture/Erdos385ZeroDecay.lean) and [removal of proper prime powers](../LegendreConjecture/Erdos385PrimePowers.lean).
* [The mean value estimate](../LegendreConjecture/Erdos385MeanValue.lean) bounds the integrated squared modulus of the second transform on $[-T,T]$ by $O(TN(1+\log N))$ for $T\ge N$, after bounding the squared coefficients by Chebyshev's estimate.
* [Plancherel and frequency summation](../LegendreConjecture/Erdos385Localization.lean) give $\int|S-S_0|^2\ll N(1+\log N)^5$. Near an exceptional endpoint with $4h\le N$, the prime products vanish on a log interval of length $1/(400N)$, while $S_0\gg N$ by the prime number theorem. Each of these intervals therefore costs $\gg N$ in the integral.

It follows that $O((1+\log X)^5)$ intervals of $\lfloor N/100\rfloor+1$ integers cover the exceptions. Applying the local bound in each interval and absorbing the logarithms yields the fixed-margin dyadic result.

## Limits of upgrading almost-all estimates

The [exception module](../LegendreConjecture/Erdos385Exceptions.lean) checks the auxiliary function
$$
G(n)=\min\left(n-1+\lfloor\sqrt{n-1}\rfloor,\,2^{\lceil\log_2 n\rceil}\right).
$$
It is monotone, satisfies the same lower and upper bounds as $F$ for $n\ge6$, and reaches the upper bound outside at most $2\lfloor\sqrt{2X}\rfloor$ positions in each block $[X,2X]$. Yet at every positive power of two greater than one, $G(n)=n$. Thus the bounds and monotonicity alone still allow infinitely many exceptions even at square-root error counts.

On the special blocks $X=2^k\ge64$, the [exact count](../LegendreConjecture/Erdos385Packing.lean) for $G(n)\le n+h$ is $h+2$ whenever $0\le h\le\lfloor\sqrt X/4\rfloor$. The exceptional set is $\{X\}\cup[2X-h,2X]$ in integers. This illustrates why the fixed-margin exponent $2/5$ alone cannot yield eventual positivity. Propagating a single genuine exception to an interval of length $L$ raises the margin by $L$. Near the limiting parameters the uniform bound pays roughly $(1+h)^{6/5}$, which can exceed the entire interval length. At the exact growing margin used in the transfer, `dyadic_growing_margin_bound_of_rh` gives
$$
 |E_{\lfloor\sqrt X/4\rfloor}\cap[X,2X]|\le C(1+\log X)^5\lfloor\sqrt X\rfloor
$$
under RH by counting all positions in the covering intervals. The transfer requires at most $\lfloor\sqrt X/8\rfloor$ exceptions. It still needs the logarithmic loss removed and a sufficiently small leading constant.

## Replay

Run `lake --wfail build +LegendreConjecture.Erdos385Bounds +LegendreConjecture.Erdos385Obstruction` for the modules, `lake build +CheckAxioms` for the project axiom audit, and `lake env lean scripts/verify_erdos385.lean` for the examples. The script evaluates the exception list from $5$ through $48$ and the quotient test at $267680$. Lean's kernel checks the three-pair certificate for the whole cell below $13053^2$.
