# Erdős #385 and the windows with small reach

[JSP-000318](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0301-0400.md#JSP-000318) asks about
$$
F(n)=\max_{1<m<n,\ m\ {\rm composite}}\bigl(m+P^-(m)\bigr),
$$
where $P^-$ is the least prime factor. The two original questions ask whether $F(n)>n$ eventually and whether $F(n)-n\to\infty$.
[The Lean module](../LegendreConjecture/Erdos385.lean) states both. Both remain open here. The [common-endpoint construction](30-erdos385-common-endpoint.md) gives near-optimal reach on whole square intervals and a shifted correlation test for the remaining exceptions.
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
  The threshold may depend on both $h$ and $\varepsilon$. RH is an explicit argument of this library theorem. The [opt-in Lean 4.36 check](../scripts/verify_erdos385_grid_rh.lean) applies the pinned OAI proof to discharge it.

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

The following argument records the original fifth-power bound. The [common-endpoint proof](30-erdos385-common-endpoint.md) sharpens the logarithmic exponent to three for the Fourier energy and separated-anchor count.

Following the log-coordinate approach of [Tong](https://hexagonmath.org/pdf/2611.01517v2),
set $N=\lfloor\sqrt X\rfloor$ and $u=\log(t/N^2)$. Use log-weighted prime
measures at $\log(p/N)$ and $\log(q/N)$ with weights $A(p/N)$ and $B(q/N)$.
Convolve both measures with $W(Nu)$. The three smooth functions in
[Lean's `gridProfile`](../LegendreConjecture/Erdos385Localization.lean)
take values in $[0,1]$ and have the following normalizations.

| Function | Vanishes outside | Equals one on |
| --- | --- | --- |
| $A$ | $(0.6,0.7)$ | $[0.62,0.68]$ |
| $B$ | $(1,3.8)$ | $[1.3,3.5]$ |
| $W$ | $(0,0.01)$ | $[0.004,0.006]$ |

Write $S$ for the result and $S_0$ for the same convolution with the first
measure replaced by the density $Ne^v A(e^v)\,dv$.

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

## What diagonal arithmetic tensor geometry detects

The [diagonal module](../LegendreConjecture/Erdos385Diagonal.lean) gives an equivalent condition for divergence and proves limits on one possible route to that condition. It derives the estimates for this matrix directly, using only Mathlib and the original definition of $F$. The general comparison theorem of arithmetic tensor geometry (ATG) is not an assumption.

For a window of length $H>0$, offset $1\le j\le H$ and prime $p$, let
$$
 b_{pj}=\begin{cases}v_p(n-j)&p\le j+h,\\0&p>j+h,\end{cases}
 \qquad d_j=\prod_{p\le H+h}p^{b_{pj}}.
$$
We take $n>H$. On composite rows, $d_j=1$ is exactly the witness condition. Consider the diagonal matrix with entries $d_j$. For its two indices placed one unit apart, the [matrix case of simultaneous adelic comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L265) uses the local loss
$$
 L_p(s)=-\log\left(\frac1H\sum_{j=1}^H p^{-s b_{pj}}\right), \qquad s>0.
$$
The order of the entries is irrelevant at a single prime. The proof of `diagonalLoss_le_height` shows that applying the arithmetic-geometric mean inequality twice gives
$$
 \sum_p L_p(s)\le \frac{s}{H}\sum_j\log d_j
 \le s\log\sqrt{\sum_j d_j^2}-\frac{s}{2}\log H .
$$
Thus even the stronger bound with the final subtraction holds regardless of which rows different primes block.

### Separate and joint weights

Define two positive-scale measurements
$$
 P=\exp\left(-\sum_p L_p(H)\right),\qquad
 J=\sum_{1\le j\le H,\ n-j\ {\rm composite}}d_j^{-H}.
$$
$P$ averages over all offsets separately at each prime. $J$ uses the same offset at every prime and restricts to composite rows.

For $2h\le H$ the theorem `separateWeight_bounds` gives $(H+h)^{-2}\le P\le1$. Indeed, offsets blocked by $p$ have $j+h\equiv n+h\pmod p$ and $j+h\ge p$. Their quotients $\lfloor(j+h)/p\rfloor$ are distinct, so at most $\lfloor(H+h)/p\rfloor$ rows can be blocked. Each local average is at least $1-3/(2p)\ge(1-1/p)^2$. Including all integers between $2$ and $H+h$ in the latter product gives the lower bound by telescoping.

The joint weight is either at least one, when a witness exists in the window, or at most $H2^{-H}$, when every composite row is blocked. At $H=\lfloor\sqrt{n-1}\rfloor$ the window contains every possible witness. Consequently `overshootDiverges_iff_relativeWeight` proves
$$
 F(n)-n\to\infty \quad\Longleftrightarrow\quad
 \forall h\in\mathbb N\ \exists r\in(1/2,1)\ \forall n\text{ sufficiently large},\quad J\ge r^H P .
$$
The exponential factor is a consequence of choosing the exponent $H$ in the weights. Proving the right-hand side remains open. In particular, the bound on $P$ alone does not prove it.

### The boundary at margin zero

For $h=0$, `eventuallyPositive_iff_relativeWeight` gives the same equivalence with that single margin. Lean proves the endpoint estimate $J\ge 2^{-H}$ for **all** $n\ge8$ and $4\le H<n$ in `jointWeight_lower_zero`.

If $n-1$ is composite then $d_1=1$. Otherwise $n$ is even and $3\nmid n-1$. For $4\mid n$ the second row has $d_2=2$. For $n\equiv2\pmod4$ the fourth row has $d_4=2$ since $n-4\equiv2\pmod4$ and $3\nmid n-4$. Both rows used here are composite. In particular, for the full window and $n\ge17$, $J\ge(1/2)^H P$ holds unconditionally.

Every possible margin-zero exception with $n\ge17$ would satisfy
$$
 2^{-H}\le J/P\le H^3 2^{-H}.
$$
Thus the endpoint estimate is compatible with every exception. Even a fixed improvement of the exponential base above $1/2$ for all sufficiently large $n$ would exclude them.

### When separate measurements agree

The [full-window example](../scripts/verify_erdos385_diagonal.lean) takes $H=8$ and $h=2$. The two lists of diagonal entries in increasing order of offset are

| Endpoint | Diagonal entries | Composite rows | Reach |
| --- | --- | --- | --- |
| 65 | 64, 9, 2, 1, 60, 1, 2, 3 | 6 | 66 |
| 67 | 6, 1, 64, 9, 2, 1, 60, 1 | 6 | 70 |

Every $L_p(s)$ agrees. At 67 the composite $65=5\cdot13$ gives a strict overshoot. At 65 both unit entries correspond to primes. The Frobenius norms need not agree.

Two further results concern **truncated** windows.

* For each $h>0$ and positive $H$ divisible by $h+1$, `diagonalLoss_collision` constructs arbitrarily far out two all-composite windows with identical local losses and opposite witness outcomes. Start with $a\equiv-h$ at every relevant prime power. For $p\mid h+1$, switch the second endpoint to $b\equiv H+1+h$ at that prime power. The valuations at these primes are reflected by $j\mapsto H+1-j$. All other primes keep their order. The Chinese remainder theorem and a common factorial multiple enforce these congruences and compositeness.
* For any fixed $H>0$, $h\ge0$ and $Z\ge H+h$, `labelled_windows` keeps even the individual valuations at every offset for $p\le Z$. One predecessor is prime, the other composite with no prime factor at most $Z$. This illustrates the separate need to certify compositeness.

Neither construction keeps $H=\lfloor\sqrt{n-1}\rfloor$ as $n$ grows. They give no infinite family of exceptions to Erdős 385 and do not address all possible ATG constructions.

## A shared prime label and its geometric price

The [price calculation](../LegendreConjecture/Erdos385Price.lean) uses the Lean 4.36 port of
[OpenAI's local price laws](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Basic.lean)
and [direct sums](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Sum.lean). The idea is to retain a
[shared label](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L278-L339)
while measuring all the possible obstructions to the same quotient.

Set $H=\lfloor\sqrt{n-1}\rfloor$. Use rows $i=0,\ldots,H$ and columns $(i',r)$, where
both indices range from $0$ to $H$. A row is eligible when $i$ is prime and
$0<n\bmod i<i-h$. Ineligible rows record $r=0$. An eligible row records every
$1<r<i$ dividing $\lfloor n/i\rfloor$. Write $R(i,r)$ for this relation. Define
$$
 M_{i,(i',r)}={\bf1}_{i=i'}{\bf1}_{R(i,r)} .
$$
If $W$ primes pass the strict quotient test, then $\operatorname{rank} M=H+1-W$
over **every field**. Indeed, choosing one record for each supported row
exhibits an identity minor of that size. The extra row zero makes the rank
positive. At sites a distance $d>0$ apart the geometric price is
$d\log(H+1-W)$. Thus the required gain at $n$ is equivalent to a strict
drop below $d\log(H+1)$. For the example above, the ranks are nine at $65$
and eight at $67$, over any field.

The same minor and the reverse operation of copying a label and applying
zero-one masks are integral at every finite place. Theorem
`labelledIncidence_price` gives the **same price at every place** for this
matrix. Thus the local losses in simultaneous adelic comparison all vanish,
even when the endpoint is exceptional.

There is a more general result for any signed integer array $w_{ij}$.
Theorem `weightedLabel_price_gcd` proves, for every nonarchimedean
`FlexPrice` in the OpenAI library, the identity
$$
 P\big(({\bf1}_{i=i'}w_{ij})_{i,(i',j)}\big)
   = P\big(\operatorname{diag}_i \gcd_j w_{ij}\big).
$$
To recover the diagonal, apply Bézout coefficients at the site holding
$(i',j)$. To recover the original array, copy the label and multiply by
the integer quotients of its weights by their gcd, using zero coefficients
on a zero row. The maps work simultaneously at all finite places. Integer
weights can produce a local loss, but only through these row gcds. The
argument uses the placement of $j$ at the site of $i'$. It gives no such
reduction for a record at an independent third site.

### Recording a function at a third site

Theorem `thirdSite_price` evaluates a different placement. Put
$T=\sum_i w_i e_i\otimes e_i\otimes e_{f(i)}$ at sites $a,b,c$.
Write $d=|a-b|$ and let $D$ be half the perimeter of the triangle.
For $d>0$, at a place with absolute value $v$ the formula is
$$
 P_v(T)=D\log\sum_j\left(\sum_{i:f(i)=j}|w_i|_v^{1/d}\right)^{d/D}.
$$
Here $\log 0=-\infty$. Lean states the result using the library's
`soft` operation, which also covers coincident sites. Group by the
third record $j$. Inside each group, different $i$ are distinguished
at $a$ and $b$. Different groups are distinguished at all three sites,
so the direct sum rule applies twice. With unit coefficients, only the
fiber sizes matter and there is again no local loss. This covers, for example,
recording one chosen divisor per blocked quotient.

More generally, `thirdSite_loss_le` bounds the total loss for nonzero
coefficients and a surjective record map. For any finite set of places $S$,
$$
 \sum_{v\in S}(P_{\rm geom}(T)-P_v(T))
 \le \max_i\sum_{v\in S}-\log |w_i|_v .
$$
The point is that the maximum is **outside** the sum over places. Write
$L_d(x)=d\log\sum_i\exp(x_i/d)$ and $\mu_i=\exp((x_i-L_d(x))/d)$.
The tangent inequality
$$
 L_d(x)-L_d(y)\le\sum_i\mu_i(x_i-y_i)
$$
uses the same weights at every place when $x$ is the geometric price
vector. These weights sum to one. Theorem `sumPrice_loss_le` applies this
observation first inside each fiber and then across the third-site records.
For nonzero rational integers with the usual $p$-adic normalizations the
right side is at most $\log\max_i |w_i|$, already bounded by the logarithm
of the Euclidean norm of the tensor. This explains why this comparison alone
cannot force a witness. The argument requires a single value $f(i)$ per
label. A sum of distinct divisor records at the third site for the same
label lies outside the calculation.

### All subset tests at once

The [subset calculation](../LegendreConjecture/Erdos385Subsets.lean)
covers one genuine superposition. For a row with set of records $M$, give
the third site the vector $Z_M(A)={\bf1}_{A\subseteq M}$ indexed by all
subsets of the finite universe $U$. This retains every intersection of
divisor tests. Nevertheless the change of coordinates
$$
 \sum_{D\subseteq U\setminus A} (-1)^{|D|} Z_M(A\cup D)
 = {\bf1}_{M=A}
$$
and its inverse both use integer coefficients. They act entirely at the
third site and preserve every local tensor price. Theorem
`obstructionSubsets_no_loss` applies this to the actual obstruction matrix,
using the zero vector on rows without records and retaining the empty
subset coordinate on the other rows. The geometric and local prices agree
for every endpoint. This argument uses all subsets. Keeping only a selected
family can destroy the inverse.

## A cycle with a nonzero arithmetic loss at every exception

The [cycle construction](../LegendreConjecture/Erdos385Cycle.lean) lets
different candidate primes use the same three columns. Let $k_i$ be the
number of records in row $i$ of the obstruction matrix. In particular
$k_0=1$, and $k_i=0$ precisely for a successful prime. Use the matrix
$$
 A=\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix},
 \qquad T_{n,h}=\begin{pmatrix}A^{k_0}\\ A^{k_1}\\ \vdots\\ A^{k_H}\end{pmatrix}.
$$
At each record, a path can stay or advance around the cycle. The entries
of the corresponding block count paths between each pair of states.

Let $m=\min_i k_i$. Selecting one block with $m$ steps gives $A^m$.
Conversely every block is an integral left multiple of $A^m$. These two
local operations give equality of prices at every finite place in
`pathStack_price`. This reduction works for every square integer matrix.
Here $m=0$ when a witness exists and $m=1$ otherwise.

The identity has three unit invariant factors. For $A$, integral row and
column operations in both directions give $\operatorname{diag}(1,1,2)$.
The [price existence theorem](../LegendreConjecture/Erdos385CyclePrices.lean)
uses [OpenAI's number-field height construction](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/HeightPrice/Close.lean)
to choose one geometric price $G$ and one normalized dyadic price $P_2$
over $\mathbb Q$ for all endpoints and margins, at unit separation.
The direct sum rule gives the following exact values.

| Outcome | $\exp G(T_{n,h})$ | $\exp P_2(T_{n,h})$ | $G(T_{n,h})-P_2(T_{n,h})$ |
| --- | --- | --- | --- |
| $F(n)>n+h$ | $3$ | $3$ | $0$ |
| $F(n)\le n+h$ | $3$ | $5/2$ | $\log(6/5)$ |

Thus the two examples at $65$ and $67$ have different dyadic losses.
The calculation detects a deficiency without giving an upper bound on
where it can occur.

### Testing the height inequality at every scale

At scale $t>0$ the absolute value of two is $x=2^{-t}$. At an exception
the only nonzero loss is at two, where it is $\log 3-\log(2+x)$.
The identity $(2+x)^3-27x=(x-1)^2(x+8)$ gives
$$
 G(T_{n,h})-P_{2,t}(T_{n,h})
 \le \frac{t\log 2}{3}
 < \frac{t}{2}\log\|T_{n,h}\|_F^2.
$$
The strict inequality already follows from the six ones in the block
at label zero. Lean proves this comparison in `cycle_loss_slack`.
Consequently the [simultaneous height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L215-L239)
is consistent with the exceptional value at every scale. For this
construction, ruling out the fixed loss $\log(6/5)$ at scale one for
all sufficiently large $n$ remains the missing pointwise step.

## Bounded divisor coordinates

The [three-index calculation](../LegendreConjecture/Erdos385Tensor.lean)
keeps two divisor arguments for each prime. Write $Q=\lfloor n/p\rfloor$ and
$$
 T(p,a,b)={\bf1}_{0<n\bmod p<p-h}\,{\bf1}_{ab\mid Q}.
$$
For each subset $S$ of primes $r<p$, $r\le L$, put $d=\prod_{r\in S}r$.
If $d=ab$ with $a,b\le L$, use one such pair, fixed independently of $n$,
and include $(-1)^{|S|}T(p,a,b)$ in the sum. Otherwise omit the term.
Lean proves that the sum is exactly the indicator of success at $p$ for
either of the following bounds.

* For the full test use $L=H$ and $2\le p\le H$. When the remainder is
  positive and $d\mid Q$, take a largest-cardinality subproduct $a\le H$
  and let $b=d/a$. If $b>H$, any remaining prime $r$ has $ar>H$, hence
  $ap>H$. This would give $(H+1)^2\le p d\le n-1$, a contradiction.
* If $p\le Q\le B^3$ and $B\ge1$, use $L=B^2$. A factor at least $B$
  can stand alone, leaving a product at most $B^2$. If all factors are
  smaller, the maximal subproduct must exceed $B$ whenever the remainder
  exceeds $B^2$, again impossible. All possible least prime divisors of a
  composite $Q$ are covered since $\sqrt Q\le B^2$.

For an eligible remainder the surviving terms sum to $(1-1)^k$, where $k$
counts the distinct tested primes dividing the quotient. If $k=0$ only the
empty subset contributes and its value is one. Ineligible remainders give zero.
`tensorCount_eq` identifies the total across primes with $W$. This is
an exact identity. Its proof does not bound the cancellation uniformly in $n$.

### A sharp exponent for linear recovery

The [cutoff theorem](../LegendreConjecture/Erdos385TensorCutoff.lean)
shows that a bound of order $o(B^2)$ cannot recover the success indicator
by a fixed linear combination of these entries uniformly for $p\le Q\le B^3$.
For any integer $x\ge16$, take $B=8x$ and choose primes $r,s,t,p,u$ in
$(x,2x],(2x,4x],(4x,8x],(8x,16x],(x^2,2x^2]$, respectively.
Use the endpoints $n=pQ+1$ at margin zero with the following two groups.

| Quotients $Q$ | Successful tests at $p$ |
| --- | --- |
| $u,rs,rt,st$ | 1 |
| $ru,su,tu,rst$ | 0 |

For any $1\le a,b\le x^2$, neither coordinate contains $u$ and each is
divisible by at most one of $r,s,t$. Some prime among the three is
therefore invisible to the entry. Toggling that prime in the subset
pairs the two groups with equal entries. Thus even the entire arrays
summed within each group agree up to $x^2$. The result concerns a fixed
prime slice aggregated over different endpoints. It does not exclude
nonlinear tests on individual endpoints.

## First witness at a shifted even endpoint

The [shift theorem](../LegendreConjecture/Erdos385Shift.lean) gives an
unconditional positive result in part of the remaining range. Write
$Y=n+k$ with $Y$ even. Let $p$ be the first prime missing from $Y$, and
assume $0<k<p$ and $p+1<Y$. Up to distance $p-k-1$ below $n$, the
shifted primorial obstruction bounds every reach by $Y$. At distance
$p-k$ the integer $Y-p$ has no prime factor at most $p$. Since $p$ and
$P^-(Y-p)$ are odd, $P^-(Y-p)\ge p+2$.
If $Y-p$ is composite, it follows that $F(n)\ge Y+2$.

In particular, take $k=1$ for odd $n$ and $k=2$ for even $n$. For every
$\varepsilon>0$ and all sufficiently large $n$, a failure of the bound
$F(n)\ge n+k+2$ forces a specific prime $Y-p$ at distance
$p-k\le(1+\varepsilon)\log Y$ below $n$. Primality here is only necessary
for failure. At $n=179$, $Y-p=173$ is prime, yet $169=13^2$ reaches $182$.

## Replay

Run `lake --wfail build +LegendreConjecture.Erdos385Bounds +LegendreConjecture.Erdos385Obstruction` for the modules, `lake build +CheckAxioms` for the project axiom audit, and `lake env lean scripts/verify_erdos385.lean` for the examples. The script evaluates the exception list from $5$ through $48$ and the quotient test at $267680$. Lean's kernel checks the three-pair certificate for the whole cell below $13053^2$.

For the diagonal comparison and the two full-window examples, run `lake --wfail build +LegendreConjecture.Erdos385Diagonal` and `lake env lean -DwarningAsError=true scripts/verify_erdos385_diagonal.lean`.

For the core prices, cycle, cutoff, and shift, run
`lake --wfail build +LegendreConjecture.Erdos385Cycle +LegendreConjecture.Erdos385TensorCutoff +LegendreConjecture.Erdos385Shift`.
The rational price existence theorem also uses the full upstream height construction,
which has Lean 4.36 warnings. Run `lake build +LegendreConjecture.Erdos385CyclePrices`,
then `lake env lean -DwarningAsError=true LegendreConjecture/Erdos385CyclePrices.lean`
and `lake env lean -DwarningAsError=true scripts/verify_erdos385_tensor.lean`.
