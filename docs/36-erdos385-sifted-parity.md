# Parity after removing a growing set of small primes

This paper argument strengthens the [factor transfer](35-erdos385-factor-transfer.md)
in a different direction. We can forbid **every** prime up to
$\exp((\log N)^\theta)$ for an absolute $\theta>0$ while still
obtaining both signs in every strip. There are two significant
limitations. The value of $\theta$ obtained here is extremely small,
and the cutoff is smaller than every fixed positive power of $N$.

Write $N=\sqrt X$, $B=\log N$ and fix $0<a<b$, $c>0$. Put
$$
 \mathcal I=\{(m,n):aN<m<bN,\ X-cN<mn<X\},\qquad
 Z=\exp(B^\theta),\qquad V(Z)=\prod_{p\le Z}(1-1/p).
$$
The number of pairs in $\mathcal I$ with no prime $\le Z$ in $mn$
and $\lambda(mn)=\sigma$ is
$$
           (1+o(1))\,\tfrac12 cN\log(b/a)V(Z)^2                 \tag{1}
$$
for each $\sigma=\pm1$. We can also insist that both factors have
a large prime divisor. If $1/2<\alpha<\beta<1$ and
$2\log(\beta/\alpha)>1$, for each sign at least
$$
  \big(2\log(\beta/\alpha)-1-o(1)\big)
                 \,\tfrac12 cN\log(b/a)V(Z)^2                     \tag{2}
$$
such pairs have a prime in $[N^\alpha,N^\beta]$ on each side.
For example $\alpha=3/5$ and $\beta=199/200$ work. Thus the
cofactor in (2) is smaller than $X^{2/5}$ in this example and has no
small prime factors. The factorization with the much smaller cofactor
$X^\varepsilon$ in the preceding note did not impose this growing sieve.

We give the quantitative details because a qualitative cancellation
theorem for fixed functions does not give (1).

The [weighted assignment estimates](../LegendreConjecture/Erdos385OrbitEnergy.lean)
prove the finite tilted identities and Cauchy inequality used below.
The [two-point twist](../LegendreConjecture/Erdos385ReciprocalTwist.lean)
proves the exact conversion of the multiplicative phase to the two
reciprocal endpoints with a bound for the variation. The
[partner calculation](../LegendreConjecture/Erdos385Partners.lean)
proves the second moment identity and the Cauchy bound on an arbitrary
finite strip. The asymptotic estimates, including the modification to
the divisor graph argument, have not been verified in Lean.

## A logarithmic estimate using the divisor graph

Use [OpenAI, *Ordinary two-point correlations of multiplicative functions*,
Part I, Sections 2–8](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026).
We retain its letters $L,J,W,K,\eta,H_0,A$ locally. We will use the
following modification of its Proposition 2.1, with progression
modulus one. There are absolute $d_0,d_1>0$ such that for
$N/B\le Y\le N B$, $1\le h\le B^{d_0}$ and $|T|\le N^3$,
$$
  \left|\sum_{n\le Y} f(n)\overline{f(n+h)}\right|
                         \ll Y B^{-d_1},                          \tag{3}
$$
where $f(n)=g(n)n^{iT}$ is completely multiplicative,
$|g|\le1$, and at primes
$$
              g(p)=-1\quad(\exp(B^{d_0})<p<N^{1/3}).
$$
We may take $g(p)$ to have arbitrary values of modulus at most one
outside this range. The modified statement (3) is derived below.
It is not the fixed-Liouville statement as published.

For a compact test of the source argument, the changes concern the
short exponential sums, the supply of padding primes, growing $h$
and the two orientations of the graph. We spell out these changes.

### Dilation and short exponential sums

Use $Y$ as the long cutoff of the cited paper and put
$$
 L=(\log Y)^{1/A},\quad \delta=1/200,\quad
 J=\lfloor\delta\log L/(6W)\rfloor,\quad
 \eta=e^{-J},\quad K=e^{4J}.
$$
Use its absolute choice of $A$ and then $W$ as in Section 8.4.
Write $b_0=\delta/(6W)$ and take $d_0$ sufficiently small that
$2A d_0<b_0/100$. We are free to decrease $d_0$ below. In the
padding prime set $\mathcal Q$ delete also the primes up to
$\exp(B^{d_0})$. Use the resulting set throughout, including in
$S$, $w(n)$, $\rho_j(n,d)$ and the degree cutoffs. The centered
supplies $\mathcal P_i$ are unchanged since they start at
$H_0=\exp(L^{1-\delta})$. All participating primes are now in
the range where $|f(p)|=1$. In (2.6) and every oriented sum replace
$\lambda(n)\lambda(n+hqd)$ by $f(n)\overline{f(n+hqd)}$.
The full-divisibility calculation (2.7) and every substitution
in the partial-centering expansion are unchanged:
$f(qd)\overline{f(qd)}=1$ and likewise for every divisor of $qd$.
All endpoint errors still use the bound one.

For the analogue of (4.6), apply
[Matomäki–Radziwiłł–Tao, Theorem 1.7 and (1.12)](https://arxiv.org/pdf/1503.05121#page=6)
to $f$ or $\overline f$. Each long variable $Y'$ there is
$N^{1+o(1)}$. The required squared pretentious distance is
$\gg\log\log N$ uniformly. In detail, apply the **prime sum**
lower bound in (1.12) for Liouville at cutoff $N^5$, which
accommodates the heights $T+O(Y')$ and all moduli up to
$(\log Y')^{1/125}$. Take the lower prime endpoint there to be
$\exp((\log(N^5))^{2/3+1/30})$. Dropping primes above $N^{1/3}$
costs $O(1)$ in harmonic mass. The remaining prime values are
exactly those of the Liouville function with the fixed frequency shift
$T$ or $-T$. All omitted terms in the new distance are nonnegative.
In particular the squared distance is at least
$(1/4)\log\log N$ for sufficiently large $N$. Since $A\ge1000$,
the term $\exp(-M/20)$ in Theorem 1.7 and the other terms are
$O(L^{-0.8})$, using $\log D\gg L^{0.995}$ for the short lengths
$D$ in Lemma 4.4. The frequency supremum remains outside the integral.

In (4.7), the two bounds with explicit $h$ dependence are
$O(\sqrt{2h+1}\,L^{-1.05})$ from Parseval and
$O((2h+1)L^{-1.55})$ from the large multiplier set.
The multiplier fourth moment is uniform in the nonzero integer $h$
by the substitution $\theta\mapsto h\theta$ on the circle.
Thus the term $\eta^{-1}2^J L^{-1/20}$ in (4.1) may be replaced by
$O(\eta^{-1}2^J L^{-1/20+2A d_0})$.

### Cost of deleting small padding primes

The lower mass estimate in Lemma 2.2 uses the expectation of
$\omega(q)$ and $\log q$ under the tilted padding law. Both decrease
when primes are removed. In Lemma 4.5 compare the sum in (4.12)
first with the sum without exclusions. The change from all removed
primes, including prime divisors of $h$, is at most
$$
           2\sum_{p\le\exp(B^{d_0})} 1/p
                        \le 2d_0\log B+O(1).
$$
Here $h\le B^{d_0}<\exp(B^{d_0})$. The exponent $8/5$ in (4.11)
therefore costs at most $O(L^{4A d_0})$ for large $N$.
This changes $K^{-1}$ in (4.17) to $O(L^{4A d_0}K^{-1})$.
The other deletion estimates use the upper harmonic bounds,
$S\ge1$, and the unchanged centered prime counts. The upper
moments and the count of finite residue states only decrease under
the restriction. The new cutoff requires no extra predicate on
the origin since it just fixes the set of allowed labels before
the graph is formed.

### Closed walks and the two orientations

Use the matrices of Section 5.2 with the restricted padding set.
For an arbitrary $|\xi|=1$ multiply the upper entries by $\xi$
and the lower entries by $\overline\xi$. These matrices are
self-adjoint. In the Hilbert–Schmidt square (5.3) the second
path is conjugated, which is exactly the reversal used to form
the closed word. Its extra factor has absolute value one and is
constant for each fixed signed word, independently of every residue
and the block origin. The proof takes absolute values *after*
each word expectation. All the centered-coordinate cancellations
therefore survive. The following details track uniformity in the
shift and the reduced padding set.

* The finite-law comparison and state counts in Sections 3 and 5
  are uniform in the translates in residue tests. The numerical
  step bound is $h\exp(100L+1)\ll\exp(101L)$, below the block
  length $\lceil\exp(103L)\rceil$. The product $dq$ still determines
  the two labels uniquely. The positive counts of padding prime
  classes use only their disjointness from the supplies and upper
  harmonic bounds.
* The rank-witness size bound in Section 6.2 remains $\exp(O(L))$
  with an absolute exponent since $\log h=o(L)$. The congruence
  eliminations use primes in the centered supplies that divide
  neither the shift nor a padding label. The same exclusions hold
  in the present construction. The pattern count is unchanged.
* In Sections 7.3–7.4 the padding sum in the retained paths uses
  $\sum_q c_i(n,q)\le K$ for the fixed noncentered environment,
  which is the definition of the degree cut using the new
  $\rho_j$. The denominator identity and the proof of (5.3)
  use the same new vertex weight on both copies of each site.
  No lower bound on the harmonic sum of the omitted padding primes
  is needed.
* Lemma 8.1 is stated for complex Hilbert spaces. The weighted
  row bounds (8.2)–(8.5) use entrywise absolute values. Test the
  resulting bound in Proposition 8.4 against the vertex vector
  $\sqrt{w(n)}\,\overline{f(n)}$ with the same degree cut.
  The expression in (8.12) becomes the real part of the oriented
  sum multiplied by $\xi$. Taking $\xi=1,i$ bounds both parts.
  The norm upper bound still holds when $f$ vanishes. The boundary
  loss contains $h\exp(100L+1)/\exp(103L)$ and is negligible.

In (8.14) the two changes are thus the factor $O(L^{2A d_0})$
on the partial-centering term and $O(L^{4A d_0})$ on the
$2^J/K$ term. Since $J=b_0\log L+O(1)$, the choices above leave
a bound $O(L^{-b_0/2})$. This proves (3), for example with
$d_1=b_0/(3A)$. The small $d_0$ is chosen after the absolute
graph constants, which were unaffected by the unit phases and
the padding restriction.

## Quantitative factor transfer

We record the rate needed in (4) of the preceding note. For
$1\le U\le B$ one can move $(aN,bN)$ to $(aN/U,bN/U)$,
with error $O(N B^{-1/200})$ in the **unnormalized** sum, provided
the two completely multiplicative weights of modulus at most one
agree on primes up to $P=\exp(B^{1/10})$. In fact only invariance
under transfer of the primes up to $P$ is needed. The error is
uniform in these weights. Here are details of the passage from
fixed to growing primes.

Smooth the fixed log interval indicator on a scale $B^{-1}$ by
a nonnegative smooth mollifier of integral one. The cost at either
location is $O(N/B+1)$, since there are $O(N/(UB)+1)$ possible
first coordinates near each moved endpoint and $O(U)$ partners,
with the analogous estimate before moving. Use
$K_0=\lceil B^{1/10}\rceil$. In the orbit average keep only sets
$S$ of cardinality $\le K_0$. The log displacement of an assignment
is then at most $K_0\log P\le2B^{1/5}$. All the pairs needed
lie in $|\log(m/N)|\le4B^{1/5}$.

We explain the residue comparison on this enlarged range. For a
modulus $M\le\exp(C B^{1/5})$, a prescribed pair of residues, and
a log interval inside this enlarged range, the count differs from
the continuous main term of (5) multiplied by $N$ by
$O(N^{1-\delta_1})$ for some absolute $\delta_1>0$ and all
sufficiently large $N$ (depending on $C$). On a dyadic interval
the second derivative of the sawtooth harmonic has magnitude
$hN^{-1+o(1)}$ uniformly for $h\le N^{1/10}$. The second
derivative estimate followed by the Erdős–Turán inequality bounds
the discrepancy by $N^{9/10+o(1)}$. Summation against a sawtooth
uses bounded variation. The main harmonic sum can be replaced by
its integral with error $N^{o(1)}$. There are $O(B^{1/5}+1)$
dyadic intervals. The estimate also holds for tests of bounded
variation at the cost of their sup norm plus total variation.
The functions $|W_S(t)-W_S(t+\log U)|$, translated by any fixed
assignment, have these two quantities bounded independently of
the smoothing scale, by convexity and the variation of the
original interval indicator.

The pairs with more than $K_0$ active primes in the original or
translated log interval are negligible. Count all choices of
$K_0$ such primes and use the residue estimate modulo the product
of their squares. The sum of the independent-model probabilities
is at most $(C\log B)^{K_0}/K_0!$. The number of sets, assignments
and even all residue pairs used here is $\exp(O(B^{1/5}))$, so
the total power error is negligible. For each exact active set of
size at most $K_0$ and a specified assignment, impose the inactivity
of the other primes by the upper Bonferroni sum through the largest
even integer $\le K_0$. The product-model error after summing all
these upper bounds is at most
$$
   O((1+B)^{C'})\frac{(C'\log B)^{K_0-1}}{(K_0-1)!}.
$$
Indeed the mass of the imposed active sets before the exclusions
is at most $\prod_{p\le P}(1+r_p)$, and the remaining error is
bounded by one elementary symmetric sum. The integrals of the
absolute test differences are uniformly bounded. Every modulus
used still has at most $2K_0$ primes with exponents at most two.
Thus (6) holds with a negligible added error, even though the full
product modulus is much too large. The use of the upper bound is
legitimate because the orbit triangle inequality was taken before
the comparison.

Here is a convenient quantitative version of the Fourier step.
Put $L_0'=\log P$ and $z=3/2$. Replacing $2^{|S|}$ by $z^{|S|}$
in the expected squared multiplier gives
$$
 \prod_{p\le P}\left(1+r_p\left(\frac z2-1+
                      \frac z2\cos(t\log p)\right)\right)
       \ll (L_0')^{z-2}|\zeta(1+1/L_0'+it)|^z .
$$
This follows from the logarithm and the Euler comparison used in
(7). The smoothed indicator has Fourier transform
$O(\min(1,1/|t|))$, uniformly. By Plancherel, with
$\Delta W_S(t)=W_S(t)-W_S(t+\log U)$,
$$
    \mathbb E[z^{|S|}\|\Delta W_S\|_2^2]
       \ll (L_0')^{z-2}(1+\log U)^2.
$$
The contribution at zero is integrable since $z<3$. The support
of the difference has measure at most $C(1+\sum_{p\in S}\log p)$,
using the union of two intervals. By independence,
$$
   \mathbb E\left[z^{-|S|}\left(1+\sum_{p\in S}\log p\right)\right]
        \ll (L_0')^{2/z-1}.
$$
For this bound the product of the local expectations is
$O((L_0')^{2/z-2})$, and the expected log sum under the normalized
changed probabilities is $O(L_0')$. Cauchy–Schwarz on each support
and then across the sets gives
$$
       \mathbb E\|\Delta W_S\|_1
       \ll(1+\log U)(L_0')^{(z+2/z-3)/2}
       =(1+\log U)O(B^{-1/120}).
$$
This proves the stated transfer estimate.

## The signed count

Let $R_Z$ be the indicator of the positive integers without a prime
factor $\le Z$. Let $s_{\mathcal P}$ be the completely multiplicative
sign equal to $-1$ on a subset $\mathcal P$ of the primes in
$[N^\alpha,N^\beta]$ and $+1$ on the other primes. We allow different
subsets on the two sides, including the empty set. Write
$$
 f=\lambda R_Z s_{\mathcal P},\qquad g=\lambda R_Z s_{\mathcal Q}.
$$
For sufficiently small $\theta$ these agree at every prime up to
$\exp(B^{1/10})$. In particular, if a small prime with value zero
is moved, the product before and after the move is zero.
We prove that for some absolute $d_2>0$, independently of sufficiently
small $\theta$,
$$
          \sum_{(m,n)\in\mathcal I} f(m)g(n)\ll N B^{-d_2}.        \tag{4}
$$

Take $U=B^u$ with $u>0$ sufficiently small in terms of $d_0,d_1$,
and apply the quantitative transfer to move the first coordinate
to $(aN/U,bN/U)$. For $m$ in this interval the partners $n$ run
through $J_m=((X-cN)/m,X/m)$. We claim
$$
         \sum_{aN/U<m<bN/U}\left|\sum_{n\in J_m}g(n)\right|^2
                         \ll N.                                   \tag{5}
$$
The diagonal costs $O(N)$ since each $J_m$ has length $O(U)$.
For $1\le h\le C U$ consider $n,n+h\in J_m$. Apart from
$O(U)$ integers $n$ near the two ends, the count of such $m$
equals an interval test on $\{-X/n\}$ of length
$$
             (cN/n-hX/(n(n+h)))_+\ll 1/U ,
$$
translated on the circle by a smooth function of $n$. Indeed the
interval of $m$ is $((X-cN)/n,X/(n+h))$. We can work directly
with the difference of the endpoint sawtooth functions plus the
length wherever the latter is positive. The positive range is an
interval since $cN(n+h)>hX$ there. Boundary equalities only cost
$N^{o(1)}$ at each endpoint. Here $n\asymp NU$, so for each $h$
the real length on this range has variation $O(1/U)$.
Its contribution with weight $g(n)g(n+h)$ is $O(NB^{-d_1})$
by (3) at $T=0$ and partial summation.

For a signed sawtooth use
[Vaaler's polynomial and its nonnegative error majorant](https://doi.org/10.1090/S0273-0979-1985-15349-2)
of order $K=\lceil B^{3u}\rceil$. The error costs
$O(NU/K+N^{1/2+o(1)})$ per $h$ by dropping the signs in the
majorant and using the unweighted second derivative estimate for
all nonconstant modes. For $1\le |k|\le K$, the two endpoint
phases $e(k(X-cN)/n)$ and $e(kX/(n+h))$ equal
$(n/(n+h))^{iT}$, $T=-2\pi kX/h$, times smooth unit factors
of variation $O(K)$ on this range. For example the difference
between $kX/n$ and $kX\log(1+h/n)/h$ is
$$
     \frac{kX}{h}\int_0^h \frac{t}{n(n+t)}\,dt ,
$$
which has constant sign and absolute value decreasing from
$O(|k|h/U^2)$. The corrections $-kcN/n$ and
$-kXh/(n(n+h))$ have the same variation bound. The frequencies
obey $|T|\le N^3$, and $h\le B^{d_0}$ for $u<d_0/2$.
With $\theta<d_0$, use (3) and partial summation on each mode.
Summing the coefficient bound $O(1/|k|)$ costs in total
$$
           O(NUK\log(2K)B^{-d_1})
$$
per shift. Thus taking $u<\min(d_0/2,d_1/10,1/100)$ makes the
whole off-diagonal $o(N)$, proving (5). Cauchy–Schwarz in $m$
gives (4) with $d_2=\min(1/200,u/2)$.

## The positive counts

Choose $0<\theta<\min(d_0,d_2/4,1/10)$. For (1) without the
sign condition the main term is $cN\log(b/a)V(Z)^2$, with error
$o(NV(Z)^2)$. This follows from the same elementary Bonferroni
comparison, now excluding the event $p\mid mn$ with probability
$2/p-1/p^2$ under the independent law. Both upper and lower sums
can be taken with orders $K_0+O(1)$.

In the count with $p\mid m$ for some prime of the prescribed band
the main term gains a factor $\log(\beta/\alpha)+o(1)$.
Here are details for the larger modulus. There can be at most one
such $p$. Write $m=pw$, and impose the sieve on $w,n$. Fix a
residue pair for $w,n$ modulo a product $M$ of at most $K_0+1$
primes up to $Z$. Put $D=N/p\ge N^{1-\beta}$. For
$w=r+Mj\asymp D$ the endpoint phases of harmonic number $h$ are
constant translates of
$$
              \frac{hY}{pM(r+Mj)},\qquad Y=X, X-cN .
$$
The derivative of order $l$ has magnitude comparable to
$(hN/M)(M/D)^l$. Take $l>3/(1-\beta)+2$ fixed and
$1\le h\le N^{1/10}$. The derivative is polynomially small
while its product with $(D/M)^l$ is polynomially large. Thus
the derivative test and Erdős–Turán give a discrepancy
$O(D N^{-\delta_2})$ for some $\delta_2(\beta)>0$. This is
uniform for subintervals by using the trivial estimate for sufficiently
short ones. The continuous main term per residue pair is
$cD\log(b/a)/M^2$, with a sum-integral error $N^{o(1)}$.
Summing over residue data costs only $N^{o(1)}$, and
$\sum_p D=(\log(\beta/\alpha)+o(1))N$. This proves the asserted
one-sided count. For a large prime dividing $n$ interchange the two
coordinates. The range of $n$ may be replaced by $(N/b,N/a)$
with a total error $O_{a,b,c}(1)$ before sieving, since the two
boundary slices have bounded length and each point has boundedly
many partners.

In all three counts the sign restriction divides the main term
by two. Use (4) with empty sets for the first count. For a
one-sided restriction use the identity
$\mathbf1_{p\mid m\text{ for some band prime}}=(1-s_{\mathcal P}(m))/2$
on the relevant range, with the corresponding identity on the other
side. The signed errors are $o(NV(Z)^2)$ by Mertens' product theorem
and the choice $2\theta<d_2$. This proves (1). Subtracting from
the total the two counts missing a band prime gives (2).

Even parity in (1) is now a condition on numbers that are already
free of a growing range of prime factors. To use this as it stands
for Erdős 385 one would need the distance to the endpoint to be
less than the least remaining prime factor. Here $Z=o(N^\epsilon)$
for every fixed $\epsilon>0$, while the allowed distance is $cN$.
The proof has not removed this difference of scales.

## Intervals shorter than the square root

One can take $c=(\log N)^{-\gamma}$ for some fixed $\gamma>0$
in (1) and (2). More precisely all preceding absolute errors are
uniform for $0<c\le1$. The amplitude in the log-coordinate transfer
uses a fixed $m$ interval. Its residue comparisons use sawtooth
estimates for the two endpoints separately and an integral multiplied
by $c$. In the second moment the number of shifts and the length of
each partner interval only decrease with $c$. The two endpoint
corrections have the same uniform upper bounds. In the positive
counts, each of the two phase parameters stays comparable to $N^2$
before division by the modulus and by the prescribed prime. Thus
one only needs $2\theta+\gamma<d_2$ for the signed error to be
little-oh of the main term. For example take
$\gamma=d_2/4$ with $\theta$ as above.

Consequently **every** sufficiently large $X$ has both Liouville
signs among integers in
$$
      \left(X-\sqrt X/(\log\sqrt X)^\gamma, X\right)
$$
that are free of primes up to $\exp((\log\sqrt X)^\theta)$ and
have two prime factors in $[X^{3/10},X^{199/400}]$. This is an
existence conclusion because (2) counts representations. Removing
repeated prime factors in the large band costs $O(N^{199/200+o(1)})$
representations as in the preceding note. It still allows a composite
cofactor as large as $X^{2/5}$.
