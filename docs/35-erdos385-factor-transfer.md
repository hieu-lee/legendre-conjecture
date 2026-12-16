# Moving small factors across a product in a strip

The argument here is on paper. It concerns **every** endpoint. It
uses the divisor graph estimate and centering argument from
[OpenAI, *Ordinary two-point correlations of multiplicative functions*, Part II](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026).
The frequency needed below varies with the size of the problem. We
give the uniformity argument separately, since it is important not to
apply a fixed-function conclusion to a changing pair of functions.

## What this gives

Fix $0<a<b$, $c>0$ and $1/2<\alpha<\beta<1$. Let $N=\sqrt X$ and
let $\mathcal P_N,\mathcal Q_N$ be **any** two sets of primes in
$[N^\alpha,N^\beta]$. Put $d(\mathcal P)=\sum_{p\in\mathcal P}1/p$.
Consider the pairs of positive integers
$$
        aN<m<bN,\qquad X-cN<mn<X.                                  \tag{1}
$$
Count pairs such that $m=pu,n=qv$ with $p\in\mathcal P_N$ and
$q\in\mathcal Q_N$. Each factorization is unique for sufficiently
large $N$. For **either** sign $\sigma\in\{1,-1\}$ the number with
$\lambda(uv)=\sigma$ is
$$
   \frac{cN}{2}\log(b/a)\,d(\mathcal P_N)d(\mathcal Q_N)+o(N),        \tag{2}
$$
where $\lambda(n)=(-1)^{\Omega(n)}$ is the Liouville function.
The error is uniform in the two sets. We can require $p\ne q$ at
a cost $o(N)$. There is also an unrestricted cancellation estimate
$$
              \sum_{(m,n)\ \text{in (1)}}\lambda(mn)=o(N).         \tag{3}
$$

In particular, for every $\varepsilon>0$ and every sufficiently large
$X$ there is a product
$$
          X-c\sqrt X < k p q < X,\qquad k\le X^\varepsilon,
$$
with $p,q$ distinct primes greater than $X^{1/2-\varepsilon}$.
We may prescribe either sign of $\lambda(k)$. In fact take all primes
in the band, for which $d(\mathcal P_N)=\log(\beta/\alpha)+o(1)$,
and choose $\alpha>1-\varepsilon$. Then
$k=uv<X/N^{2\alpha}=X^{1-\alpha}$. For repeated primes $p=q$,
the number of possible products in the interval is at most
$\sum_{N^\alpha\le p\le N^\beta}(1+cN/p^2)=O(N^\beta)$.
Each product has $N^{o(1)}$ factorizations. These estimates prove
the claims about distinct primes.

The distinction between (2) and Erdős 385 matters. A cofactor with
positive Liouville sign can have two, four or more prime factors.
Even two small extra factors can destroy the required least-prime-factor
bound. Neither (2) nor (3) gives the result when $k=1$.

### What is checked in Lean

* [The assignment identity](../LegendreConjecture/Erdos385Transfer.lean)
  partitions the full divisor antidiagonal by the assignments of
  primes occurring once, for any invariant weight.
* [The weighted Fourier identity](../LegendreConjecture/Erdos385OrbitEnergy.lean)
  proves the finite product formula used in (7) and its upper bound
  after a cutoff on the number of primes.
* [The parity expansion](../LegendreConjecture/Erdos385Cofactor.lean)
  gives the exact signed counts for the project's strips. It proves
  that at a failed endpoint every selected even cofactor must be a
  composite greater than one. The analytic limits in this note have
  not been checked in Lean.

A [quantitative variant](36-erdos385-sifted-parity.md) permits a growing
sieve cutoff, at the price of a different range of large primes.

## A transfer valid for arbitrary product weights

For a bounded compactly supported test $W$ on the log scale write
$$
       S(W;F)=\frac1N\sum_{X-cN<mn<X} F_N(m,n) W(\log(m/N)).
$$
The summands can depend on $N$ and $X$. Suppose $|F_N|\le1$ and
for every fixed $P$, eventually $F_N$ is unchanged by moving any
prime $p\le P$ that occurs exactly once in $mn$ between $m$ and $n$.
This applies to any bounded function of $mn$, even one selected as
a function of the endpoint. It also applies to arbitrary functions
of the large prime divisors on the two separate sides.

For every fixed $v\in\mathbb R$ and $W\in C_c^\infty(\mathbb R)$,
$$
                 S(W;F)-S(W(\cdot-v);F)=o(1).                     \tag{4}
$$
We require only the stated invariance, with no decorrelation assumption
on $F_N$. In particular the convergence holds in total variation
for the two induced weighted distributions of the integer product.

### The fixed residue calculation

For any fixed modulus $M$ and prescribed pair of residues, and
continuous compactly supported $V$,
$$
 \lim_{N\to\infty}
 \frac1N\sum_{\substack{X-cN<mn<X\\
                   (m,n)\equiv(r,s)\pmod M}} V(\log(m/N))
          =\frac{c}{M^2}\int_{\mathbb R} V(t)\,dt.                \tag{5}
$$
Indeed on any fixed subinterval with $m\asymp N$, count $n$
in its progression. The main term per $m$ is $cN/(mM)$.
The two endpoint sawtooth errors have mean zero by Weyl's criterion.
For each fixed nonzero harmonic their phases in $j$ with $m=r+Mj$
are constant translates of $hY/(M(r+Mj))$ with $Y=X$ or $X-cN$.
Their second derivatives have magnitude comparable to $1/N$, and
the second derivative sum test gives $O(\sqrt N)$. The distinction
between strict and weak endpoints costs $N^{o(1)}$ by the divisor
bound. Approximation by step functions proves (5), also for piecewise
continuous tests. In particular a fixed bounded interval $I$ in log
coordinates gives $cN|I|+o(N)$ unweighted pairs.

### Averaging over the assignments

For a fixed $P$ let $S$ be the set of primes $p\le P$ that occur
to exponent exactly one in $mn$. On removing these primes write
$m=m_0\prod_{p\in A}p$ and $n=n_0\prod_{p\in S\setminus A}p$.
All $2^{|S|}$ assignments have the same product, the same core
$(m_0,n_0)$ and the same weight. Define
$$
 W_S(t)=2^{-|S|}\sum_{A\subseteq S}
       W\left(t+\sum_{p\in A}\log p\right).
$$
On each orbit replace $W(\log(m/N))$ by $W_S(\log(m_0/N))$.
This preserves the sum exactly. Do this also for the translate.
After the triangle inequality apply (5) to the absolute difference.
Membership in $S$ and the assignment for each of its primes are
determined by the two residues modulo $\prod_{p\le P}p^2$. For
each residue pair, the log argument at the core differs from that at
$m$ by a fixed translation, which disappears in the integral. There
are only finitely many such translations before $N$ tends to infinity.
Consequently
$$
 \limsup_{N\to\infty}|S(W;F)-S(W(\cdot-v);F)|
     \le c\,\mathbb E\|W_S-W_S(\cdot-v)\|_1.                       \tag{6}
$$
On the right the primes occur independently with probabilities
$r_p=2(1-1/p)^2/p$. This is just the Chinese remainder theorem,
counting a multiple of $p$ that is not a multiple of $p^2$ on one
side and a nonmultiple on the other. No independence for a growing
modulus was used.

### Why the small primes smooth the distribution

The extra factor $2$ in $r_p$ is essential to this estimate. Take
the Fourier convention $\widehat W(t)=\int W(x)e^{-itx}\,dx$.
The multiplier attached to $p\in S$ is $(1+p^{it})/2$, and hence
$$
 \mathbb E\big[2^{|S|}|\widehat W_S(t)|^2\big]
     =|\widehat W(t)|^2\prod_{p\le P}(1+r_p\cos(t\log p)).
$$
For $L=\log P\ge2$ the product is at most
$C|\zeta(1+1/L+it)|^2$. Indeed take logs, use
$\log(1+u)\le u$ and $r_p=2/p+O(p^{-2})$, and compare with
the absolutely convergent Euler product. The cost of changing the
weights at $p\le P$ is $O(\sum_{p\le P}(\log p)/(pL))=O(1)$,
and $\sum_{p>P}p^{-1-1/L}=O(1)$ by the prime counting upper bound.
For $1<\sigma\le2$,
$$
        |\zeta(\sigma+it)|\ll \log(2+|t|)+1/|t|\qquad(t\ne0)
$$
by summing through $2+|t|$ and comparing the tail with its integral.
The factor $|1-e^{-itv}|^2$ kills the pole in this upper bound.
Plancherel gives, uniformly in $P$,
$$
 \mathbb E\big[2^{|S|}\|W_S-W_S(\cdot-v)\|_2^2\big]\ll_{W,v}1.       \tag{7}
$$

By the harmonic prime sum, $\mathbb E|S|=2\log L+O(1)$ and
$\operatorname{Var}|S|=O(\log L)$. Also
$\mathbb E\sum_{p\in S}\log p=O(L)$. Fix $M_0>1$. Except with
probability $O(1/M_0)+o(1)$ we have $|S|\ge(7/4)\log L$ and
$\sum_{p\in S}\log p\le M_0 L$. On this event the support length
is $O_{W,v}(M_0L)$ and $2^{|S|}\ge L^{(7/4)\log 2}$.
By Cauchy–Schwarz and (7) its contribution to the expected norm
in (6) is
$$
                O_{W,v}(\sqrt{M_0}\,L^{(1-(7/4)\log 2)/2})=o(1).
$$
The complementary event costs at most twice $\|W\|_1$ times
its probability. Letting $P$ tend to infinity, then $M_0$ tend to
infinity proves (4). By (5) smooth approximation extends (4) to a
fixed interval indicator.

In particular we may test (1) by first moving the $m$ range to
$(aN/A,bN/A)$ with **any fixed** $A>1$, taking $N\to\infty$
first. There the interval in $n$ for each $m$ has length of order
$A$. A remaining issue is the possible bias in where those intervals
start. They only sample a fraction of order $1/A$ of the $n$ axis.

## Removing the bias at reciprocal endpoints

Write $e(t)=\exp(2\pi i t)$. For any family of completely multiplicative
signs $g_N:\mathbb N_{>0}\to\{-1,1\}$, any fixed compact positive
interval $J$, fixed integer $h\ge1$ and fixed nonzero integer $k$, we
claim
$$
 \sum_{n/N\in J}g_N(n)g_N(n+h)e(kX/n)=o(N).                        \tag{8}
$$
Uniformity in the signs is useful. We detail how to deduce (8) from
the OpenAI graph proof. No ordinary untwisted two-point estimate is
assumed for arbitrary signs.

### The changing multiplicative twist

For $|T|\asymp N^2$ let $f(n)=g_N(n)n^{iT}$. For every fixed
$C>0$, every fixed Dirichlet character $\chi$, and $Y\asymp N$,
$$
 \inf_{|t|\le C N}\mathbb D(f,\chi n^{it};Y)\longrightarrow\infty,
 \qquad
 \mathbb D(f,b;Y)^2=\sum_{p\le Y}\frac{1-\Re(f(p)\overline{b(p)})}p.  \tag{9}
$$
Indeed by squaring the phases at primes, the sum for $f^2=n^{2iT}$
against $\chi^2 n^{2it}$ is at most four times the original one.
At the finitely many primes dividing the modulus the inequality still
holds. The new sum is
$$
    \log\log Y-\log |L(1+1/\log Y+2i(T-t),\chi^2)|+O(1),
$$
by the same Euler product comparison as above. Conjugation of both
the character and the complex argument does not affect the absolute
value.

For completeness, uniformly for a fixed character $\psi$ and
$|u|\asymp Y^2$, we have $L(1+1/\log Y+iu,\psi)=o(\log Y)$.
Fix $0<\delta<1$. Below $Y^\delta$ take absolute values for a
cost at most $\delta\log Y+O(1)$. Above $Y^4$ split into the fixed
residue classes, compare each sum with its integral and use
$O((1+|u|)Y^{-4})$ for the total comparison error. The integrals
cost $O(1/|u|)$. In between, in each dyadic interval of size $M$
the phase along a fixed progression has derivative of order $j$
of size comparable to $Y^2/M^j$. Take fixed $j>2/\delta+2$.
The [van der Corput derivative estimate](https://arxiv.org/pdf/2407.02094)
saves a fixed power over $M$ in the exponential sum, uniformly in
partial intervals. Indeed $Y^2/M^j$ is polynomially small and
$M^j(Y^2/M^j)$ polynomially large. Equivalently difference $j-2$
times with step sizes adjusted to leave the second derivative
between $M^{-2+\epsilon}$ and $M^{-\epsilon}$, discarding a
polynomially small fraction of unusually small steps. Partial
summation absorbs the real weight. Let $\delta$ decrease to zero.
This proves (9), also for $\overline f$.

### Using the graph proof with varying functions

The following is the exact consequence needed from
[Part II, Sections 10–17](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026).
For fixed $h\ge1$, as $N$ increases,
$$
            \sum_{n\le Y} f(n)\overline{f(n+h)}=o(Y)
                       \quad (Y\asymp N).                           \tag{10}
$$
The statement of Theorem 1.2 concerns fixed functions. Here is the
modification to its proof, including the order of the limits.

* Suppose that a sequence of prefixes $Y_j\asymp N_j$ gives absolute
  normalized bias at least $\gamma>0$. Use the choices of $\tau$ and
  the smooth cutoff from Section 11 for this $\gamma$. The functions
  have modulus one, so the defect (11.1) of that paper is zero.
  At every fixed graph scale $B$ the divisor family, the interval
  $(H,\tau H]$ and its harmonic mass bound in Lemma 11.2 can be chosen
  identically for every $j$. All divisors satisfy the size test on
  the two function values.
* Take $a_d=1$ in (11.7) and (11.8). In the raw sum through $H Y_j$
  the substitution $x=dm$ cancels the factors $f(d)\overline{f(d)}$
  exactly. The vector of functions at scale $N_j$ is held fixed
  during this substitution. Changing the prefix $H Y_j/d$ back
  to $Y_j$ costs at most $(1-1/\tau)Y_j+1$ per divisor before its
  weight. The two cutoff losses are the same as in Lemma 11.3
  because they involve only ordinary residue counts at fixed $B$.
  The proof of (11.9) therefore gives a lower limit of at least
  $c_\gamma L_0/B$ for the absolute raw sum divided by $H Y_j$,
  with $L_0$ the normalizing factor (11.4).
* Proposition 10.1 bounds the centered sum by
  $O(L_0 B^{-1-c_*/2})$ in the same normalization. Its proof in
  Sections 13–17 only tests bounded vectors against a matrix norm.
  More explicitly the exceptional blocks, the edges removed, the
  matrix bound and the weighted norm estimate in Section 17 are
  independent of the two test vectors. They hold on the same prefix
  for all test vectors, including the ones chosen at index $j$.
* For the difference of the two sums use the proof of Proposition
  11.4. In Section 12.1 the expansion at $x=uz$ involves fixed $u$
  for fixed $B$, and the finite-prime exponential twists (12.3).
  Each such twist changes squared distances by at most
  $2\sum_{p\in\mathcal C}1/p$, a constant depending on $B$.
  For (12.7) the new long variable is $H Y_j/u\asymp_B N_j$.
  For fixed $B$ there are finitely many possible short lengths $D$
  there and only characters of modulus at most $(\log D)^5$.
  Thus (9) gives precisely the divergence needed in the
  [Matomäki–Radziwiłł–Tao estimate](https://arxiv.org/abs/1503.05121)
  stated as Theorem 12.2. That finite estimate is uniform in the
  multiplicative function. Section 12.3 concerns the rough shift
  coefficients alone. The Fourier argument in Section 12.4 uses
  (12.7) and bounded coefficients, so the remaining upper limit is
  $O(L_0(B^{-1-10^{-4}}+\lceil C_0\log B\rceil/P_0))$
  with $P_0=\exp(B^{1-10^{-4}})$, exactly as in (11.11).

First take the long-variable limit along the sequence for each
fixed $B$. Then let $B\to\infty$. The two upper bounds together
are $o(L_0/B)$, contradicting the lower bound. This proves (10).

Take $T=-2\pi kX/h$. Uniformly for $n/N\in J$,
$$
    (n/(n+h))^{iT}
       = e(kX/n) e(-khX/(2n^2)) + O_{J,h,k}(N^{-1}).
$$
The second factor is a fixed smooth function of $n/N$. Applying
(10) to subintervals and partial summation proves (8). The quadratic
term in the Taylor expansion cannot simply be discarded.

### One factor and the rounding step

We also need
$$
               \sum_{n/N\in J}g_N(n)e(kX/n)=o(N).                 \tag{11}
$$
Here the elementary Kátai argument suffices. Let $W$ now denote
$\sum_{p\le P}1/p$ for fixed $P$. Replacing $W$ by
$\sum_{p\le P,p\mid n}1$ inside the sum weighted by $W$ costs
$O_J(N\sqrt W)+o_P(N)$ by the Chinese remainder theorem and
Cauchy–Schwarz. On substituting $n=pm$, apply Cauchy–Schwarz in
$m$ after summing over $p$. The diagonal in the squared inner sum
is $O_J(NW)$. Each off-diagonal pair $p\ne q$ gives a sum of
$e(kX(1/p-1/q)/m)$ on an interval of $m\asymp_P N$,
hence $O_{P,J,k}(\sqrt N)$ by the second derivative estimate.
Divide by $W$ and let $P\to\infty$. This also proves (11) with
$X$ replaced by $X-cN$, or one can incorporate the resulting
smooth weight directly.

Consequently for any of $b_n=1,g_N(n),g_N(n+h)$ or
$g_N(n)g_N(n+h)$ and fixed $h\ge1$,
$$
  \sum_{n/N\in J} b_n\left(\mathbf1_{\{-X/n\}<D(n/N)}
                                       -D(n/N)\right)=o(N)       \tag{12}
$$
for continuous $0\le D\le1$. First freeze $D$ on a fine finite
partition, then approximate the interval indicators by trigonometric
polynomials. The transition errors are bounded by the unweighted
Weyl estimate since $|b_n|\le1$. A shift of the argument in (11)
changes the phase by a fixed smooth function of $n/N$ plus $o(1)$.
This proves (12) also for thresholds converging uniformly to $D$.
For $h=0$ the square of the sign is one.

## From a long partner interval back to the original strip

Suppose $f_N,g_N$ are completely multiplicative signs, agreeing at
each fixed prime for all sufficiently large $N$. Suppose each has
a long mean $\mu_f,\mu_g$ in the sense
$$
       \sum_{n\le tN} f_N(n)=\mu_f tN+o_t(N)\quad (t>0)
$$
and similarly for $g_N$. The means may vary with $N$. We prove
$$
 \sum_{(m,n)\ \text{in (1)}} f_N(m)g_N(n)
            = cN\log(b/a)\mu_f\mu_g+o(N).                        \tag{13}
$$
The agreement on each fixed prime permits (4), so take the range
$I=(aN/A,bN/A)$ for $m$, with $A$ large and fixed. Write
$$
      J_t=((X-cN)/t,X/t),\qquad R(n)=g_N(n)-\mu_g.
$$
The essential estimate is
$$
 \sum_{m\in I\cap\mathbb N}\left|\sum_{n\in J_m} R(n)\right|^2
    =\int_I\left|\sum_{n\in J_t} R(n)\right|^2dt + o_A(N).       \tag{14}
$$
Indeed expand the squares into ordered pairs $n,n+h$, taking $h\ge0$
with multiplicity two for $h>0$. There are only $O_{a,c}(A)$ possible
shifts. The real $t$ interval at a pair is the intersection of $I$ with
$$
                    ((X-cN)/n,X/(n+h)).
$$
At the two boundaries of $I$ only $O_A(1)$ integers $n$ can produce
partial intersections. On the interior take the positive part of
the length
$$
           \frac{cN}{n}-\frac{hX}{n(n+h)}.
$$
For $n\asymp AN$ it is less than one when $A$ is sufficiently large.
It tends uniformly, in $z=n/N$ on the fixed compact range in use,
to $(c/z-h/z^2)_+$. Up to endpoint equalities the count of integers
in the interval is the test in (12), with phase
$-(X-cN)/n$ in place of $-X/n$. The shift $cN/n=c/z$ is smooth
and (12) is unchanged by such a shift of the fractional part.
Endpoint equalities cost $o_A(N)$ by the divisor bound or Weyl's
criterion. Expanding $R(n)R(n+h)$ into the four allowed weights
therefore proves (14).

The integral in (14) is $o(AN)$ in the successive limits $N\to\infty$,
then $A\to\infty$. To see this set $y=X/t$. Now $AN/b<y<AN/a$,
$|dt/dy|\ll A^{-2}$ and $J_t=(y-cy/N,y)$. We use
[Matomäki–Radziwiłł, Theorem 1](https://arxiv.org/pdf/1501.04585#page=1).
For a fixed length $H$ increasing after the long-variable limit,
this gives
$$
 \lim_{H\to\infty}\limsup_{N\to\infty}
 \frac1{YH^2}\int_Y^{2Y}
       \left|\sum_{y-H<n<y}R(n)\right|^2dy=0,
$$
where $Y$ is a fixed multiple of $N$ for each $H$. The comparison
mean on $[Y,2Y]$ equals $\mu_g+o(1)$ by the long-mean assumption,
and both the functions and normalized averages are bounded.
The theorem is uniform in the real multiplicative signs. Its
exceptional proportion and error for fixed tolerance are independent
of the fixed multiple in the inner limit. To allow the varying length
$cy/N$, round it to a grid of spacing $\xi A$ for fixed small
$\xi>0$. Only $O_{a,b,c}(1/\xi)$ lengths are needed, each
comparable to $A$. The rounding costs $O(1+\xi A)$ in each sum.
A bounded number of dyadic intervals covers the $y$ range.
Let $N$, then $A$ tend to infinity and finally $\xi$ tend to zero.
This proves the claimed integral estimate.

Cauchy–Schwarz in $m$ now bounds the contribution of $R$ divided
by $N$ by a quantity tending to zero in these successive limits,
since there are $O(N/A)$ choices for $m$. For the remaining term,
$$
 \sum_{m\in I\cap\mathbb N} f_N(m)\#(J_m\cap\mathbb N)
     =\sum_{m\in I\cap\mathbb N} f_N(m)\frac{cN}{m}+o_A(N)
     =cN\log(b/a)\mu_f+o_A(N).
$$
For the first equality use the two endpoint sawtooth functions,
(11) and trigonometric approximation with the unweighted Weyl
estimate for transition errors. The second follows by partial
summation or fixed step-function approximation. This proves (13).
In particular the argument did not apply the almost-all theorem
directly to a sample of density tending to zero. Equation (14)
first removes the sampling bias at each fixed $A$.

## Specializing the signs

For a prime set $\mathcal P_N$ in the specified band let $s_P$
be the completely multiplicative sign equal to $-1$ at the primes
of $\mathcal P_N$ and $+1$ at all others. On any fixed compact
positive multiple range of $N$, $(1-s_P(n))/2$ is exactly the
indicator of a prime factor in $\mathcal P_N$, since two factors
in the band already have product greater than the upper endpoint.
The mean of $s_P$ is $1-2d(\mathcal P_N)$, up to $o(1)$, since the
total cost of the floor errors up to $tN$ is $O(N^\beta)$.
The mean of $\lambda s_P$ is zero up to $o(1)$. Indeed,
$$
 \sum_{n\le tN}\lambda(n)s_P(n)
   =\sum_{n\le tN}\lambda(n)
       +2\sum_{p\in\mathcal P_N}\sum_{u\le tN/p}\lambda(u).
$$
Apply the prime number theorem in its Liouville form. The inner
cutoffs tend to infinity uniformly and $d(\mathcal P_N)=O(1)$.
The same facts hold for $s_Q$.

Apply (13) to the expansion of $(1-s_P(m))(1-s_Q(n))/4$, then to
the same expansion multiplied by $\lambda(m)\lambda(n)$. In the
first expansion both signs are eventually $+1$ at each fixed
prime, and in the second they are eventually $-1$ there. The two
main terms are $cN\log(b/a)d(\mathcal P_N)d(\mathcal Q_N)$ and
zero, respectively. On the selected set $\lambda(mn)=\lambda(uv)$.
Adding and subtracting gives (2). Taking both functions equal to
$\lambda$ gives (3). Arbitrary choices of the two prime sets along
a sequence of endpoints were allowed, which gives the stated
uniformity.

The small-prime transfer (4) has an important limit. A product of
two primes greater than $P$ has an orbit of size one. The averaged
transfer error is $o(N)$, while the expected number of prime pairs
is only of order $N/\log^2 N$. A relative estimate for those orbits
does not follow from the argument.
