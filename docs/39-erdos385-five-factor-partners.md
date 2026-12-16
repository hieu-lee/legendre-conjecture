# A prime and a five-factor partner at every endpoint

Fix $0\le c<1$ and put $\delta=(1-c)/100$. There exists an absolute
$\sigma>0$ such that for every sufficiently large integer $X$, with
$N=\sqrt X$ and $H=N^{1-\sigma}$, there are
$\gg_c H/\log^2 N$ distinct primes $p$ with
$$
 (1-2\delta)N<p\le(1-\delta)N,\quad q=\lfloor X/p\rfloor,\quad
 X-H<pq<X,\qquad
 q\ \text{squarefree},\quad P^-(q)\ge N^{1/20},\quad \Omega(q)\le5.       \tag{1}
$$
Here $\Omega$ counts prime factors with multiplicity. In particular
$p<q$, and the prime and its partner both lie within $3\delta N$ of $N$.
All pairs satisfy $pq+p>X+c\sqrt X$. If $q$ is prime this gives the
desired gain. The proof below gives (1) for **every endpoint** and
reduces the search for such a prime partner to three divisor counts.
The $O_c(1)$ bound on exceptional square cells still requires a lower
bound on the resulting prime count.

The [previous six-factor calculation](07-prime-factors-in-the-square-strip.md)
used a single distribution level for the cofactor. The improvement is
to sum over a marked prime divisor **before** estimating the sieve error.
This leaves two independently weighted factors of the modulus. We can
then group either factor with a variable from Vaughan's identity.

The analytic estimates below are on paper. The [Lean module](../LegendreConjecture/Erdos385Five.lean)
verifies the exponent choices, the strict numerical inequality, the
finite weighted extraction and the prime count. No RH input is used in
this argument.

## Separate weights for the two factors of the modulus

Let $A=X-H$, $B=X-1$, $J=((1-2\delta)N,(1-\delta)N]$. Put
$$
 a_m=\sum_{\substack{p\in J\ \mathrm{prime}\\ A<pm\le B}}\log p,\qquad
 Y=(B-A)\sum_{p\in J\ \mathrm{prime}}\frac{\log p}{p},\qquad
 R_d=\sum_{d\mid m}a_m-Y/d ,
$$
where the last sum runs over positive multiples of $d$.
By the prime number theorem $Y\sim H\log((1-\delta)/(1-2\delta))$.
For $0\le g<1/5$ the available level for the second modulus is determined by
$$
 J_*(g)=
 \begin{cases}
  3/20&g\le 2/25,\\
  (1-5g)/4&2/25\le g\le1/9,\\
  (1-4g)/5&1/9\le g\le2/13,\\
  (1-5g)/3&2/13\le g<1/5.
 \end{cases}
$$

For any fixed compact subset of
$0\le g<1/5,\ 0\le j<J_*(g)$, there is a $\rho>0$ such that
$$
 \left|\sum_{\ell\asymp N^g,\ d\asymp N^j}
        u_\ell v_d R_{\ell d}\right|\ll_c N^{1-\rho},                \tag{2}
$$
uniformly for $|u_\ell|,|v_d|\le1$. Either range may be restricted
to a subinterval. We may use $d=1$ alone, giving absolute distribution
through any fixed level below $N^{1/5}$ by choosing signs. The exponent
$\rho$ depends on the compact set. The choice of $\sigma$ in (1) comes
after fixing finitely many ranges and their power savings. All implicit
constants in (2) may also depend on that compact set.

### Proof of (2)

Write $t=g+j<1/4$. Replacing the prime weight in the discrepancy by
$\Lambda$ costs $O(N^{1/2+t+o(1)})$, since a floor difference minus
its expected length is bounded, and there are $O(\sqrt N\log N)$ proper
prime powers in the range. At the two floor endpoints $A/(\ell d m)$
and $B/(\ell d m)$ use [Vaaler's trigonometric polynomials](https://doi.org/10.1090/S0273-0979-1985-15349-2)
of order $K=\lfloor N^{t+\epsilon}\rfloor$, with $\epsilon>0$ small.
Their error majorants have Fourier coefficients $O(1/K)$ including
the constant term, whose total cost is $O(N^{1-\epsilon+o(1)})$.
Here use absolute values of $u_\ell,v_d$ and the nonnegativity of $\Lambda$.
The principal difference at a positive frequency $h$ has the factor
$$
 \frac{e(hB/(\ell d m))-e(hA/(\ell d m))}{h}
     =\frac{2\pi i}{\ell d m}\int_A^B e(hy/(\ell d m))\,dy ,
 \qquad e(x)=\exp(2\pi i x).
$$
Its multiplier after integration is $O(N^{-t})$ in absolute mass
and all factors outside the phase separate. Negative frequencies
are handled by conjugation. It suffices to save a fixed power over
$N^{1+t}$ in
$$
 \sum_{\substack{h\asymp N^w,\ \ell\asymp N^g\\ d\asymp N^j,\ m\in J}}
     b_h u_\ell v_d\Lambda(m)e(hy/(\ell d m)),
 \qquad 0\le w\le t+\epsilon,\quad A\le y\le B,                     \tag{3}
$$
where $|b_h|\le1$. Smooth factors such as $N/m$
are permitted by partial summation.

Use [Vaughan's identity](https://personal.science.psu.edu/rcv4/publications.html)
with both cutoffs $\lfloor N^{1/3}\rfloor$. For clarity, if $\mu_0$
and $\Lambda_0$ are the respective truncations of $\mu$ and $\Lambda$,
then
$$
 \Lambda=\Lambda_0+\mu_0*\log-\mu_0*\Lambda_0*1+
              (\mu-\mu_0)*((\Lambda-\Lambda_0)*1).
$$
The last term has two factors above the cutoff with divisor-bounded
coefficients. In the preceding two terms the short factor has size at
most $N^{2/3}$, with the other coefficient one or a logarithm.
The term $\Lambda_0$ is empty here. Split $m=uv$ dyadically and let
$z\le1/2$ denote the exponent of the smaller factor, up to $o(1)$.
When grouping variables, the restriction $uv\in J$ can be separated
at a logarithmic cost by taking half-integral endpoints for the integer
product and using truncated Perron inversion on $\Re s=1/\log N$
up to height $N^{10}$. On the dyadic boxes meeting $J$, the log
distance from each boundary is $\gg 1/N$, so the truncation error
is $O(N^{-8})$ per summand.

The four possible exponents of the smaller factor after attaching
neither, either, or both modulus variables are
$$
                    z,\quad z+g,\quad z+j,\quad z+t.
$$
Their successive gaps in sorted order are
$\min(g,j), |g-j|, \min(g,j)$. The displayed choices of $J_*$ make
all three gaps strictly smaller than $1-4t$. If $z>t$, then
$z+t>2t$ and $z\le1/2<1-2t$. Hence one of the four exponents $u_0$
lies strictly between $2t$ and $1-2t$. If $z\le t$ then $z<1/3$ and
$z+t<1/2$, so we can use the short-factor estimate below.
[Lean grouping proof](../LegendreConjecture/Erdos385Five.lean#L48)

For $2t<u_0<1-2t$ use [Robert and Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2).
The standalone variable has length $N^{u_0}$, the remaining denominator
factors multiply to a variable of length $N^{1+t-u_0}$, and the third
variable is $h$. All grouped coefficients are $N^{o(1)}$ by the divisor
bound. Independent coefficients of $\ell$ and $d$ allow this separation.
The monomial exponents are $1,-1,-1$ with phase parameter
$\asymp N^{1+w-t}$. Relative to $N^{1+t+w+o(1)}$ the four terms are
$$
 N^{-(u_0+2t)/4},\quad N^{-(1+t+w-u_0)/4},\quad
 N^{-u_0/2},\quad N^{-(1+w-t)/2}.
$$
Each saves strictly more than $N^{-w}$ when $w\le t$.
[Lean exponent check](../LegendreConjecture/Erdos385Five.lean#L79)

In the case $z<1/3,\ z+t<1/2$ the larger variable of length
$V\asymp N^{1-z}$ has weight one or a logarithm. Retain the original
interval restriction on it. The second derivative test with
$F\asymp N^{1+w-t}$, second derivative $\asymp F/V^2$, costs
$O((\sqrt F+V/\sqrt F)\log N)$ by partial summation. Including the
other variables gives the exponents
$$
 w+t+z+(1+w-t)/2,\qquad w+t+1-(1+w-t)/2 .
$$
At $w=t$ both are strictly below $1+t$, and they only decrease with
$w$. These alternatives are open conditions covering a compact set
of exponents for $0\le w\le t$. Thus the maximum available saving has
a positive minimum, persisting for $w\le t+\epsilon$ with sufficiently
small fixed $\epsilon$ and under the dyadic $o(1)$ changes in exponents.
This proves (2), uniformly also when $H$ is shorter than $N$.

## The weighted lower bound

Take $a=1/20$, $z=N^a$, $y=N^b$ with $b<1/5$ close to $1/5$, and
$\eta$ positive and slightly less than $6-1/b$. Use the weight
$$
 W(m)=\eta-\sum_{\substack{z\le\ell<y\\ \ell\mid m,\ \ell\ {\rm prime}}}
             \left(1-\frac{\log\ell}{\log y}\right)
$$
on $m$ with no prime divisor below $z$. Sum $a_m W(m)$.
Use the dimension-one [Rosser–Iwaniec sieve, Lemma 2](https://users.utu.fi/ksmato/wp-content/uploads/sites/1432/2025/04/Goldbach_k2pl2p1.pdf#page=3)
with density $1/d$. The dimension hypothesis follows from Mertens'
product formula. The [linear functions](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf) used are
$f(s)=2e^\gamma\log(s-1)/s$ on $2<s\le4$ and
$F(s)=2e^\gamma/s$ on $1\le s\le3$.

For the positive term take lower level $N^{d_0}$ with $d_0<1/5$
close to $1/5$. By (2) with $d=1$ the resulting main term is
$$
        \left(\frac{\eta}{d_0}\log(d_0/a-1)+o(1)\right)
                \frac{2Y}{\log N}.
$$
For the negative terms partition $[a,b]$ into finitely many intervals
$I$ and choose $0<j_I<\min_{g\in I}J_*(g)$ using closed intervals
for the minima. In each interval use the single nonnegative sequence
$$
 b_m^{(I)}=\sum_{\substack{\ell\ {\rm prime}\\ \log\ell/\log N\in I\\z\le\ell<y}}
                 (1-\log\ell/\log y)\,a_{\ell m},
$$
assigning each boundary prime to just one interval. Sifting $m$ at
$z$ is equivalent to sifting $\ell m$. Its density is again $1/d$,
with main mass $Y\sum_\ell (1-\log\ell/\log y)/\ell$. The required
remainder sum through $N^{j_I}$ is
$$
  \sum_{d\le N^{j_I}}\left|\sum_\ell
                 (1-\log\ell/\log y)\,R_{\ell d}\right| .
$$
Choose $v_d$ to be the sign of the inner sum. Estimate (2) now applies
after dyadic splitting. Use the upper sieve at level $N^{j_I}$.
If $j_I<a$, relaxing the sifting limit to $N^{j_I}$ gives the same
upper constant. As $j_I/a\le3$, the upper main term for this interval,
in units of $2Y/\log N$, is
$$
                     \frac1{j_I}\int_I(1-g/b)\frac{dg}{g}+o(1)
$$
by the prime harmonic sum.

At fixed $b$ take a fine partition and approximate $J_*$ strictly
from below. Then let $b,d_0$ tend to $1/5$ from below and $\eta$ to
one. The upper integrals converge by domination by the limiting
integrable function. Their limiting total is
$$
 \int_{1/20}^{1/5}\frac{1-5g}{gJ_*(g)}\,dg
  =\frac{20}3\log(8/5)-1+4\log(25/18)
    +5\log(18/13)+\frac54\log(9/13)+3\log(13/10).
$$
The limiting lower term is $5\log3$. Its excess over the upper total
is greater than $9/100$, as [verified in Lean](../LegendreConjecture/Erdos385Five.lean#L88).
Fix the parameters and finite partition with a positive margin before
letting $N$ grow. All the resulting error estimates (2) then have a
common positive exponent $\rho$. Take $0<\sigma<\min(\rho,1/20)$.
This makes all errors $o(Y/\log N)$ for every fixed $\delta>0$.

An $m$ has at most one partner since $m\asymp N$ and $H=o(N)$.
The positive weight lost on nonsquarefree sifted $m$ is
$O((N/z+\sqrt N)\log N)$ by summing $O(N/\ell^2+1)$ over possible
square divisors $\ell^2$ with $\ell\ge z$. On the remaining terms
the sum subtracted in $W$ is at least $\Omega(m)-\log m/\log y$.
Since $m\le(1+3\delta)N$ for large $N$, positivity implies
$\Omega(m)<\eta+1/b+o(1)<6$. Since $\eta<1$, each positive term contributes at most
$\log N$. A prime $p$ also has at most one partner, and $0<X-pm<p$
implies $m=\lfloor X/p\rfloor$. This proves (1).
[Lean extraction](../LegendreConjecture/Erdos385Five.lean#L107)

## Exact extraction of the prime pairs

On the retained set take the divisor coordinates of the
[shared test](../LegendreConjecture/Erdos385Shared.lean).
For the squarefree partner $q$, let $D_j(q)$ count its **proper**
divisors with $j$ prime factors. Each such divisor is at most
$(1+3\delta)N^{19/20}$ since its complement is at least $z$.
The prime indicator on this whole set satisfies
$$
        30\,{\bf1}_{q\ {\rm prime}} = 30-15D_1(q)+5D_2(q)-D_4(q).
$$
Indeed, writing $k=\Omega(q)$, one has $D_j=\binom kj$ for $j<k$
and zero otherwise. Substitution proves the identity through $k=6$.
In fact one can use
the expression on **any** integer partner $q>1$ by counting subsets of
prime-factor positions with multiplicities. It is always at most
$30\,{\bf1}_{q\ {\rm prime}}$. For $k\ge6$ it is precisely
$$
                -(k+8)(k-3)(k-5)(k-6)/24 .
$$
[Lean proof of the lower bound](../LegendreConjecture/Erdos385Five.lean#L187)
The identity is a short version of the
[proper-subset construction](../LegendreConjecture/Erdos385DivisorSupport.lean#L162).
[Lean checks the exact total and the gain implication](../LegendreConjecture/Erdos385Five.lean#L150).

In particular let $M$ be the number of retained pairs, and $S_j$ the
sum of $D_j$ on them. The inequality
$$
                   15S_1+S_4<30M+5S_2
$$
suffices for the fixed-$c$ gain. The supply theorem gives a positive
lower bound on $M$ at every endpoint. If the strict inequality fails at only $O_c(T)$
integer endpoints
in $[T^2-r,4T^2)$ at margin $\lfloor\sqrt m\rfloor-r$, where
$r=\lfloor (1-c)T/4\rfloor$, the
[backward count](../LegendreConjecture/Erdos385Shared.lean#L256)
gives the requested bounded number of exceptional cells. Here one uses
(1) at a slightly larger fixed gain coefficient, for example
$1-(1-c)/16$, which dominates this margin for large $T$.
Controlling the three signed sums to this precision remains open.

## Determinant form of the transfer

An alternative sufficient condition uses the same quotient data shared
across all endpoints. For a candidate prime $p$ at endpoint $m$ satisfying
$p^2<m$ and $0<m\bmod p<p-h$, let $B$ consist of the primes $r<p$
dividing $\lfloor m/p\rfloor$. For an integer $b>1$ assign the entry
$$
           \sum_{S\subseteq B}(b-1)^{|S|}=b^{|B|}.
$$
Other labels, including zero, have entry $b$. The column at $m$ contains
one exactly when there is a witness at margin $h$. For a prime modulus
$b$ with $2^b\ge8T$, [one set of proper-subset coefficients](../LegendreConjecture/Erdos385Shared.lean#L348)
computes all eligible entries modulo $b$ on the block. The construction
solves the triangular equations
$\sum_{j<k}\binom{k}{j}f_j={\bf1}_{k=1}$ for $1\le k<b$.
The final coefficient in the $k$th equation has multiplier $k$, invertible
modulo $b$.

For each column form arbitrary integral linear combinations of its
entries to obtain a square matrix $A$. Allow the further correction
$A-UV$ through $s$ shared coordinates. If there are $D$ missed endpoints,
$b^D$ divides $b^s\det(A-UV)$. To see this, adjoin $U$ at top right
and $(V,I_s)$ as the bottom rows. Multiply those rows by $b$ and
take a factor $b$ out of every missed column.
With $h(m)=\lfloor\sqrt m\rfloor-r$ and $r$ as above,
a nonzero determinant of magnitude at most $b^K$ with $K+s\le CT$
would therefore imply
$$
                    \#\{\text{bad cells}\}\le 8C/(1-c).
$$
[Lean implication, including the rounding constants](../LegendreConjecture/Erdos385Shared.lean#L309)
The determinant and its size bound are explicit hypotheses.
