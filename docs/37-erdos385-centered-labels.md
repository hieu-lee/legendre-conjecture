# A small cofactor with no small prime factors

This paper argument combines the [large-prime labels](35-erdos385-factor-transfer.md)
with the [growing sieve cutoff](36-erdos385-sifted-parity.md).
The additional step is to subtract the mean of the large-prime
indicator *within the sifted set* before applying the divisor graph.
The resulting function is not multiplicative. It still has the
dilation property used by the graph.

For sufficiently small absolute constants $\theta,\gamma,\kappa>0$
put $N=\sqrt X$, $B=\log N$,
$$
   Z=\exp(B^\theta),\quad V=\prod_{p\le Z}(1-1/p),\quad
   \Delta=B^{-\kappa},\quad H=N B^{-\gamma}.
$$
Then for each sufficiently large $X$ and each prescribed
$\sigma\in\{-1,1\}$ there exist **distinct** primes $p,q$ and a
positive integer $k$ with
$$
 \begin{gathered}
    X-H<kpq<X,\qquad N^{1-\Delta}\le p,q\le N,\\
    k<X^\Delta,\qquad \lambda(k)=\sigma,\qquad
    r\mid k,\ r\text{ prime}\ \Longrightarrow\ r>Z.                \tag{1}
 \end{gathered}
$$
In particular the conclusion with positive sign permits $k=1$ or
a cofactor larger than $Z^2$. The argument does not yet force $k=1$.

We show a uniform estimate. Fix $0<a<b$. Take arbitrary sets
$\mathcal P,\mathcal Q$ of primes in $[N^{3/4},4N]$, write
$d_P=\sum_{p\in\mathcal P}1/p$ and similarly $d_Q$, and allow
$0<H\le N$. For each sign, count representations
$$
 aN<m<bN,\quad X-H<mn<X,\quad m=pu,\quad n=qv,
 \quad p\in\mathcal P,\quad q\in\mathcal Q,
$$
with $R_Z(mn)=1$ and $\lambda(uv)=\sigma$, using the notation
$R_Z(t)=\mathbf1_{r\nmid t\text{ for all primes }r\le Z}$.
For some **absolute** $d>0$, and all sufficiently small $\theta$,
the count is
$$
     \frac12 H\log(b/a)V^2 d_P d_Q+O_{a,b}(NB^{-d}).               \tag{2}
$$
The error is absolute, which matters if the prime bands are very thin.
Neither the endpoints nor the prime sets are averaged.

## The function used at one endpoint of the graph

For the moment restrict all upper prime endpoints to $N\exp(-\sqrt B)$.
Put $s_P(p)=-1$ at primes in $\mathcal P$ and $+1$ at all other primes,
extending by complete multiplicativity. Use
$$
      F_P(n)=R_Z(n)\left(\frac{1-s_P(n)}2-d_P\right).              \tag{3}
$$
The fraction is the large-prime indicator in the ranges used below,
since these are all $N^{1+o(1)}$ and at most one such prime can
divide an integer there, counting multiplicities. In particular
$|F_P|\le1$ for large $N$ by $d_P\le\log(4/3)+o(1)$.
The function is a linear combination of the two real completely
multiplicative functions $R_Z$ and $R_Zs_P$.

We retain the parameters and estimates of the
[preceding graph argument](36-erdos385-sifted-parity.md#a-logarithmic-estimate-using-the-divisor-graph).
In particular the graph parameter $L=(\log Y)^{1/A}$ with $A\ge1000$
may be taken with $A$ as large as needed before choosing $W$.
For every graph multiplier $d'$ used in the full and partial
centering terms we have
$$
              F_P(d'n)=F_P(n)\quad(n\ge1).                         \tag{4}
$$
Indeed its primes are above $\exp(B^{d_0})\ge Z$ and below
$\exp(L)<N^{3/4}$. Thus the product of $F_P(n)n^{iT}$ with its
conjugate at a second argument is unchanged by simultaneously
multiplying both arguments by $d'$. This is the only multiplicative
identity needed in the algebra of the graph and the partial-centering
substitutions. The short exponential sums of this new function must
be checked afresh.

We use two elementary properties of the long averages. Uniformly for
$|\log(Y'/N)|\le 300L+10\log B$ and every fixed $C>0$,
$$
  \frac1{Y'}\sum_{Y'<n\le2Y'} F_P(n)\ll_C B^{-C}.                \tag{5}
$$
To see this, count the rough integers, then for each prescribed $p$
count rough multiples $pm$. In the second count $m\asymp Y'/p$
with $Y'/p\ge\exp(\sqrt B/2)$ for large $N$. On both ranges
inclusion–exclusion through orders $\lceil B^{1/10}\rceil+O(1)$
gives density $V+O_C(B^{-C})$. The floor errors are at most
$\exp(O(B^{1/10+\theta}))$, and the independent-model tail is
bounded by $(C'\log B)^j/j!$ at the truncation order $j$. Sum
with weights $1/p$ to get (5). Also, for $q\le L$,
both component functions vanish on nonunits modulo $q$ and
multiplication by the principal character leaves them unchanged.

## Uniform short Fourier bound

At each long variable $Y'$ required in (4.6) of
[OpenAI, *Ordinary two-point correlations*, Part I](https://github.com/openai/math/tree/main/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026)
and $\frac12\exp(L^{0.995})\le D\le\exp(2L)$, we claim
$$
 \sup_\alpha\frac1{DY'}\int_0^{Y'}
     \left|\sum_{x<n\le x+D}F_P(n)n^{iT} e(\alpha n)\right|dx
                           \ll L^{-1/5},                           \tag{6}
$$
where $T=0$ or $N^{3/2}\le|T|\le N^3$. The long variables of that
argument are within $\exp(\pm(110L+3\log B))$ of $N$. The margin
in (5) allows the dyadic subdivisions below.

The centering idea here is related to
[OpenAI, *The joint Dickman law for consecutive integers*, Section 2](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026).
We need a rate and a growing sieve, so we supply the details.

### Character estimates

For a fixed choice $b=R_Z$ or $R_Zs_P$, a character $\chi$ of
modulus $q\le L$, and $Y''$ in the range of (5), let
$$
 M=\inf_{|t|\le Y''}\sum_{p\le Y''}
     \frac{1-\Re(b(p)\chi(p)p^{i(T-t)})}{p}.
$$
If $\chi$ is nonprincipal or $|T|\ge N^{3/2}$ then
$M\ge(1/5)\log\log N$ for large $N$. Here is a direct verification.
Changing $b(p)$ to one costs at most $\log\log Z+O(1)$ by the bound
on the reciprocal mass of $\mathcal P$. For $s=1+1/\log Y''+i(t-T)$,
the real prime sum with $b$ removed is
$\log|L(s,\chi)|+O(1)$ by the Euler product comparison.
For $|t-T|\le 2N^3$ in the cases under consideration,
$$
                    |L(s,\chi)|\ll \log(2q)+B^{2/3}.
$$
In fact on the line of real part one and at heights at least
three, [Ford, Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/zetabd.pdf#page=1)
bounds the Hurwitz zeta function after removing its initial term
by $O(\log^{2/3}|t-T|)$ uniformly in the residue fraction.
Summing the initial terms costs $O(\log(2q))$. At small heights
for a nonprincipal character use partial summation after $q$ and
the vanishing complete period sum. The same bounds hold just to the
right of the line. For example multiply $L(w,\chi)$ by
$\exp((w-s)^2)$ and use the maximum principle in $1\le\Re w\le2$,
also multiplying by $(w-1)/w$ for the principal character. This last
factor is bounded below at $s$ when $|T|\ge N^{3/2}$. Horizontal
sides tend to zero by elementary polynomial growth from summing
the Dirichlet series through $q(2+|\Im w|)^2$ and comparing the
remaining progressions to integrals. Subtracting from the harmonic
prime sum proves the claimed distance bound for $\theta<1/10$.

### Near a rational frequency

Take $Q=\lfloor D/L^{10}\rfloor$, and choose coprime $a',q$ with
$1\le q\le Q$, $|\alpha-a'/q|\le1/(qQ)$. Suppose $q\le L^{3/5}$.
Partition the interval of length $D$ into intervals of length
$D'=\lfloor D/L^{15}\rfloor$ with one leftover. Freezing the residual
phase on each interval costs $O(L^{-5})$ after normalization. The
remaining rational phase on units is a linear combination of characters
modulo $q$ with sum of absolute coefficients at most $\sqrt q$
by Parseval. The nonunits contribute nothing.

For the nonprincipal characters or the large twists, use the complex
short-interval mean square estimate of
[Matomäki–Radziwiłł–Tao, Theorem A.1](https://arxiv.org/pdf/1503.05121),
in the revised form also stated as Theorem 2.5 in the joint Dickman
paper. On each dyadic long interval its normalized mean square for
$b\chi n^{iT}$ is bounded by a constant times
$$
 (1+M)e^{-M}
       +(\log\log D'/\log D')^2+(\log Y'')^{-1/50}.
$$
By the preceding estimate the mean absolute value is $O(L^{-0.9})$.
For $T=0$ and the principal character apply the real theorem of
[Matomäki–Radziwiłł, Theorem 1](https://arxiv.org/pdf/1501.04585#page=1)
to the two terms in (3) and then use (5) for their linear combination.
Taking tolerance $L^{-4/5}$ gives mean absolute value $O(L^{-4/5})$:
the exponent of $D'$ in its exceptional fraction is at least a
constant times $L^{-4/5}$ and $\log D'\gg L^{0.995}$. These applications
can discard origins smaller than $Y'/L^2$ and cover the rest by dyadic
intervals with total length $O(Y')$, even with the short translations
arising in the partition. The loss $\sqrt q\le L^{3/10}$ is acceptable.

### Away from the small denominators

Now suppose $L^{3/5}<q\le Q$. We include a proof independent of
the pretentious distance for this case. Work with either of the
completely multiplicative terms $b(n)n^{iT}=v(n)$ in (3). We may
restrict $n$ to $[1,Y']$ at a normalized cost $O(D/Y')$. Use the
prime set
$$
        \mathcal R=\{p:L^{20}<p\le \exp(L^{4/5})\},\qquad
        j(n)=\#\{p\in\mathcal R:p\mid n\}.
$$
Integers with $j(n)=0$ have density $O(L^{-4/5}\log L)$
by the prime product estimate and the same elementary truncated
sieve as in (5). This bounds their cost also in the averaged short
sums, by exchanging the integral and the sum after taking absolute
values. Split the rest by $n=pm$ with $p\in\mathcal R$, giving each
occurrence weight $1/j(n)$. Replacing $j(pm)$ by $1+j(m)$ costs
$O(\sum_{p>L^{20}}p^{-2})$ after normalization, since the change
is confined to $p\mid m$.

Dualize the integral of the absolute value by $|\omega(x)|\le1$
on $[0,Y']$ and put
$$
     J(u)=\frac1D\int_0^{Y'}\omega(x)\mathbf1_{x<u\le x+D}\,dx .
$$
Then $|J|\le1$ and $J$ is $2/D$-Lipschitz. For a dyadic prime
block $p\asymp P$ inside $\mathcal R$ the sum to estimate is
$$
 \frac1{Y'}\sum_{m\le Y'/P}\frac{v(m)}{1+j(m)}
   \sum_{p\asymp P,\ pm\le Y'}v(p)e(\alpha pm)J(pm).
$$
By Cauchy–Schwarz in $m$ and partial summation, its square is
bounded by a constant times
$$
  \frac1{P^2}\sum_{p,p'\asymp P}
    \min\left(1,\frac{P}{D\|\alpha(p-p')\|_{\mathbb R/\mathbb Z}}\right).
                                                                    \tag{7}
$$
Indeed the variation of $J(pm)\overline{J(p'm)}$ on the common
$m$ range is $O(Y'/D)$ and the geometric sum is at most the
reciprocal distance, or we take the trivial length $Y'/P$.

For $1\le l\le2P$ there are
$O(P(\log\log P)^C/\log^2 P)$ pairs of primes in this box
with difference $l$, for an absolute $C$. To see this, sieve the
forms $m,m+l$ by primes below
$P^{1/(10j_0)}$, with $j_0=2\lceil100\log\log P\rceil$.
For odd $l$ there are no pairs for large $P$. For even $l$ use
the upper Bonferroni sum to order $j_0$. Its modulus errors are
$O(P^{1/10+o(1)})$, since each squarefree modulus has at most
$2^{j_0}$ forbidden simultaneous classes in an intersection.
The independent-model error is bounded by the next elementary
symmetric sum and is $O((\log P)^{-10})$. The product is
$O((\log\log P)^2/\log^2 P)$ times
$\prod_{p\mid l,p>2}(1+1/(p-2))$. This last product is
$O(\log\log P)$ by first taking primes up to $\log P$ and bounding
the number of remaining prime divisors by $O(\log P/\log\log P)$.

Partition the positive differences into intervals of at most
$\lfloor q/2\rfloor$ consecutive integers. The fractional parts
of $\alpha l$ are $1/(2q)$ separated in each interval, by the
rational approximation. Summing inverse distances in each interval
gives
$$
 \sum_{1\le l\le2P}
    \min\left(1,\frac{P}{D\|\alpha l\|_{\mathbb R/\mathbb Z}}\right)
       \ll (P/q+1)(1+(Pq/D)\log(2q)).
$$
Thus (7) is at most
$$
  O\left(P^{-1}+\frac{(\log\log P)^C}{\log^2P}
       \left(\frac1q+\frac1P+\frac{(P+q)\log(2q)}D\right)\right).
$$
The parentheses are $O(L^{-3/5})$. Taking square roots and summing
over dyadic $P$ loses at most a fixed power of $\log L$ on the
second term, by the factor $1/\log P$. This proves (6).

## From short averages to pairs in the strip

For the new test functions we have proved (6) with exponent $1/5$
instead of the $0.8$ appearing in (4.6) of the two-point paper.
We give the adjustment of that argument explicitly. Keep the rough
multiplier bounds of Lemma 4.2. In (4.7) cut the frequency circle at
$|B(\theta)|=L^{-1.01}$, using the paper's notation for its multiplier.
The part below the cutoff costs $O(\sqrt{2h+1} L^{-1.01})$ by
Parseval. The fourth moment bounds the complementary measure by
$O(D^{-1}L^{4.04-3.96})$. On it (6) gives a cost
$$
     O\big((2h+1)L^{0.08-0.99-0.2}\big)
                       =O\big((2h+1)L^{-1.11}\big).
$$
Thus the partial-centering error in (8.14) is at most
$O(\eta^{-1}2^J L^{-0.01+2A d_0})$. This is absorbed with the
same choice of $W$ increased if necessary before fixing $d_0$,
since $(2+\log 2)\delta/(6W)+2A d_0<0.01$.
The graph weights and the padding analysis in the preceding note
are unchanged. In particular (4) is enough at both dilation steps,
and no short-average estimate for a nonlinear combination other
than (6) is being assumed.

Consequently (3) of the preceding note holds also with
$f(n)=F_P(n)n^{iT}$ for $T=0$ or $N^{3/2}\le |T|\le N^3$,
with absolute exponents. These ranges contain every twist needed
for (5) of that note, since $1\le h\le C B^u$ and
$1\le|k|\le\lceil B^{3u}\rceil$ there give
$|2\pi kX/h|=N^{2+o(1)}$. Its Cauchy argument therefore gives
$$
              \sum_{(m,n)\in\mathcal I} G(m) F_Q(n)
                                      \ll N B^{-d_2}                \tag{8}
$$
for $G=F_P$ or $G=R_Z$. Here $\mathcal I$ uses the present window
$H$. The factor-transfer hypothesis holds because moving a prime
up to $\exp(B^{1/10})$ either leaves both weights unchanged or
annihilates the product on both assignments. The same estimate
with $m,n$ interchanged follows by using $(1/b,1/a)$ for the
first-coordinate interval, at a cost $O_{a,b}(1)$ for the end
slices.

Expand the two positive hit indicators on the sifted set as
$F_P+d_PR_Z$ and $F_Q+d_QR_Z$. Apart from the product of their
means, every term is covered by (8). The rough-pair count in
the preceding note has error $O_C(NB^{-C})$ for every fixed $C$.
The signed count follows by multiplying the large-prime indicators
by $\lambda(m)\lambda(n)R_Z(mn)$ and using the original (4)
of that note. This proves (2) for the truncated prime ranges.

To remove the upper truncation, the primes in
$[N\exp(-\sqrt B),4N]$ have reciprocal sum $O(B^{-1/2})$
by partial summation. The number of $m\asymp N$ divisible by any
such prime is $O(N B^{-1/2})$, since one may count multiples from
one to a fixed multiple of $N$. Each such $m$ has $O_{a,b}(1)$
partners. The same bound holds in the other orientation. This
absorbs the error in the count and in the stated main term. We may
take $d=\min(d_2,1/4)$, decreasing the absolute exponents if needed.

## Choice of the prime band

Choose $0<\theta,\gamma,\kappa<d/10$ with $\theta$ also small
enough for the graph. Take both prime sets to be the primes in
$[N^{1-\Delta},N]$. Their reciprocal sums are
$-\log(1-\Delta)+O(1/B)\sim\Delta$ by Mertens' estimate.
Since $V\asymp B^{-\theta}$, the main term of (2) at
$H=NB^{-\gamma}$ is of order $NB^{-\gamma-2\theta-2\kappa}$.
The error is smaller. The representations with $p=q$ can be
bounded by counting multiples of $p^2$ in the window and their
factorizations. For a fixed power cutoff $p\le N^\beta$ this is
immediate, but here a little extra care is needed. Write
$mn=k p^2$ with $k\le X^\Delta$. For each $k$ the interval of
possible $p$ has bounded length by the difference of square roots
and $H\le N$. Thus there are $N^{o(1)}$ such products, and
$N^{o(1)}$ representations per product by the divisor bound.
This proves (1).

The [finite extraction lemma](../LegendreConjecture/Erdos385SiftedPairs.lean)
`product_of_centered_estimates` takes three explicit error bounds
in one inequality and works in an arbitrary finite strip. To use
disjoint bands as in that lemma, split the log interval of primes
in (1) at its midpoint. Both reciprocal masses are then asymptotic
to $\Delta/2$. This also gives distinct primes without a diagonal
subtraction. The asymptotic inputs remain on paper.

The most important loss for the original
problem is the absolute error in (2). The uniformity in the prime
sets is useful for selecting a cofactor of subpower size. It does
not turn the estimate into a relative one for prime sets restricted
to constant multiples of $N$.

## The precise cutoff for the witness test

For a positive Liouville sign and an integer cutoff $Z_0=\lfloor Z\rfloor$,
the [finite split in Lean](../LegendreConjecture/Erdos385SiftedPairs.lean)
gives the alternative $k=1$ or $k\ge (Z_0+1)^2$. In a strip with
upper endpoint $X$, a sufficient condition to force the first case is
$$
                p q (Z_0+1)^2\ge X
$$
throughout the chosen prime bands. For instance take both lower
endpoints $N/(Z_0+1)$ and upper endpoints $4N$. For a strip with $H=cN$, taking $c<a<b<1$ puts the smaller
coordinate strictly above $H$ and leaves room for a positive gain.
One can simply take $a=3/5,b=7/10,c=1/10$. If both entries are
prime, their smaller value exceeds $3N/5$. An integer endpoint
$X$ gains more than $N/2$ from their product.

In these bands $d_P,d_Q\sim (\log Z)/\log N$, whereas
$V\asymp1/\log Z$. Thus the quantity that must be protected against
a negative error is of order $N/\log^2 N$. The proof of (2) gives
an error with a much smaller logarithmic exponent. What would suffice
is a **one-sided** bound in these specific bands. A two-sided small
error uniformly in arbitrary prime subsets would be too much to ask.
In the example $a=3/5,b=7/10,c=1/10$, keep the two prime sets
$[N/(Z_0+1),4N]$ initially intact. Every even hit has $k=1$, so
the two primes are precisely the two coordinates. Each has only one
possible partner. Delete from the first set the smaller primes of all
these pairs. By the [upper sieve](31-erdos385-shifted-correlation.md#how-many-actual-prime-pairs-can-enter-the-windows)
this removes at most $O(N/\log^2 N)$ primes. Indeed the same proof
applies to $n=\lfloor(\lceil X\rceil-1)/m\rfloor$, since the strip
is shorter than $m$. All removed primes exceed $3N/5$. The loss in
$d_P$ is $O(1/\log^2 N)$, so the predicted main term is still of
order $N/\log^2 N$, but the new count is zero. This example changes
the test sets and gives no exceptional endpoint for the full bands.
