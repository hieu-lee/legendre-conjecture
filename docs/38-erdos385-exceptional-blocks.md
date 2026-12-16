# Product relations among exceptional square cells

Fix $0\le c<1$. Call an index $T\le t<2T$ bad if at least one integer
$t^2\le n<(t+1)^2$ satisfies $F(n)\le n+c\sqrt n$. Put $L=1+\log T$.
The [whole-cell theorem](30-erdos385-common-endpoint.md) bounds the number
of bad indices by $O_c(L^3)$. The following argument restricts their
arrangement. It uses the same RH input as that theorem.
A bound $O_c(1)$ for the total count remains open here.

## A bound for every subset

Let $S$ be any set of bad indices and $R=|S|$. For $k\ge1$, let $E_k(S)$
count ordered tuples $(t_1,\ldots,t_k,s_1,\ldots,s_k)\in S^{2k}$ with
$$
 \left|\log\frac{t_1\cdots t_k}{s_1\cdots s_k}\right|
 \le \frac{k+1/2}{T}.
$$
For all sufficiently large $T$ and every integer $k\ge1$,
$$
                  R^{2k}\le C_c^{2k} L^{2k+1} E_k(S).             \tag{1}
$$
The constant and the threshold for $T$ are independent of $k$.
Here are three consequences.

* $E_1(S)\ll R$ since $\log t$ has derivative at least $1/(2T)$ on
  this block. Thus $k=1$ recovers the cubic logarithm.
* If $E_2(S)\le A R^2$, then $R\ll_c \sqrt A\,L^{5/2}$.
  In particular, $R$ comparable to $L^3$ would require $\gg_c L^7$
  ordered near equalities of two products, with the lower constant
  also depending on the comparison constant.
* Put $k=\lceil\log L\rceil$. There is a subset $D$ of at most
  $O_c(L^2\log L)$ bad indices such that every other bad index $t$
  satisfies
  $$
    \left|m\log t-\sum_{d\in D}a_d\log d\right|\le (k+1/2)/T,
    \qquad 1\le m\le k,\quad \sum_d |a_d|\le 2k-m,\quad \sum_d a_d=m
  $$
  for integers $m,a_d$. Indeed take a maximal subset $D$ in which the
  only tuples counted are permutations of the same multiset. Then
  $E_k(D)\le k! |D|^k$, giving $|D|\le C_c^2 k L^{2+1/k}$ by (1).
  On adjoining $t$, cancel equal factors in a new relation. Unequal
  multiplicities of $t$ must remain, since otherwise padding the
  uncancelled relation with equal factors from $D$ contradicts the
  defining property of $D$.

These bounds do not force $R$ to be bounded. For instance, in a run
of $R=o(\sqrt T)$ consecutive indices, equality of the two sums of
indices already implies the product condition for $k=2$, by Taylor
expansion of $\log$. This gives $\gg R^3$ tuples. This example concerns
the geometry of the test and makes no claim that such a run is bad.

## Proof of (1)

Write $e(x)=\exp(2\pi i x)$, with the negative sign in the Fourier
transform. Choose $0<\delta<\min(1/1000,(1-c)/30)$. Partition $[T,2T)$
into $O_c(1)$ consecutive pieces so that on each piece there is an even
integer $N\asymp T$ satisfying $N\le t$ and $t+1\le(1+\delta)N$.
For example use pieces of length at most $\delta T/2$ and round the
first index down to an even integer. Take a piece with $S'\subseteq S$
containing at least a constant fraction of $S$. For each $t\in S'$
choose one failing endpoint $n_t$ and set $x_t=\log(n_t/N^2)$.

Use the [narrow bumps](30-erdos385-common-endpoint.md#moving-the-primes-close-to-the-square-root)
$A,W$ and a smooth $0\le B\le1$ supported in $(1,1+8\delta)$, equal to
one on $[1+5\delta,1+6\delta]$. Let $\mu,\nu$ be the prime measures
with masses $(\log p)A(p/N)$ and $(\log p)B(p/N)$ at $\log(p/N)$.
Their smooth versions $\mu_0,\nu_0$ have densities $Ne^v A(e^v)$ and
$Ne^v B(e^v)$. Put $W_N(x)=W(Nx)$. At every $x_t$,
$$
  (\mu*\nu*W_N)(x_t)=0,\qquad
  (\mu_0*\nu_0*W_N)(x_t)\gg_c N.
$$
Indeed an active pair would have $0<n_t-pq<4\delta N$ and
$p>(1-10\delta)N$, hence $pq+p>n_t+c\sqrt{n_t}$ for large $T$.
For the lower bound integrate $e^v$ in $[1+5\delta,1+6\delta]$ on
the second factor and $N(x_t-u-v)$ in $[\delta/4,3\delta/4]$ on the
kernel. Then $e^u\in[1-9\delta,1-\delta]$, so both cutoffs equal one.

Define
$$
  P=(\widehat\mu-\widehat\mu_0)/\sqrt N,\qquad
  Q=(\widehat\nu-\widehat\nu_0)/\sqrt N.
$$
The [smooth prime estimate](../LegendreConjecture/Erdos385PrimeFourier.lean#L500)
gives $|P|+|Q|\ll_c\log(2N+|\xi|)$. For $B$ use the scale $3N/2$
and cutoff $B(3u/2)$, which introduces just a common phase.
Both smooth transforms are $O_c(N(1+|\xi|)^{-2})$. Thus each convolution
of one difference and one smooth measure with $W_N$ is
$O_c(\sqrt N L)$ pointwise, by Fourier inversion and
$\widehat W_N(\xi)=\widehat W(\xi/N)/N$.
Consequently the convolution of the two differences with $W_N$ is
negative with magnitude $\gg_c N$ at every chosen endpoint.

Put $Z(\xi)=\sum_{t\in S'}e(\xi x_t)$. Summing before taking absolute
values gives
$$
 R\ll_c \left|\int P(\xi)Q(\xi)\widehat W(\xi/N)Z(\xi)\,
                      \frac{d\xi}{N}\right|.                       \tag{2}
$$
Use $\operatorname{sinc}(y)=\sin(\pi y)/(\pi y)$ with value one at
zero, and set
$$
 \rho(y)=\operatorname{sinc}^2(y)+\operatorname{sinc}^2(y-1/2),
 \qquad d\lambda=\rho(\xi/T)d\xi/T,\qquad
 H=\frac{T P Q\widehat W(\xi/N)}{N\rho(\xi/T)} .
$$
The two squared numerators are complementary, so
$\rho(y)\asymp(1+|y|)^{-2}$. Its transform is supported on $[-1,1]$
and bounded in magnitude by two, by convolution of two interval
indicators and translation. We have
$$
       \|H\|_\infty\ll_c L^2,\qquad \|H\|_{L^1(\lambda)}\ll_c L.
$$
The first estimate uses rapid decay of $\widehat W$. For the second,
on $[-U,U]$, $U\ge N$, the [prime mean value theorem](../LegendreConjecture/Erdos385MeanValue.lean#L108)
gives $\int(|P|^2+|Q|^2)\ll_c U L$. Indeed the prime coefficient
square sums before normalization are $O(NL)$ by Chebyshev, and the
smooth terms cost $O_c(N)$ after normalization. Apply $2|PQ|\le
|P|^2+|Q|^2$ on $[-N,N]$ and on doubling bands with the rapidly
decaying weight.

For $p=2k/(2k-1)$ this gives $\|H\|_{L^p(\lambda)}\ll_c L^{1+1/(2k)}$
by bounding $|H|^{p-1}$ by its supremum. Expanding
$\int |Z|^{2k}\,d\lambda$ leaves only terms with
$|\sum x_{t_i}-\sum x_{s_i}|\le1/T$. Since
$0\le\log n_t-2\log t\le2/T$, the difference of the two sums of
rounding errors has magnitude at most $2k/T$. Hence the moment is
at most $2E_k(S)$. Hölder in (2) proves (1).

The [Lean reduction](../LegendreConjecture/Erdos385EndpointEnergy.lean#L224)
takes the finite measure, its Fourier support, the two norm bounds and
the signed deficit as inputs. Apply it with $u=\log N^2$ and discrepancy
$-H$ divided by a sufficiently large constant depending only on $c$.
The parameter called $c$ in the Lean reduction is the resulting positive
lower bound for each real part, distinct from the target gain coefficient.
The [moment expansion](../LegendreConjecture/Erdos385EndpointEnergy.lean#L91)
and endpoint rounding are included. Lean uses a split at
$2L|Z|=c|S'|$ in place of Hölder, with the same powers of $L$ and an
extra absolute constant after taking roots. The construction of this
measure and discrepancy from the prime estimates is on paper.

## Short progressions of failing endpoints

There is an improvement for another configuration, including long runs
in which every endpoint fails. Put $h=\lceil L\rceil$ and fix $a>0$.
Suppose there are $J$ real numbers $b_j$ at mutual distances at least
$(2a+2)h/T$. For every $j$ and every integer $|r|<h$, suppose there
is a failing endpoint $n_{jr}$ in $[T^2,4T^2)$ with
$$
       |\log n_{jr}-b_j-ra/T|\le\eta_c/T .
$$
For a sufficiently small constant $\eta_c>0$ we have
$$
                            Jh\ll_{c,a} L^2.                       \tag{3}
$$
This hypothesis allows different offsets in different progressions.

Use the preceding partition on the cells containing the central endpoints
$n_{j0}$, keeping a piece with $\gg_c J$ centers. We may use pieces of
length $\delta T/4$ and round down to an even $N$ below the first index
by $\delta T/4+O(1)$. This leaves room on both sides for the other
endpoints, which are $O_a(h)$ cells away. In this proof take a nonzero
smooth nonnegative $W$ supported in $(\delta/4,3\delta/4)$. The same
negative double discrepancy holds at the **exact** log positions
$b_j-\log N^2+ra/T$. Indeed for $\eta_c<\delta/20$ the translated
kernel stays inside $(0,\delta)$ in the coordinate relative to $n_{jr}$,
and the lower bound for the smooth convolution persists.

Write $Z_0(\xi)=\sum_j e(\xi(b_j-\log N^2))$ over the retained centers.
Sum as in (2) with weights $1-|r|/h$. The weight in frequency is
$$
 D(\xi)=\sum_{|r|<h}(1-|r|/h)e(ra\xi/T)
       =h^{-1}\left|\sum_{0\le r<h}e(ra\xi/T)\right|^2\ge0 .
$$
Hence
$$
 Jh\ll_c \left|\int H Z_0 D\,d\lambda\right|
 \ll_c L\left(\int D |P|^2\,d\lambda\right)^{1/2}
         \left(\int D |Z_0|^2\,d\lambda\right)^{1/2},
$$
using the bound for $Q$ and rapid decay of $\widehat W$. The second
integral is $O_a(J)$ by the Fourier support of $\rho$. Distinct centers
cannot contribute, and on the diagonal only $|r|a\le1$ contributes.

The first integral is $O_{c,a}(L)$. For the smooth part this follows
from $D\le h$, boundedness of $\rho$ and
$\int|\widehat\mu_0|^2\ll_c N^2$. For the prime part, expand the
square. The transform of $\rho$ requires
$|T\log(p/p')-ra|\le1$. Each prime pair occurs for $O_a(1)$ values
of $r$ and has $|p-p'|\ll_a L$. The estimate (5) below applies on
any fixed interval of positive multiples of $T$. Thus there are
$O_{c,a}(T/L)$ pairs, each costing $O_c(L^2/N)$ after normalization.
This proves (3).

In particular, the total number of cells in maximal runs of at least
$h$ cells in $[T,2T)$ **in which every integer endpoint fails** is
$O_c(L^2)$. Split each run into disjoint chunks of $h$ cells, discarding
a remainder shorter than $h$, so the chunks account for at least half
the total. The interval of log endpoints of a chunk has length at least
$h/T$ before rounding, since $d(2\log t)/dt\ge1/T$. Use its midpoint
as center, take $a=1/4$, and retain the first chunk and every fourth
one thereafter for separation.
Rounding the exponentials to integers costs $O(T^{-2})$ in the logarithm
and stays in the chunk. Now apply (3). A bad cell in the original problem
may have just one failing endpoint, so the conclusion for runs cannot
be applied to an arbitrary sequence of bad cells.

## What the separate prime estimates allow

For each fixed $0<c<1$ there is a single function $w$ on the ordinary
primes, with values in $\{0,1,2,4\}$, such that the following hold.

1. At infinitely many integers $T$, put $K=\lfloor\log T\rfloor$.
   For **every** $T^2\le n<(T+K)^2$ and all primes $p\le q$ with
   $pq<n$ and $pq+p>n+c\sqrt n$, one has $w(p)w(q)=0$.
2. For every real $Y\ge2$, frequency $u$ and Dirichlet character $\chi$
   of modulus $d$,
   $$
   \left|\sum_{p\le Y}(w(p)-1)(\log p)\chi(p)p^{iu}\right|
      \ll_c \sqrt{Y\log(2Y)\log(2Y+d+|u|)}.                        \tag{4}
   $$
3. One can also retain every zero and pole with multiplicity of each
   fixed $L(s,\chi)$ in $\Re s>0$, in the sense specified below.

Thus the weighted examples satisfy the single-logarithm smooth Fourier
estimate whenever the ordinary primes do, by partial summation. The
mean square input continues to hold since $w\le4$. In particular the
two estimates used in (2) permit unbounded runs of missing products
in this larger class. This does not disprove a bounded count for
ordinary primes. For positive $c$ the pair condition captures all
possible witnesses at large $n$: three or more prime factors would
give $P^-(m)\le n^{1/3}<c\sqrt n$. The construction makes no assertion
about all such witnesses for $c=0$.

### Erasing a run

At one large scale modify only the primes in $cT<p\le U=\lceil4T/c\rceil$.
All pairs in part 1 lie there, since $p>cT$ and $q<(T+K)^2/(cT)$.
Also $p<T+K$ and $q\ge T$ since $q<T$ gives $p(q+1)<T^2$.
Set $w=0$ in $[T,T+K)$. For remaining pairs $p<T$ and $q\ge T+K$, so
$$
 s(q)=\lfloor T^2/q\rfloor\le p\le s(q)+2K .
$$
Indeed $(p+1)q\ge pq+p>T^2$ and $pq<(T+K)^2\le T^2+2Kq$.
With $D=2K+1$, the block $j(p)=\lfloor p/D\rfloor$ is therefore
$i(q)=\lfloor s(q)/D\rfloor$ or $i(q)+1$.

Give each block a sign variable $\epsilon_j\in\{-1,1\}$.
Use the weights
$$
 w(p)=1+\epsilon_{j(p)}\quad(p<T),\qquad
 w(q)=(1-\epsilon_{i(q)})(1-\epsilon_{i(q)+1})\quad(q\ge T+K)
$$
on the two outer ranges being modified. Every possible product is
annihilated for **every** assignment of signs.
[Lean proof of erasure](../LegendreConjecture/Erdos385Runs.lean#L56)

Let $e(q),o(q)$ denote the even and odd indices among $i(q),i(q)+1$.
Choose signs in two stages via the identity
$$
 w(q)-1=-\epsilon_{e(q)}-(1-\epsilon_{e(q)})\epsilon_{o(q)}.
$$
First balance the terms with an even index. Freeze the even signs and
then balance the terms with an odd index. At each stage the smaller
labels with that parity enter with coefficient one. Larger labels
enter with coefficient $-1$ or $-(1-\epsilon_{e(q)})$ respectively.

For a real test $f$, assign a smaller prime to its own block at its
active stage, and a larger prime to $e(q)$ or $o(q)$ at the respective
stage. A cost bound $V$ is sufficient if it bounds, at each stage,
$$
               \sum_j \left(\sum_{r\text{ assigned to }j}|f(r)|\right)^2 .
$$
The [Lean theorem](../LegendreConjecture/Erdos385Runs.lean#L139)
uses the same cost with the inactive smaller primes included in the
neighboring block as well. For tests $f_i$ with costs $V_i>0$ and
$L_i>0$ such that every finite sum of $\exp(-L_i)$ is at most $1/4$,
it gives an error $<6\sqrt{L_i V_i}$ simultaneously on the two outer
ranges. The deleted center costs at most $K\max |f_i|$ additionally.
The estimates below and the extra balancing for part 3 are on paper.

### Bounding the cost

On either side a fixed block at either stage contains primes from an
interval of length $O_c(\log T)$. For the upper side this follows
from $|T^2/q-T^2/q'|=T^2 |q-q'|/(qq')$ and $q,q'\le U$. On each
side these fibers partition the labels, so we need only
$$
 \#\{r,r'\text{ prime in }(cT,U]: |r-r'|\le C_c\log T\}
                    \ll_c T/\log T .                             \tag{5}
$$
To prove (5), the diagonal follows from Chebyshev. For a positive
difference $h\le C_c\log T$ use $z=T^{1/10}$ and the primes
$2<\ell\le z$ not dividing $h$. For each such prime let
$$
 a_\ell(n)=1-\frac{\ell}{2}\mathbf1_{\ell\mid n(n+h)},\qquad
 b_\ell=\frac2{\ell-2}.
$$
Extend $a_m,b_m$ by products over squarefree $m$ formed from those
primes, including $m=1$. The complete mean of $a_\ell$ is zero and
that of $a_\ell^2$ is $1/b_\ell$. Consequently
$$
 J(n)=\sum_{m\le z} b_m a_m(n),\qquad G=\sum_{m\le z} b_m
$$
satisfy $J(n)=G$ at the pairs being counted and the complete mean of
$J^2$ is $G$, by the Chinese remainder theorem. Each $|b_m a_m|\le2$
since only $\ell=3$ can cost more than one. Each cross term has period
at most $z^2$, so over $1\le n\le U$ the sum of squares is at most
$UG+O(z^4)$.

For a small fixed $\alpha>0$, expand the product of $1+b_\ell$ over
the permitted primes up to $z^\alpha$. With weights proportional to
$b_m$, the mean of $\log m$ is $\sum 2\log\ell/\ell\ll \alpha\log z$
by Chebyshev. Choose $\alpha$ so at least half the mass has $m\le z$.
Since $1+b_\ell\ge(1-1/\ell)^{-2}$ and the reciprocal Euler product
through $z^\alpha$ dominates the harmonic sum to $z^\alpha$, we obtain
$$
 G\gg(\log T)^2 \bigg/\prod_{\ell\mid h,\ \ell>2}
                        (1+2/(\ell-2)),
$$
where the product is over primes. The divisor product has bounded
average over $1\le h\le H$ for every $H$, by expansion and convergence
of $\prod_{\ell>2}(1+2/(\ell(\ell-2)))$. Divide the square sum by $G^2$
and sum over differences to obtain (5).

The cost for any $|f(r)|\le\log U$ is therefore $O_c(T\log T)$:
separate the sides with $(a+b)^2\le2a^2+2b^2$ and apply (5) on each.

### Retaining fixed character sums and choosing all the signs

For part 3 we impose extra cancellation within each stage. Take
$M=\operatorname{lcm}(1,\ldots,\lfloor\sqrt{\log\log T}\rfloor)$.
Record for each active block, separately on each side and in each
residue modulo $M$, the sum of its integer coefficients at this stage
before multiplying by its own sign. The number of possible records is
at most $(O_c(\log T))^{2M}=T^{o(1)}$ since
$M\le\lfloor\sqrt{\log\log T}\rfloor!$. For each record, pair its
blocks in order and give the members of each pair opposite signs.
Allow one singleton at the end. Choose the orientations and singleton
signs independently and uniformly. This increases the sum of squared
test coefficients by at most a factor of two, since
$|a-b|^2\le2|a|^2+2|b|^2$.

For $d\mid M$, the two members cancel for the test $\chi$ on each
side separately. A cutoff in the smaller primes is a prefix of blocks,
and a cutoff in the larger primes is a suffix, with at most one partial
block on each side. At most two whole blocks per record remain
unpaired on either side. Thus the change in every partial sum of
$\chi$ at this scale is $T^{o(1)}$, including the deleted center.

To obtain (4) as well, test all integer cutoffs up to $U$, all
characters modulo $d\ge1$ and all frequencies $u=k/T^2$, $k\in\mathbb Z$.
The cost bound applies to the real and imaginary parts of each test.
For independent fair signs, $\cosh x\le\exp(x^2/2)$ and exponential
Markov give
$\Pr(|\sum\epsilon_j v_j|>\lambda)\le2\exp(-\lambda^2/(2\sum v_j^2))$
for real coefficients of nonzero squared sum. Hence a sufficiently
large constant times
$$
              \sqrt{T\log T\log(2T+d+|k|)}
$$
is exceeded with probability at most $4(2T+d+|k|)^{-8}$ for the complex
sum in each stage. There are at most $d$ characters modulo $d$. The
sum of probabilities is $O_c(T^{-4})$ by summing first in $k$ and
then in $d$. This works for every frozen first stage, so the choices
can be made successively. The center costs $O_c(\log^2 T)$, and rounding
a real $u$ to the mesh costs $O_c(\log^2 T/T)$ by differentiation.
For the nearest mesh point $\log(2T+d+|k|)\ll\log(2T+d+|u|)$.

Take $T$ through sufficiently large powers of one integer $>8/c^2$,
and use $w=1$ outside the modified ranges. The ranges are disjoint.
Summing the bounds for $T\le Y/c$ geometrically gives (4). Also for
each fixed $\chi$ the partial sums of $(w(p)-1)\chi(p)$ are $O_{\chi,\eta}(Y^\eta)$
for every $\eta>0$, since eventually $d\mid M$.

Finally, for $\Re s>1$ define
$$
 Z_w(s,\chi)=\prod_p(1-\chi(p)p^{-s})^{-w(p)}.
$$
The logarithm of its ratio to $L(s,\chi)$ is
$\sum_{j\ge1}j^{-1}\sum_p(w(p)-1)\chi^j(p)p^{-js}$.
On a compact subset of $\Re s>0$ the terms with sufficiently large
$j$ converge absolutely and uniformly, and each remaining prime sum
converges locally uniformly by partial summation for $\chi^j$.
Exponentiation gives a holomorphic nowhere-zero multiplier there.
This proves part 3. It does not provide a functional equation for
the modified products or identify them with ordinary Dirichlet
$L$-functions.
