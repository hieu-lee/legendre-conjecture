# Counting the composite part of the folded divisor sum

Let $I_n=(n^2,(n+1)^2)\cap\mathbb N$, $A=n^2$, $B=n^2+2n$. For $m\in I_n$ write

$$
 W(m)=\sum_{d\mid m,\ d\le n}\mu(d)\log(\sqrt m/d).
$$

A prime contributes half its logarithm. A squarefree composite with an odd number of factors contributes zero. A product of two primes $p<q$ contributes $\log p$, since $p\le n<q$. Let $E(n)$ be the **signed** sum of $W(m)$ over squarefree composites with an even number of at least four prime factors. If $T$ sums $\log p$ over all the semiprimes, then

$$
 \tfrac12\sum_{p\in I_n}\log p
   =\sum_{m\in I_n,\,\mu^2(m)=1} W(m)-T(n)-E(n).
$$

In a sum indexed by $p$ or $q$ below, those indices denote primes unless otherwise specified. Lean proves the identity for any partition of the semiprimes according to their smaller factor, and extracts a prime from a strict inequality. [Finite identity and prime criterion](../LegendreConjecture/SquarefreeFold.lean) · [Complementary-divisor identity](../LegendreConjecture/FoldedDivisors.lean)

## The squarefree first moment in each interval

The following argument gives $\sum_{I_n,\,\mu^2(m)=1}W(m)=2n+o(n)$ and $\sum_{I_n,\,\mu(m)=0}W(m)=o(n)$. The asymptotics here and below are written proofs. The finite floor formulas are checked in Lean.

Replace $W(m)$ by $w(m)=\sum_{d\mid m,\ d\le n}\mu(d)\log(n/d)$. The replacement costs at most $n^{-1}\sum_{d\le n}(2n/d+1)=O(\log(2n))$ in total absolute value. Expand the squarefree indicator as $\sum_{k^2\mid m}\mu(k)$. Its weighted sum becomes $\sum_{k\le n}\mu(k)T_k$, where

$$
 T_k=\sum_{d\le n}\mu(d)\log(n/d)
 \left(\left\lfloor B/[d,k^2]\right\rfloor-\left\lfloor A/[d,k^2]\right\rfloor\right).
$$

Here $[a,b]$ denotes the least common multiple. Write $T_k=M_k+R_k$, taking $2n/[d,k^2]$ for the main term. Only squarefree $k$ occur. [Exact identity on multiples of any modulus](../LegendreConjecture/SquarefreeFold.lean)

Put $U(x)=\sum_{j\le x}\mu(j)\log(x/j)/j$. The estimate $U(x)\to1$ also gives boundedness for $x\ge1$. The arithmetic function $d\mapsto\mu(d)(d,k^2)$ is $G_k*\mu$, where $G_k$ has local coefficients $-(p-1)$ on all positive powers of $p\mid k$, and zero on positive powers of other primes. Thus

$$
 \frac{M_k}{2n}=\frac1{k^2}\sum_{r\le n}\frac{G_k(r)}r U(n/r),\qquad
 \sum_r\frac{|G_k(r)|}{r}=2^{\omega(k)},\quad
 \sum_r\frac{G_k(r)}r=\mathbf1_{k=1}.
$$

Each fixed $M_k/(2n)$ tends to $\mathbf1_{k=1}$, dominated by a constant times $2^{\omega(k)}/k^2$, a summable sequence. [Ramaré, Theorem 1.5](https://ramare-olivier.github.io/Maths/mcom2914.pdf)

For fixed $k$, write $d=ge$, $g=(d,k)\mid k$. For a nonzero summand $(e,k)=1$ and $[d,k^2]=k^2 e$. The floor error is a difference of sawtooths at $A/(k^2e)$ and $B/(k^2e)$. On a fixed subinterval $e/n\in[\alpha,\beta]\subset(0,1]$, each endpoint is equidistributed modulo one. For a fixed nonzero Fourier frequency and $X=A,B$, the second derivative test gives $O(\sqrt n)$ for the corresponding exponential sum. The same bound holds for the correlation of the phases at $pe,qe$ for any two fixed distinct primes $p,q\nmid k$, because $1/p-1/q\ne0$. It holds on the intersection of the two dilated intervals as well. [Second derivative test, Graham and Kolesnik](https://assets.cambridge.org/97805213/39278/excerpt/9780521339278_excerpt.pdf)

Here is the cancellation with $f(e)=\mu(e)\mathbf1_{(e,k)=1}$. Denote the supported phase by $b(e)$. For a fixed finite prime set $P$ coprime to $k$, put $s=\sum_{p\in P}1/p$, $u(e)=\#\{p\in P:p\mid e\}$. Counting multiples gives $\sum_{e\le n}(u(e)-s)^2\le ns+O_P(1)$. Inserting $u(e)/s$ costs $O(n/\sqrt s)+o_P(n)$. Write $e=pt$. The identity $f(pt)=-f(t)$ applies except when $p\mid t$, with cost $O((n/s)\sum_{p\in P}p^{-2})$. Cauchy–Schwarz and the preceding pair correlations give another $O(n/\sqrt s)+o_P(n)$ for the remaining sum. Send $n\to\infty$ first, then $s\to\infty$. Trigonometric approximation in mean absolute value gives cancellation for the centered sawtooth by unweighted equidistribution and $|f|\le1$. Partial summation supplies the bounded logarithm on a fixed block. The omitted range $e\le\alpha n$ costs $O_k(n\alpha(1+|\log\alpha|))$. Consequently $R_k=o_k(n)$.

For $k\le n^{1/32}$, a separate uniform bound is

$$
 |R_k|\ll \tau(k)(1+\log k)^2(n/k^2+n^{5/6}).
$$

For $e\le n/k^2$, sum $\log(n/e)$ against the unit rounding error. Above that cutoff use doubled blocks $e\asymp D$ up to $n/g$. The exponential sum at frequency $h\ge1$ is $O(1+\sqrt{hn}+k\sqrt{n/h})$, by the second derivative test. Erdős–Turán with cutoff $n^{1/6}$ bounds each block's unweighted centered sawtooth sum by $O(n^{5/6})$, also on a partial final block. If $N_e=\lfloor B/(k^2 e)\rfloor-\lfloor A/(k^2e)\rfloor$ and $x_e=2n/(k^2e)$, positivity now bounds $\sum|N_e-x_e|\le\sum(N_e+x_e)\ll n/k^2+n^{5/6}$. There are $O(1+\log k)$ blocks and $\tau(k)$ possible $g$. The contribution of $n^{5/6}$ summed over $k\le n^{1/32}$ is $o(n)$. The remaining majorant divided by $n$ is summable over $k$. [Erdős–Turán inequality, Theorem A](https://projecteuclid.org/journals/proceedings-of-the-japan-academy-series-a-mathematical-sciences/volume-64/issue-1/On-the-Erd%C3%B6s-Tur%C3%A1n-inequality-on-uniform-distribution-I/10.3792/pjaa.64.27.pdf)

For $k>n^{1/32}$, count pairs $m=k^2j\in I_n$. Up to $k=n^{2/3}$, summing $2n/k^2+1$ costs $O(n^{31/32}+n^{2/3})$. Above $n^{2/3}$ there are $O(n^{2/3})$ possible $j$, and for fixed $j$ the interval for $k$ has length $1/\sqrt j\le1$. Each pair contributes at most $\tau(m)\log n=n^{o(1)}$. Their total is $o(n)$. First cutting off $k$ at a large fixed bound and then increasing it proves the squarefree first moment. The $k=1$ argument gives the unrestricted first moment and subtraction gives the nonsquarefree estimate. [Kernel-checked pair bound](../LegendreConjecture/SquarefreeFold.lean)

## A two-coordinate upper bound for the endpoint ranges

For fixed $0<\alpha<\beta<1$, let $T_{\rm end}$ select $p\le n^\alpha$ or $p>n^\beta$ in $T$. A Selberg upper sieve gives, for $\beta>1/4$,

$$
 \limsup_{n\to\infty}T_{\rm end}(n)/n
 \le 4\log(1/(1-\alpha))+64(1-\beta^2).
$$

For clarity, the ordinary sieve square at level $R$ has $G=\sum_{k\le R}\mu^2(k)/\varphi(k)\ge\log R$. To see the inequality, group $\sum_{j\le R}1/j$ by $k=\operatorname{rad}j$, then complete each group to $1/\varphi(k)$. Put $y_k=\mu(k)/(\varphi(k)G)$ and $\lambda_d/d=\sum_{dk\le R}\mu(k)y_{dk}$. Inversion gives $\lambda_1=1$ and $\sum_{d,e}\lambda_d\lambda_e/[d,e]=1/G$ upon expanding $(d,e)=\sum_{k\mid(d,e)}\varphi(k)$. For squarefree $d$, $|\lambda_d|=(d/\varphi(d))G_d(R/d)/G\le1$, where $G_d$ omits terms noncoprime to $d$. All products $sk$, $s\mid d$, from the restricted sum occur in $G$. Other coefficients vanish. The square of the divisor sum majorizes a prime indicator above $R$.

For $p\le n^\alpha$ the interval for $q$ has length $h=2n/p$. With $R=\lfloor\sqrt h/\log h\rfloor$, the sieve gives at most $h/G+R^2\le(2+o(1))h/\log h$ primes there, uniformly. Summing with weight $\log p$ and partial summation of the prime number theorem gives the first term. The limiting integral is $4\int_0^\alpha du/(1-u)$.

For $P<p\le2P$, $n^\beta/2\le P\le n$, sieve both coordinates at $R=\lfloor n^{1/8}/\log^4 n\rfloor$. Consider the count with the coordinates divisible by $D=[d_1,d_2]$, $E=[e_1,e_2]$. It is a difference of floor sums with $P/D<t\le2P/D$ and arguments $X/(DEt)$, $X=A,B$. Its main term is $2n\log2/(DE)$ with harmonic-sum error $O(n/(EP))$. Write $K=P/D$, $V=X/(EP)$. The frequency $h$ sum is $O(1+\sqrt{hV}+K/\sqrt{hV})$. If $K^2<V$ use the trivial bound on the sawtooth. Otherwise take the Erdős–Turán cutoff $\lfloor(K^2/V)^{1/3}\rfloor$. The sawtooth error is $O(1+(KV)^{1/3}+K/\sqrt V)$.

Summing the errors using $|\lambda_d|\le1$ gives

$$
 O\!\left((n/P)R^2\log^3(2R)+R^4+n^{2/3}R^{8/3}
       +(P^{3/2}/n)R^3\log^3(2R)\right)=o(n/\log^2 n).
$$

Indeed, summing $D^{-1/3}$ over two moduli costs $O(R^{4/3})$ and summing $D^{-1}$ costs $O(\log^3(2R))$, by first fixing their gcd. The sum of $\sqrt E$ is at most $R^3$. The main term is $2n\log2/G^2$. Weight each shell by $\log(2P)$ and sum backwards from $n$. These weights sum to $(1-\beta^2)\log^2 n/(2\log2)+O(\log n)$. This proves the displayed bound.

## The estimate still needed for primes

Denote the middle semiprime range by $T_{\rm mid}=T-T_{\rm end}$. Its mean over $N\le n<2N$, divided by the mean of $n$, tends to $2\log((2-\alpha)/(2-\beta))$. Indeed, count $q\in(N^2/p,4N^2/p]$ using the prime number theorem uniformly for $N^\alpha<p\le N^\beta$, then sum by parts. Moving the powers of $N$ to powers of the individual $n$ affects only two fixed-ratio bands and costs $O(N^2/\log N)$. The normalized dyadic mean of $E(n)$ tends to $1-2\log2$, by the squarefree first moment, the ordinary prime number theorem, and the endpoint bounds as $\alpha\downarrow0,\beta\uparrow1$.

For example, take $\alpha=1/100$, $\beta=9999/10000$. The two-coordinate bound gives cost $0.053001n+o(n)$. A pointwise limsup

$$
 \limsup_{n\to\infty}\frac{T_{\rm mid}(n)+E(n)}n
 <2-4\log(100/99)-64(1-\beta^2)
$$

would force a prime in every sufficiently large cell. The right side is about $1.9470$, and the normalized dyadic mean on the left is about $0.9898$. Controlling an excursion in an individual interval is the unresolved step. A numerical starting index and verification below it are also necessary for a universal proof.

The prime-coordinate exponential sum improves the endpoint cost to $0.042201n+o(n)$ and the sufficient threshold to $1.957799\ldots$. The upper bound with coefficient $64$ above uses only a two-coordinate integer sieve. [Prime-coordinate argument](07-prime-factors-in-the-square-strip.md)

## Moving the cutoff and integrating it

For $m>1$ put $L=\log m$ and
$F_m(x)=\sum_{d\mid m}\mu(d)\max(0,x-\log d)$. For every fixed $0<\alpha<3/5$, the following extension of the first moment holds in each square interval:

$$
\sum_{m\in I_n,\ \mu^2(m)=1}F_m(\alpha\log m)=2n+o(n).
$$

To prove this, first freeze $\alpha\log m$ at $\log D_0$, $D_0=n^{2\alpha}$. The positive-part function is Lipschitz with constant one. The error is $O(n^{-1}\sum_{d\le B^\alpha}(2n/d+1))=o(n)$. Expand the squarefree indicator as before. The main terms use $U(D_0/r)$ in place of $U(n/r)$, with the same summable majorant. For $k>n^\tau$ the square-divisor tail is $O((n^{1-\tau}+n^{2/3})n^{o(1)})$ for any small fixed $\tau>0$.

For $k\le n^\tau$ and $d=ge$, $g=(d,k)$, the remaining coefficient of the sawtooth difference is $\mu(g)\mu(e)\mathbf1_{(e,k)=1}\log(D_0/(ge))$ on $e\le D_0/g$. On a dyadic block $e\asymp n^u$, the trivial floor error suffices for $u\le1-\epsilon_0$. The remaining blocks have $u\le2\alpha<6/5$. Write the endpoint phase as $hx/(k^2 e)$, $x\in[A,B]$. Apply the same Vaaler difference as in the cofactor proof with $K=n^{\max(0,u-1)+\epsilon}$. For its positive error majorant use $|\mu(e)\mathbf1_{(e,k)=1}|\le1$ and partial summation for the logarithm. At nonzero frequency the unweighted endpoint sums are $O(\sqrt{V}+n^u/\sqrt{V})$, where $V\asymp h n^{2-u}/k^2$. The constant term is $O(n^u/K)$. These give $O(n^{1-c})$ for some $c>0$ after division of the nonzero terms by $K$ and summation in $h$. This holds also on partial blocks. [Fourier difference and Robert–Sargos estimate](07-prime-factors-in-the-square-strip.md)

For the main trigonometric sum use a convolution identity with $M(e)=\mu(e)\mathbf1_{(e,k)=1}$ and $Z(e)=\mathbf1_{(e,k)=1}$. Since $M*Z$ is the Dirichlet unit, for $V_0=(n^u)^{1/3}$ one has

$$
 M=2M_{\le V_0}-M_{\le V_0}*Z*M_{\le V_0}
                  +M_{>V_0}*Z*M_{>V_0}.
$$

In the last convolution group $Z$ with one of the two large factors. Both coordinates then exceed $V_0$ and have divisor-bounded coefficients. In the middle convolution group the two truncated factors, leaving the weight $Z$ on the other factor. Dyadic subdivision and the product cutoff can be handled as in the prime-coordinate proof. In each piece with both coordinates at least $(n^u)^{1/3}$ up to a fixed constant, the smaller exponent belongs to $[u/3,u/2]+o(1)$. For $1\le u<6/5$ this interval lies strictly inside $(2u-2,3-2u)$, the admissible range in the Robert–Sargos bound. The factor $k^{-2}$ changes the phase exponent by at most $2\tau$. Strictness survives for small enough $\tau$ depending on $\alpha$.

In the remaining Type I terms the grouped coordinate has exponent $\mu<u/3$ up to a dyadic endpoint error, and the ungrouped coordinate has weight $Z(v)$. Expand $Z(v)=\sum_{\ell\mid k,\ \ell\mid v}\mu(\ell)$ before applying a derivative test to $v/\ell$. Here $\ell\le n^\tau$. With $k=\ell=1$ the two bounds for the summed Type I terms have exponents $3\eta/2+\mu+1-u/2$ and $2u-2$, for $h\asymp n^\eta$, $\eta\le u-1+\epsilon$. At $\eta=u-1$ the first is $u+\mu-1/2$, strictly below $u$ since $\mu\le u/3<2/5$. Restoring $k,\ell$ perturbs the exponents by $O(\tau)$. The frequency sum therefore saves a fixed power over $n^u$. Multiplying by the difference-integral factor $O(n^{1-u})$ gives the requisite floor-error saving. On a fixed neighborhood to the left of $u=1$ the estimates persist by continuity. Partial summation handles $\log(D_0/(ge))$. First choose $\epsilon_0,\epsilon$ using the strict inequalities, then choose $\tau$ small enough that the errors summed over $k\le n^\tau$ and $g\mid k$ are $o(n)$. This proves the extension.

Writing $\widetilde F_m(\alpha)=(F_m(\alpha L)+F_m((1-\alpha)L))/2$, both terms have the proved first moment for $2/5<\alpha<3/5$. A prime contributes $L/2$ and each squarefree composite with an odd number of prime factors contributes zero. But for every fixed $2/5<a\le1/2$ there exist $c_a>0$ and arbitrarily large squarefree six-prime products with $\widetilde F_m(\alpha)\ge c_a L$ for **every** $\alpha\in[a,1-a]$. To see the cause, take one prime $p$ and five distinct primes in $(p^k,32p^k]$. When the cutoff includes the small prime together with any two of the large primes and excludes every triple of large primes, the alternating sum is exactly $6\log p$. A large enough fixed $k$ gives the stated band, uniformly in $p$. Thus even simultaneous first moments across this whole band leave positive composite contributions. [Lean proof and explicit example](../LegendreConjecture/FoldedProfiles.lean)

Averaging over *all* cutoffs eliminates every integer with three or more distinct prime factors. Termwise integration gives

$$
\frac1L\int_0^L F_m(x)\,dx
=\frac1{2L}\sum_{d\mid m}\mu(d)(L-\log d)^2 .
$$

A third finite difference of a quadratic is zero. For a prime $p$ the normalized integral is $\log p/2$, and for $m=pq$ with distinct primes it is $\log p\log q/\log(pq)$. This identifies a precise advantage of extending the cutoff range and the remaining semiprime contribution even if that extension succeeds. [Integral identities in Lean](../LegendreConjecture/FoldedProfiles.lean)

## An even-parity comparison sequence

The moving-cutoff first moments can be tested against an explicit sequence supported on composites. Give $m>1$ weight $b_m=\mu^2(m)(1+\mu(m))$. This doubles squarefree integers with an even number of prime factors and vanishes on every prime. For squarefree $m>1$ the complementary-divisor identity gives, for $0\le\alpha\le1$,

$$
\mu(m)F_m(\alpha L)=F_m((1-\alpha)L)-\mathbf1_{m\ {\rm prime}}L.
$$

For composites this is reflection of the finite difference at the sum of the logarithms of the factors. For a prime it is the identity $-\alpha L=(1-\alpha)L-L$. Thus the prime sum in an actual cell equals the unsigned reflected moment minus the Möbius-weighted moment. [Finite-difference reflection](../LegendreConjecture/FoldedProfiles.lean)

On the longer interval $(X,2X]$ one has $\sum_m\mu^2(m)F_m(\alpha L)=X+o(X)$ for **every** fixed $0<\alpha<1$. Partition it into blocks of length at most $X/\log^4 X$ and freeze $\alpha\log m$ on each block. The total replacement error is $O(\log^{-4}X\sum_{m\le2X}\tau(m))=o(X)$. Use square-divisor inversion on $k\le X^\epsilon$, where $0<\epsilon<(1-\alpha)/2$. The sum of the unit floor errors over $k,d$ and blocks is $O(X^{\alpha+\epsilon}\log^5 X)$. The contribution of larger square divisors is at most $X^{o(1)}\sum_{X^\epsilon<k\le\sqrt{2X}}(2X/k^2+1)=o(X)$. The same convolution with $U$ as above gives main term equal to the block length times $1+o(1)$, uniformly since all the frozen cutoffs tend to infinity. The prime number theorem gives $\sum_{X<p\le2X}\log p\sim X$.

Summing the reflection identity now gives $\sum_{X<m\le2X} b_m F_m(\alpha L)=X+o(X)$ for every fixed interior cutoff. Even all these asymptotic first moments are compatible, on the long interval, with zero mass on primes. The arithmetic sequence on an individual square interval still carries the original weight one. To distinguish it from this example using the reflection identity requires independent control of the parity-weighted moment in that individual interval.

### Testing fixed congruence information

The same comparison survives restriction to every fixed reduced residue class $a\bmod q$. On $(X,2X]$, both the squarefree sequence and the doubled even-parity sequence have folded first moment $X/\varphi(q)+o(X)$ for each fixed $0<\alpha<1$. In the square-divisor expansion only $k,d$ coprime to $q$ occur. The Chinese remainder theorem supplies density $1/(q[d,k^2])$. The convolution for the main term gains the factor $H_q$, the indicator of integers having all prime divisors in $q$, since $\sum_r H_q(r)/r=\prod_{\ell\mid q,\ \ell\ {\rm prime}}(1-1/\ell)^{-1}=q/\varphi(q)$. The signed local factor at each prime dividing $k$ is as before. Thus only $k=1$ contributes in the limit, and the factor $1/q$ gives $1/\varphi(q)$. The floor and tail errors used on the long interval are uniform for this fixed modulus. The prime number theorem in arithmetic progressions supplies prime mass $X/\varphi(q)+o(X)$, and reflection gives the claim for the doubled sequence. [Prime number theorem for fixed progressions](https://terrytao.wordpress.com/2009/09/24/the-prime-number-theorem-in-arithmetic-progressions-and-dueling-conspiracies/)

One also gets the unsigned first moment $2n/\varphi(q)+o(n)$ **in each square interval**, for fixed $0<\alpha<3/5$. With $d=ge$ as above, write $m=k^2 e j$. Now $j$ belongs to the class $a(k^2e)^{-1}\bmod q$. The endpoint phases acquire a fixed dilation $1/q$ and a root of unity depending on $h$ and $e\bmod q$. Split into the finitely many classes of $e$ and absorb that phase into the frequency coefficient. An indicator of a reduced class of $e$ is a finite linear combination of Dirichlet characters. In the bilinear sums these characters split over the two factors. In a Type I sum split the unweighted coordinate into progressions modulo $q$ before using the derivative test. The same progression split works for the unweighted positive Fourier majorant. Since $q$ is fixed, these changes preserve the strict power savings in the moving-cutoff proof. The square-divisor tail is bounded by its unrestricted estimate.

Consequently an empty cell would have Möbius-weighted folded moment $2n/\varphi(q)+o(n)$ on *each* reduced residue class, for every fixed cutoff $2/5<\alpha<1$, by reflecting the unsigned moment at $1-\alpha$. The long-interval construction shows explicitly how finitely many local congruence tests and all fixed-cutoff unsigned leading terms can coexist with zero weight on primes. Both statements keep $q$ fixed before passing to the limit.

## Which cutoff averages eliminate all higher products?

There is a converse to full-cutoff cancellation. Let $\nu$ be a finite signed Borel measure on $[0,1]$ of total mass one, with no atoms at the endpoints. Suppose its cutoff average vanishes on every sufficiently large squarefree product of three distinct primes and every sufficiently large squarefree product of four distinct primes. Then $\nu$ is Lebesgue measure on $[0,1]$. In particular the prime and semiprime weights computed by full integration are forced by these two cancellation requirements.

To see this put $P(t)=\int(\alpha-t)_+\,d\nu(\alpha)$, a continuous Lipschitz function. At a product whose prime factors have logarithmic shares $a_1,\ldots,a_j$, the normalized average is
$\sum_{S\subseteq\{1,\ldots,j\}}(-1)^{|S|}P(\sum_{i\in S}a_i)$.
The achievable share vectors are dense in the positive simplex. For any prescribed vector with sum one, take primes in intervals $(2^{2i}X^{a_i},2^{2i+1}X^{a_i}]$, adjusting endpoints to integers if necessary. Bertrand's postulate supplies a prime in each such interval (one can apply it to the ceiling of the left endpoint and allow an additive two at the right). The intervals are eventually disjoint, including when two exponents agree. The shares tend to $a_i$ and the products tend to infinity. Continuity therefore extends the vanishing conditions to both closed simplices.

Write $D(t)=P(t)-P(1-t)$. At $a+b+c=1$, cancellation at three factors gives $D(a)+D(b)+D(c)=D(0)$. Since $D(1-t)=-D(t)$, this says $D(a+b)-D(0)=(D(a)-D(0))+(D(b)-D(0))$ for $a,b\ge0$, $a+b\le1$. A continuous additive function on this interval is linear by rational subdivision. Hence the antisymmetric part of $P$ is affine.

For the symmetric part $Q(t)=(P(t)+P(1-t))/2$, take four shares $a,b,c,1-a-b-c$. Pair each term with the complement in the four-variable difference. The cancellation equation becomes

$$
Q(0)-Q(a)-Q(b)-Q(c)+Q(a+b)+Q(a+c)+Q(b+c)-Q(a+b+c)=0
$$

for all $a,b,c\ge0$ with $a+b+c\le1$. For every even $M$, set $a=b=1/M$ and $c=j/M$. The second differences of $Q(j/M)$ on this grid are constant, equal to the second difference at zero. The grid values consequently agree with a quadratic polynomial. Each even grid contains $0,1/2,1$, so that polynomial is the same on every even grid. By continuity $Q$ is quadratic throughout $[0,1]$. Adding the affine antisymmetric part shows $P$ is quadratic as well.

Finally the distributional second derivative of $P$ on $(0,1)$ is $\nu$. Explicitly, for a smooth test function $\phi$ compactly supported there, Fubini and two integrations by parts give $\int P(t)\phi''(t)\,dt=\int\phi(\alpha)\,d\nu(\alpha)$. The quadratic polynomial has constant second derivative. With no endpoint atoms and total mass one, the constant is one. This rules out an exact cancellation of every triple and quadruple by any probability measure supported in a proper closed interior cutoff band. It leaves room for inequalities or population estimates that use the actual positions of the products in a square interval.

Lean also proves a finite form of the interior-support obstruction. On a grid of length $M$, set $P_j=M P(j/M)$ and take $M$ large enough that the first two steps lie below the support and the last two above. The left differences are then one and two, while the last three values vanish. If all triple and quadruple differences vanished, the antisymmetric grid values would have constant first differences, and the symmetric grid values would have constant second differences. The endpoint data would force $P_{M-1}-P_M=1$, contradicting $P_{M-1}=P_M=0$. This argument needs only the grid configurations with shares proportional to $(1,j,M-1-j)$ and $(1,1,j,M-2-j)$. [Finite obstruction theorem](../LegendreConjecture/FoldedProfiles.lean)
