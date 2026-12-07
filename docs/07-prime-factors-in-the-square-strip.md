# Sieving a prime factor in each square interval

Let $A=n^2$, $B=n^2+2n$ and $I_n=(A,B]\cap\mathbb N$. Two estimates on this page hold for every sufficiently large $n$. First, $I_n$ contains $\gg n/\log^2 n$ squarefree products $kq$, where $n<q\le 2n$ is prime, $\Omega(k)\le6$, and every prime divisor of $k$ is at least $n^{7/144}$. Second, the total weight $\log p$ of semiprimes $pq\in I_n$ with $n^\beta<p\le q$ is at most $(4\log(6-5\beta)+o(1))n$ for each fixed $4/5\le\beta<1$. The following are written derivations from published exponential-sum and sieve estimates. The formal prime-extraction theorem uses a strict upper bound on the contribution of all squarefree composites. [Finite prime criterion](../LegendreConjecture/SquarefreeFold.lean)

## Distribution in the cofactor

For $P=n^\alpha$, $4/5\le\alpha\le1$, let $J$ be any subinterval of $(P,2P]$. Define

$$
r_\ell(J)=\sum_{p\in J,\ p\ {\rm prime}}\log p
\left(\left\lfloor B/(\ell p)\right\rfloor-
\left\lfloor A/(\ell p)\right\rfloor-\frac{2n}{\ell p}\right).
$$

For each fixed $0<d<6/5-\alpha$ there exists $c>0$ such that
$\sum_{\ell\le n^d}|r_\ell(J)|\ll n^{1-c}$. The saving is uniform on compact subsets of these parameter ranges. A factor $\tau(\ell)^C$ for fixed $C$ costs $n^{o(1)}$.

To prove this estimate put arbitrary coefficients $|c_\ell|\le1$ on the moduli. Split at dyadic scales $\ell\asymp n^\delta$, and put $\Sigma=\alpha+\delta$. Each floor difference has error at most one, so $\Sigma<1$ with fixed slack already suffices. For larger $\Sigma$, replace the prime weight by the von Mangoldt function. The contribution of prime powers to the original floor discrepancy is $O(n^{\delta+\alpha/2+o(1)})$. Write $e(v)=\exp(2\pi i v)$ and take Vaaler's approximation to the sawtooth at order $K\asymp n^{\max(0,\Sigma-1)+\epsilon}$. Its signed Fourier coefficients have the form $a_h/h$, with $a_h$ bounded. The error is majorized by the nonnegative Fejér polynomial divided by $2(K+1)$. Thus its constant term at both endpoints costs $O(n^{\Sigma+o(1)}/K)$. With nonnegative von Mangoldt weights one can use the absolute values of the modulus coefficients in the majorant. In the main difference use

$$
\frac{e(hB/(\ell p))-e(hA/(\ell p))}{h}
=\frac{2\pi i}{\ell p}\int_A^B e(hx/(\ell p))\,dx .
$$

The nonzero frequencies in the main term and the majorant reduce to bounding dyadic sums
$\sum_{h,\ell,p}a_h c_\ell\Lambda(p)e(hx/(\ell p))$ by $O(n^{\Sigma-c_0})$ for $h\asymp n^\eta$, $0\le\eta\le\max(0,\Sigma-1)+O(\epsilon)$, and $A\le x\le B$. The main-term multiplier is $O(n^{1-\Sigma})$, and the majorant multiplier is $O(1/K)$. Dyadic splitting costs logarithms. The smooth weights $P/p$ and $n^\delta/\ell$ can be absorbed into the coefficient or separated over factors. [Vaaler's trigonometric majorants](https://doi.org/10.1090/S0273-0979-1985-15349-2)

Use Vaughan's identity with both cutoffs $P^{1/3}$. The Type I terms have $uv\in J$, $u\asymp n^\mu$ with $\mu\le2\alpha/3+o(1)$, a divisor-bounded $u$ coefficient, and a $v$ weight of $1$ or $\log v$. The Type II terms have both factors above $P^{1/3}$ and divisor-bounded coefficients on both. Dyadically split and relabel by smaller scale in Type II. Where coefficient separation is needed, put the two endpoints of the product condition at half-integers. Truncated Perron inversion at height $n^{10}$ on the line $1/\log n$ separates the condition with $O(\log n)$ kernel mass and $O(n^{-8})$ error per term. [Vaughan, *Sommes trigonométriques sur les nombres premiers*](https://personal.science.psu.edu/rcv4/publications.html)

For a standalone variable of size $M=n^m$, a second variable $N\asymp n^{\Sigma-m}$ and $H\asymp n^\eta$, take $X\asymp n^{2+\eta-\Sigma}$. The reciprocal-phase estimate of Robert and Sargos for exponents $(1,-1,-1)$ is

$$
(HNM)^{1+o(1)}
\left[\left(\frac{X}{HNM^2}\right)^{1/4}
 +(HN)^{-1/4}+M^{-1/2}+X^{-1/2}\right].
$$

It permits an arbitrary joint coefficient on the first two variables and an independent coefficient on the third. Here $o(1)$ means that any fixed positive power loss is allowed. Relative to $HNM$, each term saves strictly more than $n^{-\eta}$ when $t=\Sigma-1\ge0$ and $2t<m<1-2t$. Indeed the four exponent conditions are $m>4\eta+2-2\Sigma$, $m<\Sigma-3\eta$, $m>2\eta$, and $\eta<2-\Sigma$. Check first at $\eta=t$, then decrease $\eta$. [Robert and Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)

One may assign $u,\ell u,v,$ or $\ell v$ to the standalone variable. Grouped coefficients are divisor-bounded. The four resulting admissible intervals for $\mu$ have length $5-4\Sigma$ and successive left endpoints
$2t-\delta,\ 2t-\delta+t,\ 2t,\ 3t$.
The gaps between these endpoints are $t,1-\alpha,t$. Since $\Sigma<6/5$ and $\alpha\ge4/5$ the intervals overlap. Their union is $(2t-\delta,2-\Sigma)$, which contains $[\alpha/3,2\alpha/3]$. This covers Type II and the Type I terms above the lower endpoint.

For smaller $\mu$, retain $uv\in J$ as an interval in $v$. Put $V\asymp n^{\alpha-\mu}$ and $\lambda\asymp hx/(\ell u V^2)$. The first derivative test at small $\lambda$ and the second derivative test otherwise bound the inner sum by $O(\sqrt{\lambda V}+\lambda^{-1})$, uniformly on subintervals. Partial summation handles $\log v$. Summing the two bounds over $h,\ell,u$ gives exponents $3\eta/2+\delta/2+\mu+1-\alpha/2$ and $2\Sigma-2$. At $\eta=t$ the first is $\Sigma+\delta+\mu-1/2$. For $\mu$ near or below $2t-\delta$ we have $\delta+\mu<1/2$ because $2t<2/5$. Both estimates have slack. Compactness allows a sufficiently small positive $\epsilon$ in the frequency cutoff and covers a neighborhood of $\Sigma=1$ on both sides. This proves the discrepancy estimate after choosing $c_\ell$ to be the sign of the remainder.

## Upper and lower sieves for the cofactor

In an exponent slice $n^a<p\le n^b$, choose $d<6/5-b$. Sieve the cofactor from above with Selberg weights of support $s\le R=n^{d/2}$. If $pq\in I_n$ and $p\le q$ are prime then $q>n$. The sieve square majorizes its prime indicator. The minimizing quadratic form has value $1/G(R)$ with $G(R)=\sum_{j\le R}\mu^2(j)/\varphi(j)\ge\log R$. The total error is bounded by $n^{o(1)}\sum_{\ell\le R^2}|r_\ell|$ on each dyadic prime block, since $\ell=[s,t]$ has at most $\tau(\ell)^2$ representations and $|\lambda_s|\le1$. The main term is at most $(2n/G(R))\sum\log p/p\le(4(b-a)/d+o(1))n$ by the prime number theorem. Refine a finite partition of $[\beta,1]$. Its limiting integral is $4\int_\beta^1 du/(6/5-u)=4\log(6-5\beta)$. [Selberg weights and the small-factor bound](05-squarefree-fold-and-semiprimes.md)

For the lower sieve set $a_k=\sum_{n<q\le2n,\ q\ {\rm prime},\ kq\in I_n}\log q$. Its support satisfies $n/2<k\le n$. At fixed $k$ the interval for $q$ has length $2n/k<4$, so $a_k\le4\log(2n)$. The divisor sums of this nonnegative sequence equal $X_n/\ell+r_\ell((n,2n])$ with $X_n=2n\sum_{n<q\le2n}\log q/q\sim2n\log2$. Thus the sieve density is $1/p$ with the usual one-dimensional Mertens product. At level $D=n^d$, $d<1/5$, the linear lower sieve leaves $\gg n/\log n$ weight free of all primes below $n^\kappa$ for $2\kappa<d$. Each product has a unique prime factor above $n$, and dividing by $\log(2n)$ counts distinct products. [Iwaniec, *A new form of the error term in the linear sieve*](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf#page=2)

To restrict the number of prime factors, set $d=7/36$, $a=7/144$, $b=7/40$, $D=n^d$, $z=n^a$, $y=n^b$. On the $z$-rough cofactors use Richert's weight

$$
w(k)=1-\sum_{z\le p<y,\ p\mid k}\left(1-\frac{\log p}{\log y}\right).
$$

For squarefree $k$ the sum is at least $\Omega(k)-\log k/\log y$. Thus $w(k)>0$ forces $\Omega(k)\le6$. Nonsquarefree rough cofactors have total positive mass $O((n/z+\sqrt n)\log n)$ by summing $n/p^2+1$ for $z\le p\le\sqrt n$. To bound the weighted total from below, sieve the first term from below at level $D$ and each subtracted term from above at $D/p$. For sieving divisors $j$ in the latter terms, $(j,p)=1$, so their remainders are precisely $r_{pj}$. The total error including multiplicities is bounded by $n^{o(1)}\sum_{\ell\le D}|r_\ell|$. All sieve ratios lie in fixed compact ranges and $D/p\ge n^{d-b}$. When $D/p<z$, use upper sifting limit $D/p$, giving the same asymptotic main factor $2/\log(D/p)$.

With the dimension-one functions $f(4)=2e^\gamma\log(3)/4$ and $F(s)=2e^\gamma/s$ for $s\le3$ (with the preceding interpretation for $s<1$), the subtracted main terms divided by the lower main term tend to

$$
\frac1{f(4)}\int_a^b(1-t/b)F((d-t)/a)\,\frac{dt}{t}
=\frac{\log(18/5)+\log(2/15)/9}{\log3}<1.
$$

The strict inequality is equivalent to $(6/5)^9(2/15)<1$. There is therefore $\gg n/\log n$ positive mass on squarefree cofactors with at most six factors. Each product contributes at most $\log(2n)$, which gives the count claimed above. [Jurkat and Richert, *An improvement of Selberg's sieve method I*](https://doi.org/10.4064/aa-11-2-217-240)

## Testing the prime lower bound

At the midpoint cutoff, the total squarefree folded weight is $2n+o(n)$. For the split at $\alpha=0.01$, $\beta=0.9999$, the preceding large-prime estimate and the small-prime bound leave the sufficient threshold

$$
\limsup_{n\to\infty}\frac{T_{\rm mid}(n)+E(n)}n
<2-4\log(100/99)-4\log(1.0005)=1.957799\ldots .
$$

Here $T_{\rm mid}$ is the semiprime weight in the middle range and $E$ is the signed weight of squarefree composites with at least four prime factors and even parity. The normalized dyadic mean on the left is about $0.9898$. Estimating its supremum requires control of the two terms *in the same cell*. [Definitions, dyadic mean and prime-extraction identity](05-squarefree-fold-and-semiprimes.md)

A second test starts with Buchstab's identity, sifting at $n^\zeta$ and subtracting the terms for a least prime factor $n^u$, $\zeta\le u\le1$. Normalize the counts by $n/\log n$. The first ordinary linear-sieve lower main term is $2e^{-\gamma}f(1/\zeta)/\zeta$, using the elementary floor-error level arbitrarily close to $n$. The switched upper main terms from the cofactor sequence have cost density $2e^{-\gamma}F(d(u)/u)/u^2$ when a level $n^{d(u)}$ is available. This follows by partial summation of the prime weight and the Mertens product up to $n^u$. For $0<\zeta\le1/2$, even using the optimistic envelopes $f\le1$, $F\ge1$ up to $u=4/5$, the remaining budget is at most $2e^{-\gamma}/(4/5)$. The last branch, with $d(u)=6/5-u$, costs

$$
4\int_{4/5}^1\frac{du}{u(6/5-u)}
=\frac{10}{3}\log(5/2)>2.5 .
$$

For $\zeta>1/2$ the starting lower sieve has $f(1/\zeta)=0$. Thus these particular upper and lower estimates yield no positive lower bound for the prime count. The discrepancy theorem supplies arithmetic information about a prime coordinate, but the independent upper estimates spend too much of it on composites.

## What the semiprimes cost after full cutoff integration

After full cutoff integration, a squarefree semiprime $pq$, $p<q$, contributes $U(pq)=\log p\log q/\log(pq)$. All squarefree products with three or more factors vanish. The doubled even-parity sequence therefore gives exactly twice the true semiprime mass and zero prime mass. Its leading semiprime contribution has a particularly simple distribution across factor sizes.

For fixed $0<a<b<1$, sum $U(pq)$ over all $N\le n<2N$ and $pq\in I_n$ with $n^a<p\le n^b$. Divide by $\sum_{N\le n<2N}n$. The limit is $b-a$. Indeed put $u=\log p/\log N$. Up to relative errors $O(1/\log N)$ on this compact exponent range, the cofactor weight $\log q/\log(pq)$ is $1-u/2$. The prime number theorem for $N^2/p<q\le4N^2/p$ gives normalized density $2\,du/(2-u)$ for the original weight $\log p$. Multiplying the two factors gives exactly $du$. Changing the endpoints from $N^a,N^b$ to $n^a,n^b$ costs only the two fixed-ratio boundary bands, which have vanishing normalized weight. The endpoint bounds above and in the first-moment argument show that their tails vanish as $a\downarrow0$, $b\uparrow1$. The total normalized semiprime mean is therefore one. Its normalized mean under doubled even parity is two, the same as the original predicted combined mass of primes and semiprimes. [Midpoint density calculation and parity comparison](05-squarefree-fold-and-semiprimes.md)

This gives a numerical test of a prospective sieve improvement. For $p$ of exponent $u$, the ordinary Selberg upper main term at cofactor level $n^{d(u)}$ charges at most $4(1-u/2)\,du/d(u)$ in the normalization above. Even inserting the hypothetical level $d(u)=2-u$, the full size exponent of $q$, gives $2\,du$ throughout. Its total is exactly two. A proof along this route would require a strict saving somewhere, with adequate control elsewhere, as well as a lower bound for the integrated mass in each cell. The calculation evaluates the ordinary sieve main term and does not assert that the hypothetical distribution level holds.

## A comparison with actual primes up to the square root

There is an independent, fully formalized lower bound for integers with large least prime factor. For every fixed $c<1$ and all sufficiently large $n$, more than $cn/\log n$ squarefree integers in $I_n$ have least prime factor greater than $n^{1/48}$. For every $n\ge1$ there is at least one integer meeting the least-factor bound, and it has at most 95 prime factors with multiplicity. [Block sieve, transfer and asymptotic in Lean](../LegendreConjecture/BlockSieve.lean)

Here the reference sample is the set of primes through $n$. Choose $z=2^{2^J}$ with $z^{24}\le n<z^{48}$. Group primes up to $z$ into disjoint blocks $(Y,Y^2]$ and a first block $\{2\}$. The total reciprocal mass of a block is at most two, since an integer through $Y^2$ cannot have two distinct prime divisors larger than $Y$. On successive blocks in decreasing size use even Bonferroni orders $8+2i$. The total of the relative differences between the upper and lower row means is at most $1/2$. If $M$ denotes the product of the upper means, the lower sieve in a translated interval of length $2n$ has main term at least $nM$. The upper sieve in the reference interval $(0,n]$ has main term $nM$. Comparing these two inequalities eliminates $M$. Every prime in $(z,n]$ survives the reference sieve.

The explicit floor error in this comparison is at most $(2J+4)R$, where $R$ is the product of the block endpoints raised to the corresponding odd truncation orders. The exact exponent sum is $22\cdot2^J-2J-13$ in base two, and in particular $R\le z^{22}$. Removing nonsquarefree survivors costs at most $4n/z$, by counting multiples of prime squares and using uniqueness of the square multiple for a fixed large-square cofactor. If $C(n)$ counts the squarefree integers satisfying the least-factor bound, the combined estimates give $(\pi(n)-C(n))_+z\le7n$ for all sufficiently large $n$. Since $z>n^{1/48}$, the prime number theorem yields the claim. The all-index existence result uses the finite lower sieve directly and $n^2+1$ at small indices.

## The full integrated mass in an individual interval

Write $J(m)=(\log m)^{-1}\int_0^{\log m}F_m(t)\,dt$ for $m>1$. A lower bound of the correct order can be obtained even without an asymptotic formula for this mass. There are absolute constants $c_0,C_0>0$ such that for every sufficiently large $n$,

$$
c_0 n\le\sum_{m\in I_n,\ \mu^2(m)=1}J(m)\le C_0 n.
$$

For the lower bound use the weighted proof of Iwaniec and Laborde on $(x-y,x]$ at $y=x^{9/20}$. Their positive lower bound for $W(\mathcal A)$ in Section 7 is $\gg y/\log x$. In their notation $a=6$, $\log D/\log x$ approaches $19/35$ and the initial sifting limit is $z=D^{1/6}>x^{0.08}$ for sufficiently small fixed losses in the level. All terms subtracted from the initial count $S(\mathcal A,z)$ in equation (3) have nonnegative coefficients. Discarding integers with a prime divisor below $z$ therefore does not decrease $W$. The combinatorial lower bound of their Lemma 1, applied to the remaining sequence, supplies $\gg y/\log x$ primes or products of two primes with least prime factor at least $z$. Equivalently one can first remove repeated large prime factors when applying the pointwise squarefree sieve weight. Their total cost in this shorter interval is $O(x^{o(1)}(y/z+x^{1/3}))$, by counting $k^2\mid m$ up to $k=x^{1/3}$ and then by the cofactor $m/k^2$ for larger $k$. For fixed cofactor the interval of possible $k$ has length at most $y/(\sqrt{x-y}\sqrt{m/k^2})<1$. [Iwaniec and Laborde, equation (3) and Lemma 1](https://www.numdam.org/item/10.5802/aif.848.pdf#page=4) · [Positive lower main term in Section 7](https://www.numdam.org/item/10.5802/aif.848.pdf#page=19)

Starting at $B=n^2+2n$, peel off consecutive intervals of this length, each with its own right endpoint $x$, as long as the lower endpoint stays at least $A=n^2$. Their total length is $2n-O(n^{9/10})$. The intervals contain no squares. A prime contributes $\log m/2$, and a qualifying semiprime contributes $\log p\log q/\log m\ge(\log p)/2\gg\log n$. Summation yields the lower bound. For the upper bound, primes in $I_n$ contribute $O(n)$ by the ordinary interval upper sieve. The semiprime weight is at most $\log p$ for $p\le q$. Split at $p=n^{4/5}$ and apply the small-factor and large-factor estimates already proved. [Integral identities](../LegendreConjecture/FoldedProfiles.lean) · [Interval upper sieve](../LegendreConjecture/SquareIntervalUpper.lean)

The full integral has a direct expression using the classical von Mangoldt function $\Lambda$ and Dirichlet convolution:

$$
2J(m)=\Lambda(m)+\frac{(\Lambda*\Lambda)(m)}{\log m}.
$$

Indeed, pointwise multiplication by $\log$ is a derivation of Dirichlet convolution. Apply it to $\log=\mathbf1*\Lambda$ and then convolve with $\mu$. This gives $\mu*(\log^2)=\log\cdot\Lambda+\Lambda*\Lambda$, exactly the integrated divisor identity. Here $\log^2$ is the pointwise square and $\mathbf1$ is the arithmetic function equal to one at positive integers. [Lean identity](../LegendreConjecture/FoldedProfiles.lean)

One can pass between the squarefree and unrestricted integrated masses with error $O(n/\log n)$ in every sufficiently large cell. To see this, the full integral vanishes for three or more distinct prime factors. A prime power $p^j$, $j\ge2$, contributes at most $\log p$. Even powers are squares, and for each remaining exponent consecutive powers are separated by more than the square-interval length near $n^2$. Their total is $O(\log^2 n)$. A product of powers of two distinct primes contributes $\log p\log q/\log m\le\min(\log p,\log q)$, regardless of the two positive exponents.

Set $Y=\log^3 n$, $T=\log^8 n$. The number of multiples of $p^2$ in $I_n$ for any $p>Y$ is $O(n/Y+n^{2/3})$ in total, using the same split at $n^{2/3}$ as in the square-divisor estimate. Multiply this by $O(\log n)$ for their total weight. For the rest choose a repeated prime $p\le Y$ and write $m=p^a q^b$, $a\ge2$. Terms with $p^a>T$ cost $O((nY/T+Y\log n)\log Y)$: for fixed $p$, the sum of $1/p^a$ over this tail is at most $2/T$, and there are $O(\log n)$ exponents. If $p^a\le T$ and $b\ge2$, for fixed $p^a,b$ the interval for $q$ has bounded length by the mean value theorem. This gives only a polylogarithmic cost. Finally for $b=1$ the interval upper sieve bounds the number of $q$ by $O(n/(p^a\log n))$, uniformly for $p^a\le T$. Use $\sum_p\sum_{a\ge2}\log p/p^a<\infty$. Combining these estimates proves the stated error. [Square-divisor count](05-squarefree-fold-and-semiprimes.md) · [Kernel-checked bound on prime powers](../LegendreConjecture/PrimePowers.lean)

Thus the full integral is positive of order $n$ in every cell and the repeated-factor contribution is lower order. A prime-free cell could still supply that entire order of magnitude through its squarefree semiprimes. The lower and upper constants proved here do not exclude that possibility.

The argument also restricts a possible counterexample. If $I_n$ is prime-free for a sufficiently large $n$, it must contain $\gg n/\log n$ squarefree semiprimes $pq$ with
$n^{0.16}<p\le n^{1-\delta}<q$ for some absolute $\delta>0$. Indeed, the shorter-interval lower sieve supplies $\gg n/\log n$ two-factor products with least prime at least $x^{0.08}>n^{0.16}$ in the above packing. For $\beta$ close to one, the number with $p>n^\beta$ is at most $(4\log(6-5\beta)+o(1))n/(\beta\log n)$ by the cofactor upper bound. Choose $\beta=1-\delta$ so that this consumes less than half the lower bound. Known estimates allow this many semiprimes with the indicated factor sizes.

## Testing a moment estimate on the cofactor intervals

Each multiplicative dyadic shell $P<p\le2P$ in the preceding range contains only $O_\delta(n/\log^2 n)$ semiprimes $pq\in I_n$. There are $O(P/\log P)$ choices of $p$. For each, the ordinary interval sieve gives $O((n/P)/\log(n/P))$ choices of $q$, uniformly since $n^{0.16}/2\le P\le n^{1-\delta}$. Thus a prime-free cell would need contributions from $\gg_\delta\log n$ different shells. This makes a possible use of moment estimates quite precise.

Write $P=n^u$, $X=n^2/P$, $H=n/P$ with $u$ in a fixed compact subinterval of $(0,1)$. The cofactor intervals have starts $t_p=n^2/p$ in $[X/2,X]$ and lengths $h_p=2n/p$ in $[H,2H]$. Even for adjacent integers the starts are separated by $\gg n^2/P^2=H^2$. Let $\vartheta(t)$ denote the sum of logarithms of the primes through $t$. Consider the following **unproved hypothesis** for some fixed $r>2$, uniformly on those scales:

$$
\int_{X/3}^{2X}\ \sup_{H\le h\le 2H}
|\vartheta(t+h)-\vartheta(t)-h|^r\,dt
\ll XH^{r/2}(\log X)^{O(1)}.
$$

For any fixed $\eta>0$, a discrepancy above $\eta H$ at $(t_p,h_p)$ persists above $\eta H/2$ on an interval of starts of length $\gg_\eta H/\log X$. Indeed moving two endpoints by $v$ changes the prime weight by at most $2(|v|+1)\log(3X)$. These intervals of starts are disjoint. The number of exceptional $p$ is consequently

$$
\ll_{\eta} XH^{-1-r/2}(\log X)^{O(1)}
=P\,n^{-(r/2-1)(1-u)}(\log n)^{O(1)} .
$$

The saving over $P$ suffices even after excluding the nonprime choices of $p$ and allowing powers of logarithms for endpoint weights. At $r=2$ this argument gives only $P$ times logarithms, too large compared with the $\asymp P/\log P$ primes sampled. Under the stated higher moment bound, summation over the good primes, followed by $\eta\downarrow0$, would give the true semiprime mean $(b-a)n+o(n)$ **in each cell** for every fixed exponent band $[a,b]$ in the range of uniformity. Here the actual summand is $(\log p/\log(pq))\log q$, and $\log(pq)=2\log n+O(1/n)$ throughout the cell. Replacing the exceptional terms using the trivial $O(H\log X)$ upper bound costs $o(n)$ even after summing the dyadic shells. This is a conditional deduction about semiprimes; without an independent lower bound for the combined integral exceeding that semiprime mass, it would still leave the prime assertion undecided.
