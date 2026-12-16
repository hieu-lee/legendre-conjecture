# The composite contribution to a missing strip

The [linear tests](31-erdos385-shifted-correlation.md) admit perturbations
that erase every shifted product at a grid start. Here we use an identity
that distinguishes the actual primes. It gives a pointwise main term on
**every** strip, with a remaining signed sum over two composite factors.
The lower bound on this signed sum is open.

Write $N=\lfloor\sqrt X\rfloor$, $r=\lfloor N/10\rfloor$ and take
$a=X+jr$, $j\ge0$, $a+r\le 2X$. For functions on the positive integers put
$$
 B(f,g)=
 \sum_{\substack{3N/5<m<7N/10\\a\le mn<a+r}} f(m)g(n).
$$
Both $m$ and $n$ are of order $N$, and $n>m$ for large $N$. For a given
$m$ the only possible $n$ is $\lfloor(a+r-1)/m\rfloor$. Each $n$ also
occurs at most once. If both entries are prime, the product works for every
endpoint $a+r\le b<a+2r$, since $mn<b$ and
$mn+m>b+\lfloor 2N/5\rfloor$.

## The arithmetic identity

Let $U\ge1$ and use $*$ for Dirichlet convolution. Subscripts $\le U$
and $>U$ truncate an arithmetic function on the indicated ranges. With
$\Lambda$ the von Mangoldt function, put
$$
 C_U(e)=\sum_{k\mid e,\ k>U}\Lambda(k),\qquad
 R_U(m)=\sum_{de=m,\ d,e>U}\mu(d)C_U(e).
$$
Vaughan's identity gives
$$
 \Lambda=I_U+R_U,\qquad
 I_U=\Lambda_{\le U}+\mu_{\le U}*\log-
      \mu_{\le U}*\Lambda_{\le U}*\mathbf1.
$$
Indeed $C_U=\Lambda_{>U}*\mathbf1$ and
$\mu*C_U=\Lambda_{>U}$. Write $P(m)=\mathbf1_{m\text{ prime}}\log m$
and $J_U=I_U+P-\Lambda$. Thus $P=J_U+R_U$ exactly, including at proper
prime powers. Define
$$
 M_U=B(P,J_U)+B(J_U,P)-B(J_U,J_U).
$$
The exact identity and its uniform main term at $U=\lfloor N^{1/40}\rfloor$
are
$$
 \boxed{\quad B(P,P)= M_U+B(R_U,R_U),\qquad
 M_U=\left(\frac{\log(7/6)}{10}+o(1)\right)N.\quad}
$$

The [Lean decomposition](../LegendreConjecture/Erdos385Vaughan.lean)
and [strip transfer](../LegendreConjecture/Erdos385TypeII.lean) prove
the finite identity, the sign constraints below and the implication from
two explicit estimates. The proof of the asymptotic for $M_U$ below is
on paper. It proves the first estimate, `PrincipalLower`, since
$\log(7/6)/10\ge1/70>1/100$. The second, `CompositeLower`, would follow
from
$$
 \sum_{\substack{3N/5<de<7N/10\\ a\le defg<a+r\\ d,e,f,g>U}}
       \mu(d)\mu(f) C_U(e)C_U(g)>-N/100.
$$
The two estimates give $F(b)>b+\lfloor 2(\lfloor\sqrt b\rfloor-1)/5\rfloor$
eventually. A failure in the indicated endpoint block forces
$B(R_U,R_U)=-M_U$ for **every** cutoff simultaneously.

## Where the sign can be negative

A nonzero summand of $B(R_U,R_U)$ requires two composite entries, each
with a factorization into two factors larger than $U$. There is a further
restriction on the positive factor of a negative summand. Regroup
$$
 R_U(m)=\sum_{tk=m,\ k>U}\Lambda(k)\sum_{d\mid t,\ d>U}\mu(d).
$$
If this is positive then for some prime power $k>U$ the inner sum is
positive. Let $D$ be the product of the distinct prime divisors of $t$
up to $U$. If $D\le U$, every squarefree divisor of $t$ up to $U$
divides $D$, and conversely every divisor of $D$ qualifies. Thus for
$t>1$ the inner sum is $-\mathbf1_{D=1}\le0$. At $t=1$ it vanishes.
Hence $D>U$. Multiplying these primes until first crossing $U$ gives
a squarefree divisor of $t$ in $(U,U^2]$ with at least two distinct
prime factors at most $U$.

The cancellation needed here concerns the product of the **two signed sums
over divisors**. Dropping every negative term or replacing a signed sum by
its absolute majorant does not prove the displayed lower bound.

## A reciprocal exponential sum

The uniform estimate for $M_U$ uses only short divisor sums against one
prime weight at a time. The following details fix the exponents and the
uniformity in the moving endpoint. Write $e(t)=\exp(2\pi i t)$.
For $Y\asymp N^2$, $1\le d\le N^{1/20}$, $1\le h\le N^{1/16}$
and any subinterval $J$ of $[cN,CN]$, with $0<c<C$ fixed, we claim
$$
 \sum_{j\in J}\Lambda(j)e(hY/(dj))\ll_\epsilon N^{15/16+\epsilon}.
$$
Put $Z=hY/(dN)$, so $N^{19/20}\ll Z\ll N^{17/16}$. We use the
[second derivative estimate](https://people.math.harvard.edu/~elkies/M229.19/vdc.pdf)
on an interval of length $O(M)$ where the second derivative has absolute
value comparable to $F/M^2$. The bound there is
$O(\sqrt F+M/\sqrt F)$.

Apply the same Vaughan identity to $\Lambda(j)$ here, with auxiliary
cutoff $W=\lfloor N^{1/6}\rfloor$. In $I_W$ group the short divisors
into $u\le W^2$. Their coefficients are bounded by $N^{o(1)}$, and
the remaining factor is unweighted or has a logarithm removable by partial
summation. The inner variable has scale $N/u$, with $F\asymp Z$.
Summing the second derivative bounds gives
$$
       N^{o(1)}(N^{1/3}\sqrt Z+N/\sqrt Z).
$$
This is smaller than the claimed bound.

In $R_W$ split both variables into dyadic ranges, with the larger
called $m\asymp M$ and the smaller $k\asymp K$, so $MK\asymp N$,
$N^{1/6}\ll K\ll N^{1/2}$. Both coefficient sequences are
$O(\log N)$ since $0\le C_W(k)\le\log k$. Put
$H=\lfloor N^{1/8}\rfloor$. Apply Cauchy–Schwarz in $m$, then the
van der Corput differencing inequality in $k$ with shifts $1\le l<H$.
For clarity, the latter inequality follows by averaging the sum of the
zero-extended sequence over $H$ translates and applying Cauchy–Schwarz
over the $O(K)$ positions. After summing over $m$ and interchanging the
sums, the remaining phase in $m$ is
$$
 \frac{hY}{dm}\left(\frac1{k+l}-\frac1k\right),
 \qquad F\asymp Zl/K.
$$
The conditions on $mk$ and $m(k+l)$ restrict $m$ to an interval.
The squared modulus of the bilinear sum, divided by $(MK)^2$, is at most
$$
 N^{o(1)}\left(
 \frac1H+\max_{1\le l<H}
  \left(\frac{\sqrt{Zl/K}}M+\sqrt{K/(Zl)}\right)\right).
$$
The first term in the maximum is $O(\sqrt{ZHK}/N)=O(N^{-5/32})$
and the second is $O(N^{-9/40})$. The diagonal term $1/H$ gives
the claimed exponent after taking square roots. The bound holds on all
the indicated subintervals and absorbs the logarithmic number of blocks.

## A finite version checked in Lean

An alternative estimate suffices, with a slightly smaller saving and
explicit constants. The [first-difference test](../LegendreConjecture/Erdos385Reciprocal.lean)
bounds the sum of $e(x/(j+r)-x/j)$ over any subinterval of $[A,2A)$
by $(1/2+\pi/8)(4A)^3/(xr)$ when $x>0$, $1\le r\le A$ and $4xr\le A^3$.
The next difference in the phase is exactly
$$
 \frac{xr}{(j+1)(j+r)}\left(\frac1j+\frac1{j+r+1}\right).
$$
It decreases and stays in the first half-period. The proof telescopes
the reciprocals of the corresponding chords of the unit circle.

Take $J$ shifts spaced by $\lceil A^2J/x\rceil$. The
[differencing inequality](../LegendreConjecture/Erdos385Differencing.lean)
then gives
$$
 \left|\sum_{j\in I}e(x/j)\right|^2\le 130 A^2/J
$$
for $I\subset[A,2A)$ an interval, $8J^2\le A$,
$2AJ^2\le x$ and $8xJ\le A^3$.
[Lean proof of the single sum](../LegendreConjecture/Erdos385ReciprocalSum.lean)

For $|a_m|,|b_k|\le B$ the
[bilinear bound](../LegendreConjecture/Erdos385Bilinear.lean) is
$$
 \left|\sum_{K\le k<2K}\sum_{m\in I_k}a_m b_k e(x/(mk))\right|^2
   \le 2 (MK)^2 B^4\left(\frac1H+\frac{12}{\sqrt J}\right),
$$
with arbitrary subintervals $I_k\subset[M,2M)$, positive integer
parameters, $H\le K$, $8J^2\le M$, $8 M K^2 J^2\le x$ and
$8xHJ\le M^3K^2$. The differencing inequality keeps the sum over
$m$ inside the absolute value for every nonzero shift.

For the reciprocal prime estimate above, take
$J=\lfloor N^{7/32}\rfloor$, $H=\lfloor N^{1/8}\rfloor$.
In the bilinear estimate $x=hY/d\asymp NZ$. Indeed
$MK^2J^2\ll N^{31/16}$ while $x\gg N^{39/20}$, and
$xHJ\ll N^{77/32}$ while $M^3 K^2\gg N^{5/2}$.
For the short-divisor terms use the single sum with
$A\asymp N/u$ and $x=hY/(du)\asymp AZ$. Then $A\gg N^{2/3}$,
$J^2\ll N^{7/16}$ and $ZJ\ll N^{41/32}=o(A^2)$.
The resulting exponent $121/128$ in place of $15/16$ still gives
$121/128+1/20=637/640<1$. The [parameter inequalities](../LegendreConjecture/Erdos385ReciprocalRange.lean),
[dyadic splitting](../LegendreConjecture/Erdos385DivisorBlocks.lean),
[short-block estimates](../LegendreConjecture/Erdos385ShortBlocks.lean)
and [assembly for the full Mangoldt sum](../LegendreConjecture/Erdos385PrimeReciprocal.lean)
are formalized. For the latter take its dyadic scale comparable to $N$,
its $W$ of order $N^{1/6}$, and its number of dyadic blocks of order
$\log N$. The power substitutions and passage to the discrepancy
estimate are on paper.

## Evaluating the short terms on each strip

On arguments $m\asymp N$, expand $I_U$ into terms
$\mathbf1_{d\mid m}$ and $\mathbf1_{d\mid m}\log m$ with $d\le N^{1/20}$
and coefficients of size $N^{o(1)}$. Replacing $\mathbf1_{d\mid m}$
in this expansion by $1/d$ gives the real function
$$
 L_U(v)=\sum_{d\le U}\frac{\mu(d)}d\log(v/d)
 -\left(\sum_{d\le U}\frac{\mu(d)}d\right)
  \left(\sum_{k\le U}\frac{\Lambda(k)}k\right).
$$
Uniformly on every fixed positive multiple range of $N$ this is $1+o(1)$.
In fact the [classical Mertens bound](https://arxiv.org/abs/2208.06141)
and partial summation give
$\sum_{d\le U}\mu(d)/d\ll_A(\log U)^{-A}$ and
$-\sum_{d\le U}\mu(d)\log d/d=1+o(1)$.
The limits follow by taking the value and derivative of $1/\zeta(s)$
at $s=1$ from the right. The remaining Mangoldt sum is $O(\log U)$
by Chebyshev's bound.

Replacing $P$ by $\Lambda$ and $J_U$ by $I_U$ in $M_U$ costs
$N^{1/2+o(1)}$. Indeed only $O(\sqrt N\log N)$ proper prime powers occur
in either coordinate, each in at most one pair, and every coefficient
is $N^{o(1)}$ by the divisor bound.

Here is the counting step for $B(I_U,\Lambda)$. Set $A=a-1$,
$B_0=a+r-1$ and $J=[a/(7N/10),a/(3N/5)]$.
Apart from $O(1)$ possible $n$ at the two ends, the number of choices of
$m$ divisible by $d$ for each $n\in J$ is
$$
    \left\lfloor B_0/(dn)\right\rfloor-\left\lfloor A/(dn)\right\rfloor.
$$
A logarithm of $m$ can be replaced by $\log(a/n)$ with error $O(1/N)$
per pair. For each of the two floor terms the fractional part can be
replaced by $1/2$ in the sum with weight $\Lambda(n)$ at cost
$O_\epsilon(N^{15/16+\epsilon})$, uniformly on subintervals.
Indeed apply the [Erdős–Turán inequality](https://math.berkeley.edu/~marks/papers/laczkovich_v17.pdf#page=30)
to the weighted points $Y/(dn)\bmod 1$ with $Y=A,B_0$ and cutoff
$\lfloor N^{1/16}\rfloor$. The total weight is $O(N)$ and the
nonzero frequencies satisfy the reciprocal estimate. Integrating the
resulting interval discrepancy over cuts in $[0,1]$ bounds the sawtooth
sum, also for points exactly at zero. Partial summation handles the
additional logarithm. Summing over $d$ costs at most
$N^{15/16+1/20+o(1)}=o(N)$. Consequently
$$
 B(I_U,\Lambda)=r\sum_{n\in J}\frac{\Lambda(n)}n L_U(a/n)+o(N)
               = r\log(7/6)+o(N)
$$
by the prime number theorem. For $B(\Lambda,I_U)$ sum over $m$ in
the original range and count multiples in $n$ by the same floor
difference. This gives the same main term.

For $B(I_U,I_U)$ expand both divisibility tests, with moduli $d,e$
respectively. Sum first over $m=e' d$ and count multiples of $e$ in
the other coordinate. The two fractional parts have phase $Y/(ed e')$.
Use cutoff $\lfloor N^{1/4}\rfloor$ this time. At frequency $h$ the
second derivative estimate applies with scale $N/d$ and
$F\asymp hN/e$ between constant multiples of $N^{19/20}$ and $N^{5/4}$.
The cost per pair of moduli is $O(N^{3/4+o(1)})$ by the same discrepancy
argument. Replace $\log n$ by $\log(a/m)$ as above and use partial
summation for both logarithms. Replacing the sums of the remaining
smooth functions on $d\mathbb Z$ by integrals with density $1/d$
costs $O(N^{o(1)})$ per pair of moduli by the elementary sum-integral
comparison. There are at most $N^{1/10}$ pairs. This gives
$$
 B(I_U,I_U)=r\int_{3N/5}^{7N/10} L_U(v)L_U(a/v)\,\frac{dv}v+o(N)
            = r\log(7/6)+o(N).
$$
Combining the three evaluations proves the asserted formula for $M_U$.

## Moving both Möbius cutoffs and removing small products

Here is a narrower sufficient estimate. The [two-dimensional estimate](33-erdos385-joint-divisors.md)
below extends the product cutoff from $\sqrt N$ to $N^{31/50}$.
The formal transfer uses that larger cutoff. This part of the analytic argument
uses [Robert–Sargos, Theorem 1](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=2)
and [Wang, (4.23)](https://arxiv.org/pdf/2611.41762#page=25).
It applies the latter preprint to partial sums on intervals, which is
important for the restriction on the smaller factor.

Take $D=\lfloor N^{17/100}\rfloor$, $V=\lfloor N^{1/50}\rfloor$.
The [two-cutoff identity](../LegendreConjecture/Erdos385Vaughan.lean)
takes the Möbius cutoff to be $D$ and the prime-power cutoff to be $V$.
In the earlier notation this changes the remainder to
$$
 R_{D,V}(m)=\sum_{de=m,\ d>D,\ e>V}\mu(d) C_V(e)
$$
and the short part to
$\Lambda_{\le V}+\mu_{\le D}*\log-\mu_{\le D}*\Lambda_{\le V}*\mathbf1$.
With the same prime-power correction and the corresponding principal
term $M_{D,V}$ we have the following uniform formula.
$$
 B(P,P)=\left(\frac{\log(7/6)}{10}+o(1)\right)N+\mathcal T,
$$
where **only** the following part of the signed sum remains:
$$
 \mathcal T=
 \sum_{\substack{3N/5<de<7N/10,\quad a\le defg<a+r\\
                  d,f>D,\quad e,g>V,\quad df>\sqrt N}}
       \mu(d)\mu(f) C_V(e)C_V(g).
$$
The [formal partition](../LegendreConjecture/Erdos385Outer.lean)
allows an arbitrary product threshold in its partition. At the larger cutoff it separates the lower bound for the
other terms, `InnerLower`, from the open estimate
$\mathcal T>-N/100$, `OuterLower`. In particular it preserves each
individual factor cutoff when imposing the joint cutoff.

### The prime against a short divisor

The largest modulus in the short part is now $DV\le N^{19/100}$.
The mean evaluation of $L_U$ above works with $D$ in the Möbius sums
and $V$ in the Mangoldt sum. Two short parts can still be handled by
the lattice estimate in the next subsection. With one prime weight, we
need the stronger discrepancy bound from the
[prime-coordinate calculation](07-prime-factors-in-the-square-strip.md).
Here are details at this endpoint and in the current normalization.

For a fixed subinterval of the prime coordinate $p\asymp N$, sum the
errors in the count of multiples of $l$ in $(A/p,B_0/p]$ against
$\Lambda(p)$, with arbitrary coefficients of modulus at most one on
$l\asymp N^t$, $0\le t\le0.19$. The expected count is $r/(lp)$.
All estimates are uniform on subintervals, so a smooth logarithmic
weight can be handled by partial summation. The end corrections for
the restriction on $m$ involve $O(1)$ values of $p$ per modulus.

Use [Vaaler's approximation](https://doi.org/10.1090/S0273-0979-1985-15349-2)
to the two sawtooth functions, with order $\asymp N^{t+\eta}$ for a
sufficiently small fixed $\eta>0$. The constant term in the majorants
costs $O(N^{1-\eta})$. For the principal trigonometric polynomial use
$$
 \frac{e(hB_0/(lp))-e(hA/(lp))}{h}
     =\frac{2\pi i}{lp}\int_A^{B_0} e(hy/(lp))\,dy.
$$
The factor after integration has order $N^{-t}$. In the error majorants
use the absolute values of the modulus coefficients and the nonnegativity
of $\Lambda$. Their nonconstant coefficients are $O(N^{-t-\eta})$.
It therefore suffices to save a fixed power over $N^{1+t}$ in
$$
        \sum_{h,l,p} b_h c_l\Lambda(p) e(hy/(lp)),
        \qquad h\asymp N^w,\quad 0\le w\le t+\eta,
$$
uniformly for $A\le y\le B_0$ and bounded $b_h,c_l$.
The letter $p$ in this sum runs through integers.

Apply Vaughan's identity on $p=uv$ with two cutoffs $N^{1/3}$.
For the bilinear part take the smaller exponent $z$ of $u,v$, so
$1/3\le z\le1/2$ up to $o(1)$. For the short part take $u$ to be the
product of the short divisors, of exponent $z\le2/3+o(1)$.
Coefficients after grouping are divisor-bounded. A restriction on $uv$
can be separated by truncated Perron inversion with endpoints at
half-integers, real part $1/\log N$ and height $N^{10}$. This costs
$O(\log N)$ in integral weight and $O(N^{-8})$ per term. Equivalently,
integrate the Fourier kernel for the interval in $\log(uv)$ up to
height $N^{10}$, using the distance $\gg1/N$ to its endpoints for
the tail bound.

Choose one of $u,lu,v,lv$ as the independent variable of exponent $z'$.
The remaining factors besides $h$ are grouped into a variable of
exponent $1+t-z'$. With phase size $N^{1+w-t}$ the four terms of
Robert–Sargos, relative to $N^{1+t+w}$ and up to $N^{o(1)}$, are
$$
 N^{-(z'+2t)/4},\quad N^{-(1+t+w-z')/4},\quad
 N^{-z'/2},\quad N^{-(1+w-t)/2}.
$$
Each saves more than $N^{-w}$ for $w\le t$ when $2t<z'<1-2t$.
At $t\le0.19$ the choices cover all the exponents above except
possibly the short part with $z\le t+0.005$. Indeed, for
$s=\min(z,1-z)$ one may choose $s$ or $s+t$ when $s>t$,
since $2t<1-3t$. In the excluded short case the $v$ weight is
one or a logarithm. Summing its second derivative estimate over $h,l,u$
costs at most
$$
 N^{w+t+z+(1+w-t)/2+o(1)}+N^{w+t+1-(1+w-t)/2+o(1)}.
$$
Both exponents are strictly below $1+t$. Compactness gives fixed slack
and permits the small extension to $w\le t+\eta$ throughout.
This proves the needed $o(N)$ error after the Fourier multipliers,
including all logarithmic losses. The same proof works in either
orientation of the strip. It follows that
$M_{D,V}=(\log(7/6)/10+o(1))N$.

### The joint cutoff

For $L_1,L_2\ge1$, $Q=L_1 L_2\le N^{0.54}$, count the pairs in the strip
with $L_1\mid m$ and $L_2\mid n$. We allow a weight $w(m,n)$ equal to a
product of one logarithm or one constant in each coordinate, with the
logarithms of the form $\log(m/d)$ and $\log(n/f)$ for $1\le d,f\le N$.
The result is
$$
 \frac rQ \int_{3N/5}^{7N/10} w(v,a/v)\,\frac{dv}{v}
       +O_\epsilon((N^2/Q)^{\beta+\epsilon}N^\epsilon),
       \qquad \beta=293/940 .
$$

To see the relevant scale, if $L_2\le4 L_1$, use $j=m/L_1$ as the
outer variable. The floor endpoints for the other variable are
$Y/(Qj)$, $Y=A,B_0$. Here
$j\le0.7N/L_1\le 1.4N/\sqrt Q<2\sqrt{Y/Q}$ for large $N$.
Otherwise use $j=n/L_2$. Then
$j\le B_0/(0.6NL_2)$, again below $2\sqrt{Y/Q}$ because
$B_0\le2X$, $A\ge X-1$, $B_0/A=1+O(1/N)$ and $L_2>4 L_1$.
The two end slices created in this orientation contain only $O(1)$
lattice points since $r=O(N)$ and the other coordinate is of order $N$.
In both cases the sawtooth sum has Wang's parameters $T=4Y/Q$ and
$\alpha=\kappa=0$. Equation (4.23) applies on every dyadic subinterval
of the outer range. Partial summation absorbs the logarithms. Moving the
inner coordinate to the curve $mn=a$ costs $O(N^{-1}\log N)$ per
point, and there are $O(N)$ points even without congruence conditions.
The sum-integral comparison for the main term and the possible change of
variables $v\mapsto a/v$ give the displayed integral.

For $B(I_{D,V},I_{D,V})$ use this estimate with $Q\le(DV)^2\le N^{0.38}$,
giving the same main term as before. For $df\le\sqrt N$ in the remainder,
expand
$$
 C_V(e)=\log e-\sum_{j\mid e,\ j\le V}\Lambda(j)
$$
and likewise for $g$. The restrictions $e,g>V$ are automatic here since
$d,f\le\sqrt N$. The congruence moduli are $L_1=dj$, $L_2=fk$, with
$j,k\le V$ including $1$ for a logarithmic term. Thus $Q\le N^{0.54}$,
and the multiplicity at a given $Q$ is at most the fourfold divisor function.
Summing the errors costs
$$
 N^{2\beta+0.54(1-\beta)+o(1)}=o(N),
 \qquad 0.54<\frac{1-2\beta}{1-\beta}=\frac{354}{647}.
$$
Here one can take any sufficiently small fixed loss in the sawtooth bound.

In the main term set $A_V=\sum_{k\le V}\Lambda(k)/k$. The integrand
after removing $r$ and $dv/v$ is
$$
 \sum_{\substack{d,f>D\\ df\le\sqrt N}}\frac{\mu(d)\mu(f)}{df}
       (\log(v/d)-A_V)(\log(a/(vf))-A_V).
$$
For fixed $d$ the $f$ sum, including the second parenthesis, is
$O_B((\log N)^{-B})$ for every fixed $B$, uniformly in the upper
endpoint, by the Mertens bound and partial summation. The absolute
cost of the $d$ sum is $O(\log^2 N)$. This proves that all the removed
terms together contribute $o(N)$. The argument explains why one can
discard them in the signed sum. It does not estimate the sum of their
absolute values.

## Replay of the formal portion

Run the targeted command below.
```sh
LEAN_NUM_THREADS=1 lake --wfail build +LegendreConjecture.Erdos385Outer +LegendreConjecture.Erdos385PrimeReciprocal
```
The project axiom checker imports the constituent modules. The statement
`overshootDiverges_of_typeII` explicitly retains both quantitative inputs.
