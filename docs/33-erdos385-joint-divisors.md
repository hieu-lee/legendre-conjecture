# A joint divisor estimate by two-dimensional Poisson summation

This argument on paper extends the range that can be removed from the
[composite pairing](32-erdos385-composite-pairing.md). It uses the
square-root spacing estimate of
[Robert and Sargos, Theorem 2](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12).
The critical step is to group the **two dual frequencies** by their product
before taking a fourth moment.

## Uniform estimate

Use $N$, $a$ and $r$ as in the preceding note. Put $c=3/5$, $b=7/10$.
For positive integers $u,v$ write
$$
 E(u,v)=\sum_{\substack{cN<m<bN,\ a\le mn<a+r\\ u\mid m,\ v\mid n}} w(m/N,n/N)
   -\frac{r}{uv}\int_c^b w(s,a/(N^2s))\,\frac{ds}s.
$$
Here $w$ is any fixed smooth function on a neighbourhood of the possible
arguments, with a smooth compactly supported extension into the positive
quadrant. In particular $1,\log s,\log z,(\log s)(\log z)$ on those
arguments are allowed. For fixed $0<\delta<2/3$ we have, for some
$\sigma=\sigma(\delta)>0$,
$$
              \sum_{uv\le N^{2/3-\delta}} |E(u,v)|\ll_{w,\delta} N^{1-\sigma}.
              \tag{1}
$$
All estimates are uniform for the allowed $a$. Equivalently we may sum
$E(u,v)$ with arbitrary coefficients $|c_{u,v}|\le1$. The coefficients
may depend jointly on the two moduli and on the endpoint. In the application
to the composite pairing, divisor-bounded coefficients cost $N^{o(1)}$.

## Smoothing and transformation

Fix a small $\eta>0$ in terms of $\delta$. Replace the two interval tests
by smooth cutoffs $A(m/N)$ and $W((mn-a)/N)$ taking values between zero
and one. They agree with the interval indicators away from distances at
most $N^{-\eta}$ from the endpoints in the scaled variables, and each
derivative of order $j$ costs $O_j(N^{j\eta})$. At the two $m$ boundaries
there are $O(N^{1-\eta})$ choices of $m$ and $O(1)$ partners per $m$.
At the product boundaries there are $O(N^{1-\eta})$ integers $mn$, each
with $N^{o(1)}$ factorizations. A pair belongs to at most $N^{o(1)}$
modulus pairs by the divisor bound. Thus the total cost in the counts is
$O(N^{1-\eta+o(1)})$, regardless of the signs. The same bound for the
main terms follows from $\sum_{uv\le N}1/(uv)\ll\log^2 N$.

Apply [Poisson summation](https://www2.math.upenn.edu/~gressman/analysis/14-poisson.html)
in the two lattice coordinates. Put $\alpha=a/N^2$. With $e(x)=e^{2\pi i x}$
the frequency $(h,k)\in\mathbb Z^2$ has contribution
$$
 \frac N{uv} \int_{s>0}\int_{\mathbb R}
 A(s) W(t) w\left(s,\frac{\alpha+t/N}s\right)
 e\left(-N\left(\frac{hs}u+\frac{k\alpha}{vs}\right)
              -\frac{kt}{vs}\right)dt\,\frac{ds}s .                 \tag{2}
$$
Indeed $s=m/N$, $t=(mn-a)/N$ and the Jacobian is $N/s$.
The zero frequency gives the smoothed main term, up to $O(1/(uv))$
by the mean value theorem on the second argument of $w$.

In the original coordinates $m,n$, the smoothed function has support
of area $O(N)$, and every derivative of total order $j$ costs
$O_j(N^{j\eta})$ there. Integrating by parts in both variables bounds
(2) by
$$
 \ll_B \frac{N}{uv}
 (1+|h|/(uN^\eta))^{-B}(1+|k|/(vN^\eta))^{-B}.
$$
Hence the total contribution outside $|h|\le uN^{2\eta}$,
$|k|\le vN^{2\eta}$ is $O(N^{-10})$ by taking $B$ large in terms of
$\eta$. One may use constant multiples of these cutoffs on dyadic boxes.

Split the positive moduli into dyadic ranges $u\asymp U$, $v\asymp V$
and put $D=UV$. Split nonzero $|h|,|k|$ dyadically at $H,K$.
If one frequency vanishes, the signs differ, or $H/U$ and $K/V$ are
not comparable within a sufficiently large fixed factor, the derivative
of the full phase in $s$ has magnitude
$\gg N\max(|h|/u,|k|/v)\gg N^{1/3+\delta}$
throughout the support. The higher derivatives are bounded by constants
times the same scale. Repeated integration by parts in $s$ makes the
total contribution of these boxes negligible.

## A stationary phase calculation

Consider positive frequencies with
$\lambda=H/U\asymp K/V$, and write $T=N\lambda$, $R=HK\asymp D\lambda^2$.
The following bounds are useful throughout:
$$
  D\le N^{2/3-\delta},\qquad
  D^{-1/2}\ll\lambda\ll N^{2\eta},\qquad
  T/D\gg N^{3\delta/2}.
$$
The lower bound on $\lambda$ uses **both** positive integer frequencies.
Define $p=h/(u\lambda)$ and $q=k/(v\lambda)$. These two real parameters
stay in a fixed compact subset of $(0,\infty)$. After the $t$ integration,
the phase is $-T(ps+\alpha q/s)$. Its unique critical point is
$s_0=\sqrt{\alpha q/p}$. On the positive axis
$$
 ps+\alpha q/s = 2\sqrt{\alpha p q}+z^2,\qquad
 z=\sqrt{p/s}\,(s-s_0).
$$
The change of variable and its inverse have bounded derivatives of every
fixed order on the fixed compact ranges in use. This includes the case when
the critical point is outside the support, by extending the transformed
amplitude by zero there.

The resulting leading contribution to (2) is
$$
 \frac{N}{D\sqrt T}\,
 G(u/U,v/V,h/H,k/K)\,e\left(-2\sqrt{a hk/(uv)}\right),              \tag{3}
$$
with error $O(N D^{-1}T^{-3/2} N^{O(\eta)})$. The smooth function $G$
may depend on the scales and the endpoint. Its derivatives up to any
fixed order $j$ are $O_j(N^{O_j(\eta)})$. For detail, the extra phase
$e(-kt/(vs))$ in the amplitude costs at most $O(N^{2\eta})$ per
derivative. If $B_1(z)$ is the resulting compactly supported amplitude,
Fourier inversion against $e(-Tz^2)$ gives
$$
 \int B_1(z)e(-Tz^2)\,dz
 =\frac{e(-1/8)}{\sqrt{2T}}\int \widehat B_1(\xi)e(\xi^2/(4T))\,d\xi .
$$
This follows first with a Gaussian damping factor and then by dominated
convergence on the Fourier side. Replacing the last exponential by one
costs $O(T^{-3/2}\int \xi^2|\widehat B_1(\xi)|\,d\xi)$ including
the prefactor. Four derivatives bound the integral by $N^{O(\eta)}$.
The leading amplitude at zero includes $D/(uv)$ and the Jacobian.
There are $O(DR)$ terms in a box, so the total error there is
$O(D N^{-1/2}\lambda^{1/2} N^{O(\eta)})$.

Multiply $G$ by auxiliary smooth cutoffs equal to one on $[1,2]^4$
and supported inside a fixed larger cube. A Fourier series on that cube
separates the four variables in (3), with total absolute coefficient
sum $N^{O(\eta)}$ by integration by parts in six derivatives.
The original joint coefficient $c_{u,v}$ can stay on the modulus side.
After grouping $j=uv$ and $l=hk$, it suffices to bound
$$
 \frac{N}{D\sqrt T}
    \sum_{j\asymp D} b_j\sum_{l\asymp R} c_l
       e\left(-2\sqrt{a l/j}\right).                                  \tag{4}
$$
Both coefficient sequences are $N^{o(1)}$ by the divisor bound. The
product restriction $uv\le N^{2/3-\delta}$ is a restriction on $j$ alone.
The two negative frequencies give the conjugate phase and the same bounds.

## The fourth moment at separated samples

Set $F(y)=\sum_{l\asymp R}c_l e(-y\sqrt{l/R})$ and
$y_j=2\sqrt{aR/j}$. Then $y_j\asymp T$ with pairwise spacing
$\gg T/D\gg N^{3\delta/2}$. In particular the intervals of length
one centered on the $y_j$ are disjoint for large $N$. The fundamental
theorem of calculus on each such interval and Hölder's inequality give
$$
 \sum_j |F(y_j)|^4\ll\int_{-C T}^{C T}(|F(y)|^4+|F'(y)|^4)\,dy
       \ll N^{o(1)}(T R^2+R^4).                                      \tag{5}
$$
For the last step majorize the interval by a nonnegative Schwartz function
of $y/T$ with compactly supported Fourier transform. One can square the
absolute value of a function with smooth compactly supported transform
that is nonzero at zero, and dilate by a fixed constant. On expanding the
fourth power only quadruples with
$$
 |\sqrt{l_1}+\sqrt{l_2}-\sqrt{l_3}-\sqrt{l_4}|\ll\sqrt R/T
$$
contribute. Split the range into a bounded number of dyadic intervals
before taking fourth powers, and use Robert–Sargos on each interval
with exponent $1/2$ and tolerance $O(1/T)$. The derivative has the
same bound because $\sqrt{l/R}\asymp1$.

Hölder in $j$ now bounds (4) by
$$
 N^{o(1)}\frac{N}{D\sqrt T}D^{3/4}(T R^2+R^4)^{1/4}
 \ll N^{o(1)}\left(N^{3/4}D^{1/4}\lambda^{3/4}
                    +N^{1/2}D^{3/4}\lambda^{3/2}\right).
$$
The second term is at most $N^{1-3\delta/4+O(\eta)+o(1)}$ and the first
has a fixed power saving too. Choose $\eta$ sufficiently small in terms
of $\delta$ and then absorb the finitely many derivative costs and the
polylogarithmic number of boxes. Together with the separate smoothing
error this proves (1).

## Consequence for the remaining sum

Use $D_0=\lfloor N^{17/100}\rfloor$ for the Möbius cutoff and
$V_0=\lfloor N^{1/50}\rfloor$ for the prime-power cutoff in the
[preceding identity](32-erdos385-composite-pairing.md). In the range
$df\le N^{31/50}$, expanding $C_{V_0}(e) C_{V_0}(g)$ produces two
divisibility conditions with product
$$
       (dj)(fk)\le N^{31/50} V_0^2\le N^{33/50}=N^{2/3-1/150}.
$$
The restrictions $e,g>V_0$ hold automatically since $d,f\le N^{31/50}$
and $de,fg\asymp N$. Separate each logarithm as a fixed smooth weight plus
a constant depending on its divisor. After collecting all choices with
given moduli, the coefficients are bounded by a divisor function times
$O(\log^2 N)$. Formula (1) absorbs them. The main integral is $o(N)$
by the same Möbius partial summation as in the preceding note, now
with upper endpoint $N^{31/50}/d$ in the $f$ sum.

This proves the paper estimate called `InnerLower` in the
[formal transfer](../LegendreConjecture/Erdos385Outer.lean).
The unresolved estimate concerns $d,f>D_0$, $e,g>V_0$,
**$df>N^{31/50}$**. In particular (1) does not control moduli of size
$N$ or larger. The [sixth moment argument](34-erdos385-sixth-moment.md)
treats a small further range around the exponent $2/3$.

## Formal part of the moment argument

The [finite sampling lemma](../LegendreConjecture/Erdos385Sampling.lean)
and [fourth moment](../LegendreConjecture/Erdos385FourthMoment.lean)
give an alternative to using a Sobolev estimate in (5). The proof sorts
the frequencies by their integer parts. Moving them within their unit
bins costs a factor of at most $1+2\pi$ in the bilinear estimate, by a
telescoping argument over the fractional parts. The sum of the squared
bin masses is bounded by counting pairs of frequencies within distance
one. Apply this to the square of the original exponential sum, so that
pairs of frequencies in the new estimate correspond to quadruples of
the original ones.

The [specialization to square roots](../LegendreConjecture/Erdos385RootSums.lean)
uses sampling nodes $-\sqrt{D/j}/2$ for $D\le j\le4D$ and frequencies
$4\sqrt{a/D}\sqrt l$. Their product gives exactly the phase in (4).
The nodes are separated modulo one by at least $1/(64D)$. Thus the
checked bound has an extra logarithm arising from the geometric sum
estimate and counts quadruples with square-root gap at most
$\sqrt{D/a}/4$. This is consistent with (5) up to $N^{o(1)}$.
Robert–Sargos spacing, the Poisson and stationary phase steps and the
full estimate (1) remain paper arguments.
