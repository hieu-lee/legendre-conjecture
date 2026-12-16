# A sixth moment for the two-dimensional divisor estimate

This note gives a paper argument for going a little beyond the exponent
$2/3$ in the [joint divisor estimate](33-erdos385-joint-divisors.md).
The gain here is existential. The proof gives no useful numerical value
for it. Its main purpose is to deal with the configurations on which the
fourth moment by itself stops giving a saving.

Write $e(t)=\exp(2\pi i t)$. In this note $D$ and $R$ denote the two
lengths in the transformed sum. Let $T$ be large and suppose that
$$
 T^{2/3-\epsilon}\le D,R\le T^{2/3+\epsilon}.
$$
There are absolute $\epsilon,\nu>0$ for which the matrix
$$
             M_{jl}=e(T(j/D)^{-1/2}(l/R)^{1/2}),
             \quad j\asymp D,\quad l\asymp R
$$
has operator norm $O(T^{1/2-\nu})$ on $\ell^2$. The implicit constants
may depend on the fixed compact positive ranges. The sign of the phase
can be reversed by conjugation. This is stronger in this range than
bounding a single sum with a special divisor coefficient.

The variable names $a,b$ below are local coordinates, unrelated to the
endpoint of the original strip. We may insert fixed smooth real cutoff
functions $U(j/D),V(l/R)$ and restrict both coordinates to single dyadic intervals. A fixed finite
partition and restriction of rows and columns recover the result. Write
$x_i=j_i/D$, $y_i=l_i/R$, $a_i=x_i^{-1/2}$ and $b_i=y_i^{1/2}$. With
indices taken cyclically modulo three, the trace of $(MM^*)^3$ is the
sixfold sum with weights $\prod_i U(x_i)^2 V(y_i)^2$ and phase $T\Phi$,
where
$$
                 \Phi(x,y)=\sum_{i=1}^3(a_i-a_{i+1})b_i.
$$
The trace is the sum of the sixth powers of the singular values. We
will bound it by $O(T^{3-c})$ for some $c>0$.

## Removing close coordinates

Choose $\rho=T^{-r}$ with $r>0$ small. Call a triple close if at least
two of its coordinates differ by $O(\rho)$. We first justify inserting
the weight
$$
 \prod_{i=1}^3(1-\chi((a_i-a_{i+1})/\rho))
             (1-\chi((b_i-b_{i+1})/\rho))
$$
where $\chi$ is smooth, equals one on $[-1,1]$ and vanishes outside
$[-2,2]$. The cost is
$$
      O_\eta\big(T^{3+O(\epsilon)+\eta}\rho^{1/4}
                   +T^{8/3+O(\epsilon)+\eta}\big)                 \tag{1}
$$
for every $\eta>0$. All constants in an $O(\epsilon)$ exponent
are independent of $\epsilon,r,\eta$.

Here are the moment estimates used to prove (1). Take $L=D$ or $R$,
$\beta=-1/2$ or $1/2$, and $W$ smooth on a fixed compact subinterval of
the positive axis. Set
$$
           F(t)=\sum_n W(n/L)e(t(n/L)^\beta).
$$
For $c_1L\le H\ll T$ with fixed $c_1>0$,
$$
      \int_{|t|\asymp H}(|F(t)|^4+|F'(t)|^4)\,dt
                 \ll_\eta T^\eta H L^2.                            \tag{2}
$$
Indeed, Poisson summation and one-dimensional stationary phase give on
each sign range a sum of $O(H/L)$ terms with scale $K=H/L$ and
prefactor $L/\sqrt H$. Its phase, up to a fixed nonzero real constant, is
$$
             H(|t|/H)^{1/(1-\beta)} (|k|/K)^{\beta/(\beta-1)}.
$$
The stationary point solves $\beta t u^{\beta-1}=kL$ in $u=n/L$.
Only $|k|\asymp K$ and the appropriate sign can contribute. Smooth
amplitudes in $|t|/H,|k|/K$ have bounded derivatives of each fixed order
and separate by an absolutely converging Fourier series. The total
stationary phase remainder is $O(KLH^{-3/2})$, and the other frequencies
cost $O_A(LH^{-A})$ by integration by parts. These assertions hold also
for $F'$ by changing $W$. After changing the integration variable to
$H(|t|/H)^{1/(1-\beta)}$, the same fourth moment argument as in
[the preceding note](33-erdos385-joint-divisors.md#the-fourth-moment-at-separated-samples)
bounds the integral by
$$
      \ll_\eta T^\eta(L/\sqrt H)^4(H K^2+K^4).
$$
The exponents in
[Robert–Sargos, Theorem 2](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12)
are now $1/3$ and $-1$. Since $H\ll L^2$, this proves (2).
For bounded $K$ one can apply the trivial estimate to the transformed
sum. For $1\ll |t|\le c_1 L$ with $c_1$ sufficiently small the original
sum is $O_A(L |t|^{-A})$ by nonstationary phase in Poisson summation.

Let $z_j=(j/P)^\gamma$ be the coordinates on the opposite side, so that
$P$ is the other length and $\gamma$ the other exponent. For any fixed
$|v|\le T^{1/10}$ write
$$
              A_{jk}=|F(T(z_j-z_k)+v)|.
$$
For $j\ne k$ the gaps $T|z_j-z_k|\gg T/P$ greatly exceed $|v|$.
On a dyadic range $T|z_j-z_k|\asymp H$ let $m_u$ count the arguments
in the unit interval $[u,u+1)$. By the spacing theorem with exponent
$\gamma$,
$$
                \sum_u m_u^2\ll_\eta T^\eta(P^2+P^4/T).
$$
We can take all coordinates within one dyadic range on each side,
by the fixed partition at the start. Applying Cauchy–Schwarz and using
(2) to bound the sum of the suprema of $|F|^4$ on the unit intervals,
we obtain
$$
    \sum_{T|z_j-z_k|\asymp H,\ j\ne k} A_{jk}^2
       \ll_\eta T^\eta (P^2+P^4/T)^{1/2}H^{1/2}L
       \ll_\eta T^{2+O(\epsilon)+\eta}(H/T)^{1/2}.                 \tag{3}
$$
The small $H$ ranges satisfy the same bound by rapid decay. The
diagonal costs $O(PL^2)$.

First remove close $a$ triples with $b$ unrestricted. Summing the
three $b$ variables gives a product of three entries of matrices of
the above kind. The sum of their absolute products over triangles is
at most the product of the three Frobenius norms, by Cauchy–Schwarz.
For a close off-diagonal pair, (3) saves $\rho^{1/4}$ on the
corresponding norm. An exact diagonal has entry $O(L)$ and the other
two factors sum to at most the product of their Frobenius norms.
This gives (1). Next remove close $b$ triples with the $a$ cutoff
present. Fourier inversion on each factor $\chi((a_i-a_{i+1})/\rho)$
separates the $a$ variables with bounded total coefficient mass and
introduces exactly the shifts $v$ allowed above. The tail beyond
$T^{1/10}$ is negligible for $r<1/20$. Interchanging the two sides
now proves (1) in full.

## Classifying the stationary points

All three $a_i$ are now distinct, as are all three $b_i$. We show
that the Hessian in the original $x,y$ coordinates has rank at least
five. At a singular point, eliminating five variables by stationary
phase leaves a nonzero third or fourth derivative. This last assertion
concerns the phase **after** elimination of the other variables.

Write $c_i=b_i-b_{i-1}$. The gradient in $x,y$ is
$$
        p_i=-a_i^3 c_i/2,\qquad q_i=(a_i-a_{i+1})/(2b_i).
$$
Let $z_i=\dot a_i$, $s_i=z_i/a_i$ be an infinitesimal displacement
in the kernel of the differential of this gradient. It satisfies
$$
 \dot b_i=b_i\frac{z_i-z_{i+1}}{a_i-a_{i+1}},
             \qquad \dot c_i=-3c_i s_i.                            \tag{4}
$$
Summing the latter gives $\sum c_i s_i=0$. Multiplying by $a_i$ and
summing gives $-3\sum c_i z_i=\sum(a_i-a_{i+1})\dot b_i=\sum c_i z_i$.
Thus $\sum c_i z_i=0$ too. A nonzero constant vector $z$ is impossible
by (4). The kernel injects into the two-dimensional plane orthogonal
to $c$, and a two-dimensional image would contain the constant vector.
This proves the rank assertion.

The [Lean kernel calculation](../LegendreConjecture/Erdos385Kernel.lean) proves that a zero difference $z_1-z_2$ forces all six velocities to vanish.

At a singular point take a nonzero displacement. Then $s=Cz+E\mathbf1$
because $\mathbf1,z$ span this plane. If $C=0$, (4) gives $\dot b_i=E b_i$
and hence $E=0$. If $E=0$, the distinct $a_i$ allow at most one nonzero
$z_i$, which is impossible since every $c_i\ne0$. Rescale to $E=1$.
We have
$$
  s_i=(1-Ca_i)^{-1},\quad z_i=a_i s_i,\quad
  \dot b_i=b_i s_i s_{i+1},\quad
  b_i(3+s_{i+1})=b_{i-1}(3+s_{i-1}).
$$
All $s_i$ are distinct. No $3+s_i$ vanishes, since otherwise another
would vanish. Consequently
$$
                      b_i=B(3+s_{i+2})                               \tag{5}
$$
for a common nonzero $B$. Conversely, (5) with the displayed $s_i$
gives a kernel vector by the same equations.

To compute the cubic derivative, subtract $p\cdot x+q\cdot y$ from
$\Phi$ at the given gradient. The three $b$ variables are quadratic
and can be eliminated exactly near the point, leaving
$$
              \sum_i \frac{(a_i-a_{i+1})^2}{4q_i}
                      -\sum_i p_i a_i^{-2}.
$$
Its third derivative in the null direction is
$$
   -12\sum_i c_i z_i s_i^2
       =-\frac{12}{C}(s_1+s_2+s_3-1)\sum_i c_i s_i^2.              \tag{6}
$$
For the equality use $Cz_i=s_i-1$ and the monic cubic with roots
$s_i$, together with $\sum c_i=\sum c_i s_i=0$. The final sum in
(6) is nonzero by the Vandermonde determinant. A change of local
coordinates or elimination of the other nondegenerate variables
gives the same cubic on the same tangent vector. In the chain rule
all extra terms have a factor equal to the gradient of the subtracted
phase or the Hessian applied to the null vector.

It remains to treat $s_1+s_2+s_3=1$. We exhibit a curve of singular points tangent to the null vector at
this point. In (5) vary $a,C,B$ with initial velocities
$$
          \dot a_i=a_i s_i,\qquad \dot C=3C,\qquad
          \dot B=B e_2,\qquad e_2=s_1s_2+s_2s_3+s_3s_1.
$$
Differentiation gives $\dot s_i=s_i(s_i-1)(3+s_i)$. For each
permutation $(i,j,k)$ of $(1,2,3)$,
$$
              e_2+s_i(s_i-1)=s_j s_k.
$$
Thus (5) gives precisely $\dot b_i=b_i s_i s_{i+1}$ as required.
The derivative of $\sum s_i-1$ along this curve is nonzero. In fact
$$
         CB\dot s_i=C^2a_i s_i^2B(3+s_i)>0
$$
for every $i$, because all the original $b_i$ are positive. Hence
(6) has a simple zero on the curve. The [finite algebra](../LegendreConjecture/Erdos385Cusp.lean)
includes the Vandermonde step, the factorization in (6), the
velocity calculation and the nonvanishing of the derivative sum.

For clarity, choose an invertible principal five-by-five Hessian
minor, which exists for a real symmetric matrix of rank five. Let
$t$ be the omitted coordinate, $u$ the other five, and $P$ their
five dual variables. Solve $\Phi_u(u,t)=P$ for $u$ and put
$g(P,t)=\Phi(u,t)-P\cdot u$. At nearby singular points $g_{ttt}$
equals (6) scaled by the cube of the factor making the $t$ component
of the null vector one. This factor stays smooth and nonzero on the
curve. The velocity of $P$ is zero along the null vector at the
point, whereas the velocity of $t$ is nonzero. Hence the nonzero
derivative of $g_{ttt}$ on this curve proves $g_{tttt}\ne0$ there.
This establishes the asserted finite order without estimating a
quartic derivative before elimination.

## Poisson summation on the trace

Here we detail how the finite order suffices for a power saving.
The two small parameters in the proof are $\rho=T^{-r}$ above and
$\tau=T^{-s}$, with $r$ sufficiently small in terms of $s$, and
$s$ sufficiently small in absolute terms. All polynomial losses in
their inverses below have fixed exponents independent of $r,s$.

We use the following quantitative consequence of the calculation.
The region with the six gaps at least $\rho$ can be covered by
$O(\rho^{-C_0})$ small coordinate patches, with smooth cutoffs costing
fixed powers of $1/\rho$ in each fixed number of derivatives. On each
patch either the full Hessian determinant is bounded below in absolute
value by a power of $\rho$, or a principal minor of size five has
such a bound and one of $|g_{ttt}|,|g_{tttt}|$ has such a bound.
To see this, take the maximum of the full absolute determinant and,
for each principal minor, the minimum of its absolute determinant
and $|g_{ttt}|+|g_{tttt}|$. Interpret the minimum as zero at a
vanishing minor. The derivatives in this expression are evaluated
at $(P,t)=(\Phi_u,t)$ by implicit differentiation, so this is a
continuous semialgebraic function on a fixed compact box. Its zero
set is contained in the zero set of the product of the gaps. The
[semialgebraic Łojasiewicz inequality](https://arxiv.org/pdf/2211.10034#page=2)
gives the power bound. A fine grid of balls of radius a sufficiently
high fixed power of $\rho$ now suffices. On enlarged balls the
implicit maps exist with all fixed derivative costs polynomial in
$1/\rho$, by the inverse function theorem with the bound on the
inverse minor and the bounded next derivatives. One can first take
the inverse charts on a ball and then take the support in a
polynomially smaller concentric ball, so the needed coordinate and
dual rectangles are contained in the charts.

After six-dimensional Poisson summation, divide out the factor
$D^3R^3$. The resulting sum consists of integrals
$$
       \int A(z)e(T(\Phi(z)-\xi\cdot z))\,dz,\qquad
       \xi\in (D/T)\mathbb Z^3\times(R/T)\mathbb Z^3.             \tag{7}
$$
It suffices to take a fixed bounded box of $\xi$ by nonstationary
phase. Outside it repeated integration by parts gives arbitrary
decay in $T(1+|\xi|)$ up to the cutoff costs. Write $K_i=T/D$ or
$T/R$ according to the coordinate. We need an average over the grid
in this box of size $O(T^{-3-c})$, since the product of all $K_i$
times $D^3R^3$ is $T^6$.

We use smooth stationary phase with parameters, in dimension five
or six. The main term in dimension $d$ is $T^{-d/2}$ times the
exponential of the critical value, times the amplitude at the
stationary point divided by the square root of the absolute Hessian
determinant and a constant of modulus one. The error is
$O(T^{-d/2-1}(\rho\tau)^{-C_1})$. These bounds use only fixed
derivative orders. For example, in a small inverse chart translate
the critical point to zero, write the quadratic part using the
integral of the second derivative and diagonalize by smooth
congruence near its value at the center. After one fixed orthogonal
change of coordinates the pivots of this congruence are bounded below
by powers of the determinant bound, on a sufficiently small ball.
The change of variables and its inverse therefore have polynomial
derivative costs. Fourier inversion of the quadratic exponential
then gives the error by the same argument as in the preceding note,
using more than $d+2$ derivatives. Outside these charts integration
by parts costs fixed powers of the inverse gradient bound. One can
use dual cutoffs equal to one near the gradient image of each support
and zero outside its enlarged inverse chart, with polynomial costs.
See also [Vasy's stationary phase notes](https://math.stanford.edu/~andras/205C-2.pdf).
All such costs can be absorbed in the remainder by choosing $s,r$
small enough.

### The nearly singular part

On a patch with five chosen variables split off the region where the
absolute Schur complement is at most $2\tau$, using a smooth cutoff
$\chi(g_{tt}/\tau)$ evaluated in primal coordinates at $P=\Phi_u$.
On the remaining supports the full determinant is bounded below by
a power of $\rho\tau$. On the split-off part first apply stationary
phase to $u$. Apart from $T^{-5/2}$ the leading term for fixed $P$
takes the form
$$
          \int A_1(t)\chi(g''(t)/\tau)e(T(g(t)-\xi_6 t))\,dt,
$$
where the omitted coordinate is denoted by $6$. The smooth factor
$A_1$ has sup norm and total variation $O(\rho^{-C_2})$, independent
of $\tau$. On the chart either the third or fourth derivative of
$g$ is bounded away from zero by a power of $\rho$. Thus $g''$ is
monotone on at most two intervals. In particular the extra cutoff
costs bounded total variation.

Split $|g''|$ into dyadic ranges of size $q$ between $T^{-1/2}$ and
$2\tau$, and one range below $T^{-1/2}$. For each interval of the
first kind the image of $g'$ has length $O(q)$. Among the $O(K_6)$
frequencies, a fraction $O(q+1/K_6)$ lie in or within one mesh step
of this image. For them the second derivative integral test gives
$O(\rho^{-C_2}(Tq)^{-1/2})$. For the other frequencies the first
derivative estimate with monotone derivative gives average cost
$O(\rho^{-C_2}T^{-1}\log T)$, by summing reciprocal distances.
For the smallest range use $q=T^{-1/2}$ in the count and the third
or fourth derivative integral test, giving $O(\rho^{-C_3}T^{-1/4})$
for each nearby frequency. The integral tests here follow by cutting
out a sublevel set of the first derivative and integrating by parts
on its complement. For an order $k$ derivative bounded below by
$\lambda$, the subset $|g'-\xi_6|\le u$ has length
$O_k((u/\lambda)^{1/(k-1)})$ by divided differences. Splitting into
monotone intervals and optimizing gives $O_k((T\lambda)^{-1/k})$.

In total, including the other five variables, the absolute average
on this part is
$$
 \ll \rho^{-C_4}T^{-3}\log T
          \big(\tau^{1/2}+T^{1/4}/K_6+T^{-1/2}\big).               \tag{8}
$$
This saves a power because $K_6\ge T^{1/3-\epsilon}$. In particular,
a bad grid frequency cannot be discarded on a measure-zero argument.

### The nonsingular part

Refine the remaining supports into inverse charts using powers of
$\rho\tau$. Full stationary phase reduces the leading terms to
$T^{-3}A_2(\xi)e(T\Psi(\xi))$ with
$$
             \Psi(\xi)=\Phi(z(\xi))-\xi\cdot z(\xi),
             \qquad \nabla\Phi(z(\xi))=\xi.
$$
Here $A_2$ and the phase derivatives of fixed order have polynomial
costs in $(\rho\tau)^{-1}$. A useful feature is the simultaneous
degree zero homogeneity of $\Phi$. Locally $z(t\xi)=z(\xi)/t$,
so $\nabla\Psi(t\xi)=-z(\xi)/t$. Differentiating three times gives
$$
           \partial^4\Psi(\xi)[\xi,\xi,\xi,e_j]=6 z_j(\xi),
$$
bounded below by a positive constant. Write $K=T^{1/3}$ and
$E=\operatorname{diag}(K/K_i)$. By polarization there is a vector
$v\in\mathbb Z^6$ of bounded norm with
$$
       |\partial^4\Psi(\xi)[Ev,Ev,Ev,Ev]|\gg T^{-4\epsilon}.
$$
Indeed, expand the displayed mixed derivative using the basis $Ee_i$
and polarize each four-linear entry with sums and differences of at
most four basis vectors. A primitive direction suffices. Subdivide
into smaller boxes with $O((\rho\tau)^{-C_5}T^{O(\epsilon)})$
cost so that one direction works on the box with fourth derivative
comparable to its value at the center.

Along integer lines parallel to this $v$ in the grid indices the
fourth derivative of the phase is comparable to a number $\lambda$
between $T^{-1/3-O(\epsilon)}$ times a fixed constant and
$T^{-1/3+O(\epsilon)}(\rho\tau)^{-C_6}$. The factor is $T/K^4$.
On any segment of length at most $L=O(T^{1/3+\epsilon})$ the
exponential sum is $O(L T^{-c_1})$ for an absolute $c_1>0$, if the
small parameters are sufficiently small. For an elementary verification,
difference twice with step limits $H=\lfloor T^{1/40}\rfloor$.
For $1\le h,k\le H$ the second derivative of the double difference
is comparable to $hk\lambda$ by integration. The second derivative
sum test gives
$$
 O\big(LH\sqrt\lambda+\lambda^{-1/2}\big).
$$
Two applications of the van der Corput inequality give the asserted
fixed saving, including the diagonal costs $O(1/H)$ in the normalized
inequalities. One may use the full length bound $L$ in both applications
by extending each segment by zero. See the
[derivative estimates](https://arxiv.org/pdf/2407.02094).
Partial summation handles $A_2$ with polynomial costs. There are at
most $O(T^{5/3+O(\epsilon)})$ lines, since the primitive direction
has bounded coordinates. This saves a fixed power on the entire
nonsingular part, before the losses $(\rho\tau)^{-C_7}T^{O(\epsilon)}$.

Choose $s$ small to absorb the losses in stationary phase and the
nonsingular estimate. Then choose $r$ small in terms of $s$ for (8).
Finally choose $\epsilon$ and $\eta$ sufficiently small in terms
of $r$ so that (1) also saves a power. All inequalities have strict
slack. This proves the trace estimate and the asserted operator bound.

## Returning to the original count

The estimate (1) in the [joint divisor note](33-erdos385-joint-divisors.md)
holds up to $uv\le N^{2/3+\kappa}$ for some fixed $\kappa>0$ by this
argument. Here are details on the transition between the two methods.

Write $D=UV$, $R\asymp D\lambda^2$ and $T\asymp N\lambda$ as there.
The smoothing exponent can be arbitrarily small. The earlier
nonstationary phase bounds continue to hold with a lower bound
$\gg N^{1/3-\kappa}$ on the nonstationary derivative. The same
stationary phase error is harmless. In the fourth moment, if
$T/D$ is small, the unit intervals around samples now overlap at
most $O(1+D/T)$ times. Thus the earlier estimate for (4) becomes
$$
 N^{o(1)}(1+D/T)^{1/4}
 \big(N^{3/4}D^{1/4}\lambda^{3/4}
                  +N^{1/2}D^{3/4}\lambda^{3/2}\big).              \tag{9}
$$
The $N^{o(1)}$ here excludes the fixed derivative costs of smoothing,
which are absorbed after choosing the other parameters. For $T<D$,
the two terms after the overlap factor are
$O(N^{1/2}D^{1/2}\lambda^{1/2}+N^{1/4}D\lambda^{5/4})$,
which save a fixed power even for small positive $\kappa$.

Fix $b>0$ sufficiently small in terms of $\epsilon,\nu$ in the
matrix estimate, then $0<\kappa<b/10$. For $T\ge D$, (9) has a power
saving if $D\le N^{2/3-b}$ or $\lambda\le N^{-b}$, taking the smoothing
exponent sufficiently small. Otherwise take the precise phase scale
$T=2\sqrt{aR/D}$, using $a$ again for the strip endpoint. The
lengths $D,R$ both lie in $[T^{2/3-\epsilon},T^{2/3+\epsilon}]$.
Apply the matrix estimate to (4), with the two coefficient vectors
of Euclidean norms at most $N^{o(1)}\sqrt D$ and $N^{o(1)}\sqrt R$.
It gives
$$
            \ll N^{1+o(1)}T^{-\nu}\sqrt{R/D},
$$
also a power saving, since $\lambda\ll N^{2\eta}$ for the smoothing
exponent $\eta$. All derivative costs are now absorbed by choosing
$\eta$ sufficiently small. This proves the claimed extension.

In particular, in the [two-cutoff argument](32-erdos385-composite-pairing.md)
one can take the Möbius cutoff $N^{19/100-\theta}$ and the prime-power
cutoff $N^\theta$ for any fixed $0<\theta<\min(\kappa/2,1/100)$.
Integer cutoffs are rounded down. The principal estimate only needs
their product to be at most $N^{19/100}$. In the joint term the
expanded product of moduli is at most $N^{2/3+2\theta}$ when
$df\le N^{2/3}$. The same main-term cancellation therefore removes
that entire range. The problem that remains is controlling the signed
sum for $df>N^{2/3}$ with these two individual cutoffs.

This note is a written argument. The finite fourth moment and the
square-root sampling estimates have separate Lean proofs. The sixth
moment analysis in this note has not been verified in Lean.
