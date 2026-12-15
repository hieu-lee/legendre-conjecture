#set document(title: "A sharp regularity threshold for erasing primes between squares",
  keywords: ("Dirichlet series", "Euler products", "prime gaps", "primes between squares"))
#set page(paper: "a4", margin: (x: 26mm, y: 26mm),
  header: context if counter(page).get().first() > 1 [
    #set text(9.5pt)
    #emph[Prime support between squares] #h(1fr) #counter(page).display()
    #v(-4pt)
    #line(length: 100%, stroke: 0.35pt)
  ], footer: context if counter(page).get().first() == 1 [#align(center)[1]])
#set text(font: "New Computer Modern", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em, spacing: 0.68em)
#set math.equation(numbering: "(1)")
#let eqref(target) = context link(target, [(#counter(math.equation).at(target).first())])
#set heading(numbering: "1.1")
#show heading.where(level: 1): set text(size: 15pt)
#show heading.where(level: 2): set text(size: 12pt)
#let R = math.op("Re")
#let J = math.op("Im")
#let P = math.bb("P")

#let result(name, body) = block(breakable: false)[*#name.* #body]
#let endproof = [#h(1fr) $square.stroked.small$]

#align(center)[
  #set text(size: 18pt, weight: "bold")
  A sharp regularity threshold for erasing\
  primes between squares
  #v(5pt)
  #text(11pt, weight: "regular")[15 December 2026]
]
#block(inset: (x: 12pt))[
  #set text(size: 10pt)
  *Abstract.* How closely can one imitate the Euler products of all Dirichlet
  $L$-functions while removing every prime from long runs of consecutive square
  intervals? We give an exact answer for moduli of continuity of the logarithms
  of the quotients on $#R s >= 1/2$. Every prescribed loss over a Lipschitz bound
  permits such erasures, with arbitrarily small constants, simultaneous
  preservation of all zero and pole orders on $#R s > 0$, and a bound on
  the growth of the logarithms there. At the endpoint a one-sided test on
  arbitrarily tall rectangles for the untwisted quotient alone forces a finite
  logarithmically weighted total variation. We characterize the sets of
  square intervals that can be erased under this test. The argument also
  gives a version of Bohr's prime-series inequality for separated rectangles.
]

= The arithmetic question

Write $I_n = (n^2,(n+1)^2)$ and let $#P$ be the rational primes.
A cell means one such open interval. For $n>=2$ put
$ D_n = (log n)/n thin #sym.hash (#P ∩ I_n). $
The prime number theorem gives an average count of order $N/(log N)$ for $N<=n<2N$.
The lower bound $liminf_(n -> oo) D_n > 0$ would imply the eventual
form of Legendre's conjecture. Even eventual nonemptiness remains open.

We keep the prime locations and choose multiplicities $w(p) in {0,1,2}$.
A prime survives if $w(p)>0$. We take $w(p)=1$ for $p<16$ throughout.
This convention puts $p^(-1/2)<=1/4$ at every changed prime and affects
the exact erasure question only at the first few cells.
The question concerns which analytic properties distinguish deletion of
an entire cell from a harmless change in multiplicity.

For complex numbers $a_p$ with $abs(a_p)<=1$ let
$ G_a (s)=sum_p (1-w(p)) log(1-a_p p^(-s)), quad #R s>1. $ <logdef>
Each logarithm is principal. Its argument lies in the open right half-plane.
For a character $chi$ of any positive modulus the modified product satisfies
$ Z_(w,chi) (s)=product_p (1-chi(p)p^(-s))^(-w(p))
  =L(s,chi)exp(G_chi (s)). $
We call $exp(G_chi)$ the quotient even at a common zero. In this terminology
the quotient is defined by continuation wherever the logarithm extends.
We denote the untwisted logarithm by $G$, taking $a_p=1$ for all $p$.

#block(above: 7pt)[
  #set text(9.5pt)
  #set par(leading: 0.41em, spacing: 0.4em)
  #text(weight: "bold", size: 10pt)[Contents]
  #outline(title: none, depth: 1, indent: auto)
]

#set par(leading: 0.715em)
= Statements and consequences

== The construction

Let $omega:(0,oo) -> (0,oo)$ be nondecreasing. The relevant condition is
$ lim_(h arrow.r 0^+) omega(h)/h = +oo. $ <loss>
Only positive distances occur. We do not require concavity or subadditivity.

#result("Theorem A (simultaneous construction)")[
  Assume #eqref(<loss>). Fix $epsilon>0$ and $M in NN$. There is one choice of
  multiplicities with $w(p)=1$ for $p<=M$ satisfying all the following
  assertions.
]
+ The sum $sum_p abs(1-w(p))/sqrt(p)$ is at most $epsilon$. For every
  choice of $a$ the series #eqref(<logdef>) converges absolutely on $#R s>=1/2$ and
  $ abs(G_a (s))<=epsilon, quad
    abs(G_a (s)-G_a (z))<=epsilon omega(abs(s-z)) $
  whenever both points lie in this closed half-plane and $s!=z$.
+ For each Dirichlet character $chi$, the function $G_chi$ extends
  holomorphically to $#R s>0$. For each fixed $0<delta<1/2$,
  $ G_chi (s)=o(abs(s)^(1-2 delta)) quad
    (abs(s) -> oo, space #R s>=delta). $
  In particular $Z_(w,chi)$ and $L(s,chi)$ have the same order at each point
  of $#R s>0$.
+ For every positive integer $L$ there are integers $N>=L$ and $b$ with
  $N<=b L<(b+1)L<=2N$ such that $w(p)=0$ for all primes in the union
  $ union.big_(b L<=n<(b+1)L) I_n. $
  More than $L/64$ of the cells in that run
  each originally contained more than $N/(2 log N)$ primes.
+ Given $C in RR$, for every sufficiently small $h>0$ there exists $H>0$
  such that every interval of heights of length $H$ contains a $t$ with
  $ #R (G(1/2+h+i t)-G(1/2+i t))>C h. $ <rise>

Every square separating these cells is composite.
The distance between the end squares is $2 b L^2 + L^2$. Thus the length
measured in units of the square root of the left endpoint is at least $2 L$.
The scales can grow very quickly.

A convenient example in #eqref(<loss>) is
$ omega(h)=cases(h(1-log h) & "if" 0<h<=1, 1 & "if" h>1). $
Its derivative on $(0,1)$ is $-log h>0$. This single choice entails
Hölder continuity of every order strictly between zero and one, since
$h^(1-alpha)(1-log h)$ is bounded there for each such $alpha$.
For $epsilon<=1$ both the quotient and its reciprocal differ from $1$ by
at most $2 epsilon$ on the closed half-plane, by the exponential series.

== The converse <inverse>

Suppose only that #eqref(<logdef>) for $a_p=1$ continues holomorphically to
$#R s>1/2$. Consider the following test. There is a constant $C$ and there
are arbitrarily small $h>0$ for which, for every $H>0$, one can find
$u in RR$ such that
$ #R (G(s+h)-G(s)) <= C h quad
  (1/2<#R s<2, space u<=#J s<=u+H). $ <flat>
The location $u$ may depend on both $h$ and $H$. The same rectangle
must work for all the real parts in the displayed range. In terms of the
quotient $Q=exp G$, the condition bounds $abs(Q(s+h))/abs(Q(s))$ above
by $exp(C h)$. The test requires no prior boundary values.

#result("Theorem B (one-sided recovery)")[
  For each allowed $w$ the following conditions are equivalent.
]
+ The untwisted continuation exists and passes #eqref(<flat>).
+ $sum_p abs(1-w(p)) (log p)/sqrt(p)<oo$.
+ The sum $sum_p abs(1-w(p))/sqrt(p)$ converges and the functions $G_a$
  given by #eqref(<logdef>) satisfy a common Lipschitz bound on $#R s>=1/2$ for all
  $abs(a_p)<=1$.
+ Writing $V_n=(log n)/n sum_(p in #P ∩ I_n) abs(1-w(p))$, we have
  $sum_(n>=4) V_n < oo$.

The difficult implication starts with the first condition. In particular
absolute convergence at the boundary is a conclusion. Heights outside the
selected rectangles are unrestricted. The proof of this implication occupies
the middle part of the argument.

#result("Corollary C (exact threshold)")[
  Condition #eqref(<loss>) is equivalent to the existence of an allowed $w$ with
  the runs in Theorem A and an untwisted continuation to $#R s>1/2$ such
  that, for every $h>0$ and $H>0$, some rectangle as in #eqref(<flat>) satisfies
  $#R (G(s+h)-G(s))<=omega(h)$.
]
Indeed Theorem A gives sufficiency with $epsilon=1$. If #eqref(<loss>) fails, a
sequence $h_j$ decreasing to zero satisfies $omega(h_j)<=C h_j$ for some
constant $C$. Theorem B then gives $V_n -> 0$. A removed cell counted
in Theorem A has $V_n=D_n>1/4$ because $N<=n<2N$ and $log n>=log N$.
Such cells occur at unbounded indices by $N>=L$. This proves necessity.
#endproof

== Which ordinary prime counts survive?

#result("Theorem D (erasure and survival)")[
  Let $U subset.eq {4,5,...}$. There is an allowed $w$ passing #eqref(<flat>)
  that removes all primes from every $I_n$ with $n in U$ if and only if
  $ sum_(n in U) D_n < oo. $
  Moreover, for every set $S$ of positive integers the following are equivalent.
]
+ Some $c>0$ satisfies $D_n>=c$ for all sufficiently large $n in S$.
+ For each allowed $w$ passing #eqref(<flat>), every sufficiently large $n in S$
  has a surviving prime in $I_n$. The starting index may depend on $w$.

The first equivalence allows additional changes outside the prescribed cells.
The existence direction uses pure deletion and requires continuation only
to $#R s>1/2$. Theorem A gives stronger continuation and preserves the divisors of all
Dirichlet twists for the particular system constructed there.

With $S=NN$ the second equivalence reformulates a quantitative strengthening
of eventual Legendre. To apply it one would still have to establish one
side for this particular $S$. In particular the unchanged multiplicity
$w=1$ passes #eqref(<flat>). The test alone gives no lower bound for the ordinary prime count in each cell.

= Context and plan of proof

== Two precedents for the construction

The operation of deleting and doubling whole intervals of ordinary primes
has a direct precedent. Schlage-Puchta and Vindas #link(<sv>)[\[1\], §6,
Claim 6.1 and the definition before Proposition 6.2] use four intervals near
each of a sparse sequence of points. On alternate stages the multiplicities
there are $2,0,2,0$, with the assignments reversed at the other stages.
For a deleted set $A$ and a doubled set $B$, the finite correction at
$s=1$ is
$ product_(p in A) (1-1/p) product_(p in B) (1-1/p)^(-1). $
Their intervals balance this product to within $O(1/x_i)$ of one. The
construction already makes large gaps in ordinary prime support.
Debruyne, Schlage-Puchta and Vindas #link(<dsv>)[\[2\], §6, Lemma 6.1 and
Proposition 6.2] revisit the construction and correct the analysis of the
associated generalized integers. Their discussion distinguishes pointwise
oscillation from estimates after averaging. We use neither of those
generalized-integer estimates.

A second precedent is the comparison of nearby Euler factors. Grosswald
and Schnitzer #link(<gs>)[\[3\], Theorems 1 and 2] move primes to nearby
integers. For a fixed modulus they require congruence to keep the character
values equal. Here the partners must be distinct ordinary primes. We also
need one assignment of multiplicities to work for every modulus. A finite
selection argument achieves these two requirements without any information
about primes in short arithmetic progressions.

In our construction the selected runs may be very sparse. By choosing the next scale sufficiently large we can sum
absolute values at $1/2$, control the modulus of continuity there, and
estimate the logarithm farther to the left. A bound on the logarithm
still allows its exponential to grow rapidly.

== The inverse problem

Bohr's inequality for a prime-supported Dirichlet series controls the
sum of absolute coefficients by a supremum over a half-plane. See
#link(<bohr>)[\[4\], equation (1.1)] for the classical formulation and its
historical source. We need a related assertion where only the real part
is bounded above and rectangles of arbitrary height are available.
No common vertical translate works a priori for two different heights.

We use the independence of the prime logarithms twice. In the
first, a finite Taylor polynomial transfers the information from a rectangle
to absolute convergence at its left boundary. The second use extracts a
large positive increment at that boundary. Interchanging these two steps
would assume the convergence needed to estimate the unaligned tail.

Sections 4 and 5 construct the examples. Sections 6–9 recover the two
weighted sums successively. Section 10 translates the resulting estimates
into assertions about the original prime counts.

= Finding a run and its compensating primes

== A supply of populated cells

Call $I_n$ rich at scale $N$ if
$ P_n log N > N/2, quad P_n=#sym.hash (#P ∩ I_n). $
For all sufficiently large $N$ we have
$ P_n log n <= 9n quad (n>=N), quad
  #sym.hash {n in [N,2N) : P_n log N>N/2} > N/32. $ <rich>

For the first estimate take $z=floor(sqrt(n))$ and let $mu$ and $phi$
denote the Möbius function and Euler's totient. Put
$ A_z=sum_(k<=z) (mu(k)^2)/k, quad
  lambda_d=d sum_(k<=z, d divides k) mu(k/d) (mu(k))/k
  quad (1<=d<=z). $
All divisor indices here are positive. Each integer is uniquely a square
times a squarefree integer. Summing reciprocals in this decomposition gives
$ 1/2 log n <= log(z+1) <= sum_(m<=z) 1/m
  <= A_z sum_(j>=1) 1/j^2 <= 2 A_z. $
Write $W(m)=sum_(d<=z, d divides m) lambda_d$. For each prime $p$ in the
cell the only divisor at most $z$ is one, so $W(p)=lambda_1=A_z$.
Expanding the square and counting multiples gives
$ P_n A_z^2 <= sum_(n^2<m<=n^2+2n) W(m)^2
  <= 2n sum_(d,e<=z) (lambda_d lambda_e)/([d,e])
      + (sum_(d<=z) abs(lambda_d))^2, $
where $[d,e]$ denotes the least common multiple. The error comes from
counting multiples of $[d,e]$ in an interval of $2n$ consecutive integers.

To evaluate the quadratic form, write
$1/[d,e]=gcd(d,e)/(d e)$ and expand the greatest common divisor as
the sum of $phi(k)$ over common divisors $k$. Möbius inversion gives
$ sum_(d<=z, k divides d) lambda_d/d =
   sum_(j<=z, k divides j) (mu(j))/j
     sum_(d divides j, k divides d) mu(j/d) = (mu(k))/k $
for $k<=z$. It follows that
$ sum_(d,e<=z) (lambda_d lambda_e)/([d,e])
   = sum_(k<=z) phi(k) ((mu(k))/k)^2 <= A_z. $
Finally $abs(lambda_d)<=sum_(j<=z/d) 1/j$, by setting $k=d j$ in
its definition. Summing in the opposite order bounds the total
$sum_(d<=z) abs(lambda_d)$ by $z sum_(j>=1) 1/j^2 <=2z$.
Combining the estimates yields
$ P_n A_z^2 <= 2n A_z+4n, quad
  P_n log n <= 8n + (64n)/(log n) quad (n>1). $
This proves the first assertion for large $n$.

For the second assertion, summing the cell counts telescopes because
no square is prime. The ordinary prime number theorem gives
$ (log N)/N^2 sum_(N<=n<2N) P_n
   = (log N)/N^2 (pi(4N^2)-pi(N^2)) -> 3/2, $
where $pi(x)$ denotes the prime counting function. If at most $N/32$ cells
were rich, the first assertion would bound this expression by
$1/2+18/32<3/2$ for arbitrarily large $N$, a contradiction.
There is ample room in these constants.

== A finite selection lemma

#result("Lemma 1")[
  Fix positive integers $q,L$. At arbitrarily large $N$ there is a run of
  $L$ adjacent cells as in Theorem A, with set of primes $A$, and an
  injection $f:A -> #P$ such that $f(A) ∩ A = emptyset$ and, for $p in A$,
  $ f(p) equiv p mod q, quad
    N^2<=p,f(p)<=(2N)^2, quad abs(f(p)-p)<=4W N, $
  where $W=64q L$. Also $abs(A)log N <=18 L N$.
]

*Proof.* Choose $N$ arbitrarily large and divisible by $64 q L$. Partition
$[N,2N)$ in the root coordinate into $D=N/L$ runs of $L$ consecutive
integers. Call a run crowded if more than $L/64$ of its cells are rich.
If there are $m$ crowded runs, the number of rich cells is at most
$N/64 + m L$. Hence $m>D/64$ by #eqref(<rich>).

Group the runs into consecutive blocks of $64q$ runs. Some block contains
more than $q$ crowded runs, since otherwise $m<=D/64$.
For each residue $j mod q$, reserve a crowded run in that block with the
largest number of primes in the residue among these crowded runs.
Even an empty residue can be assigned a maximizer. The number of distinct
reserved runs is at most $q$, so a crowded run is left unreserved. Choose
it for $A$.

For each $j$ inject the primes of $A$ in residue $j$ into the primes in
that residue of its reserved run. The injections have disjoint images even
when two residues use the same run. No image lies in $A$. Both square roots
of a matched pair are in an interval of length $W$ contained in $[N,2N]$.
Factoring the difference of the primes gives the asserted bound. Finally
each of the $L$ cells contains at most $(18 N)/(log N)$ primes by #eqref(<rich>).
#endproof

The choice of the run comes *after* identifying all the maximizers.
We do not claim that an arbitrarily prescribed run admits the matching.
This restriction is important when interpreting Theorem D.

= Uniform control and continuation

== Logarithmic estimates

Put $B=f(A)$, $ell_p (s)=log(1-a_p p^(-s))$ and
$ T_a (s)=sum_(p in A) (ell_p (s)-ell_(f(p)) (s)). $
Assume $N>=4$. For $sigma=#R s>=1/2$ the size of $a_p p^(-s)$ is at most
$1/N$ throughout the block. The derivative of $log(1+z)$ has modulus at
most two on $abs(z)<=1/2$. Integration along segments gives
$ abs(ell_p (s))<=2/sqrt(p), quad
  abs(ell_p (s)-ell_p (z)) <= (2 log p)/sqrt(p) abs(s-z) $
for the primes under consideration and $#R z>=1/2$.
Indeed the exponential in $p^(-s)$ has derivative of modulus at most
$(log p)/sqrt(p)$ on that convex half-plane. Since $log p<=4log N$,
Lemma 1 gives the uniform estimates
$ abs(T_a (s)) <= (4 abs(A))/N, quad
  abs(T_a (s)-T_a (z)) <= 288 L abs(s-z). $ <row>
The factor $288$ is $2 dot 2 dot 4 dot 18$. It accounts respectively
for the two sides of a pair, the derivative bound for the logarithm,
the bound for $log p$, and the upper sieve. Crucially the second
constant in #eqref(<row>) does not grow with $N$.

For the continuation suppose $a_p=a_(f(p))$ for every $p in A$.
For $delta>0$, $#R s>=delta$ and $delta log N>=1$,
$ abs(ell_p (s)-ell_(f(p)) (s))
   <= N^(-2 delta) min(4, (8 W abs(s))/N). $ <pair>
Both exponentials have modulus at most $N^(-2 delta)<=exp(-2)<1/2$.
This gives the first bound. For the second, the real logarithms of the two
primes differ by at most $4W/N$, by Lemma 1 and the derivative bound
$1/N^2$ for the real logarithm on their interval. Integrating the derivative
of $x mapsto exp(-s x)$ between those logarithms contributes a factor
$abs(s)N^(-2 delta)$. The factor of two from the outer logarithm finishes
the estimate.

== Spending an arbitrarily small error at each stage

Fix $L,q$ and a positive allowance $eta$. Choose $d>0$ so small that
$288 L h <= eta omega(h)$ for $0<h<d$. By Lemma 1, $abs(A)/N$
can be made arbitrarily small with $L,q$ fixed. Take $N$ large enough
that simultaneously
$ (8 abs(A))/N <= eta, quad (8W abs(A))/N <= eta, quad
    (8 abs(A))/N <= eta omega(d). $ <budget>
The displacement bound is allowed to depend on $q$.
For $0<abs(s-z)<d$ use the second inequality of #eqref(<row>). At larger distances
use the first inequality twice, then monotonicity of $omega$. The result is
$ abs(T_a (s)-T_a (z))<=eta omega(abs(s-z)) $
for any two distinct points on the closed half-plane.
The total of $1/sqrt(p)$ over $A union B$ is at most $2 abs(A)/N$.

If the twist agrees on each pair, summing #eqref(<pair>) and using #eqref(<budget>) gives
$ abs(T_a (s)) <= eta (min(N,abs(s)))/(N^(2 delta)). $ <matched>
The two terms in this minimum serve different purposes. The term containing
$abs(s)$ allows continuation past $1/2$. Keeping both terms removes a
potential loss in the vertical growth bound.

== One system for all twists

For $k>=0$ take
$ L_k=k+1, quad q_k=(k+1)!, quad eta_k=epsilon 2^(-k-1). $
At each stage apply the preceding selection with these parameters.
Choose $N_0 > M$ and $N_(k+1)>2N_k$. Write $A_k,B_k$ for the sets and
$T_(k,a)$ for the finite correction. The prime ranges are disjoint. Assign
multiplicity zero on the $A_k$, two on the $B_k$, and one elsewhere.
The prefix and the required runs follow immediately. In particular every
root in a selected run is at least $N_k>=k+1$.

The allowances sum to $epsilon$. The absolute bound on the sum over the
changed primes permits rearranging #eqref(<logdef>) into
$ G_a (s)=sum_(k>=0) T_(k,a) (s) quad (#R s>=1/2). $
This proves the uniform bounds in Theorem A without any periodicity.
On $#R s>1$, exponentiation converts the unordered sum into the quotient
of the ordinary Euler products. At a changed prime the local correction
is exactly $(1-a_p p^(-s))^(1-w(p))$. The factor is nonzero there.
At a prime dividing a character's modulus, its character value is zero
and the correction is one.

For a periodic twist of period $q$, the congruences in Lemma 1 imply
agreement of each pair as soon as $q$ divides $q_k$, which eventually
holds. Fix a compact subset of $#R s>0$ with $#R s>=delta>0$ and
$abs(s)<=R$. Eventually $delta log N_k>=1$, and #eqref(<matched>) bounds the
$k$th term by $eta_k R$. All terms are holomorphic on $#R s>0$.
Normal convergence there gives the desired continuation. For a Dirichlet
character, multiplication by the holomorphic and nowhere vanishing
$exp(G_chi)$ leaves all meromorphic orders unchanged, including the
principal character's pole at one.

== The vertical growth estimate

Fix the periodic twist and $0<delta<1/2$. For positive $t,N$,
$ (min(N,t))/(N^(2 delta)) <= t^(1-2 delta). $
For $N<=t$ use $N^(1-2 delta)<= t^(1-2 delta)$.
For $t<=N$ use $t/N^(2 delta)<= t/t^(2 delta)$.
Given $c>0$, choose a tail to which #eqref(<matched>) applies throughout
$#R s>=delta$ and whose total allowance is at most $c/2$.
It contributes at most $(c/2)abs(s)^(1-2 delta)$.
Every factor in the finite head is bounded on this entire half-plane,
since $abs(a_p p^(-s))<=2^(-delta)<1$. Thus the head contributes at
most the same bound when $abs(s)$ is large enough. This proves the
little-oh assertion, with no uniformity in the period or $delta$.
Only the recurrence assertion of Theorem A remains.

= Aligning finitely many primes

#result("Lemma 2 (relative density)")[
  Let $E$ be a finite set of primes and $c_p in RR$ for $p in E$.
  Some $H>0$ has the property that every real interval $[u,u+H]$
  contains a $t$ with
  $ sum_(p in E) c_p cos(t log p) >= 3/4 sum_(p in E) abs(c_p). $ <align>
]

*Proof.* Put $d_p=abs(c_p)$ and take $theta_p=0$ for $c_p>=0$ and $theta_p=pi$
otherwise. Then $c_p cos(t log p)=d_p cos(t log p-theta_p)$.
For $e in {0,...,8}^E$, put
$ lambda_e=sum_(p in E) e_p log p, quad
  b_e=exp(-i sum_(p in E) e_p theta_p), quad
  K(t)=abs(sum_e b_e exp(i lambda_e t))^2. $
The $lambda_e$ are distinct by exponentiation and unique factorization.
The same argument shows that $lambda_e-lambda_f+log p=0$ precisely
when $f$ is obtained by adding one to the coordinate $p$ of $e$.
There are $(8/9)B$ such ordered pairs, where $B=9^(abs(E))$ is
the number of vectors.

Let $⟨ F ⟩$ denote the mean over $[u,u+H]$. The modulus
of the mean of $exp(i beta t)$ is at most $2/(H abs(beta))$ for nonzero
$beta$, by explicit integration. This bound is independent of $u$.
In the expansions of $K$ and $K(t) exp(i t log p)$ only finitely many
frequencies occur. Choose $delta>0$ no greater than the absolute value
of any nonzero one. If all frequencies vanish we may take any positive
$delta$. Taking $H=64 B/delta$, the total error from nonzero frequencies
in either mean is at most $2 B^2/(H delta)=B/32$.

The constant coefficient of $K$ is $B$. In the second mean each resonant
pair contributes $b_e overline(b_f)=exp(i theta_p)$, which is canceled
by the phase $exp(-i theta_p)$. Taking real parts gives
$ ⟨ K ⟩ <= B (1+1/32), quad
  ⟨ K(t) cos(t log p-theta_p) ⟩ >= B (8/9-1/32). $
Since $8/9-1/32>(3/4)(1+1/32)$ and $K>=0$, the weighted mean forces
#eqref(<align>) somewhere on the interval when $sum_p d_p>0$. When all coefficients
vanish every point works. #endproof

The length can depend on the entire finite set. We shall always choose
the finite set before asking for a tall rectangle.
Only the logarithms of distinct primes enter this argument. No independence
hypothesis on the imaginary parts of zeta zeros is needed.

= Recovering a prime series from rectangles

#result("Lemma 3 (one-sided prime series)")[
  Let $0<=sigma<=1$. Suppose $F$ is holomorphic on $#R s>sigma$ and
  $ F(s)=sum_p a_p p^(-s) quad (#R s>1) $
  with absolute convergence there and real coefficients. Suppose a fixed
  $B$ works for every $H>0$ in the following sense. For some $u$,
  $ #R F(s)<=B quad (sigma<#R s<4, quad u<=#J s<=u+H). $ <rect>
  Then $sum_p abs(a_p) p^(-sigma)<oo$.
]

The conclusion concerns the endpoint itself. The rectangles can lie far
apart. In particular, translating a selected rectangle to the origin could
also rotate every Dirichlet coefficient by a different phase. We recover
the coefficients directly.

== Two estimates for Taylor polynomials

For $c=2+i t$ write
$ T_d (f,c,r)=sum_(j=0)^(d-1) ((-r)^j)/(j!) f^((j))(c). $
Here $f^((j))$ denotes the $j$th derivative. Fix a real $x$ with
$sigma<x<2$ and put $r=2-x$. Choose radii
$ 0<r<R<S<2-sigma. $
All subsequent choices may depend on $x$. The final bound for each
finite sum will be independent of $x$.

First suppose the closed disc of radius $S$ about $c$ is in the region
of #eqref(<rect>). The bound at its center
$ abs(F(c))<=A=sum_p abs(a_p)p^(-2) $
is independent of $t$. Let $M=abs(B)+1$. Borel–Carathéodory on the
disc of radius $S$ gives the following uniform bound for $abs(z-c)<=R$,
$ abs(F(z))<=D=(2M R)/(S-R)+A (S+R)/(S-R). $
The function is analytic on a neighborhood of the larger closed disc,
and its real part is bounded by $M$ there. Cauchy's estimate at radius
$R$ bounds the $j$th term of $T_d$ by $D(r/R)^j$.
Consequently for every sufficiently large $d$,
$ abs(F(c-r)-T_d (F,c,r))<=1. $ <tail>
The required $d$ is independent of the height and of the rectangle.
We retain only the real part of $F(c-r)$ at the last step, so the
growth of $D$ as $x$ decreases to $sigma$ will not enter the final bound.

Next fix such a $d$ and any finite set $U$ of primes. Write
$ F_K (z)=sum_(p<K) a_p p^(-z). $
For $abs(z-c)<=1/2$, absolute convergence at $3/2$ bounds the error
by $sum_(p>=K) abs(a_p)p^(-3/2)$, independently of $t$.
Take $K$ larger than every member of $U$ and so large that this tail
is at most
$ eta=(1+sum_(j=0)^(d-1) (2r)^j)^(-1). $
Cauchy's estimate for the error on that disc gives
$ abs(T_d (F,c,r)-T_d (F_K,c,r))<=eta sum_(j=0)^(d-1)(2r)^j <=1. $ <tiny>
The smaller disc is used solely to control the derivatives at its center.
The target $c-r$ may lie outside it.

== Returning to the prime coefficients

Differentiating the finite polynomial gives
$ #R T_d (F_K,c,r)=sum_(p<K) b_(p,d) cos(t log p), quad
  b_(p,d)=a_p p^(-2) sum_(j=0)^(d-1) (r log p)^j/(j!). $
All Taylor weights in the inner sum are nonnegative. Apply Lemma 2
to these coefficients and let $H$ be its length. Now use #eqref(<rect>) with
height $H+4$, starting at some $u$. Align in $[u+2,u+2+H]$.
The resulting $c$ has its entire closed disc of radius $S$ inside the
selected region, since $S<2-sigma<=2$.

By #eqref(<align>), #eqref(<tiny>) and #eqref(<tail>) we obtain
$ 3/4 sum_(p in U) abs(b_(p,d)) <= #R T_d (F_K,c,r)
   <= #R F(c-r)+2 <= M+2. $
This estimate holds for every sufficiently large $d$. Although $K$,
the height, and the point of alignment may change with $d$, the left side
only involves the prescribed finite set. For each $p in U$,
$ lim_(d -> oo) abs(b_(p,d))=abs(a_p)p^(-2) exp(r log p)
     =abs(a_p)p^(-x). $
Passing to the limit and then letting $x$ decrease to $sigma$ gives
$ sum_(p in U) abs(a_p)p^(-sigma) <= 2(abs(B)+3). $
All summands are nonnegative and $U$ is arbitrary, proving Lemma 3.
#endproof

The order of choice is essential. We first fix the real part and a finite
set, then a Taylor degree and a truncation. Only at that point do we need
a rectangle of sufficient height.

= The one-sided test recovers absolute convergence

Let $b_p=1-w(p)$ and suppose #eqref(<flat>) holds. We first show
$ sum_p abs(b_p)p^(-1/2)<oo. $ <thin>
Two reductions are needed. We turn the increment inequality into a bound
on a function, then separate the higher powers in its Euler logarithm.

== Horizontal telescoping

Fix just one admissible $h>0$. There is a constant $A$ with $abs(G(s))<=A$
on $#R s>=2$, by absolute convergence of #eqref(<logdef>) there. Fix an integer
$m$ with $m h>2$. For any height $H>0$ choose a rectangle furnished by
#eqref(<flat>) for this $h$. At each $s$ in the corresponding wider strip
$1/2<#R s<4$, $u<=#J s<=u+H$, let $j$ be the least nonnegative integer
with $#R s+j h>=2$. Then $j<=m$. Every step before that index lies in
the range in which #eqref(<flat>) applies. Hence
$ #R (-G(s)) <= -#R G(s+j h) + j C h <= A + m abs(C)h. $ <minus>
This also holds for $j=0$. The upper bound is independent of $H$.
The minus sign is necessary because #eqref(<flat>) bounds increases to the right.

== Removing higher powers

Set
$ E_p (s)=b_p (log(1-p^(-s))+p^(-s)). $
For a changed prime $p>=16$ and $#R s>=tau>=1/2$, put $z=p^(-s)$.
Since $abs(z)<=1/4$,
$ abs(log(1-z)+z)<=abs(z)^2/(2(1-abs(z)))<=abs(z)^2. $
Thus $abs(E_p (s))<=abs(b_p)p^(-2 tau)$, also true at every unchanged
prime. If $1/2<=tau<=1$ and $sum_p abs(b_p)p^(-2 tau)<oo$, then
$E(s)=sum_p E_p (s)$ is uniformly bounded on $#R s>=tau$ and holomorphic
inside. On $#R s>1$ we have
$ E(s)-G(s)=sum_p b_p p^(-s). $
By #eqref(<minus>) the real part of this continuation satisfies #eqref(<rect>) with
$sigma=tau$. Lemma 3 yields the implication
$ sum_p abs(b_p)p^(-2 tau)<oo quad ==> quad
  sum_p abs(b_p)p^(-tau)<oo. $ <bootstrap>

Take $tau=3/4$. The left side follows from $abs(b_p)<=1$ and the
convergence of $sum_(n>=1) n^(-3/2)$. The conclusion at $3/4$ implies
$sum_p abs(b_p)p^(-1)<oo$, which is the input at $tau=1/2$.
A second application of #eqref(<bootstrap>) proves #eqref(<thin>).
The role of the first step is to avoid presupposing convergence of a
harmonic sum over the changed primes.

== Passing to the boundary

The series #eqref(<logdef>) now converges uniformly on the closed half-plane
$#R s>=1/2$, since $abs(ell_p (s))<=2/sqrt(p)$ at every changed prime.
It is continuous there and holomorphic in the interior. The identity
theorem identifies the untwisted sum with $G$ throughout $#R s>1/2$.
For the selected $h,H,u$, let the real part decrease to $1/2$ in #eqref(<flat>),
at each fixed height $t in [u,u+H]$. We have proved
$ #R (G(1/2+h+i t)-G(1/2+i t))<=C h $ <quiet>
on arbitrarily long intervals for arbitrarily small $h$.
The boundary values in #eqref(<quiet>) are those of the uniformly convergent sum.

= Detecting the extra logarithm

== The directional increment of one factor

For $h>0$ write $s_t=1/2+i t$ and
$ c_p (h)=b_p p^(-1/2)(1-exp(-h log p)). $
Let $Delta_p=b_p (ell_p (s_t+h)-ell_p (s_t))$ for the untwisted factor.
At a changed prime put $v=-p^(-s_t)$ and $u=-p^(-(s_t+h))$.
Both lie in the disc of radius $1/4$. The derivative of
$z mapsto log(1+z)-z$ there has modulus at most
$(1/4)/(1-1/4)<=1/2$. Integration on the segment from $v$ to $u$ gives
$ abs(Delta_p - b_p (u-v))<=1/2 abs(b_p (u-v)). $
The linear term is $c_p (h)exp(-i t log p)$. In particular,
$ #R Delta_p >= c_p (h)cos(t log p)-1/2 abs(c_p (h)), quad
   abs(Delta_p)<=4 abs(b_p)/sqrt(p). $ <inc>
The second estimate follows directly from the two logarithm bounds, and
both hold at unchanged primes.

== A finite witness for recurrence

For fixed $h>0$ and a finite prime set $U$, suppose
$ y < 1/4 sum_(p in U) abs(c_p (h)). $
Choose $K$ so large that $U$ lies below $K$ and
$ 4 sum_(p>=K) abs(b_p)/sqrt(p) <
   1/4 sum_(p in U) abs(c_p (h))-y. $
This is possible by #eqref(<thin>). Apply Lemma 2 to all the changed primes
below $K$, with coefficients $c_p (h)$. On a relatively dense set of
heights the first inequality of #eqref(<inc>) then gives
$ sum_(p<K) #R Delta_p >= (3/4-1/2)sum_(p<K) abs(c_p (h)). $
Here relatively dense means that some length works for every translate
of an interval of that length. The second bound of #eqref(<inc>) controls the
infinite tail uniformly in $t$. Thus at those heights
$ #R (G(s_t+h)-G(s_t))>y. $ <signal>
This argument does not differentiate an infinite series on the boundary.

If $sum_p abs(b_p)(log p)/sqrt(p)$ diverges, for any real $C$ choose $U$
with partial sum greater than $8 C$. For all sufficiently small $h>0$
one has $0<=h log p<=1$ simultaneously for $p in U$. On $[0,1]$ the
inequality $1-exp(-x)>=x/2$ follows from $exp(x)>=1+x$. Consequently
$ 1/4 sum_(p in U) abs(c_p (h)) >=
    h/8 sum_(p in U) abs(b_p) (log p)/sqrt(p) > C h. $
Taking $y=C h$ proves #eqref(<rise>), with the allowed length depending on $C,h$.
For a system passing #eqref(<flat>) this contradicts #eqref(<quiet>), since one of the quiet
intervals can be taken at least as long as the recurrence length.
This proves the implication from the first to the second condition in
Theorem B.

== The converse estimate

If the logarithmically weighted series converges, so does #eqref(<thin>) because
$log p>1$ at each changed prime. Summing the Lipschitz estimate in
Section 5 gives, for all unit-disc twists, a common Lipschitz constant
$ 2 sum_p abs(b_p) (log p)/sqrt(p). $
The untwisted series then supplies the required continuation and
passes #eqref(<flat>) on every rectangle. This proves equivalence of the first
three conditions in Theorem B. The elementary comparison with square
intervals below completes the proof.

= The cost of an empty cell

== Passage from primes to cells

If $p in I_n$ and $n>=4$ then
$ (log n)/n <= (log p)/sqrt(p) <=4 (log n)/n. $
For the lower estimate use $log p>=2 log n$ and $sqrt(p)<=n+1<=2n$.
For the upper estimate use $sqrt(p)>=n$ and
$log p<=2 log(n+1)<=4log n$. Each changed prime belongs to exactly
one such cell. Multiplying by $abs(b_p)$ and summing gives
$ sum_(n>=4) V_n <= sum_p abs(b_p)(log p)/sqrt(p) <=4 sum_(n>=4) V_n. $
This proves the last equivalence of Theorem B. At a completely erased
cell $V_n=D_n$, so the populated runs constructed in Theorem A force
divergence of the middle sum. The recurrence argument applies by the
absolute convergence already established in the construction.
This completes Theorem A as well. #endproof

One consequence is that any system passing #eqref(<flat>) changes the population
of the $n$th cell by $o(n/(log n))$, even when changes of opposite signs
are counted separately. Indeed $V_n -> 0$ by summability. This is a bound
on the difference between two counts. It gives no estimate of the size
of the smaller count in a cell that was already exceptional.

== Prescribed sets and the diagonal argument

*Proof of Theorem D.* If every cell with index in $U$ is erased, then
$sum_(n in U) D_n <= sum_(n>=4) V_n$. Conversely set $w(p)=0$ precisely
when $floor(sqrt(p)) in U$, keeping all other primes unchanged.
This assignment respects the small-prime convention. Now $V_n=D_n$ on
$U$ and vanishes elsewhere, so Theorem B supplies #eqref(<flat>).

For the second assertion, suppose $D_n>=c>0$ eventually along $S$.
For each fixed system passing #eqref(<flat>) there is a point beyond which
$V_n<c$. No such cell in $S$ with $D_n>=c$ can have been erased.

Conversely, suppose there is no such uniform lower bound along $S$.
Choose inductively a strictly increasing sequence $n_k in S$, starting
at $n_0>=4$, with $D_(n_k)<2^(-k)$. At each step use failure of the lower
bound with that constant beyond the last index. The set of chosen indices
has finite total $D_n$. The first assertion therefore gives a single
system passing #eqref(<flat>) that erases every chosen cell, contradicting eventual
survival along $S$. This also covers the possibility that some chosen
cells were already empty. If $S$ is finite, both eventual statements
hold vacuously. #endproof

#block(above: 12pt)[
  *Formalisation.* The main results are formalised in Lean. The proofs are
  available at #box[#link("https://github.com/hieu-lee/legendre-conjecture/tree/master/LegendreConjecture")[github.com/hieu-lee/legendre-conjecture]].

  #v(3pt)
  *Acknowledgment.* OpenAI Codex assisted with the mathematical
  development and preparation of this manuscript.
]

#heading(level: 1, numbering: none)[References]

#let refitem(tag, body) = [
  #block(breakable: false, above: 6pt, below: 6pt)[#body]#label(tag)
]
#refitem("sv")[
  \[1\] J.-C. Schlage-Puchta and J. Vindas,
  #link("https://doi.org/10.4064/aa153-3-5")[The prime number theorem for
  Beurling's generalized numbers. New cases], _Acta Arith._ *153* (2012),
  299–324. #link("https://cage.ugent.be/~jvindas/Publications_files/PNT_Beurling's_Numbers.pdf")[Full text, §6].
]
#refitem("dsv")[
  \[2\] G. Debruyne, J.-C. Schlage-Puchta and J. Vindas,
  #link("https://doi.org/10.4064/aa8168-7-2016")[Some examples in the theory
  of Beurling's generalized prime numbers], _Acta Arith._ *176* (2016),
  101–129. #link("https://arxiv.org/abs/1505.04174v2")[arXiv:1505.04174v2].
]
#refitem("gs")[
  \[3\] E. Grosswald and F. J. Schnitzer,
  #link("https://doi.org/10.2140/pjm.1978.74.357")[A class of modified
  $zeta$ and $L$-functions], _Pacific J. Math._ *74* (1978), 357–364.
]
#refitem("bohr")[
  \[4\] D. Carando, A. Defant, D. García, M. Maestre and P. Sevilla-Peris,
  #link("https://doi.org/10.4064/aa171-1-3")[The Dirichlet–Bohr radius],
  _Acta Arith._ *171* (2015), no. 1, equation (1.1).
]
