# Erdős 385 on whole intervals between squares

Write $p(m)$ for the least prime factor of $m$ and
$$
 F(n)=\max_{1<m<n,\ m\text{ composite}}(m+p(m)).
$$
A **square cell** is the set of integers $t^2\le n<(t+1)^2$ for a single index $t$.
The maximum possible jump is at most $\sqrt n$, since $p(m)^2\le m$.

## Results and scope

* Fix $0\le c<1$. For all sufficiently large integers $T$, at most
  $O_c((1+\log T)^3)$ indices $T\le t<2T$ need to be discarded. In every other
  cell, **every** endpoint satisfies $F(n)>n+c\sqrt n$.
  [Lean proof](../LegendreConjecture/Erdos385Narrow.lean)
* There are many choices at a given endpoint. With margin $\lfloor ct\rfloor$,
  there are more than $\kappa_c t/\log^2(4t)$ prime pairs for some $\kappa_c>0$,
  on every endpoint of every retained cell in the corresponding bound.
  Removing any one prime, even as the larger factor, destroys at most one pair
  at that endpoint. [Matching and determinant](../LegendreConjecture/Erdos385SquareCover.lean)
* For any function $\omega(T)\to\infty$ there is **one** set $E$ of square indices
  with $|E\cap[T,2T)|\le\omega(T)(1+\log T)^3$ eventually, such that
  $F(n)-n=(1+o(1))\sqrt n$ as $n\to\infty$ with $\lfloor\sqrt n\rfloor\notin E$.
  The argument gives no explicit rate of convergence.
  [Diagonal argument](../LegendreConjecture/Erdos385Asymptotic.lean)

The library versions take RH explicitly. The [opt-in source check](../scripts/verify_erdos385_grid_rh.lean)
applies the pinned Lean 4.36 [OAI proof](https://github.com/markprizmic1-source/openai-math-lean436/blob/0a39fb52b8a2f36603dd3e776b2a05e86658d0e1/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
and checks the axiom dependencies of the resulting theorems. The dependency is
kept out of the default import graph because its source build is large.

All three statements permit infinitely many exceptional square cells. Neither
eventual positivity nor divergence of the overshoot has been established here.
The [product relations among exceptional cells](38-erdos385-exceptional-blocks.md)
restrict how the exceptions can be arranged and give a smaller bound for
short progressions of failing endpoints. The
[five-factor partner theorem](39-erdos385-five-factor-partners.md)
supplies candidates at every endpoint and gives an exact prime count
on the retained set.

## What simultaneous failure costs

At margin $h$ the smaller prime $p$ succeeds at $n$ precisely when
$$
 p^2<n,\qquad 0<n\bmod p<p-h,\qquad p\le p(\lfloor n/p\rfloor).
$$
Its witness is $m=p\lfloor n/p\rfloor$. Consider endpoints $a+i$ for $0\le i<L$
and a finite set $P$ of prime candidates. Let $D$ count the positions missed by
**all** candidates. Computing the failure count separately for each prime
loses the information that matters. In $[52,57)$ at margin zero, $7\cdot 7$
covers $52,53,54,55$ and $5\cdot 11$ covers $56$. Each prime can fail. Here
$D=0$. At margin one the two candidates miss $55$ together, so $D=1$.
[Kernel-checked examples](../scripts/verify_erdos385_common.lean)

For $p\ge L+h$ the entire set of hits consists of a prefix and a suffix.
Indeed, an interval of success from $pq$ is $[pq+1,pq+p-h)$, of length
$p-h-1\ge L-1$. Any such interval meeting the cell must contain an endpoint
of it. At $a$, a success gives prefix length $\min(L,p-h-a\bmod p)$.
At $b=a+L-1$, a success gives suffix length $\min(L,b\bmod p)$.
Use zero on a failure. If $A,B$ are the largest two reaches, respectively,
the common failure set in offset coordinates is $[A,L-B)$. Consequently
$$
 D=\max(0,L-A-B).
$$
Two prime labels attaining the maxima suffice whenever the family is nonempty.
With shorter primes allowed, these two reaches still give an upper bound on $D$.
[Proof of the cutoff, including equality](../LegendreConjecture/Erdos385Common.lean)

### One integer matrix and two ATG measurements

Use the [cycle matrix](../LegendreConjecture/Erdos385Cycle.lean)
$$
 U=\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix},\qquad \det U=2.
$$
At each $i$ stack $U^{k(i,p)}$ vertically over the labels $p$.
Here $k$ counts the obstruction records of the actual quotient at $a+i$.
It vanishes exactly on success. A reference label $0$ always takes one step.
Put the stacks side by side in a block diagonal matrix $M$, one block for each
endpoint. All labels at an endpoint share three columns.

Let $e_i=\min_p k(i,p)$. It is $0$ on any success and $1$ on a common miss.
Every row block at $i$ factors over the integers as
$U^{k(i,p)-e_i} U^{e_i}$. Selecting a minimizing label in each block gives the
reverse inclusion of the integer row lattices. Thus every integer row contraction
$R$ making $RM$ square satisfies
$$
 2^D\mid\det(RM),\qquad D=\sum_i e_i,
$$
including contractions mixing different endpoints. Some maximal minor equals
$2^D$. The divisibility is sharp. [Integer factorization and minors](../LegendreConjecture/Erdos385Volume.lean)

The same [pair of rational prices](../LegendreConjecture/Erdos385CyclePrices.lean)
works for all cells simultaneously. In exponential coordinates the two-site
geometric price of $M$ is $3L$ and its price over two is $3L-D/2$.
This follows from the direct sum law at distance one and the three invariant
factors $1,1,2$ of $U$. For the vector of maximal minors at a single site,
the two values are $1$ and $2^{-D}$. The second identity uses the exact
determinantal divisor, including attainment. This separates the two-site
calculation from the exterior product. For the motivation behind measuring one
integer object locally and globally, see [Eto, §§4–6](https://hexagonmath.org/pdf/2612.01637v1).

Suppose $a+r\le n<a+L$ and $F(n)\le n+h$. Monotonicity gives
$F(n-j)\le(n-j)+(h+r)$ for $0\le j\le r$. At the enlarged margin $h+r$,
therefore, $D\ge r+1$. Any nonzero projected determinant then has magnitude
at least $2^{r+1}$. A single nonzero determinant below this threshold certifies
all the inner endpoints at once. The exponential lower bound by itself leaves
open the possibility that the smallest nonzero determinant really is that large.

An [ordered chain of products](../LegendreConjecture/Erdos385Bridge.lean)
covering the cell is equivalent to a minor equal to one. A chain can continue
greedily to the end of any interval covering its first still-uncovered endpoint.
The reverse implication uses the divisibility of *every* maximal minor.

### Many simultaneous certificates

[Counting by blocks](../LegendreConjecture/Erdos385MinorCount.lean), choose one label per endpoint and take the three corresponding rows in the canonical order. The determinant is $2^{\sum_i k(i,p_i)}$. The number of these minors equal to one is exactly the product, over endpoints, of the numbers of successful labels there. Thus $m$ choices at each endpoint give at least $m^{2t+1}$ distinct unit minors on a whole square cell. Different choices change the row set, so permutations contribute no multiplicity.

There is also a [bounded-size construction](../LegendreConjecture/Erdos385Tables.lean) tying the different endpoints together. Fix $c<b<1$ with $c\ge0$ and an integer $B>1/(b-c)$. Break the square cell into at most $2B+1$ blocks of length $\lfloor t/B\rfloor+1$. A product valid at the start of a block with margin $\lfloor bt\rfloor$ covers the whole block at margin $\lfloor ct\rfloor$. For each block, put $m$ such pairs in one row of a table. For a constant $\eta_c>0$, any positive $m\le\eta_c t/\log^2(4t)$ is allowed on the retained cells. No two slots anywhere in the table use the same prime. To see this, once a pair $pq$ works at $n$, both $\lfloor n/p\rfloor=q$ and $\lfloor n/q\rfloor=p$. At the next anchor each already-used prime therefore forbids at most one new pair. There are at most $2(2B+1)m$ forbidden primes, which the choice of $\eta_c$ allows for. Empty rows past the end use the last endpoint. Choosing any one slot from each row gives a complete cover. In particular, the $m$ columns supply pairwise prime-disjoint covers.

## The analytic upper bound

The supply of products comes from a log-coordinate argument following
[Tong](https://hexagonmath.org/pdf/2611.01517v2). Fix two smooth bump functions
$A,W$ taking values in $[0,1]$ and a second prime weight $0\le B\le1$.
As in [the Lean profile](../LegendreConjecture/Erdos385ProductProfile.lean),
$A$ vanishes outside $(1/2,1)$ and $W$ vanishes outside $[0,1/100]$.
At scale $N$ and log coordinate $u$ sum
$$
 S(u)=\sum_{p\le N,\ q\le4N}
 (\log p)A(p/N)(\log q)B(q/N)
 W\big(N(u-\log(p/N)-\log(q/N))\big)
$$
over primes. In $S_0$ replace the first prime measure by $Ne^v A(e^v)\,dv$.
The [Fourier bound](../LegendreConjecture/Erdos385PrimeFourier.lean) for the
difference of those first measures is $O_A(\sqrt N\log(2N+|\xi|))$. The
Guinand–Weil estimate already gives one logarithm. Removing prime powers costs
at most $\psi(N)-\theta(N)\le2\sqrt N\log N$ by [Chebyshev's estimate](../LegendreConjecture/Erdos385PrimePowers.lean).
The [second factor](../LegendreConjecture/Erdos385MeanValue.lean) costs one
logarithm in mean square. [Plancherel and frequency bands](../LegendreConjecture/Erdos385ProductProfile.lean)
now give
$$
 \int_{\mathbb R}|S-S_0|^2\,du\ll_{A,B,W}N(1+\log N)^3.
$$

### Moving the primes close to the square root

Choose a fixed $0<\delta\le1/1000$. The [narrow profile](../LegendreConjecture/Erdos385ProfileMain.lean)
takes $B=1$. It chooses $A$ to vanish outside $(1-10\delta,1)$ and equal
one on $[1-9\delta,1-\delta]$. It chooses $W$ to vanish outside $(0,\delta)$
and equal one on $[\delta/4,3\delta/4]$.
For $N\le t$ with $t+1\le(1+\delta)N$, consider any $n$ in its square cell.
Use the log interval
$$
 \log(n/N^2)-\delta/N<u\le\log(n/N^2).
$$
Every nonzero term satisfies $0<n-pq<4\delta N$ and $p>(1-10\delta)N$.
In particular $q=\lfloor n/p\rfloor$, $p\le q$ and $pq+p>n+(1-15\delta)t$.
Each small prime contributes at most $\log^2(4N)$.

For the main term, the prime number theorem supplies at least $\delta N/2$
in logarithmic weight from $(1+5\delta)N<q\le(1+6\delta)N$ for all sufficiently
large $N$. On the middle half of the kernel support the integrand is at least
$1/2$, so $S_0\ge\delta^2 N/8$. If the number of available pairs is at most
$\delta^2 t/(32\log^2(4t))$, then $S\le\delta^2 N/16$ throughout the log interval.
One such endpoint consumes at least $\delta^5 N/256$ of the integral.

The [separation argument](../LegendreConjecture/Erdos385Localization.lean)
bounds any set of these endpoints spaced by at least $\lfloor N/100\rfloor+1$.
A maximal greedy selection covers the other endpoints by short intervals each
meeting at most two square cells. For fixed $k>1/\delta$, take scales
$N=j\lfloor T/k\rfloor$ for $k\le j\le2k$. They handle every sufficiently
large $T\le t<2T$. Choosing $\delta$ small enough gives any fixed coefficient
below one. Moving from $ct$ to $c\sqrt n$ uses a slightly larger coefficient
below one and $\sqrt n<t+1$.

For the single exceptional set use the increasing coefficients $1-1/(k+1)$.
At index $t$ choose the largest $k\le t$ whose exceptional count fits the
prescribed bound at every scale $T$ with $t\le2T$, using zero if none qualifies.
This level is nondecreasing and tends to infinity. Throughout $[T,2T)$ all
the resulting exceptions are counted at the single level chosen at $2T$.
This proves the asserted simultaneous limit.

## What would remove the exceptional cells

The following two tests are sufficient. Both still require an upper bound.

1. Put $N=\lfloor\sqrt X\rfloor$ and $r=\lfloor N/10\rfloor$. On the grid
   $a=X+jr\le2X$, use length $2r$, margin $2r$ and primes $0.6N<p<0.7N$.
   The [grid theorem](../LegendreConjecture/Erdos385Grid.lean) proves that a
   nonzero minor of magnitude at most $2^r$ exists exactly when the two
   reaches from the ends sum to at least $r$.
   This certifies the second half of the cell at margin $r$. Proving it on
   every sufficiently large grid would imply both parts of Erdős 385.
2. Use [`gridProfile`](../LegendreConjecture/Erdos385Localization.lean) with
   the [fixed cutoffs in the preceding note](29-erdos385-exceptional-windows.md#localization-under-rh).
   For sufficiently large $N$ these give $S_0(u)\ge N/30000$ whenever
   $0.99\le e^u\le2.1$. Put $M=N/(400\cdot60000^2)$ and let $J(a)$ be the
   integral of $|S-S_0|^2$ on the log interval of length $1/(400N)$ ending
   at $\log(a/N^2)$, capped at $M$. For an integer $N/20<s\le r$ define
   $$
    C_X(s)=\sum_{a=X+jr,\ a+r\le 2X}J(a)J(a+s).
   $$
   If $C_X(s)<M^2$, then for each grid start $a$ in this sum, either
   $b=a$ or $b=a+s$ satisfies $J(b)<M$. On that log interval $S$ must
   exceed $N/60000$ somewhere, since otherwise the squared error would
   contribute at least $M$. Each contributing product $pq$ lies strictly
   below $b$ by less than $N/20$ and has $0.6N<p<0.7N$ with $p\le q$.
   As $a\le b\le a+r$, the same product covers $[a+r,a+3r)$ even at
   margin $\lfloor N/4\rfloor$.
   Thus a single shift with $C_X(s)<M^2$ at every sufficiently large scale
   gives unit minors and $F(n)>n+\lfloor(\lfloor\sqrt n\rfloor-1)/4\rfloor$
   eventually. [Lean implication](../LegendreConjecture/Erdos385Lag.lean)

The available estimate is $C_X(s)\ll M^2(1+\log N)^3$ by disjointness of the
first intervals and the cap on the second. The two windows within each summand
are disjoint as well. Controlling their simultaneous large losses is the
remaining analytic issue. The theorem `plateau_obstruction` gives a concrete
limit to this approach. At $X=N^2$ replace the true squared error density by
$(N/60000)^2$ on $(-1/(400N),1/(10N)]$ and zero elsewhere. Its integral is
$41M$. Yet both intervals at $a=X$ and $a+s$ lie in this plateau for every
allowed $s$, giving a contribution of $M^2$ in each comparison. This concerns
arbitrary nonnegative densities. Proving that the arithmetic density cannot
have the relevant concentration is still open here.

The [shifted correlation analysis](31-erdos385-shifted-correlation.md)
proves a vanishing bound for the repeated prime labels in a signed
version of the test. It also constructs perturbations that preserve
accurate linear estimates while eliminating all active pairs.

## Replay

From the repository root, these commands check the new modules, the full
project axiom audit and the specialization to the pinned RH proof.
The OAI source build emits upstream warnings on Lean 4.36.

```sh
export LEAN_NUM_THREADS=1
lake --wfail build +LegendreConjecture.Erdos385Correlation +LegendreConjecture.Erdos385PerturbedFourier \
  +LegendreConjecture.Erdos385Asymptotic \
  +LegendreConjecture.Erdos385Tables +LegendreConjecture.Erdos385MinorCount
lake build +LegendreConjecture +CheckAxioms
lake env lean -DwarningAsError=true scripts/verify_erdos385_common.lean
lake build +OAI.NumberTheory.ExtendedRiemannHypothesis.Main
lake env lean -DwarningAsError=true scripts/verify_erdos385_grid_rh.lean
```

For a machine with limited memory, use
`python3 scripts/verify_erdos385_low_memory.py` in place of the last two commands.
The [driver](../scripts/verify_erdos385_low_memory.py) builds the unchanged
dependencies with Lake. In a temporary directory it replaces the blanket
`import Mathlib` in 37 OAI sources by named Mathlib imports, preserving all
declarations. It recompiles the 47 affected modules in dependency order
and checks the same file of specializations. The installed package stays intact.

## Finite checks

The combined calculation gives $F(n)>n$ for every integer
$267681\le n<2^{64}$. The initial segment and selected square cells were
checked by Lean. The exhaustive part uses an external C++ computation.
The [256 ordered output records](erdos385-cover.txt) give each half-open
range of square indices, starting at 518 and ending at $2^{32}$. The
records are summaries for comparison on replay. They do not contain all
the prime pairs needed to certify the whole range in Lean.

The [first certificates](../scripts/verify_erdos385_common.lean) use eight
products to prove strict gain from $267681$ through $518^2-1$. Two of the
quotients are composite. A prime-pair-only search can fail in a cell that
still admits suitable composites.

The [interval checker](../scripts/verify_erdos385_cover.cpp) tests for gain at
margin
$$
 h(t)=\max(0,t-6\lceil t^{3/4}\rceil).
$$
All 4,294,966,778 square cells from $t=518$ through $2^{32}-1$ passed
with this same constant. In total the checker accepted 395,368,140,614
product intervals. Of them, 73,612,327,861 used a center beyond $t+1$.
The largest center offset was 293. The largest number of pieces in any
one cell was 138.

At the first endpoint $x=t^2+u$ still to be covered, it tries centers
$c=t+k$ for $1\le k\le1024$. With $\Delta=c^2-x$, the pair $c-d,c+d$
works exactly when both are primes and
$$
 \Delta<d^2,\qquad d^2+d+h<\Delta+c.
$$
A successful pair covers the next $c-d-h-(d^2-\Delta)$ endpoints.
Two oppositely ordered bit arrays test primality of both factors in parallel.
The checker verifies the product and both strict inequalities with 128-bit
arithmetic on each accepted piece. Square roots are rounded with integer
comparisons. Exhausting the center budget only means that the search is incomplete.

To replay a particular record, pass the three numbers labeled `first`,
`stop` and `constant` to the executable. For a single exhaustive run use
`cover 518 4294967296 6`. The entire calculation takes substantially
longer than the short checks below. The source used for the recorded run
has SHA-256 `e2704879569d08fa86b7327c9cde28f75adb295ddf433e2b777e300f52dc5a0d`.

The [standalone proof generator](../scripts/erdos385_square_certificate.py)
repeats the search for a chosen cell with exact integers and trial division,
then emits a Lean certificate. Mathlib's Lucas tactic checks the large primes.
The output proves both the inequality throughout the selected cell and the
existence of a unit minor. The following whole cells passed the independent
generation and Lean checks. Replaying the first and the 249th output records
also reproduced the two extreme search statistics.

| Square index $t$ | Pieces | Largest $k$ |
| ---: | ---: | ---: |
| 518 | 3 | 6 |
| 37,614 | 13 | 293 |
| 2,147,483,648 | 89 | 4 |
| 4,165,142,655 | 138 | 9 |
| 4,294,967,295 | 119 | 5 |

The last cell has certified margin $4194303999$.

```sh
mkdir -p "$HOME/.cache/task-tmp"
work=$(mktemp -d "$HOME/.cache/task-tmp/erdos385.XXXXXX")
g++ -O3 -std=c++20 -Wall -Wextra -Werror scripts/verify_erdos385_cover.cpp -o "$work/cover"
"$work/cover" 518 800 6
"$work/cover" 4294967295 4294967296 6
python3 scripts/erdos385_square_certificate.py 4294967295 > "$work/Last.lean"
lake env lean -DwarningAsError=true "$work/Last.lean"
rm "$work/Last.lean" "$work/cover"
rmdir "$work"
```
