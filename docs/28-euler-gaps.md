# The same zeros and poles for every Dirichlet twist, with long gaps between retained primes

Can the locations and multiplicities of the zeros of all Dirichlet $L$-functions, together with an Euler product with nonnegative integer multiplicities at ordinary primes, force a prime between consecutive squares? In the class below the answer is **no**. Even the *same* change of prime multiplicities for every character can empty a positive fraction of very long runs of square intervals. The proof is unconditional.

## The theorem

There exists a single function $w$ on the primes with values in $\{0,1,2\}$. For every Dirichlet character $\chi$ of every positive modulus, including the trivial character of modulus one, set
$$
 Z_{w,\chi}(s)=\prod_p (1-\chi(p)p^{-s})^{-w(p)}
 \qquad (\Re s>1).
$$
Then the following hold simultaneously.

1. On $\Re s>1$ this product equals $L(s,\chi)\exp G_\chi(s)$ for a function $G_\chi$ holomorphic throughout $\Re s>0$. Consequently the meromorphic continuation has exactly the same orders at **every** point of that half-plane as $L(s,\chi)$, including the pole of the principal character.
2. For every sufficiently large integer $m$, put $H=2^m$, $N=m^3 H$. Partition the roots $N\le n<2N$ into $m^3$ runs $bH\le n<(b+1)H$. For **more than $m^3/512$** of those runs, every prime in $((bH)^2,((b+1)H)^2)$ has $w(p)=0$. In each such run, more than $H/64$ of the original square intervals each contain more than $N/(2\log N)$ ordinary primes.

The empty intervals in the modified system have length $(2b+1)H^2$ at height $x=(bH)^2$. Since $m^3\le b<2m^3$ and $\log x\asymp m$, their lengths are comparable to $x/(\log x)^3$. This is much longer than the $2\sqrt{x}+1$ length relevant to Legendre. Even a single one of the previously populated square cells lost here would be enough to obstruct the proposed implication.

[The Euler product identities, order equalities and missed squares](../LegendreConjecture/EulerGaps.lean) are formalized as `dirichlet_gaps`, `same_orders_with_gaps` and `LargeGaps.missed_squares` in the namespace `LegendreConjecture.Euler`. The exact finite fractions and endpoints are part of `LargeGaps`. The asymptotic description of the lengths above is an interpretation of those endpoints.

## What changes

Only the multiplicities change. Multiplicity zero removes a local factor, one keeps it and two repeats it. For the untwisted product the prime-power coefficients are nonnegative integers. At a doubled prime the coefficient at $p^j$ is $j+1$. All prime locations are actual rational primes, and the coefficients are bounded by the ordinary divisor function. The systems do differ arithmetically. For instance the coefficients of $\zeta$ itself are identically one.

This result strengthens the [symmetric relocation example](23-spectral-barrier.md) in the support, Euler product, family of twists and size of gaps. The older example continues the correction to a larger half-plane and controls its growth. Here there is **no assertion** of a classical functional equation, growth bounds as $|\Im s|$ tends to infinity, equality of pole residues, or preservation of the full explicit formula. The theorem cannot be used to refute Legendre or to exclude proofs exploiting those additional properties. The actual primes in the lost cells still exist.

## Proof

### 1. Find many runs worth removing

[PrimeBlocks.lean](../LegendreConjecture/PrimeBlocks.lean) applies the project's [prime-rich square interval theorem](../LegendreConjecture/SquareIntervalUpper.lean) with $b=1/2$ and $r=1/32$. For all large $N$, more than $N/32$ roots in $[N,2N)$ have more than $N/(2\log N)$ primes in their cell. A run has at most $H$ such roots. The runs with at most $H/64$ each account for at most $N/64$ altogether. Thus the set $S$ of remaining runs has $|S|>m^3/64$. No short-interval conjecture is used.

### 2. Bound how much information a disc can retain

Fix $K$ twists $a_i(p)$ with $|a_i(p)|\le1$. For $U\subseteq S$, form
$$
 f_{U,i}(s)=\sum_{p\text{ in runs of }U}\log(1-a_i(p)p^{-s}).
$$
Each summand uses the principal branch and is holomorphic for $\Re s>0$. On a closed disc of radius $R$ centered at $c$ in that half-plane, its norm is at most one for all sufficiently large $m$, uniformly in the twist. With $B=2^m$, the number of terms is at most $(2N)^2\le B^{14}$.

[HolomorphicCode.lean](../LegendreConjecture/HolomorphicCode.lean) quantizes the complex Taylor coefficients in the coordinate $(s-c)/R$. Cauchy's estimate bounds their moduli by $B^{14}$. Round the real and imaginary parts down on mesh $1/B$ after translating by $B^{14}$. Each coordinate uses at most $B^{17}+1$ choices. Fix $0<t<1$ and an integer $D$ with $2^{15}t^D\le1$. Record the first $Dm$ coefficients of each function. At most $36DKm^2$ bits suffice for all $K$ functions together.

If two selections have identical codes, their difference on $|s-c|\le Rt^2$ has norm at most
$$
 \frac{2}{B(1-t)}.
$$
Indeed, for $j<Dm$ the difference of coefficients is at most $2/B$. For $j\ge Dm$ use $2B^{14}t^{2j}\le(2/B)t^j$. Sum the geometric series. For fixed $t$ the bound is at most $(3/4)^m$ eventually.

### 3. Force two selections far apart

[SeparatedSubsets.lean](../LegendreConjecture/SeparatedSubsets.lean) proves a finite counting lemma. If a map on the subsets of an $n$-element set has at most $2^d$ values and $16d<n$, some $U,V$ have the same value and $|U\setminus V|>n/8$.

Otherwise fix $U$ in any nonempty fibre. Each $V$ in the fibre agrees with $U$ at $L=n-2\lfloor n/8\rfloor$ or more positions. The agreement set determines $V$. The sum of $2^{|A|}$ over all agreement sets $A$ is at most $3^n$. Summing over fibres would give $2^{n+L}\le2^d3^n$, impossible since $3^3<2^5$ and $3d+5n<3(n+L)$.

Apply this with $n=|S|$ and $d=36DKm^2$. Delete all primes in $U\setminus V$ and double all primes in $V\setminus U$. The common part drops out. The logarithm of the modified product divided by the usual product changes by exactly $f_{U,i}-f_{V,i}$. [EulerPackets.lean](../LegendreConjecture/EulerPackets.lean) supplies the desired error and more than $m^3/512$ deleted runs at every sufficiently large scale.

### 4. Use a single choice for the whole family

[EulerTwists.lean](../LegendreConjecture/EulerTwists.lean) exhausts $\Re s>0$ by nested open discs centered at $k+2$ with radii $k+2-1/(k+2)$. For any fixed $k$, extend that radius slightly within the half-plane to use step 2. Eventually each scale admits a change working on disc $k$ for twists $0$ through $k$. At scale $m$ take the largest feasible level below a finite cutoff tending to infinity. The level tends to infinity because every fixed level is eventually feasible.

The bands are disjoint since $2N_m\le N_{m+1}$. The series of changes for each twist converges normally on compact subsets of $\Re s>0$ by the geometric error. On $\Re s>1$, absolute convergence permits regrouping the individual prime factors. [EulerGaps.lean](../LegendreConjecture/EulerGaps.lean) checks the regrouping via an injection of the disjoint union into the ordinary primes. This gives an unordered Euler product identity there. The meromorphic order calculation uses the nonvanishing of the exponential and also treats the removed singularity of $(s-1)L(s,\chi)$ for principal characters.

The proof of simultaneous cancellation works for **any prescribed countable family** of unit-disc-valued prime parameters. The multiplicities may depend on that family. The quantifiers do not give a single choice valid for every possible family.

## Origin and scope

The motivation was to test what survives if one retains all twists when extracting information from [OpenAI's ERH argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Statement.lean) and the [Alpöge–Anonymous–Claude Frobenius estimates](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M29208.lean). The [conditional resampling argument](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M77800.lean#L23-L36) suggested looking for two very different objects with the same compressed observation. The proof here needs neither upstream formalization. It does not purport to reproduce their full hypotheses.

Related work includes [Andersson's construction of Helson zeta functions with prescribed singularities](https://arxiv.org/abs/2408.15713). That setting allows completely multiplicative unimodular coefficients. The simultaneous constraints here concern integer local multiplicities, all Dirichlet twists and the locations of omitted prime factors.

Build the proof and its dependencies with `lake --wfail build +LegendreConjecture.EulerGaps`. The project axiom audit includes all six modules.
