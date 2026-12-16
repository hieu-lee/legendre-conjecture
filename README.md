# `legendre-conjecture`

Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) formalizations, interval-arithmetic certificates and write-ups about primes in the intervals $I_n = (n^2, (n+1)^2)$. Legendre's conjecture itself remains open. Most results here are partial results, reductions or conditional statements, and each section says which parts Lean checks.

The local Lean sources build without warnings and use no proof placeholders, native decision proofs, or custom axioms. The default build also runs [an axiom audit](scripts/CheckAxioms.lean) over every project declaration and the [vendored sieve](vendor/iwaniec/README.md), allowing only `propext`, `Classical.choice` and `Quot.sound`.

## Legendre's conjecture

`LegendreConjecture : Prop` states that for every natural number $n \ge 1$ there is a prime $p$ with $n^2 < p < (n+1)^2$. The universal claim remains open. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LegendreConjecture.lean)

The frontier map connects the Lean proofs to current work on short intervals, exceptional prime gaps, almost primes, and consecutive real powers. It also tracks the DeepMind, Sernau and OpenAI proof artifacts and identifies the external hypotheses in each local reduction. [Frontier map](docs/08-frontier.md)

[Proof coverage](docs/16-checked-inputs.md) separates the checked consequences of abc and GRH from the analytic estimates and large finite certificates that remain external.

### Which extra hypothesis is needed

For Chebyshev's $\psi$, put $J_n=\int_{n^2}^{n^2+n}(\psi(x+n)-\psi(x)-n)^2\,dx$. Lean proves that **$J_n\le 0.96n^3$ for every $n>4096$ would settle Legendre for every positive index**. An empty interval above the verified prefix would cost at least $0.9604n^3$. A separate theorem proves eventual Legendre from the two-term variance asymptotic restricted to $h=\lfloor\sqrt X\rfloor$. Both estimates are open inputs. [Local variance and zeta ratios](docs/24-local-variance.md) · [LocalVariance.lean](LegendreConjecture/LocalVariance.lean)

[Hypothesis thresholds](docs/22-extra-hypotheses.md) classifies candidate inputs by whether they survive deleting the weight from every interval $(4^k,(2^k+1)^2)$. If a hypothesis survives the deletion, then no argument that uses only that hypothesis, and so applies to every weight satisfying it, can prove Legendre. This says nothing about the actual primes, which deletion does not change. Lean shows that the deleted von Mangoldt weight keeps a property equivalent to RH, every global error bound of size at least $\sqrt x$, a Brun–Titchmarsh bound, and every Gaussian-size short-interval moment of order $q\le2$ at the scale $\sqrt X$. Under RH, pair correlation implies the Gaussian second moment at this scale. In the other direction, an empty interval leaves a deficit of about $-\sqrt x$ at $\asymp\sqrt x$ consecutive centers. So a moment of order $q$ that is $o(X^{(q+1)/2})$ at scale $\sqrt X$ forces eventual Legendre. This holds in particular for a Gaussian-size moment of any order $q>2$, and for second moments on windows of $o(X/\log X)$ centers. Both thresholds are sharp up to constants. A version stated purely in terms of the nontrivial zeros follows unconditionally from the Guinand–Weil formula. [ShortMoments.lean](LegendreConjecture/ShortMoments.lean) · [DeletionBarrier.lean](LegendreConjecture/DeletionBarrier.lean) · [AnalyticBarrier.lean](LegendreConjecture/AnalyticBarrier.lean) · [ZeroMoments.lean](LegendreConjecture/ZeroMoments.lean)

The [spectral barrier](docs/23-spectral-barrier.md) moves the weight instead of deleting it. Each point of $(4^k,(2^k+1)^2)$ sends half its weight a distance $2^{k+1}$ to the left and half the same distance to the right, for $k\ge2$. Lean proves that the Dirichlet series of the relocated von Mangoldt weight differs from $-\zeta'/\zeta$ by a function holomorphic on $\Re s>-1/2$ with polynomial growth. So its poles in the critical strip are exactly the zeta zeros with their multiplicities, and it still misses infinitely many square intervals. A proof through zeros therefore needs more than the location of the zeros, for example the exact explicit formula or arithmetic structure that the relocated weight lacks. [SpectralBarrier.lean](LegendreConjecture/SpectralBarrier.lean)

[Euler products with long gaps](docs/28-euler-gaps.md) gives a single choice of multiplicities $0,1,2$ on the ordinary primes that preserves all zero and pole orders of every Dirichlet twist in $\Re s>0$. The modified system misses a positive fraction of long runs of square intervals at every sufficiently large scale. The construction leaves Legendre for ordinary primes open. [Lean proof](LegendreConjecture/EulerGaps.lean) · [Paper](papers/large-gaps-dirichlet-twists.pdf)

[A sharp regularity threshold for erasing primes between squares](papers/critical-square-intervals.pdf) studies multiplicities $0,1,2$ with the primes below $16$ fixed. A one-sided Lipschitz bound on increments of the untwisted logarithm in arbitrarily tall rectangles in $1/2<\Re s<2$ forces $\sum_p |1-w(p)| (\log p)/\sqrt p < \infty$. A prescribed set of cells $I_n$ with $n\ge4$ can be emptied under this test exactly when the sum of their ordinary prime counts weighted by $(\log n)/n$ is finite. For every positive nondecreasing $\omega$ with $\omega(h)/h\to\infty$ at zero, one can erase arbitrarily long runs with a fixed positive fraction of prime-rich cells. All twisted logarithms can simultaneously satisfy arbitrarily small $\omega$-bounds on $\Re s\ge 1/2$, preserving the zero and pole orders for all Dirichlet characters on $\Re s>0$. The pointwise lower bound for ordinary primes remains open. [Threshold](LegendreConjecture/CriticalThreshold.lean) · [Construction](LegendreConjecture/CriticalEuler.lean) · [Inverse theorem](LegendreConjecture/CriticalInverse.lean)

### One-sided cancellation research

The [three-sample Montgomery criterion](docs/27-montgomery-curvature.md) gives an unconditional bound on $|Q_n|$ in terms of a normalized difference of three ordinary pair-correlation values with the common cutoff $H=2\pi(n+2)$. Under RH, a fixed upper bound below $6\pi^2/(8\pi^2+15)$ for this difference at every sufficiently large index with $Q_n\ge1/4$ would give eventual Legendre. The pointwise bound for actual zeta zeros and an effective starting index remain open. [Lean transfer](LegendreConjecture/CurvatureTransfer.lean) · [Upstream RH replay](scripts/upstreams/checked/CurvatureAverages.lean)

The [sine-weighted criterion](docs/26-sine-bandwidth.md) uses zeros through $(5\pi/6)(n+2)$. Under RH, an empty square interval eventually forces the normalized sum to be at least $1/12-\varepsilon$ for each $\varepsilon>0$. Together with RH, an eventual fixed saving below $1/12$ would imply eventual Legendre. Lean also proves an unconditional dyadic energy estimate for this family of sums. [Prime-mass transfer](LegendreConjecture/SineTransfer.lean) · [Upstream RH replay](scripts/upstreams/checked/SineAverages.lean)

The [pair-correlation criterion](docs/25-pair-correlation.md) uses the Gaussian-smoothed triangular kernel in [Gou, Wang and Xu, §5](https://arxiv.org/html/2611.18825v1#S5). At indices where the signed zero average $Q_n\ge1/4$, an upper bound on a sum of $O(\log\log n)$ correlations would force $Q_n<0.45$ eventually. With RH this implies eventual Legendre. The [Lean proof](LegendreConjecture/PairTransfer.lean) uses a real-variable estimate for the two smoothed trigonometric sums. The correlation bound and the paper's zeta-ratios hypothesis remain open.

Lean proves the [positive-axis Guinand–Weil formula](docs/19-positive-axis-formula.md) for smooth compactly supported real tests vanishing on the nonpositive half-line and a [dyadic energy bound](docs/18-dyadic-cancellation.md) for the signed zero averages. Both are independent of RH. With RH, the two results imply that for each fixed $\delta>0$, all but $O_\delta(\log^2 N)$ indices $N\le n<2N$ have more than $(1-\delta)n/(2\log(n+1))$ primes strictly between the squares. The [upstream replay](scripts/upstreams/checked/CriticalAverages.lean) supplies the RH proof. The count still permits one prime-free interval in every block. [Lean statements](LegendreConjecture/SquareExplicitFormula.lean)

Keeping the [negative exterior contribution](docs/20-exterior-margin.md) shows that under RH, every sufficiently large empty interval would force the signed average $Q_n$ above $1/2$ by at least $c/\log^3 n$ for some $c>0$. A pointwise upper bound $Q_n\le 1/2+o(1/\log^3 n)$ would now suffice for eventual Legendre. Proving it at the exceptional indices remains open.

The [pointwise bound](docs/21-pointwise-average.md) gives $Q_n<0.6223$ for every sufficiently large $n$ using RH. It also turns the desired inverse-log-cube estimate into a sign test on a finite sum of primes within $D n\log n$ of the midpoint, for every fixed $D\ge1$. The [Lean bound](LegendreConjecture/IwaniecLimit.lean) $\limsup (Q_n+M_n)\le0.599162$ uses RH and Iwaniec's short-interval estimate as hypotheses. Neither bound settles the sign test.

The [exact cosine filter](docs/10-exact-cosine-filter.md) removes every proper prime power without erasing a prime. Under RH, [Lean proves](LegendreConjecture/CosineTransfer.lean) that Legendre is equivalent to the strict comparison $Z_n<M_n$ for every $n\ge2$ in the notation of that filter. Without RH, a matrix of residue samples still has rank equal to the prime count. Proving that rank is always positive remains open.

The [moving-window proof](docs/11-moving-zero-windows.md#what-lean-proves) gives uniform decay of the prime signal’s relative mean square on long windows at prime-free anchors. The remaining task is to separate the zero deficit from the error in the explicit formula. The [moving energy estimate](LegendreConjecture/MovingEnergyGap.lean) bounds the cost of the residual on moving windows under RH. A [finite-height variant](docs/13-finite-height-cosine-test.md) gives a separation threshold on paper. The [tensor comparison](docs/12-tensor-gap-transfer.md) explains why a single gap has insufficient weight for the current ERH argument and why a localized upper bound faces an oscillation obstruction.

The [alignment analysis](docs/14-alignment-orbits.md) shows under RH why shifting the zero cutoff by $2\pi(n^2+n+1/2)$ nearly reverses the signed deviation on long windows. It characterizes persistent alignment by a weighted count of prime powers near the midpoint. Lean verifies the [asymptotic alternation](LegendreConjecture/AlignmentLimit.lean), [finite shift bound](LegendreConjecture/HalfIntegerWindow.lean) and [resonance argument](LegendreConjecture/PrimeResonance.lean). The missing step is a lower bound at every anchor.

The [integer sampling formulas](docs/15-integer-sampling.md) use a different center for each integer. Under RH, [Lean reconstructs](LegendreConjecture/SamplingTransfer.lean) $\Lambda(m)$ from zeros through height $(\pi+4a)m$ with error $O_a(\log m/m)$ for $0<a<\pi/4$. Applying the threshold $3\log m/4$ recovers the full prime set between consecutive squares for all sufficiently large indices. Its nonemptiness remains open. The shorter $O(m/\log m)$ construction with a local sieve is a paper argument.

### Other verified results and reductions

- **Finite verification.** Lean's kernel checks the first 4,096 open square intervals and both pronic halves of the first 256, with the shared endpoint $2$ allowed in the lower half of the first interval. [FiniteChecks.lean](LegendreConjecture/Frontier/FiniteChecks.lean)
- **A computable lower bound in each interval.** An odd-order inclusion–exclusion sum for the primes through $n/2$, minus a count of surviving factor pairs, bounds the prime count from below for $n\ge7$. Lean checks the bound and the finite error from truncation. Positivity for every $n$ remains open. [TangentSieve.lean](LegendreConjecture/TangentSieve.lean) · [Argument and computation](docs/04-tangent-sieve.md)
- **Consecutive primes.** The conjecture is equivalent to $\lfloor\sqrt{p_{k+1}}\rfloor \le \lfloor\sqrt{p_k}\rfloor+1$ for every pair of consecutive primes. It is also equivalent to $\pi(n^2)<\pi((n+1)^2)$ for every $n\ge1$. [Basic.lean](LegendreConjecture/Basic.lean)
- **Exact sieve for each interval.** Möbius inversion gives the prime count as $M_n+R_n$, where $M_n=2n\prod_{p\le n}(1-1/p)$ and $R_n$ is an explicit signed sum of endpoint remainders. The open step is to prove $R_n>-M_n$ for every $n>4096$. [IntervalSieve.lean](LegendreConjecture/IntervalSieve.lean)
- **Dependence on the starting square.** Fourier inversion gives the exact prime count using the principal Dirichlet character modulo the primorial. Translating the sieve changes its Fourier phases and preserves every coefficient's magnitude. For large $n$, some translates have $2n$ consecutive integers each divisible by a prime at most $n$, so a lower bound based only on those magnitudes cannot suffice. [IntervalFourier.lean](LegendreConjecture/IntervalFourier.lean) · [Ford, Green, Konyagin, Maynard and Tao, Definition 1 and (1.1)](https://ford126.web.illinois.edu/wwwpapers/primegaps2.pdf#page=3)
- **Almost primes in every interval.** Lean proves that for every $n\ge1$, some $m\in I_n$ has least prime factor greater than $n^{1/48}$ and at most 95 prime factors counted with multiplicity. For every fixed $c<1$ and every sufficiently large $n$, more than $cn/\log n$ distinct squarefree $m\in I_n$ satisfy that least-factor bound. The formal bound of 95 uses an elementary block sieve. Campbell's journal paper proves the stronger count of three for at least one integer in every interval. [Block sieve in Lean](LegendreConjecture/BlockSieve.lean) · [Campbell, journal article](https://doi.org/10.1016/j.jnt.2026.07.014)
- **Folded divisor sums.** Lean separates the prime contribution from the signed composite contribution. The written argument gives total squarefree weight $2n+o(n)$ in each interval and derives a sufficient upper bound for the remaining composite contribution. Lean also proves that integrating over all cutoffs cancels every product with three or more distinct prime factors and yields an exact comparison with the Dirichlet convolution of the von Mangoldt function with itself. [Prime criterion](LegendreConjecture/SquarefreeFold.lean) · [Cutoff profiles](LegendreConjecture/FoldedProfiles.lean) · [Squarefree first moment](docs/05-squarefree-fold-and-semiprimes.md)
- **A prime near the square root as a factor.** A written application of the Robert–Sargos exponential-sum estimate and the linear sieve gives $\gg n/\log^2 n$ squarefree $kq\in I_n$ for each sufficiently large $n$, with $n<q\le2n$ prime and $\Omega(k)\le6$. The same discrepancy estimate bounds the contribution of semiprimes with two large factors. [Derivation and test against the prime lower bound](docs/07-prime-factors-in-the-square-strip.md)
- **Overlapping factor rows.** Four failed overlaps near $\sqrt m$ force three distinct nearby square multiples. Lean checks this implication and a Pell recurrence attaining three failures infinitely often. A published height bound limits the number of failures to three in a growing strip. The OpenAI abc manuscript gives a wider strip via a moving binary form estimate. The [checked replay](docs/17-moving-radical.md) derives the required three-shift bound from classical and four-term abc. [RowGeometry.lean](LegendreConjecture/RowGeometry.lean) · [MovingRadicalRows.lean](LegendreConjecture/MovingRadicalRows.lean) · [Height arguments](docs/06-square-interval-row-geometry.md)
- **Prime counts and consecutive runs.** For $b\ge0$, $r>0$ and $b+16r<3/2$, Lean proves that more than $rN$ of the indices in $[N,2N)$ have at least $bN/\log N$ primes between their squares, for every sufficiently large $N$. A second Lean theorem charges the full width of each empty interval to its enclosing prime gap. Järviniemi's gap estimate then gives a run of $\gg_\epsilon N^{0.86-\epsilon}$ consecutive nonempty intervals in every sufficiently large dyadic block. [Prime-count estimates](LegendreConjecture/SquareIntervalUpper.lean) · [Finite gap and run inequalities](LegendreConjecture/GapPacking.lean) · [Järviniemi, Theorem 1.1](https://arxiv.org/html/2212.10965v2#S1.Thmtheorem1)
- **Contribution of higher prime powers.** Put $B=n^2+2n$. Each odd prime exponent $r$ contributes at most one proper power to the interval. Their total von Mangoldt weight is at most $\log B\sum_{3\le r\le\lfloor\log_2 B\rfloor,\ r\;\mathrm{prime}}1/r$. An increase of Chebyshev's $\psi$ exceeding this bound forces a prime in that interval. [PrimePowers.lean](LegendreConjecture/PrimePowers.lean)
- **One-sided zeta-zero criterion.** Under RH, [an empty square interval](LegendreConjecture/OneSidedTransfer.lean) at a sufficiently large index forces a set of exceptional cutoffs of measure greater than $1/510000000^2$. A matching upper bound at every sufficiently large index remains open. The [finite-height criterion](LegendreConjecture/EffectiveCutoff.lean) uses a separate signed estimate for each $n>4096$ and the verified prefix. [Proof and numerical check](docs/09-one-sided-zeros.md)

---

## Further results

[Erdős #385 (JSP-000318)](docs/29-erdos385-exceptional-windows.md) asks how far a composite below an endpoint can reach after adding its least prime factor. **Both eventual statements remain open.**

- [Lean proves](LegendreConjecture/Erdos385Bounds.lean) that for each fixed $h\ge0$ and $\varepsilon>0$, at most $O_{h,\varepsilon}(Y^{4/5+\varepsilon})$ endpoints in $[a,a+Y)$ with $a\ge Y$ satisfy $F(n)\le n+h$. The [opt-in RH specialization](scripts/verify_erdos385_grid_rh.lean) gives the eventual bound $X^{2/5+\varepsilon}$ on $[X,2X]$. For each fixed $0\le c<1$ the [square-interval result](docs/30-erdos385-common-endpoint.md) gives $F(n)>n+c\sqrt n$ throughout all but $O_c((1+\log T)^3)$ cells $[t^2,(t+1)^2)$ with $T\le t<2T$.
- The [finite check](docs/30-erdos385-common-endpoint.md#finite-checks) found $F(n)>n$ throughout $267681\le n<2^{64}$ using C++ and selected Lean certificates.
- The [shifted fourth moment](docs/31-erdos385-shifted-correlation.md) has a vanishing contribution from repeated prime labels under RH. The distinct-label estimate is open. A second approach [isolates a signed sum over composite pairs](docs/32-erdos385-composite-pairing.md). The [joint divisor](docs/33-erdos385-joint-divisors.md) and [sixth moment](docs/34-erdos385-sixth-moment.md) arguments narrow that sum on paper.
- The [factor transfer](docs/35-erdos385-factor-transfer.md), [sifted parity](docs/36-erdos385-sifted-parity.md) and [centered label](docs/37-erdos385-centered-labels.md) notes develop a paper argument for two large prime factors with an extra cofactor. The [Lean transfer](LegendreConjecture/Erdos385SiftedPairs.lean) retains the one-sided estimate needed to force a unit cofactor.

Each item below has a status label:
- **Lean** means the stated theorem is checked by the kernel with no extra hypotheses.
- **Lean, assuming X** means the hypotheses are explicit in the theorem statement.
- **Paper** means a written argument that is not formalized.
- **Script** means a numerical certificate that runs outside Lean.

### Fourier constants for primes in short intervals under RH and GRH

Put $\mathbf{B}_q=\limsup_{x\to\infty}(\pi(x+\sqrt x;q,b)-\pi(x;q,b))/(\sqrt x/(\varphi(q)\log x))$ and $\mathbf{B}=\mathbf{B}_1$. The [write-up](docs/01-prime-gaps-world-record.md) proves the bounds below through the Carneiro–Milinovich–Soundararajan extremal problem $\mathcal{C}^+(A)$ and Buchstab level boosting.

| Regime | Bound | Lean witness for $\mathcal{C}^+(A)$ | Interval-arithmetic primal ($D=32/40$) | Dual |
|---|---|---|---|---|
| RH, depths 3–6 | $\mathbf{B}\le 2.964922<593/200$ | `< 0.82398` (`world_record_depth56_A_593_200`) | $\le 0.8239765572$ | $\ge 0.8221037388$ |
| RH, depths 3+4 | $\mathbf{B}\le 2.984820<597/200$ | — | $\le 0.8246921520$ | — |
| RH, depth 4 | $\mathbf{B}\le 2.985835<1493/500$ | — | $\le 0.8247276601$ | $\ge 0.8227502962$ |
| RH, LW31 single rectangle | $\mathbf{B}\le 3$ | `< 0.82523` (`world_record_lw31_A_3`) | $\le 0.8252220559$ | $\ge 0.8232219722$ |
| GRH, every fixed $q$ | $\mathbf{B}_q\le 336/109\approx3.082569$ | `< 0.82804` (`world_record_bourgain_336_109`) | $\le 0.8280391578$ | $\ge 0.8260104069$ |
| Classical van der Corput | $\mathbf{B}_q\le 96/31$ | — | $\le 0.8285078873$ | — |

Status:
- **Lean:** the witness inequalities for $\mathcal{C}^+(A)$ and the exact rational exponent-pair margins ([ExponentPairs.lean](LegendreConjecture/ExponentPairs.lean), [WorldRecordFourier.lean](LegendreConjecture/WorldRecordFourier.lean)).
- **Paper:** the passage from $\mathcal{C}^+(A)$ to $\mathbf{B}$ under RH or GRH.
- **Script:** the depth 3–6 Buchstab certificates, written in `mpmath.iv`.

### Zeros of $\zeta'$ near the critical line

**Lean, assuming RH.** [The trap](LegendreConjecture/TrapTransfer.lean) applies to every sufficiently high pair of consecutive zeros with normalized gap $0<\Delta_n\le\lambda<2/\pi$. The rectangle attached to the pair contains exactly one simple zero of $\zeta'$, and its scaled horizontal offset is less than $c_*(\Delta_n)+\varepsilon$, where $c_*(\Delta)=2-\sqrt{4-\pi^2\Delta^2}$.

**Lean, assuming RH and a spacing estimate.** The [dyadic lower bound](LegendreConjecture/TrapDensity.lean) assumes the Durkan–Pearce-Crump small-gap estimate.

Inserting published small-gap results gives $m^-(c)>0$ in two cases ([density applications](docs/02-zeta-prime-small-gap-trap.md); [the cutoffs are checked in Lean](LegendreConjecture/ZetaPrimeTrap.lean)):
- $c>1.36707$, from $\mu_D\le0.6039$ (BGMM 2023);
- $c>0.76202$, from $\mu_D\le1/2$ (Durkan–Pearce-Crump preprint, October 2026).

### Structure of the integers in $I_n=(n^2,(n+1)^2)$

**Lean.** [LegendreSidon.lean](LegendreConjecture/LegendreSidon.lean) and [HyperbolaForest.lean](LegendreConjecture/HyperbolaForest.lean) prove four results:
- If $ab=cd$ with all four numbers in $I_n$, then $\{a,b\}=\{c,d\}$. This fails on the closed interval.
- The graph $\{(a,b):2\le a\le b,\ ab\in I_n\}$ is acyclic for every $n\ge1$.
- For $n\ge4$, the semiprimes $pq\in I_n$ with $n/2<p\le q$ number at most the primes in $(n/2,n]$ plus the twin pairs $(q,q+2)$ with $n<q\le2n$.
- The integers in $I_n$ with $\Omega\le2$ are multiplicatively independent, and so are the $n^{2/3}$-rough integers in $I_n$.

### Paper series 01–22

Each paper is a self-contained LaTeX/PDF note with a Lean module and a standard-library Python replay. The verification ledger at the end of each paper separates the Lean theorems from the paper arguments. The short descriptions below follow those ledgers.

| # | Topic | Status | Lean | Replay |
|---|---|---|---|---|
| 01 | [Sieve variance in square intervals and class numbers](papers/01-sieve-hyperuniformity-class-numbers.pdf) | Lean for the exact identities. The class-number formula is cited. | [SieveHyperuniformity](LegendreConjecture/SieveHyperuniformity.lean) | [script](scripts/verify_01_sieve_hyperuniformity.py) |
| 02 | [Truncated Möbius self-duality and prime-count parity](papers/02-truncated-mobius-self-duality.pdf) | Lean | [TruncatedMobiusDuality](LegendreConjecture/TruncatedMobiusDuality.lean) | [script](scripts/verify_02_truncated_mobius.py) |
| 03 | [Equal products force nearly equal sums in $I_n$](papers/03-multiplicative-sum-rigidity.pdf) | Lean | [MultiplicativeSumRigidity](LegendreConjecture/MultiplicativeSumRigidity.lean) | [script](scripts/verify_03_sum_rigidity.py) |
| 04 | [Power classes, $\sqrt m$ independence and Pell jumps](papers/04-power-class-independence.pdf) | Lean | [PowerClassIndependence](LegendreConjecture/PowerClassIndependence.lean) | [script](scripts/verify_04_power_classes.py) |
| 05 | [The non-coprimality graph on $I_n$](papers/05-non-coprimality-topology.pdf) | Lean. The $\lambda_2$ form is a paper argument. | [CoprimalityTopology](LegendreConjecture/CoprimalityTopology.lean) | [script](scripts/verify_05_coprimality_topology.py) |
| 06 | [GCD matrices and the Grimm–Hall contraction](papers/06-gcd-spectral-grimm-hall.pdf) | Lean. Minimality is checked by the replay. | [GcdSpectralHall](LegendreConjecture/GcdSpectralHall.lean) | [script](scripts/verify_06_gcd_spectral_hall.py) |
| 07 | [Kummer carries in $\binom{n^2+2n}{2n}$ and $P^+(I_n)>n\log n/\log 2$](papers/07-kummer-binomial-anatomy.pdf) | Lean | [KummerBinomialAnatomy](LegendreConjecture/KummerBinomialAnatomy.lean) | [script](scripts/verify_07_kummer_binomial.py) |
| 08 | [Split primes on the Fermat slice and Gaussian annuli](papers/08-gaussian-fermat-geometry.pdf) | Lean. One limit is a paper argument. | [GaussianFermatGeometry](LegendreConjecture/GaussianFermatGeometry.lean) | [script](scripts/verify_08_gaussian_fermat.py) |
| 09 | [Pronic mirror duality and Lorentzian layers](papers/09-mirror-lorentzian-jacobsthal.pdf) | Lean. One asymptotic is a paper argument. | [MirrorLorentzianLayers](LegendreConjecture/MirrorLorentzianLayers.lean) | [script](scripts/verify_09_mirror_lorentzian.py) |
| 10 | [A quadratic Jacobsthal function](papers/10-quadratic-jacobsthal-ceilings.pdf) | Lean. The growth lower bound is a paper argument. | [QuadraticJacobsthalTheory](LegendreConjecture/QuadraticJacobsthalTheory.lean) | [script](scripts/verify_10_quadratic_jacobsthal.py) |
| 11 | [Prime locks with small support and word length](papers/11-prime-locks-word-complexity.pdf) | Lean | [PrimeLockClassification](LegendreConjecture/PrimeLockClassification.lean) | [script](scripts/verify_11_prime_locks_words.py) |
| 12 | [Dependence on the Fermat slice](papers/12-fermat-slice-dependence-rigidity.pdf) | Lean for the engine and the three-term rigidity. The rank growth also uses paper 08. | [FermatSliceDependence](LegendreConjecture/FermatSliceDependence.lean) | [script](scripts/verify_12_fermat_slice_dependence.py) |
| 13 | [The spectrum of the truncated Möbius function](papers/13-self-dual-mobius-spectrum.pdf) | Lean | [SelfDualOrderIdealSpectrum](LegendreConjecture/SelfDualOrderIdealSpectrum.lean) | [script](scripts/verify_13_self_dual_spectrum.py) |
| 14 | [Lag variances and Hurwitz class numbers](papers/14-hurwitz-lag-reciprocity-moments.pdf) | Lean. The reciprocity law is a paper argument. | [HurwitzLagReciprocity](LegendreConjecture/HurwitzLagReciprocity.lean) | [script](scripts/verify_14_hurwitz_reciprocity.py) |
| 15 | [Covariance of sieve remainders for composite moduli](papers/15-bilinear-sieve-covariance-spectrum.pdf) | Lean | [BilinearSieveCovariance](LegendreConjecture/BilinearSieveCovariance.lean) | [script](scripts/verify_15_bilinear_covariance.py) |
| 16 | [Prime certificates from positive damped zeta powers](papers/16-positive-damped-zeta-certificates.pdf) | Lean for the certificates. The exceptional-set exponent is a paper argument under RH and moment bounds. | [PositiveDampedPrimeCertificates](LegendreConjecture/PositiveDampedPrimeCertificates.lean) | [script](scripts/verify_16_positive_damped_certificates.py) |
| 17 | [Semiprimes anchored at squares](papers/17-square-anchored-semiprime-collapse.pdf) | Lean for the weights and the character collapse. The mass bounds are paper arguments. | [SquareAnchoredSemiprimeReduction](LegendreConjecture/SquareAnchoredSemiprimeReduction.lean) | [script](scripts/verify_17_semiprime_collapse.py) |
| 18 | [Biquadratic fibers and factorial towers](papers/18-biquadratic-rapidity-towers.pdf) | Lean. The asymptotic parts are paper arguments. | [BiquadraticRapidityTowers](LegendreConjecture/BiquadraticRapidityTowers.lean) | [script](scripts/verify_18_biquadratic_towers.py) |
| 19 | [Farey spectra and optimal block kernels](papers/19-farey-kernel-inversion-sieve.pdf) | Lean. The prefix-sum variance is a paper argument. | [FareyKernelInversionSieve](LegendreConjecture/FareyKernelInversionSieve.lean) | [script](scripts/verify_19_farey_kernel_sieve.py) |
| 20 | [Concentration of primes in short intervals](papers/20-sub-selberg-short-interval-concentration.pdf) | Lean for the integrals and the reductions. The bounds are paper arguments under RH and moment conjectures. | [SubSelbergShortIntervalConcentration](LegendreConjecture/SubSelbergShortIntervalConcentration.lean) | [script](scripts/verify_20_sub_selberg_concentration.py) |
| 21 | [Gap mass $x^{0.549+\varepsilon}$ and runs of nonempty intervals](papers/21-unconditional-prime-gap-world-record.pdf) | Paper and C++ certificate, plus Lean for the transfer and the ledger rules (see below). | [UnconditionalPrimeGapRecord](LegendreConjecture/UnconditionalPrimeGapRecord.lean), [HarmanLedger](LegendreConjecture/HarmanLedger.lean) | [script](scripts/verify_21_unconditional_prime_gaps.py) |
| 22 | [Constants for prime-free square intervals under RH](papers/22-sharp-rh-prime-free-constants.pdf) | Paper under RH, with Lean for the finite and algebraic core. | [SharpRHPrimeFreeConstants](LegendreConjecture/SharpRHPrimeFreeConstants.lean) | [script](scripts/verify_22_sharp_rh_constants.py) |

### Paper 21: what is checked

The paper claims an unconditional bound $\sum_{x\le p_n\le 2x,\ p_{n+1}-p_n\ge\sqrt x}(p_{n+1}-p_n)\ll_\varepsilon x^{0.549+\varepsilon}$. This would improve Järviniemi's $0.57$. It would imply at most $O_\varepsilon(N^{0.098+\varepsilon})$ prime-free intervals $I_n$ with $N\le n<2N$, and a run of $\gg_\varepsilon N^{0.902-\varepsilon}$ consecutive nonempty ones. The proof combines three parts:
1. the Guth–Maynard and Chen–Gupta–Li large-value estimates;
2. Harman's sieve;
3. a finite certificate showing that the sieve loss is at most $0.970459<1$.

The checks split as follows:

- **Lean, assuming the gap-mass bound.** The transfer from gap mass to the counts of empty intervals and to the nonempty runs is in [UnconditionalPrimeGapRecord.lean](LegendreConjecture/UnconditionalPrimeGapRecord.lean). The same file proves the large-value inversion lemmas, the tiny-$t$ Huxley diagonal step, the $k=4$ split geometry and the cofactor-one guard.
- **Lean, the per-box rules of the finite ledger.** [HarmanLedger.lean](LegendreConjecture/HarmanLedger.lean) proves the mathematical rules that the C++ certifier applies to a box:
  - the prime-recognition lemma;
  - the three-group, five-piece and four-piece exclusions;
  - the zeta-insertion overflow;
  - the starting deficits and margins;
  - the Buchstab bound $\omega\le 71/125$ on $[2,\infty)$, proved from the delay equation;
  - the product bound for the integral over a discarded box;
  - the grid cover.
  
  These rules are what make the C++ arithmetic sound. The C++ code is trusted only to enumerate boxes and round outward correctly.
- **Script.** Running `scripts/certify_21_harman_0549.cpp` reproduces the upper loss `0x1.f0dfe8bc7fe48p-1` ($\approx0.970459$) for $\rho=49/1000$. It needs about 2.8 CPU-hours, which was 31 minutes of wall-clock time on 8 cores in a reproduction on 2026-12-15. Lean does not replay this enumeration. With `--certificate` the run also writes a root-cell certificate, which `scripts/check_21_certificate.py` checks independently.
- **Paper, not formalized.**
  - The large-value estimates and their translation into the sieve's Type I/II ranges.
  - The Heath-Brown identity.
  - The asymptotic sieve identity that turns the ledger into the gap-mass bound.
  
  The improvement over $0.57$ rests on these steps. Independent review of them is the main open item.

---

## Repository layout

```text
.
├── LegendreConjecture.lean       # Root module importing the library
├── LegendreConjecture/           # Lean sources, one module per topic
│   ├── Frontier/                 # Prime gaps, powers, exceptional intervals, sieve reductions
│   ├── Cryptids/                 # DeepMind machine definitions and semantics
│   └── Fourier/                  # Kernel-checked Fourier certificates and interval arithmetic
├── docs/                         # Numbered write-ups 01–28
├── papers/                       # Papers 01–22 and standalone notes (.tex/.typ with PDFs)
├── scripts/
│   ├── CheckAxioms.lean          # Axiom audit over every project declaration
│   ├── verify_*.py               # Standard-library replays for papers 01–22
│   ├── certify_*.py, *.cpp       # Interval-arithmetic certifiers
│   ├── check_*.py                # Numerical checks quoted in docs/
│   ├── data/                     # Rational witnesses and certified enclosures
│   └── upstreams/                # Pinned upstream proofs replayed on their own toolchain
└── .github/workflows/            # CI building the library
```

---

## Building and reproducing

### Build and audit the Lean 4.36 library
```bash
lake build
```
The default build runs the theorem guards and the `CheckAxioms` target. It checks transitive dependencies of public and private declarations in the project and the local sieve package against `propext`, `Classical.choice`, and `Quot.sound`. Lake reuses the successful audit when its inputs are unchanged. To rerun it directly after building, use `lake env lean scripts/CheckAxioms.lean`.

For a local proof edit, build its module first, for example `lake build +LegendreConjecture.OneSidedZeros`. When adding a module, add its `import all` to [CheckAxioms.lean](scripts/CheckAxioms.lean) so the audit sees its private declarations. Run `lake build` for the integrated check.

### Use classical abc on Lean 4.36

Import [`LegendreConjecture.CheckedAbc`](LegendreConjecture/CheckedAbc.lean) for
`LegendreConjecture.Checked.classicalAbc`. Lake builds the pinned source port of
OpenAI's proof. For example, `abc_integer_bound Checked.classicalAbc 3 (by decide)`
in the `LegendreConjecture` namespace gives a uniform bound on $c^3$ by a constant
times $\operatorname{rad}(abc)^4$. To check just this input, run
`lake --wfail build +LegendreConjecture.CheckedAbc`.

### Check the abc and GRH proofs on their original toolchain

```bash
bash scripts/verify_openai_inputs.sh
```

This separate Linux check replays the required proof terms on Lean 4.34.1 and applies them to the shared project sources. It runs independently of the default build. See [requirements, coverage and remaining assumptions](docs/16-checked-inputs.md).

### Replay scripts for papers 01–22 (Python 3.9+, standard library only)
These twenty-two verification scripts are read-only and require only the Python standard library (no third-party packages):

```bash
for s in scripts/verify_0[1-9]_*.py scripts/verify_1[0-9]_*.py scripts/verify_2[0-2]_*.py; do python3 "$s" || exit 1; done
```

### Interval-arithmetic certificates
All certification scripts below default to read-only verification mode (leaving `scripts/data/*.json` untouched; pass `--write` to regenerate JSON artifacts). Required Python packages: `mpmath`, `sympy`, `scipy`, `numpy`.

```bash
# Fast symbolic & 120-digit Sturm + mpmath.iv checks (~55s total):
python3 scripts/verify_il_proof.py
python3 scripts/verify_goal2_symbolic_audit.py
python3 scripts/certify_rigorous_iv.py
python3 scripts/certify_fourier_records_iv.py

# Full pure-mpmath.iv Buchstab & dual certifications (multi-core):
python3 scripts/certify_depth4_iv.py        # ~70s (16 cores)
python3 scripts/certify_dual_iv.py          # ~4m  (all 6 dual cases; supports --cases 336_109 ...)
python3 scripts/certify_depth56_iv.py       # ~8m  (16 cores)
```

### Paper 21 certificate

```bash
clang++ -O3 -std=c++20 -pthread scripts/certify_21_harman_0549.cpp -o /tmp/certify_21
/tmp/certify_21 49 750 350 16   # rho = 49/1000, upper loss 0x1.f0dfe8bc7fe48p-1
/tmp/certify_21 50 800 350 16   # rho = 1/20,    upper loss 0x1.e795abd36463ap-1
python3 scripts/verify_21_unconditional_prime_gaps.py --checker /tmp/certify_21

# Root-cell certificate: one line per root cell, checked independently.
/tmp/certify_21 49 750 350 8 --certificate=/tmp/cert49.txt
python3 scripts/check_21_certificate.py /tmp/cert49.txt --rho 49 --outer 750 \
    --expect 0x1.f0dfe8bc7fe48p-1 --region 0.30 0.45 0.06 0.10 --table 0.05 \
    --checker /tmp/certify_21 --spot 200
/tmp/certify_21 49 750 350 8 --cell=338,100   # recompute one root cell
```

The checker uses only the Python standard library. It recomputes the band cover, checks that every root cell appears exactly once, and repeats the outward-rounded sum bit for bit. Appendix A of paper 21 lists the results for both values of $\rho$.
