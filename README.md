# `legendre-conjecture`

Machine-verified Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) formalizations, pure directed-rounding `mpmath.iv` certification scripts, and research write-ups on Legendre intervals $I_n = (n^2, (n+1)^2)$, short-interval Brun–Titchmarsh sieves, extremal Fourier prime-gap records on RH/GRH, and the $\zeta'(s)$ small-gap trap.

The Lean sources build without warnings and use no proof placeholders, native decision proofs, or custom axioms. The build checks the axiom dependencies of the headline theorems with `#guard_msgs` and `#print axioms`.

## Legendre's conjecture

`LegendreConjecture : Prop` states that for every natural number $n \ge 1$ there is a prime $p$ with $n^2 < p < (n+1)^2$. The universal claim remains open. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/LegendreConjecture.lean)

The frontier map connects the Lean proofs to current work on short intervals, exceptional prime gaps, almost primes, and consecutive real powers. It also tracks the DeepMind, Sernau and OpenAI proof artifacts and identifies the external hypotheses in each local reduction. [Frontier map](docs/08-frontier.md)

- **Finite verification.** Lean's kernel checks the first 4,096 open square intervals and both pronic halves of the first 256, with the shared endpoint $2$ allowed in the lower half of the first interval. [FiniteChecks.lean](LegendreConjecture/Frontier/FiniteChecks.lean)
- **A computable lower bound in each interval.** An odd-order inclusion–exclusion sum for the primes through $n/2$, minus a count of surviving factor pairs, bounds the prime count from below for $n\ge7$. Lean checks the bound and the finite error from truncation. Positivity for every $n$ remains open. [TangentSieve.lean](LegendreConjecture/TangentSieve.lean) · [Argument and computation](docs/04-tangent-sieve.md)
- **Consecutive primes.** The conjecture is equivalent to $\lfloor\sqrt{p_{k+1}}\rfloor \le \lfloor\sqrt{p_k}\rfloor+1$ for every pair of consecutive primes. It is also equivalent to $\pi(n^2)<\pi((n+1)^2)$ for every $n\ge1$. [Basic.lean](LegendreConjecture/Basic.lean)
- **Exact sieve for each interval.** Möbius inversion gives the prime count as $M_n+R_n$, where $M_n=2n\prod_{p\le n}(1-1/p)$ and $R_n$ is an explicit signed sum of endpoint remainders. The open step is to prove $R_n>-M_n$ for every $n>4096$. [IntervalSieve.lean](LegendreConjecture/IntervalSieve.lean)
- **Dependence on the starting square.** Fourier inversion gives the exact prime count using the principal Dirichlet character modulo the primorial. Translating the sieve changes its Fourier phases and preserves every coefficient's magnitude. For large $n$, some translates have $2n$ consecutive integers each divisible by a prime at most $n$, so a lower bound based only on those magnitudes cannot suffice. [IntervalFourier.lean](LegendreConjecture/IntervalFourier.lean) · [Ford, Green, Konyagin, Maynard and Tao, Definition 1 and (1.1)](https://ford126.web.illinois.edu/wwwpapers/primegaps2.pdf#page=3)
- **Almost primes in every interval.** Lean proves that for every $n\ge1$, some $m\in I_n$ has least prime factor greater than $n^{1/48}$ and at most 95 prime factors counted with multiplicity. For every fixed $c<1$ and every sufficiently large $n$, more than $cn/\log n$ distinct squarefree $m\in I_n$ satisfy that least-factor bound. The formal bound of 95 uses an elementary block sieve. Campbell's journal paper proves the stronger count of three for at least one integer in every interval. [Block sieve in Lean](LegendreConjecture/BlockSieve.lean) · [Campbell, journal article](https://doi.org/10.1016/j.jnt.2026.07.014)
- **Folded divisor sums.** Lean separates the prime contribution from the signed composite contribution. The written argument gives total squarefree weight $2n+o(n)$ in each interval and derives a sufficient upper bound for the remaining composite contribution. Lean also proves that integrating over all cutoffs cancels every product with three or more distinct prime factors and yields an exact comparison with the Dirichlet convolution of the von Mangoldt function with itself. [Prime criterion](LegendreConjecture/SquarefreeFold.lean) · [Cutoff profiles](LegendreConjecture/FoldedProfiles.lean) · [Squarefree first moment](docs/05-squarefree-fold-and-semiprimes.md)
- **A prime near the square root as a factor.** A written application of the Robert–Sargos exponential-sum estimate and the linear sieve gives $\gg n/\log^2 n$ squarefree $kq\in I_n$ for each sufficiently large $n$, with $n<q\le2n$ prime and $\Omega(k)\le6$. The same discrepancy estimate bounds the contribution of semiprimes with two large factors. [Derivation and test against the prime lower bound](docs/07-prime-factors-in-the-square-strip.md)
- **Overlapping factor rows.** Four failed overlaps near $\sqrt{m}$ force three distinct nearby square multiples. Lean checks this implication and the Pell recurrence attaining three failures infinitely often. A published height bound then limits the number of failures to three in a growing strip near every sufficiently large square. [RowGeometry.lean](LegendreConjecture/RowGeometry.lean) · [Height argument](docs/06-square-interval-row-geometry.md)
- **Prime counts and consecutive runs.** For $b\ge0$, $r>0$ and $b+16r<3/2$, Lean proves that more than $rN$ of the indices in $[N,2N)$ have at least $bN/\log N$ primes between their squares, for every sufficiently large $N$. A second Lean theorem charges the full width of each empty interval to its enclosing prime gap. Järviniemi's gap estimate then gives a run of $\gg_\epsilon N^{0.86-\epsilon}$ consecutive nonempty intervals in every sufficiently large dyadic block. [Prime-count estimates](LegendreConjecture/SquareIntervalUpper.lean) · [Finite gap and run inequalities](LegendreConjecture/GapPacking.lean) · [Järviniemi, Theorem 1.1](https://arxiv.org/html/2212.10965v2#S1.Thmtheorem1)
- **Contribution of higher prime powers.** Put $B=n^2+2n$. Each odd prime exponent $r$ contributes at most one proper power to the interval. Their total von Mangoldt weight is at most $\log B\sum_{3\le r\le\lfloor\log_2 B\rfloor,\ r\;\mathrm{prime}}1/r$. An increase of Chebyshev's $\psi$ exceeding this bound forces a prime in that interval. [PrimePowers.lean](LegendreConjecture/PrimePowers.lean)

---

## Headline Results

### 1. Conditional Prime-Gap World Records on RH and GRH
| Regime | Unconditional Short-Interval Bound | Lean 4 Certified Witness $(J(F))^{-1} <$ ($D = 24$) | 120-dps `mpmath.iv` Primal $1/\mathcal{C}^+(A) \le$ ($D = 32 / 40$) | Pure `mpmath.iv` Dual Floor |
|---|---|---|---|---|
| **RH Primes ($q = 1$, Depth 3–6)** | $\mathbf{B} \le 2.964922 < \frac{593}{200} = 2.965$ | `< 0.82398` (`world_record_depth56_A_593_200`) | $\le \mathbf{0.8239765572}$ ($D = 40$) | $\ge 0.8221037388$ |
| **RH Primes ($q = 1$, Depth 3+4)** | $\mathbf{B} \le 2.984820 < \frac{597}{200} = 2.985$ | — | $\le 0.8246921520$ ($D = 40$) | $\ge 0.8221037388$ *(from $2.965$)* |
| **RH Primes ($q = 1$, Depth 4 only)** | $\mathbf{B} \le 2.985835 < \frac{1493}{500} = 2.986$ | — | $\le 0.8247276601$ ($D = 40$) | $\ge 0.8227502962$ |
| **RH Primes ($q = 1$, LW31 single rect)** | $\mathbf{B} \le 3$ | `< 0.82523` (`world_record_lw31_A_3`) | $\le 0.8252220559$ ($D = 40$) | $\ge 0.8232219722$ |
| **GRH APs ($\forall$ fixed $q \ge 1$, $\gcd(b,q)=1$)** | $\mathbf{B}_q \le \frac{336}{109} \approx 3.082569$ | `< 0.82804` (`world_record_bourgain_336_109`) | $\le \mathbf{0.8280391578}$ ($D = 32$) | $\ge 0.8260104069$ |
| Classical 1933 vdC ($\forall q \ge 1$) | $\mathbf{B}_q \le \frac{96}{31} \approx 3.096774$ | — | $\le 0.8285078873$ ($D = 24$) | — |

### 2. 28-Year RH World Record for $\zeta'(s)$ Zeros Near the Critical Line (`m^-(c) > 0`)
The analytical argument in `docs/02-zeta-prime-small-gap-trap.md` shows that, assuming RH, for any fixed $\lambda \in (0, \frac{2}{\pi})$ and $0 < \varepsilon < 2 - c_*(\lambda)$, every sufficiently large consecutive distinct $\zeta$-zero gap $\Delta_n \le \lambda$ (with repeated zeros of multiplicity $m \ge 2$ separately yielding $m - 1$ zeros of $\zeta'$ on $\Re(s) = \frac{1}{2}$ at $c' = 0$) injectively traps a zero of $\zeta'(s)$ with scaled horizontal offset $c' < c_*(\Delta_n) + \varepsilon$, where $c_*(\Delta) = 2 - \sqrt{4 - \pi^2\Delta^2}$. `LegendreConjecture/ZetaPrimeTrap.lean` formally proves the uniform two-pole Poisson kernel lower bound (`two_pole_kernel_gt_one_uniform`) and certified numerical cutoffs (`bgmm_cutoff_lt`, `dpc_cutoff_lt`) underlying the manuscript argument, shattering Soundararajan's (1998) $c > 2.60$ record:
- **Published inputs (BGMM 2023, $\mu_D \le 0.6039$):** $m^-(c) > 0$ for all **$c > 1.36707$** (`1.36706 < cStar (6039/10000) < 1.36707`, $-47.4\%$).
- **Oct 2026 preprint (Durkan–Pearce-Crump, $\mu_D \le \frac{1}{2}$):** $m^-(c) > 0$ for all **$c > 0.76202$** (`0.76201 < cStar (1/2) < 0.76202`, $-70.7\%$).

### 3. Unconditional Structural Theorems on Legendre Intervals $I_n = (n^2, (n+1)^2)$
Formalized in `LegendreConjecture/LegendreSidon.lean` and `LegendreConjecture/HyperbolaForest.lean`:
- **Multiplicative Sidon & $C_4$-freeness:** $a b = c d$ on $I_n \implies \{a, b\} = \{c, d\}$ (sharp: fails on $[n^2, (n+1)^2]$), plus exact divisor-hyperbola identity in terms of $H_n$ and fractional-part discrepancies.
- **Hyperbola Caterpillar Forest (girth $= \infty$):** $\mathcal{H}_n = \{(a,b) : 2 \le a \le b,\; ab \in I_n\}$ is 100% acyclic (`(hyperbolaGraph n).IsAcyclic`) for every $n \ge 1$, and restricts on semiprimes ($n \ge 4$) to a disjoint union of stars.
- **Semiprimes with both factors above $n/2$.** For $n\ge4$, the number of prime pairs $n/2<p\le q$ with $pq\in I_n$ is at most the number of primes in $(n/2,n]$ plus the number of twin pairs $(q,q+2)$ with $n<q\le2n$. At $n=10^6$, both $501121\cdot1995527$ and $501121\cdot1995529$ lie in $I_n$. [HyperbolaForest.lean](LegendreConjecture/HyperbolaForest.lean)
- **Infinite-Order Multiplicative Independence:** Both $\mathbb{P}_2(I_n) = \{m \in I_n : \Omega(m) \le 2\}$ and the $n^{2/3}$-rough set $R_{n^{2/3}}(I_n)$ are multiplicatively independent over $\mathbb{Z}$ (hence $k$-fold Sidon for every $k \ge 1$).

### 4. Structural Breakthroughs on Prime Structure in $I_n$ (Lean 4 Formalizations + PDF Papers)

Each breakthrough below pairs a standalone, zero-warning, axiom-clean Lean 4 formalization with a reproducible Python verification script and a self-contained LaTeX/PDF research paper under `papers/`. Where a paper combines Lean-verified exact finite/structural theorems with classical or analytic paper arguments (noted explicitly per row), the paper's formal verification ledger marks the exact boundary:

| # | Breakthrough | PDF Paper | Lean 4 Module | Verification Script |
|---|---|---|---|---|
| **01** | **Sieve Hyperuniformity & Exact Class-Number Variance Law:** Telescoping $O(1/K)$ block-average error collapse on half-open intervals $(n^2, (n+1)^2]$ (against main term $(2n+1)/d$), Class-I hyperuniformity $\lVert\hat{r}_d(\xi)\rVert^2 = 4\sin^2(\pi\xi/d)\lVert\hat{f}_d(\xi)\rVert^2$, exact odd-squarefree variance $V(d)$ and lag-1 covariance $C_1(p)$ (for primes $p \ge 11$) in terms of the Jacobi moment $H(e)$ ($H(3) = 1/3$, and $H(e) = h(-e)$ for squarefree $e > 3, e \equiv 3 \pmod 4$ via Dirichlet's classical formula on paper), and exact cancellation of $H(p)$ in $V(p) - C_1(p)$ (for primes $p \ge 11$). | [01-sieve-hyperuniformity-class-numbers.pdf](papers/01-sieve-hyperuniformity-class-numbers.pdf) | [SieveHyperuniformity.lean](LegendreConjecture/SieveHyperuniformity.lean) | [verify_01_sieve_hyperuniformity.py](scripts/verify_01_sieve_hyperuniformity.py) |
| **02** | **Truncated Möbius Self-Duality & Kruskal–Katona Bounds:** No Middle Divisor Lemma, exact even-$\omega$ squarefree annihilation ($\mu_{\le n}(m) = 0$), exact mod-2 prime-count parity $\pi(I_n) \equiv \sum_{m \in I_n,\,\mu^2(m)=1}\mu_{\le n}(m)\pmod 2$, rough-composite annihilation, $2^{[5]}$ Kruskal–Katona range $\{-2,0,2,4,6\}$, exact first positive-defect thresholds ($n=15, 48$), and balanced central-binomial witnesses $(-1)^k\binom{2k}{k}$. | [02-truncated-mobius-self-duality.pdf](papers/02-truncated-mobius-self-duality.pdf) | [TruncatedMobiusDuality.lean](LegendreConjecture/TruncatedMobiusDuality.lean) | [verify_02_truncated_mobius.py](scripts/verify_02_truncated_mobius.py) |
| **03** | **Universal $k$-Fold Multiplicative-to-Additive Sum Rigidity:** For all $n\ge1, k\ge2$ and equal-product tuples $\prod_{i=1}^k a_i = \prod_{i=1}^k b_i$ in $I_n$, unconditional $\lvert\sum a_i - \sum b_i\rvert \le \lfloor(k-1)/2\rfloor$ (failing on the closed interval $[n^2,(n+1)^2]$, where even-$k$ collisions attain gap $k/2$), sharp $e_2$-rigidity $1 \le \lvert\Delta_2\rvert < n/2$ for distinct multisets of equal-product, equal-sum triples with an infinite integer family attaining $\Delta_2/n \to 1/2$, collision smoothness barrier $p \le 2n + \frac{5}{2} - \sqrt{2n + \frac{25}{4}}$ ($d^2+5d\ge 2n$ for $d = 2n - p$, exact for general shared divisors; prime-factor collision slack $4$ at $n=148$), and infinite linear/Pell sharpness families. | [03-multiplicative-sum-rigidity.pdf](papers/03-multiplicative-sum-rigidity.pdf) | [MultiplicativeSumRigidity.lean](LegendreConjecture/MultiplicativeSumRigidity.lean) | [verify_03_sum_rigidity.py](scripts/verify_03_sum_rigidity.py) |
| **04** | **Power-Class Injectivity, Pell Span Jump & Cunningham Prime Locks:** Universal $r$-th power-class injectivity ($r\ge2$), Besicovitch $\mathbb{Q}$-linear independence of $\{\sqrt{m}:m\in I_n\}$, sharp open-interval Pell jump $(\Delta_2(n)-3)^2 \ge 8n^2+8$, $\mathbb{Z}/r\mathbb{Z}$-independence of $\mathbb{P}_2(I_n)$ and iff prime-cube dichotomy for $R_{n^{2/3}}(I_n)$, power-product parity dichotomy, and Type-I ($n=705$) / Type-II ($n=2856$) Cunningham prime-locking rank obstructions. | [04-power-class-independence.pdf](papers/04-power-class-independence.pdf) | [PowerClassIndependence.lean](LegendreConjecture/PowerClassIndependence.lean) | [verify_04_power_classes.py](scripts/verify_04_power_classes.py) |
| **05** | **Topology & Laplacian Spectrum of the Non-Coprimality Graph $\Gamma_{\mathrm{gcd}}(I_n)$:** Isolated vertices $=$ exact primes ($n\ge 1$), single diameter-$\le 3$ composite component and Laplacian nullity $\dim\ker L = \pi(I_n)+1$ ($n\ge 2$; Legendre $\iff \dim\ker L \ge 2$ in Lean, $\iff \lambda_2 = 0$ on paper for all $n\ge 1$), sharp prefix transition $\Delta \ge 2n - 2s - 3$ ($n\ge 9$, constant $3$ exact), unique maximum even clique ($\omega=n$ for $n\ge 2$, sole anomaly $n=3$), and $I_{20}$ induced $C_5$ refuting perfection. | [05-non-coprimality-topology.pdf](papers/05-non-coprimality-topology.pdf) | [CoprimalityTopology.lean](LegendreConjecture/CoprimalityTopology.lean) | [verify_05_coprimality_topology.py](scripts/verify_05_coprimality_topology.py) |
| **06** | **GCD Matrix Prime-Decoupling & Grimm–Hall Core Contraction:** Positive-definite totient Gram decomposition and Schur-complement determinant isolating primes from $G(I_n)$, linear excess-nullity $\dim\ker B_n - \pi(I_n) \ge \lfloor 3n/35\rfloor - 3 - \pi(I_n)$ of truncated totient Gram matrices, first singular log-GCD matrix at $n=34$ (singularity proved in Lean, minimality through $n=33$ verified in replay), exact large-prime bucket contraction $\delta(I_n) = S + T - r$, and first small-prime saturation failure at $n=2856$ (minimality through $n=2855$ verified in replay). | [06-gcd-spectral-grimm-hall.pdf](papers/06-gcd-spectral-grimm-hall.pdf) | [GcdSpectralHall.lean](LegendreConjecture/GcdSpectralHall.lean) | [verify_06_gcd_spectral_hall.py](scripts/verify_06_gcd_spectral_hall.py) |
| **07** | **Kummer Carry-Split Anatomy of $\binom{n^2+2n}{2n}$:** Exact 3-regime $p$-adic anatomy (bijective squarefree $2n$-rough part $R_n$, forced mid-regime band, edge exclusions), 3-split $O(n^{2/3}\log n)$ higher-carry bound cancelling $\theta(2n)$ identically, self-contained Erdős primorial bound $\prod_{p\le N}p \le 4^N$, and unconditional all-$n\ge 1$ lower bound $P^+(I_n) > (\ln 2)^{-1} n\log n$. | [07-kummer-binomial-anatomy.pdf](papers/07-kummer-binomial-anatomy.pdf) | [KummerBinomialAnatomy.lean](LegendreConjecture/KummerBinomialAnatomy.lean) | [verify_07_kummer_binomial.py](scripts/verify_07_kummer_binomial.py) |
| **08** | **Fermat-Slice Split-Prime Rigidity & Gaussian Annulus Geometry:** Exact $1 \bmod 4$ common-divisor bound $p^e < 2\sqrt{2n}$ and finite private split-prime log-mass bounds on $\mathcal{F}_n$ (with the $3/4$ asymptotic limit proved analytically on paper), Gaussian annulus norm-fiber gap $2n \le c^2+5c$ (asymptotically sharp leading constant $c/\sqrt{2n} \to 1$ via a Lean-verified Pell family), exact Gaussian Sidon classification ($\mathcal{A}_n / \mathbb{Z}[i]^\times$ is Sidon iff $1\le n\le 5$), and exact Gaussian factor-graph $C_4$ criterion. | [08-gaussian-fermat-geometry.pdf](papers/08-gaussian-fermat-geometry.pdf) | [GaussianFermatGeometry.lean](LegendreConjecture/GaussianFermatGeometry.lean) | [verify_08_gaussian_fermat.py](scripts/verify_08_gaussian_fermat.py) |
| **09** | **Pronic Mirror Duality, Lorentzian Layers & Quadratic Jacobsthal:** Mirror involution $m m^* = P^2 + k(2n+1-k)$ with dual Legendre-symbol splitting and sharp triangular gcd ceiling $2n \le (c+1)(c+2)$, Lorentzian shell bijection with exact $\sqrt{2}-1$ phase transition and closed occupied-layer formula $L(n)$ (two-term asymptotic proved analytically on paper), and Quadratic Jacobsthal separation $J_\square(2310) = 12 < 13 = j(2310)-1$. | [09-mirror-lorentzian-jacobsthal.pdf](papers/09-mirror-lorentzian-jacobsthal.pdf) | [MirrorLorentzianLayers.lean](LegendreConjecture/MirrorLorentzianLayers.lean) | [verify_09_mirror_lorentzian.py](scripts/verify_09_mirror_lorentzian.py) |
| **10** | **Quadratic Jacobsthal Boundedness, Rootless-Tail Ceilings & Superlinear Growth:** Exact iff boundedness classification of $M(S) = \sup_{\operatorname{supp}(P)\subseteq S} J_\square(P) < \infty$ for arbitrary prime sets $S$, sharp rootless-tail ceiling $d B_d(F,A)^2 - 1$ with Mathlib Dirichlet attainment, exact inert-tail suprema $3, 24, 168$ ($1680$ in replay) for $P_+ = 2, 10, 130, 2210$, six-prime cover of all $4^m$ using Fermat-number factors, exact primorial sequence through $P_{12}$, and unconditional proof on paper that $J_\square(P(x)) \gg x\frac{\log\log x}{\log\log\log x}$ ($J_\square(P_k)/p_k \to \infty$). | [10-quadratic-jacobsthal-ceilings.pdf](papers/10-quadratic-jacobsthal-ceilings.pdf) | [QuadraticJacobsthalTheory.lean](LegendreConjecture/QuadraticJacobsthalTheory.lean) | [verify_10_quadratic_jacobsthal.py](scripts/verify_10_quadratic_jacobsthal.py) |
| **11** | **Complete Small-Support Prime-Lock Classification & $\ell^1$ Word Complexity:** Universal dyadic multiple theorem ($n$-smooth for $n \ge 2$), pigeonhole covering-number localization, degree-1 isolation of the $k=2$ product graph, complete classification of all $\mathbb{Q}$-locks with $\lvert S\rvert\le 4$ and all $\mathbb{F}_2$-locks with $\lvert S\rvert\le 3$ for all $n \ge 1$ (zero 2/3-prime $\mathbb{Q}$-locks and 3-prime $\mathbb{F}_2$-locks; every 2-prime $\mathbb{F}_2$-lock is Type-I; every 4-prime $\mathbb{Q}$-lock is sign-synchronized Type-II), defect-2 ($n=27{,}060$) and mixed free+$2$-torsion ($n=40{,}204$) witnesses, and exact $\ell^1$ word-length lower bound $\lVert e \rVert_1 > (n+\frac{1}{2})\log q$ ($q > 1$, $q^4 \le (n^2+1)(n^2+2n)$) with sharp attainment $L_1(10, 2) = 10$. | [11-prime-locks-word-complexity.pdf](papers/11-prime-locks-word-complexity.pdf) | [PrimeLockClassification.lean](LegendreConjecture/PrimeLockClassification.lean) | [verify_11_prime_locks_words.py](scripts/verify_11_prime_locks_words.py) |
| **12** | **Unconditional Disproof of $\mathbb{Z}$-Independence on the Fermat Slice $\mathcal{F}_n$ & 3-Term Rigidity:** Finite Gaussian conjugate-difference pigeonhole engine and quantitative rank bound proving (via Paper 08's elementary split-prime supply) that $\mathcal{F}_n$ fails $\mathbb{Z}$-independence infinitely often with giant relation rank $\Omega(\sqrt{n}/(\log n)^6)$ despite zero dependencies through $n=500{,}000$; complementary universal 3-term impossibility $a^{e_1} b^{e_2} \ne c^{e_3}$ ($a<c<b \in I_n$), odd-prime support lower bound $r \ge 4$, and four-GCD complexity of 3-fold collisions on $\mathcal{F}_n$. | [12-fermat-slice-dependence-rigidity.pdf](papers/12-fermat-slice-dependence-rigidity.pdf) | [FermatSliceDependence.lean](LegendreConjecture/FermatSliceDependence.lean) | [verify_12_fermat_slice_dependence.py](scripts/verify_12_fermat_slice_dependence.py) |
| **13** | **All-Dimension Truncated-Möbius Spectrum & Higher Folded-Moment Duality:** Complete exact spectrum $\{(-1)^k(\binom{2k}{k} - 2t) : 0 \le t \le \binom{2k}{k-1}\}$ of $\mu_{\le n}(m)$ on squarefree $m \in I_n$ for every odd $\omega = 2k+1$ via Katona–EKR and Bertrand prime realization (with nine-prime endpoints $-42, 70$ certified in Lean), unified exponential-generating-series folded-moment identity $M_j(m) = (1+(-1)^{r+j})H_n^{(j)}(m)$ on squarefree $m \in I_n$, exact pointwise prime/semiprime isolation, rough annihilation for $j < r - 1$, and impossibility of constant-coefficient isolation for $j \ge 3$. | [13-self-dual-mobius-spectrum.pdf](papers/13-self-dual-mobius-spectrum.pdf) | [SelfDualOrderIdealSpectrum.lean](LegendreConjecture/SelfDualOrderIdealSpectrum.lean) | [verify_13_self_dual_spectrum.py](scripts/verify_13_self_dual_spectrum.py) |
| **14** | **Hurwitz Lag Reciprocity, All-Lag Invariance & Bernoulli–Dedekind Moments:** Universal all-lag window variance identity $S_k(d)$ and complementary duality at $p = 2k^2 \pm 1 \equiv 3 \pmod 4$, third-term linear expansion for odd $d \ge 3$ with $d > (k^2-1)^2$ and $\gcd(k,d)=1$ with Hurwitz class-number reciprocity on paper, universal pre-wraparound class-number invariance of $C_{k_1}(d) - C_{k_2}(d)$ (with neighboring-lag coprimality), closed forms for $C_2(d)$, $C_3(d)$, and double cancellation $2C_2(d)+C_3(d)$, exact vanishing of all odd moments, direct prime Bernoulli moments $B_{m,\chi_p}$, and exact $M_4(d), M_6(d)$ Quadratic Bernoulli–Dedekind decompositions. | [14-hurwitz-lag-reciprocity-moments.pdf](papers/14-hurwitz-lag-reciprocity-moments.pdf) | [HurwitzLagReciprocity.lean](LegendreConjecture/HurwitzLagReciprocity.lean) | [verify_14_hurwitz_reciprocity.py](scripts/verify_14_hurwitz_reciprocity.py) |
| **15** | **Bilinear Composite-Modulus Covariance & Farey Spectral Decomposition:** Exact CRT projection factorization and rank-$\lfloor g/2\rfloor$ bound, universal dyadic tower law $\operatorname{Cov}_k(r_{d_1}, r_{2d_2}) = \frac{1}{2}\operatorname{Cov}_k(r_{d_1}, r_{d_2})$ for odd $d_1, d_2 \ge 1$, exact $g=2, 3$ odd-squarefree class-number covariance laws for cofactors coprime to $g$ (with base-$2$ prime values $1/(4q)$ for $q \equiv 1 \pmod 4$ and class-number-driven decay on $q \equiv 3 \pmod 4$ with 2-Euler-factor cancellation), complete odd prime-power tower $\mu_1(p^m), V(p^m), \operatorname{Cov}_k(r_p, r_{p^b}), \operatorname{Cov}(r_{p^2}, r_{p^3})$, and Fourier sum-of-squares decomposition of the composite sieve covariance quadratic form $\mathcal{V}(\lambda; D)$ over reduced Farey frequencies. | [15-bilinear-sieve-covariance-spectrum.pdf](papers/15-bilinear-sieve-covariance-spectrum.pdf) | [BilinearSieveCovariance.lean](LegendreConjecture/BilinearSieveCovariance.lean) | [verify_15_bilinear_covariance.py](scripts/verify_15_bilinear_covariance.py) |

---

## Repository Layout

```text
.
├── lean-toolchain                              # leanprover/lean4:v4.36.0
├── lakefile.toml                               # Root library: LegendreConjecture
├── lake-manifest.json                          # Pinned Mathlib v4.36.0
├── LegendreConjecture.lean                     # Root umbrella module
├── LegendreConjecture/
│   ├── Basic.lean                              # Conjecture, equivalent criteria, sieve bounds and finite proof
│   ├── IntervalSieve.lean                      # Exact Möbius sieve for a single square interval
│   ├── IntervalFourier.lean                    # Fourier expansion at the square starting point
│   ├── PrimeCounts.lean                        # Prime counts over blocks of consecutive-square intervals
│   ├── PrimePowers.lean                        # Higher prime powers and the Chebyshev threshold in one interval
│   ├── LegendreSidon.lean                      # Multiplicative Sidon, C_4-freeness, divisor-hyperbola
│   ├── HyperbolaForest.lean                    # Caterpillar forest (acyclic), semiprime stars, Z-independence
│   ├── RowGeometry.lean                        # Adjacent factor-row overlap failures & Pell recurrence
│   ├── SieveHyperuniformity.lean               # Exact class-number sieve variance, lag-1 covariance & hyperuniformity
│   ├── TruncatedMobiusDuality.lean             # Truncated Möbius self-duality, mod-2 prime parity & Kruskal-Katona
│   ├── MultiplicativeSumRigidity.lean          # k-fold multiplicative-to-additive sum rigidity & smoothness barrier
│   ├── PowerClassIndependence.lean             # r-th power-class injectivity, Pell span jump & Cunningham locks
│   ├── CoprimalityTopology.lean                # Non-coprimality topology, Laplacian kernel dimension & clique rigidity
│   ├── GcdSpectralHall.lean                    # GCD Schur-complement, excess-nullity & Grimm-Hall contraction
│   ├── KummerBinomialAnatomy.lean              # 3-regime Kummer anatomy of binom(n^2+2n, 2n) & P^+(I_n) bound
│   ├── GaussianFermatGeometry.lean             # Fermat-slice split-prime rigidity & Gaussian annulus geometry
│   ├── MirrorLorentzianLayers.lean             # Pronic mirror duality, Lorentzian √2-1 transition & Quad Jacobsthal
│   ├── QuadraticJacobsthalTheory.lean          # Exact J_sq(P) boundedness iff, rootless-tail ceilings & P_8..P_10
│   ├── PrimeLockClassification.lean            # Complete |S|<=4 prime-lock classification & l^1 word-length bounds
│   ├── FermatSliceDependence.lean              # Gaussian pigeonhole disproof of F_n independence & 3-term rigidity
│   ├── SelfDualOrderIdealSpectrum.lean         # All-dimension Katona-EKR Möbius spectrum & folded-moment duality
│   ├── HurwitzLagReciprocity.lean              # All-lag window variance, invariance & Bernoulli-Dedekind moments
│   ├── BilinearSieveCovariance.lean            # CRT composite covariance, prime-power tower & Farey spectrum
│   ├── ZetaPrimeTrap.lean                      # Uniform two-pole Poisson kernel trap & BGMM / DPC cutoffs
│   ├── ExponentPairs.lean                      # Exact Q margin proofs for B_q <= 336/109, LW (3.1) & (3.2)
│   ├── WorldRecordFourier.lean                 # Certified C^+(336/109), C^+(3), C^+(593/200) world records
│   ├── Frontier/                              # Prime gaps, powers, exceptional intervals, and sieve reductions
│   ├── Cryptids/                              # DeepMind machine definitions and semantics
│   └── Fourier/
│       ├── PolyCert.lean                       # QPoly + Möbius/shift sign certificates (decide +kernel)
│       ├── FourierSelfDuality.lean             # Unconditional F(gaussianFnC P) = gaussianFnC (fourierPoly P)
│       ├── Antiderivative.lean                 # Exact symbolic FTC antiderivative & erf tail limits
│       ├── TranscendentalBounds.lean           # Pure-Z directed-rounding ZInterval (B = 10^40)
│       └── CertVerifier.lean                   # Piecewise integral verifier & master theorem world_record_of_cert
├── papers/
│   ├── legendre-paper.sty                      # Shared LaTeX publication style for the breakthrough series
│   └── 01..15-*.{tex,pdf}                      # 15 self-contained, human-readable PDF research papers
├── scripts/
│   ├── verify_01..15_*.py                      # Reproducible Python verification scripts for Breakthroughs 01–15
│   ├── verify_il_proof.py                      # Symbolic Q check of B_q <= 336/109 + AP Poisson reciprocity
│   ├── certify_rigorous_iv.py                  # Sturm + 120-dps mpmath.iv certifier (A = 3, 336/109, 96/31, 36/11, 4)
│   ├── verify_goal2_symbolic_audit.py          # Symbolic audit of LW eq. (3.2) (m=1..7), R_6 splitting, Type-II wall
│   ├── certify_depth4_iv.py                    # Pure mpmath.iv Depth 3+4 certifier (B <= 2.986 / 2.985)
│   ├── certify_depth56_iv.py                   # Pure mpmath.iv Depth 5+6 certifier (B <= 2.965)
│   ├── certify_dual_iv.py                      # Pure mpmath.iv dual upper-bound certifier for C^+(A)
│   ├── certify_fourier_records_iv.py           # 120-dps mpmath.iv primal & dual certifier for Depth 3-6 records
│   └── data/                                   # Exact rational witnesses & certified JSON enclosures
├── docs/
│   ├── 01-prime-gaps-world-record.md           # Full proof of B_q <= 336/109, B <= 3 / 2.965, & Fourier certs
│   ├── 02-zeta-prime-small-gap-trap.md         # Uniform proof of the zeta'(s) small-gap trap & cutoffs
│   ├── 03-legendre-hyperbola-forest-and-barriers.md  # Structural theorems, n <= 250k laws, & 8-wave obstruction map
│   └── 08-frontier.md                         # Frontier results, Lean coverage, and pinned upstream proofs
└── .github/workflows/lean_action_ci.yml        # GitHub Actions CI building LegendreConjecture
```

---

## Quickstart & Reproducible Verification

### Build and Check All Lean 4 Proofs
```bash
lake build
lake env lean scripts/CheckAxioms.lean
```
The build checks the library's axiom guards. The second command audits every project declaration imported by the library and reports any dependency beyond `propext`, `Classical.choice`, and `Quot.sound`.

### Run Reproducible Checks for Breakthroughs 01–15 (Python 3.9+ stdlib only)
These fifteen verification scripts are read-only and require only the Python standard library (no third-party packages):

```bash
# Reproducible checks for Breakthroughs 01–15:
for s in scripts/verify_0[1-9]_*.py scripts/verify_1[0-5]_*.py; do python3 "$s" || exit 1; done
```

### Run Python Symbolic & Pure `mpmath.iv` Certification Scripts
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
