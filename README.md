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
├── scripts/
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

### Run Python Symbolic & Pure `mpmath.iv` Certification Scripts
All certification scripts default to read-only verification mode (leaving `scripts/data/*.json` untouched; pass `--write` to regenerate JSON artifacts). Required Python packages: `mpmath`, `sympy`, `scipy`, `numpy`.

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
