# `legendre-conjecture`

Machine-verified Lean 4 (`v4.36.0`, Mathlib `v4.36.0`) formalizations, pure directed-rounding `mpmath.iv` certification scripts, and research write-ups on Legendre intervals $I_n = (n^2, (n+1)^2)$, short-interval Brun–Titchmarsh sieves, extremal Fourier prime-gap records on RH/GRH, and the $\zeta'(s)$ small-gap trap.

Every Lean 4 module builds cleanly with **0 errors**, **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, and **0 custom axioms**, verified by **27 `#guard_msgs in #print axioms` guards** confirming dependence exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or subsets thereof).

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
│   ├── LegendreSidon.lean                      # Multiplicative Sidon, C_4-freeness, divisor-hyperbola
│   ├── HyperbolaForest.lean                    # Caterpillar forest (acyclic), semiprime stars, Z-independence
│   ├── ZetaPrimeTrap.lean                      # Uniform two-pole Poisson kernel trap & BGMM / DPC cutoffs
│   ├── ExponentPairs.lean                      # Exact Q margin proofs for B_q <= 336/109, LW (3.1) & (3.2)
│   ├── WorldRecordFourier.lean                 # Certified C^+(336/109), C^+(3), C^+(593/200) world records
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
│   └── 03-legendre-hyperbola-forest-and-barriers.md  # Structural theorems, n <= 250k laws, & 8-wave obstruction map
└── .github/workflows/lean_action_ci.yml        # GitHub Actions CI building LegendreConjecture
```

---

## Quickstart & Reproducible Verification

### Build and Check All Lean 4 Proofs
```bash
lake build
```
Builds `LegendreConjecture` and all 10 submodules, checking every proof and all 27 `#guard_msgs in #print axioms` guards.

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
