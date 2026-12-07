# Prime-Gap World Records on RH and GRH: Short-Interval Brun–Titchmarsh Sieves and Certified Extremal Fourier Bounds

This document presents the self-contained mathematical proofs and machine-verified certifications establishing new conditional upper bounds on prime gaps under the Riemann Hypothesis (RH) and Generalized Riemann Hypothesis (GRH), verified across two independent stacks:

- **Lean 4 formal verification (`leanprover/lean4:v4.36.0` + Mathlib `v4.36.0`):**
  - `LegendreConjecture/ExponentPairs.lean` — exact `ℚ` verification of all analytic-sieve margin inequalities for $\mathbf{B}_q \le \frac{336}{109}$, modular reciprocity, Liu–Wu (1999) eq. (3.1) ($\mathbf{B} \le 3$), and Liu–Wu (1999) eq. (3.2) for $B A^m(\frac{13}{84}, \frac{55}{84})$ ($m = 1, \dots, 7$).
  - `LegendreConjecture/Fourier/{PolyCert,FourierSelfDuality,Antiderivative,TranscendentalBounds,CertVerifier}.lean` — self-contained kernel-verified Fourier self-duality, Möbius/shift sign certificates, symbolic FTC antiderivatives, and 133-bit pure-`ℤ` directed-rounding interval arithmetic ($B = 10^{40}$).
  - `LegendreConjecture/WorldRecordFourier.lean` — unconditional Lean 4 witness theorems proving existence of explicit `AdmissibleTestFn` witnesses $F$ with `(fourierRatio (336/109) F)⁻¹ < 0.82804`, `(fourierRatio 3 F)⁻¹ < 0.82523`, and `(fourierRatio (593/200) F)⁻¹ < 0.82398` (yielding the corresponding upper bounds on $1/\mathcal{C}^+(A)$ via CMS's finite supremum).
- **Reproducible Python pure directed-rounding `mpmath.iv` & exact symbolic scripts:**
  - `scripts/verify_il_proof.py` — exact-rational check of all exponent inequalities, $\varepsilon$-margins, and AP Poisson reciprocity for $\mathbf{B}_q \le 336/109$.
  - `scripts/certify_rigorous_iv.py` + `scripts/data/witnesses.json` — exact Sturm global root isolation in $\mathbb{Q}[u]$ + 120-digit `mpmath.iv` certification for $A \in \{3, 336/109, 96/31, 36/11, 4\}$.
  - `scripts/verify_goal2_symbolic_audit.py` — exact `sympy` audit of Liu–Wu eq. (3.2) ($m = 1 \dots 7$), exhaustive LP verification of the 6-tuple base-splitting lemma, and symbolic proof of zero Perron–Kloosterman Type-II range at $\theta = \frac{1}{2}$.
  - `scripts/certify_depth4_iv.py`, `scripts/certify_depth56_iv.py` — 100% pure directed-rounding `mpmath.iv` (zero NumPy) certifications of Odd + Even Buchstab level-boosting at Depths 3–6 ($\mathbf{B} \le 2.986$, $\mathbf{B} \le 2.985$, and $\mathbf{B} \le 2.965$).
  - `scripts/certify_dual_iv.py` & `scripts/certify_fourier_records_iv.py` — 120-digit `mpmath.iv` primal certifications ($D = 32, 40$) and pure `mpmath.iv` dual upper bounds on $\mathcal{C}^+(A)$.

---

## 1. Headline Theorems & Historical Progression

Recall the short-interval Brun–Titchmarsh constant in fixed arithmetic progressions $b \pmod q$ ($\gcd(b, q) = 1$),
$$\mathbf{B}_q \;:=\; \limsup_{x \to \infty} \frac{\pi(x + \sqrt{x}; q, b) - \pi(x; q, b)}{\sqrt{x} / (\varphi(q) \log x)}, \qquad \mathbf{B} := \mathbf{B}_1,$$
and the Carneiro–Milinovich–Soundararajan (2019) extremal Fourier functional
$$\mathcal{C}^+(A) \;:=\; \sup_{\substack{F \in L^1(\mathbb{R})\setminus\{0\} \\ \text{even, real, continuous}}} \frac{F(0) - A \int_{|t| > 1} (\widehat{F}(t))_+\,dt}{\|F\|_1}, \qquad \widehat{F}(t) := \int_{-\infty}^{\infty} F(x)\, e^{-2\pi i x t}\, dx.$$

### Theorem 1 (Fixed-Modulus Arithmetic Progressions: $\mathbf{B}_q \le \frac{336}{109}$)
For every fixed modulus $q \ge 1$ and residue class $b \in \mathbb{Z}$ with $\gcd(b, q) = 1$,
$$\mathbf{B}_q \;\le\; \frac{336}{109} \;\approx\; 3.08256881.$$
More generally, for any exponent pair $(\kappa, \lambda) = B(\kappa_0, \lambda_0) = (\lambda_0 - \frac{1}{2}, \kappa_0 + \frac{1}{2})$ valid under Graham–Kolesnik condition (3.3.3) with $1 + \kappa - \lambda > 0$,
$$\mathbf{B}_q \;\le\; \frac{16}{6 - (\kappa + \lambda)}.$$
Using Bourgain (2017, Theorem 6), $(\kappa_0, \lambda_0) = (\frac{13}{84} + \varepsilon', \frac{55}{84} + \varepsilon')$ gives $\mathbf{B}_q \le \frac{336}{109}$; using only classical 1933 van der Corput $(\frac{1}{6}, \frac{2}{3})$ gives $\mathbf{B}_q \le \frac{96}{31} \approx 3.09677419$.

### Theorem 2 (Unconditional $q = 1$ Short-Interval Brun–Titchmarsh Records: $\mathbf{B} \le 3$ and $\mathbf{B} \le \frac{593}{200} = 2.965$)
1. **Single-Rectangle Black-Box Bound ($\mathbf{B} \le 3$):** Applying Liu–Wu (1999, *Acta Arith.* 89, Theorem 3, eq. (3.1)) on the single rectangle $M \le x^{\frac{1}{2} - 6\varepsilon}$, $N \le x^{\frac{1}{6} - 6\varepsilon}$ ($D = x^{\frac{2}{3} - 12\varepsilon}$) yields unconditionally $\mathbf{B} \le 3$ (formalized in `LegendreConjecture/ExponentPairs.lean`, `liu_wu_B_eq_three`).
2. **Pure `mpmath.iv` Odd + Even Buchstab Level-Boosting ($\mathbf{B} \le \frac{593}{200} = 2.965$):** Iterating Buchstab's identity to Depths 3–6 and boosting well-factorable upper ($\lambda^+$) and lower ($\lambda^-$) linear-sieve levels via Liu–Wu (1999, Theorem 3, eq. (3.2)) + Bourgain-derived exponent pairs $B A^m(\frac{13}{84}, \frac{55}{84})$ ($m = 1, \dots, 7$, formalized in `liu_wu_eq32_bourgain_BA`) yields the 100% pure `mpmath.iv`-certified savings (`scripts/certify_depth4_iv.py`, `scripts/certify_depth56_iv.py`):
   - Depth 4 only: $\Delta B_4 \ge 0.0141651998 \implies \mathbf{B} \le 2.9858348002 < \frac{1493}{500} = 2.986$.
   - Depth 3 (odd $\lambda^-$) + Depth 4: $\Delta B_{3+4} \ge 0.0151805358 \implies \mathbf{B} \le 2.9848194642 < \frac{597}{200} = 2.985$.
   - Depth 3 + 4 + 5 (odd $\lambda^-$) + 6 (even $\lambda^+$):
     $$\Delta B_3 + \Delta B_4 + \Delta B_5 + \Delta B_6 \;\ge\; 0.00101533608 + 0.01416519980 + 0.00269210051 + 0.01720559650 \;=\; 0.03507823289,$$
     $$\implies \mathbf{B} \;\le\; 2.96492176711 \;<\; \frac{593}{200} = 2.965.$$

### Theorem 3 (Certified Primal–Dual Enclosures & Prime-Gap Corollaries on RH and GRH)
Combining Theorems 1–2 with Carneiro–Milinovich–Soundararajan (2019, Theorem 3 & Corollary 4), Chirre–Pereira Júnior–de Laat (2020, §3), our Lean 4 admissible-witness proofs (`LegendreConjecture/WorldRecordFourier.lean`), and our 120-digit Sturm + `mpmath.iv` primal/dual certifications (`scripts/certify_rigorous_iv.py`, `scripts/certify_fourier_records_iv.py`, `scripts/certify_dual_iv.py`):

| Parameter $A$ | Source ($\mathbf{B}_q \le A$) | Lean 4 Certified Witness $(J(F))^{-1} <$ ($D = 24$) | 120-dps `mpmath.iv` Primal $\mathcal{C}^+(A) \ge$ | Pure `mpmath.iv` Dual $\mathcal{C}^+(A) \le$ | Certified $1/\mathcal{C}^+(A)$ Enclosure |
|---|---|---:|---:|---:|---|
| **$593/200 = 2.965$** | Depth 3–6 (`mpmath.iv`, $q = 1$) | **`0.82398`** (`world_record_depth56_A_593_200`) | **`1.2136267607530208666`** ($D=40$) | $1.21639150001$ | $[0.8221037388,\; \mathbf{0.8239765572}]$ |
| $597/200 = 2.985$ | Depth 3+4 (`mpmath.iv`, $q = 1$) | — | `1.2125736829428812604` ($D=40$) | *(monotone $\le \mathcal{C}^+(2.965) \le 1.21639150001$)* | $[0.8221037388,\; 0.8246921520]$ |
| $1493/500 = 2.986$ | Depth 4 only (`mpmath.iv`, $q = 1$) | — | `1.2125214764516712230` ($D=40$) | $1.21543560001$ | $[0.8227502962,\; 0.8247276601]$ |
| **$3$** | Liu–Wu (1999) eq. (3.1) ($q = 1$) | **`0.82523`** (`world_record_lw31_A_3`) | `1.2117950470209429150` ($D=40$) | $1.21473920001$ | $[0.8232219722,\; 0.8252220559]$ |
| **$336/109 \approx 3.0826$** | Theorem 1 (Bourgain, $\forall q \ge 1$) | **`0.82804`** (`world_record_bourgain_336_109`) | **`1.2076723554487364702`** ($D=32$) | $1.21063850001$ | $[0.8260104069,\; \mathbf{0.8280391578}]$ |
| $96/31 \approx 3.0968$ | Theorem 1 (vdC 1933, $\forall q \ge 1$) | — | `1.2069891131263987670` ($D=24$) | — | $[\cdot,\; 0.8285078873]$ |
| $36/11 \approx 3.2727$ | Iwaniec (1982) benchmark | — | `1.1991184143574058014` ($D=24$) | $1.20239380001$ | $[0.8316742817,\; 0.8339459957]$ |
| $4$ | Montgomery–Vaughan benchmark | — | `1.1750148685416628926` ($D=24$) | — | $[\cdot,\; 0.8510530605]$ |

**Corollary (Conditional Prime-Gap World Records):**
1. **RH Primes ($q = 1$):** Assuming RH, for every $\alpha \ge 0$,
   $$\inf\left\{c > 0 : \liminf_{x\to\infty} \frac{\pi(x + c\sqrt{x}\log x) - \pi(x)}{\sqrt{x}} > \alpha\right\} \;\le\; \frac{1 + 2\alpha}{\mathcal{C}^+(593/200)} \;<\; \mathbf{0.82398}\,(1 + 2\alpha),$$
   $$\limsup_{n \to \infty} \frac{p_{n+1} - p_n}{\sqrt{p_n}\log p_n} \;\le\; \mathbf{0.82397656} \;<\; \mathbf{0.82398}.$$
2. **GRH Arithmetic Progressions (all fixed $q \ge 3$, $\gcd(b, q) = 1$):** Assuming GRH,
   $$\limsup_{n \to \infty} \frac{p_{n+1,q,b} - p_{n,q,b}}{\varphi(q)\sqrt{p_{n,q,b}}\log p_{n,q,b}} \;\le\; \frac{1}{\mathcal{C}^+(336/109)} \;\le\; \mathbf{0.82803916} \;<\; \mathbf{0.82804},$$
   improving Chirre–Pereira Júnior–de Laat (2020)'s $0.8531$ by $0.02506$ ($2.94\%$) and Niedbala Giraudin (2026)'s $0.8513$ by $0.02326$.

### Historical Comparison

| Source | $\mathbf{B}_q \le$ | Certified $\mathcal{C}^+(\mathbf{B}_q) \ge$ | RH Prime Gaps ($q = 1$) | GRH AP Gaps ($q \ge 3$) |
|---|---:|---:|---:|---:|
| Dudek (2015) / Dudek–Grenié–Molteni (2019) | — | $1$ | $1.0000$ | $1.0000\,\varphi(q)$ |
| Carneiro–Milinovich–Soundararajan (2019) | $36/11$ ($q=1$) | $1.194302$ | $0.8374$ ($< 21/25$) | — |
| Chirre–Pereira Júnior–de Laat (2020) | $36/11$ ($q=1$), $4$ ($q \ge 3$) | $1.1965$ / $1.17233$ | $0.8358$ | $0.8531\,\varphi(q)$ |
| Niedbala Giraudin (2026, Cor. 10) | $36/11$ ($q=1$), $4$ ($q \ge 3$) | $1.198397$ | $0.8345$ | $0.8513\,\varphi(q)$ |
| **This repo — AP Record (`Bourgain`, Lean 4 + `mpmath.iv`)** | **$336/109$ ($\forall q \ge 1$)** | **$1.20767235$** | $0.82804$ | **`0.82804`**$\,\varphi(q)$ |
| **This repo — LW31 Single Rect (`B <= 3`, Lean 4)** | **$3$ ($q = 1$)** | **$1.21179504$** | $0.82523$ | — |
| **This repo — Depth 3–6 (`B <= 2.965`, Lean 4 + `mpmath.iv`)** | **$593/200$ ($q = 1$)** | **$1.21362676$** | **`0.82398`** | — |

---

## 2. Self-Contained Proof of Theorem 1 ($\mathbf{B}_q \le \frac{336}{109}$)

Fix $q \ge 1$ and $b \in \mathbb{Z}$ with $\gcd(b, q) = 1$, arbitrarily small $\eta \in (0, \frac{1}{10})$ and $\varepsilon \in (0, 10^{-4})$, and $x \ge x_0(q, \eta, \varepsilon)$ large. Set $y := \sqrt{x}$ directly at the endpoint $\theta = \frac{1}{2}$.

### 2.1 Smooth Majorant and Iwaniec's Linear Sieve (1980)
Choose $f \in C_c^\infty(\mathbb{R})$ with $0 \le f \le 1$, $f \equiv 1$ on $[x, x+y]$, $\operatorname{supp}(f) \subseteq [x - \eta y, x + (1+\eta)y]$, total variation $\operatorname{Var}(f) = 2$, $|f^{(p)}| \ll_{p,\eta} y^{-p}$, and $\int f = (1+\eta)y$. For $\mathcal{P}_q = \{p \text{ prime} : p \nmid q\}$ and $P_q(z) = \prod_{p < z, p \nmid q} p$,
$$\pi(x+y; q, b) - \pi(x; q, b) \;\le\; z + S(\mathcal{A}_{q,b}, \mathcal{P}_q, z), \qquad |\mathcal{A}_{q,b,d}| = \frac{X_q}{d} + r(\mathcal{A}_{q,b}, d), \qquad X_q = \frac{(1+\eta)y}{q}.$$
For an exponent pair $(\kappa, \lambda) = B(\kappa_0, \lambda_0)$ with $1 + \kappa - \lambda > 0$ (for Bourgain 2017, $(\frac{13}{84} + \varepsilon', \frac{55}{84} + \varepsilon')$, $\varepsilon' = \frac{\varepsilon}{100}$), set
$$\nu_{\max} := \frac{2 - (\kappa_{\mathrm{base}} + \lambda_{\mathrm{base}})}{8}, \qquad M_0 := x^{\frac{1}{2} - 6\varepsilon}, \qquad N_0 := x^{\nu_{\max} - 6\varepsilon}, \qquad D := M_0 N_0 = x^{\frac{1}{2} + \nu_{\max} - 12\varepsilon}, \qquad z := D^{1/2}.$$
By Iwaniec (1980, *Acta Arith.* 37, Theorem 1) at $s = 2$ ($F(2) = e^\gamma$),
$$S(\mathcal{A}_{q,b}, \mathcal{P}_q, D^{1/2}) \;\le\; \bigl(1 + \eta + O_q(\varepsilon) + O_{q,\varepsilon}((\log x)^{-1/3})\bigr)\frac{2\sqrt{x}}{\varphi(q)\log D} + R^+(\mathcal{A}_{q,b}; M_0, N_0),$$
where $R^+$ decomposes into $O_\varepsilon((\log x)^2)$ dyadic bilinear remainder sums $R(\mathcal{A}_{q,b}; M, N)$ ($1 \le M \le M_0$, $1 \le N \le N_0$, $|a_m|, |b_n| \le 1$). It suffices to prove $|R(\mathcal{A}_{q,b}; M, N)| \ll_{q,\eta,\varepsilon} x^{\frac{1}{2} - \varepsilon/2}$ for every $(M, N) \in [1, M_0] \times [1, N_0]$.

### 2.2 Case 1 ($MN \le x^{\frac{1}{2}-\frac{\varepsilon}{2}}$) and AP Poisson Reciprocity
In Case 1, bounded variation gives $|r(\mathcal{A}_{q,b}, mn)| \le \operatorname{Var}(f) = 2$, hence $|R(\mathcal{A}_{q,b}; M, N)| \le 2MN \le 2x^{\frac{1}{2}-\frac{\varepsilon}{2}}$.

For $MN > x^{\frac{1}{2}-\frac{\varepsilon}{2}}$ and $\gcd(d, q) = 1$ ($d = mn$), choosing $\overline{q}_d, \overline{d}_q$ with $q\overline{q}_d \equiv 1 \pmod d$ and $d\overline{d}_q \equiv 1 \pmod q$ gives **modular reciprocity** (formalized in `ExponentPairs.modular_reciprocity_int` and verified numerically to $2.66 \times 10^{-40}$ in `scripts/verify_il_proof.py`):
$$\frac{\overline{q}_d}{d} + \frac{\overline{d}_q}{q} \;\equiv\; \frac{1}{qd} \pmod 1.$$
Poisson summation in $m' = qd\ell + b(1 - q\overline{q}_d)$ yields
$$r(\mathcal{A}_{q,b}, mn) \;=\; \frac{1}{qmn} \sum_{h \ne 0} e\!\left(-\frac{h b \overline{mn}_q}{q}\right) \int_{\mathbb{R}} f(\xi)\, e\!\left(\frac{h\xi}{qmn}\right) d\xi.$$
Truncating at $H := \frac{qMN}{y} x^\varepsilon > q x^{\varepsilon/2}$ via repeated integration by parts leaves tail $O_{\varepsilon,\eta}(x^{-1/3})$. Splitting $(m, n, h) \pmod q$ into at most $q^3 = O_q(1)$ residue triples factors the constant unimodular phase $e(-h_0 b \overline{m_0 n_0}_q/q)$ completely outside. Applying Cauchy–Schwarz in $m$ with a smooth majorant $\varphi \in C_c^\infty([\frac{3}{4}M, \frac{9}{4}M])$ and dropping $m \equiv m_0 \pmod q$ in the nonnegative inner sum reduces the problem to proving
$$T(H, M, N) := \sum_{\substack{N < n_1, n_2 \le 2N \\ n_1, n_2 \equiv n_0 (q)}} \frac{b_{n_1}\overline{b_{n_2}}}{n_1 n_2} \sum_{\substack{0 < |h_1|, |h_2| \le H \\ h_1, h_2 \equiv h_0 (q)}} \Phi\!\left(\frac{(h_1 n_2 - h_2 n_1)\xi}{q n_1 n_2}\right) \;\ll_{q,\varepsilon}\; M x^{-2\varepsilon}, \qquad \Phi(t) := \sum_{m \in \mathbb{Z}} \varphi(m) e\!\left(\frac{t}{m}\right).$$

- **Diagonal ($h_1 n_2 = h_2 n_1$):** $T^{\mathrm{diag}} \ll_{\varepsilon'} \frac{MH}{N} x^{\varepsilon'} = \frac{q M^2}{y} x^{\varepsilon + \varepsilon'} \le q M x^{-5\varepsilon + \varepsilon'} \ll_{q,\varepsilon} M x^{-2\varepsilon}$.
- **Unified Smooth Stationary Phase (covering the $T/M^2 \asymp 1$ transition range without trivial loss):** For $T \ge M^{1+\varepsilon_0}$ and $t \in (T, 2T]$, Poisson summation on $\Phi(t)$ gives $\Phi(t) = O_{\varepsilon_0}(M^{-1})$ when $L_1 := \frac{10 T}{M^2} < 1$, and
  $$\Phi(t) \;=\; (M^3 T^{-1})^{1/2} \sum_{\substack{L_0 \le \ell \le L_1 \\ \ell \in \mathbb{Z}_{\ge 1}}} b(t, \ell)\, e(2\sqrt{\ell t}) + O_{\varepsilon_0}(M^{-1}), \qquad |b(t,\ell)| \ll 1,\quad |\partial_t b(t,\ell)| \ll T^{-1},$$
  uniformly for ALL $L_1 \ge 1$ ($L_0 := \frac{T}{10M^2}$). In particular $|\Phi(t)| \ll_{\varepsilon_0} (T/M)^{1/2} + M^{-1}$ everywhere, and across $[1, M_0] \times [1, N_0]$ we have $T/M \gg_q x/(M_0 N_0^2) = x^{\frac{17}{84} + 18\varepsilon} \gg M^{0.4}$.
- **Off-Diagonal Case 2 ($M N^2 \le x^{\frac{3}{4} - 5\varepsilon}$):** Using $|\Phi(t)| \ll (T/M)^{1/2} + M^{-1}$ directly gives $T^+ \ll_q M \frac{MN^2}{x^{3/4}} x^{\frac{5}{2}\varepsilon} + M \frac{N^2}{x} x^{2\varepsilon} \ll_q M x^{-\frac{5}{2}\varepsilon}$.
- **Off-Diagonal Case 3 ($M N^2 > x^{\frac{3}{4} - 5\varepsilon}$):** Here $M > x^{\frac{19}{42} + 7\varepsilon}$. Dispersion via Iwaniec–Laborde Lemma 5 (since $H \le q N x^{-5\varepsilon} \ll_q N$) bounds $T^+ \ll_{q,\varepsilon'} x^{2\varepsilon'} \max_{K, \alpha, n_1, n_2} |U(\alpha, n_1 n_2, K)|$. For $K \le 10$ or $L_1 < 1$, trivial bounds save $\ge x^{\frac{17}{84}}$. In the unified stationary regime $K > 10, L_1 \ge 1$, applying van der Corput's $B$-process to $\sum_{K < k \le K'} e(2\sqrt{Ak} - \alpha k)$ produces dual phase $g(r) = \frac{A}{r + \alpha}$ on $I_r \subset [c_1 Q_0, c_2 Q_0]$ with $Q_0 = \sqrt{A/K} \asymp_q \frac{x}{MN^2} \ge x^{\frac{17}{84} + 18\varepsilon} \to \infty$ and first-derivative scale $Y = K > 10$. Since $\frac{\alpha}{r} = O(Q_0^{-1}) \to 0$, Graham–Kolesnik condition (3.3.3) holds for every fixed derivative order, allowing **Bourgain (2017, Theorem 6)** with $(\kappa_0, \lambda_0) = (\frac{13}{84} + \varepsilon', \frac{55}{84} + \varepsilon')$. Summing over $\ell \in [L_0, L_1] \cap \mathbb{Z}_{\ge 1}$ yields an exact strictly positive exponent margin of
  $$\frac{5309}{840}\varepsilon - \frac{\varepsilon^2}{100} \;>\; 0 \qquad (\forall\, 0 < \varepsilon \le 10^{-3}).$$

All 10 margin inequalities (for Bourgain, vdC, Iwaniec–Laborde, and Huxley) are formally proved in Lean 4 in `LegendreConjecture/ExponentPairs.lean` (`bourgain_all_margins`, `vdc_all_margins`, `iwaniec_laborde_all_margins`, `huxley_all_margins`) and cross-checked in `scripts/verify_il_proof.py`. Because the crossover $s = \frac{3}{4}$ minimizes $\kappa + \lambda$ (equivalent to minimizing the exponent-pair subconvexity bound for $\zeta(\frac{1}{2}+it)$), Bourgain's $(\frac{13}{84}, \frac{55}{84})$ is optimal among all known exponent pairs for this method.

---

## 3. Pushing $\mathbf{B}$ Below $3$: Liu–Wu (1999) Bilinear Bounds and Odd + Even Buchstab Level-Boosting

### 3.1 Single-Rectangle Bound $\mathbf{B} \le 3$ (Liu–Wu eq. (3.1))
For $q = 1$, replacing the 1D exponent-pair treatment by **Liu–Wu (1999, *Acta Arith.* 89, Theorem 3, eq. (3.1))** directly on the single rectangle $M \le x^{\frac{1}{2} - 6\varepsilon}$, $N \le x^{\frac{1}{6} - 6\varepsilon}$ ($D = x^{\frac{2}{3} - 12\varepsilon}$) satisfies both hypotheses and all 8 bilinear-sum exponent bounds with margin $\le -2\varepsilon$ across the full polytope $0 \le \mu \le \frac{1}{2} - 6\varepsilon$, $0 \le \nu \le \frac{1}{6} - 6\varepsilon$, $0 \le h \le \mu + \nu - \frac{1}{2} + \varepsilon$ for all $0 < \varepsilon \le 10^{-3}$ (formalized in `LegendreConjecture/ExponentPairs.lean`, `liu_wu_eq31_all_terms`, `liu_wu_B_eq_three`). This gives $\mathbf{B} \le 2/(2/3) = 3$ unconditionally with zero combinatorics.

### 3.2 Boosted Rectangles via Liu–Wu eq. (3.2) and Bourgain Pairs $B A^m(\frac{13}{84}, \frac{55}{84})$
Expanding $S(\mathcal{A}, x^{2/9})$ by Buchstab's identity produces subproblems $S(\mathcal{A}_{p_1 \cdots p_r}, p_r)$ parametrized by exponents $a_i = \frac{\log p_i}{\log x}$. Whenever a subset $S \subseteq \{1, \dots, r\}$ has sum $\mu_0 = \sum_{i \in S} a_i \in (\frac{181}{378}, \frac{1}{2})$, applying **Liu–Wu (1999, Theorem 3, eq. (3.2))** with the Bourgain-derived exponent pairs $B A^m(\frac{13}{84}, \frac{55}{84})$ ($m = 1, \dots, 7$) boosts the allowable remainder level $D = x^{\eta(\mu_0) - O(\varepsilon)}$ strictly above $\frac{2}{3}$ (reaching up to $\eta(\mu_0) \approx 0.7245$ for $m = 7$ as $\mu_0 \to \frac{1}{2}^-$).

**Critical symbolic audit (`scripts/verify_goal2_symbolic_audit.py` & `ExponentPairs.liu_wu_eq32_bourgain_BA`):**
For $m \ge 4$, the partial derivative $\frac{\partial t_1}{\partial \nu} = \frac{4(\lambda - \kappa)}{2 + 4\lambda}$ shrinks as $\lambda - \kappa \to 0$, so a backoff of $6\varepsilon$ on $\nu$ is insufficient to absorb the $+\varepsilon$ from $H_0 = \frac{MN}{y}x^\varepsilon$. Using an explicit backoff $N \le x^{\nu_{\max}(\mu_0) - 500\varepsilon}$ (still $O(\varepsilon) \to 0$) guarantees **strictly negative margins $\le -2\varepsilon$** across BOTH hypotheses ($H \le N$, $HN \le X^{1-\varepsilon/100}$) and ALL 4 exponent terms of eq. (3.2) for all $m = 1, \dots, 7$ and all $0 < \varepsilon \le 10^{-5}$ — proved formally in `ExponentPairs.liu_wu_eq32_bourgain_BA`.

### 3.3 Pure `mpmath.iv` Odd + Even Buchstab Certification (Depths 3–6)
1. **Even depths (Depth 4 & Depth 6):** Applying Iwaniec (1980)'s well-factorable upper-bound sieve $\lambda^+$ at the boosted level $\eta_r(\mu_S) > \frac{2}{3}$ replaces $e^{-\gamma} F(u_1)$ by $e^{-\gamma} F(u_2)$ ($u_2 > u_1$), saving $e^{-\gamma}(F(u_1) - F(u_2)) > 0$. Every 5-tuple in $R_5$ and 6-tuple in $R_6$ splits into $[0, \frac{1}{2}] \times [0, \frac{1}{6}]$ (`scripts/verify_goal2_symbolic_audit.py`, exhaustive LP across all 16 greedy patterns: $\max \nu_0 = \frac{1}{6}$).
2. **Odd depths (NEW Odd-Depth-3 & Odd-Depth-5 lower-bound boosting):** At odd depths $r \in \{3, 5\}$ where the base sieve drops $-S(\mathcal{A}_{p_1 \cdots p_r}, p_r)$ because $s_r + 2a_r \ge \frac{2}{3}$, whenever $\frac{2}{3} \le s_r + 2a_r < \eta_r(\mu_S)$, Iwaniec's well-factorable **lower-bound** sieve $\lambda^-$ at level $\eta_r(\mu_S)$ contributes a strictly positive deduction $e^{-\gamma} f(u_r) = \frac{2\log(u_r - 1)}{u_r} > 0$ ($u_r \in (2, 4)$), completely disjoint from all even-depth regions!
3. **Pure directed-rounding `mpmath.iv` integration (zero NumPy):**
   - `scripts/certify_depth4_iv.py` collapses the inner $a_1$-integral analytically ($I_1(w, a_3) = \frac{1}{w}\log\frac{A_1}{w - A_1}$), eliminates interval cancellation via the **Monotone Shift Lemma** for $e^{-\gamma}(F(u_1) - F(u_2))$ on $[1, 5]$, and certifies $\Delta B_4 \ge 0.0141651998$ (`10,928,115` boxes) and $\Delta B_3 \ge 0.0010153360$ (`55,278` boxes).
   - `scripts/certify_depth56_iv.py` uses aligned slab coordinates $(\mu_S, a_3, a_4, [a_5])$ (Jacobian $= 1$ verified in `sympy`) and exact rational split-tree replay across 3 disjoint Depth-5 regions ($\Delta B_5 \ge 0.0026921005$) and 9 disjoint Depth-6 regions ($\Delta B_6 \ge 0.0172055965$), certifying $\Delta B_{3..6} \ge 0.0350782329 \implies \mathbf{B} \le 2.9649217671 < \frac{593}{200}$.
4. **Why Perron / Harman / Watt Type-II sieves do not help at $\theta = \frac{1}{2}$:** `scripts/verify_goal2_symbolic_audit.py` proves symbolically that at $\theta = \frac{1}{2}$ ($T = x^{1/2}$), Montgomery–Vaughan's $L^2$ error exponent is $\ge \frac{1}{2}$ for all $\alpha \in [0, 1]$ and $\int_0^T |\zeta(\frac{1}{2}+it)|\,dt \gg x^{1/2}(\log x)^{1/4} \gg x^{1/2}/\log x$, giving zero Perron–Kloosterman Type-II range.

---

## 4. Certified Extremal Fourier Engine (Primal & Dual)

### 4.1 Primal Certification in the Laguerre–Hermite Eigenbasis
We construct test functions with exact rational Laguerre coefficients $c_k \in \mathbb{Q}$,
$$F(x) = e^{-\pi x^2} P(2\pi x^2), \qquad P(v) = \sum_{k=0}^D c_k L_k^{(-1/2)}(v) \in \mathbb{Q}[v],$$
whose Fourier transform is unconditionally $\widehat{F}(t) = e^{-\pi t^2} Q(2\pi t^2)$ with $Q(w) = \sum_{k=0}^D (-1)^k c_k L_k^{(-1/2)}(w) \in \mathbb{Q}[w]$ (proved in Lean 4 in `LegendreConjecture/Fourier/FourierSelfDuality.lean`). Both engines integrate $F$ and $\widehat{F}$ **with zero tail truncation** using the self-certified symbolic antiderivative
$$\mathcal{I}_P(Z) := \frac{2}{\sqrt{\pi}} \int_0^Z P(2z^2)e^{-z^2}\,dz = \Gamma_P \operatorname{erf}(Z) - \frac{2}{\sqrt{\pi}} Z S_P(Z^2) e^{-Z^2}, \qquad \Gamma_P + (2u - 1)S_P(u) - 2u S_P'(u) \equiv P(2u):$$
- **Lean 4 kernel engine (`LegendreConjecture/Fourier/*.lean`, `WorldRecordFourier.lean`):** Uses zero-subdivision Möbius (`nonneg_on_Icc_of_mobius`) and shift (`nonneg_on_Ici_of_shift`) polynomial sign certificates checked by `decide +kernel`, combined with pure-`ℤ` directed-rounding interval arithmetic (`ZInterval` at scale $B = 10^{40}$) enclosing $2/\sqrt{\pi}$, $e^{-z^2}$, and $\operatorname{erf}(z)$ (Kummer FTC for $z \le 5$, asymptotic tail FTC for $z > 5$).
- **Python 120-digit engine (`scripts/certify_rigorous_iv.py`, `scripts/certify_fourier_records_iv.py`):** Uses exact primitive-integer Sturm sequences in $\mathbb{Z}[u]$ to prove squarefreeness and global root counts on $(0, \infty)$, isolates every root to width $\le 10^{-55}$, and evaluates $\mathcal{I}_P, \mathcal{I}_Q$ in 120-digit directed-rounding `mpmath.iv` (enclosure widths $< 6 \times 10^{-49}$), with independent `scipy.integrate.quad` cross-checks at $D \le 32$.

### 4.2 Pure `mpmath.iv` Dual Upper Bounds on $\mathcal{C}^+(A)$ (`scripts/certify_dual_iv.py`)
By Carneiro–Milinovich–Soundararajan (2019, §4.5), any $\Phi \in L^\infty(\mathbb{R})$ with $\widehat{\Phi}(t) = 1$ on $(-1, 1)$ and $1 - A \le \widehat{\Phi}(t) \le 1$ on $\mathbb{R}$ proves $\mathcal{C}^+(A) \le \|\Phi\|_\infty$ across **all** admissible $F \in L^1(\mathbb{R})$. `scripts/certify_dual_iv.py` strictly separates untrusted LP witness discovery (Stage 1) from a **100% pure `mpmath.iv` Stage-2 verification kernel** (zero NumPy) checking:
1. Exact rational feasibility $1 - A \le g_q[j] \le 1$ in $\mathbb{Q}$ on exact rational knots $t_q$,
2. Exact integration-by-parts tail $|\Phi(x)| \le \mathrm{TV}_{\mathrm{half}} / (\pi x) \le M_{\mathrm{cert}}$ for $|x| \ge X_{\mathrm{tail}} = 22$, and
3. Directed-rounding 1st-order Lipschitz + 2nd-order Taylor branch-and-bound on $[0, 22]$.

These dual certificates prove that our primal witnesses are within $\approx 0.23\%$ of the exact $L^1(\mathbb{R})$ supremum $\mathcal{C}^+(A)$ (e.g., $1/\mathcal{C}^+(593/200) \in [0.8221037, 0.8239766]$ and $1/\mathcal{C}^+(336/109) \in [0.8260104, 0.8280392]$), proving that pushing prime-gap bounds past these certified dual lower floors (e.g., below $0.8221037$ at $A = 593/200$, or below $0.8260104$ at $A = 336/109$) within the CMS single-test-function framework requires improving $\mathbf{B}_q$ (which still hits the fundamental floor $1/\mathcal{C}^+(1) = 0.5$ even as $\mathbf{B}_q \to 1$).
