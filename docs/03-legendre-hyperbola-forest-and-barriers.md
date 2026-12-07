# Structural Theorems on Legendre Intervals $I_n = (n^2, (n+1)^2)$, Empirical Laws up to $n = 250{,}000$, and Unified Obstruction Map

This document brings together:
1. **Unconditional structural theorems** on open Legendre intervals $I_n = (n^2, (n+1)^2)$ — formally verified in Lean 4 in `LegendreConjecture/LegendreSidon.lean` and `LegendreConjecture/HyperbolaForest.lean` (zero `sorry`, zero custom axioms);
2. **Empirical discoveries and exact arithmetic laws** mined across all $n \le 250{,}000$ ($2.62 \times 10^9$ primes) and $n \le 50{,}000$ ($2.5 \times 10^9$ full factorizations); and
3. **Our unified 8-wave obstruction map**, explaining the exact algebraic, spectral, combinatorial, and analytic barriers blocking both full Legendre's Conjecture ($2\sqrt{x}$) and a refutation of the Alternative Hypothesis (AH).

---

## 1. Unconditional Structural Theorems on $I_n = (n^2, (n+1)^2)$ (Lean 4 Verified)

### 1.1 Multiplicative Sidon, $C_4$-Freeness, and Divisor-Hyperbola Identity (`LegendreConjecture/LegendreSidon.lean`)

- **Theorem 1.1 (Multiplicative Sidon, `legendre_interval_multiplicative_sidon`):** For every $n \ge 1$ and $a, b, c, d \in I_n = (n^2, (n+1)^2)$,
  $$a b = c d \implies (a = c \wedge b = d) \;\vee\; (a = d \wedge b = c).$$
  *Sharpness (`legendre_closed_interval_sidon_fails`):* On the closed interval $[n^2, (n+1)^2]$ ($n \ge 1$), Sidon fails immediately via $n^2 (n+1)^2 = (n(n+1))^2$.
- **Theorem 1.2 ($C_4$-Freeness of the Divisor Hyperbola, `legendre_hyperbola_c4_free`):** If $x_1 y_1, x_1 y_2, x_2 y_1, x_2 y_2 \in I_n$, then $x_1 = x_2 \vee y_1 = y_2$.
- **Theorem 1.3 (Exact Divisor-Hyperbola Identity, `legendre_divisor_hyperbola_nat`, `legendre_divisor_hyperbola_rat`):** For every $n \ge 1$,
  $$\sum_{m \in I_n} d(m) + d((n+1)^2) - 1 \;=\; 2(2n+1) H_n + 2 F(n), \qquad F(n) := \sum_{a=1}^n \left(\left\{\frac{n^2}{a}\right\} - \left\{\frac{(n+1)^2}{a}\right\}\right),$$
  where $H_n = \sum_{a=1}^n \frac{1}{a}$. Telescoping over $n = 1, \dots, N$ and invoking Voronoï's divisor bound further yields $\frac{1}{N}\sum_{n=1}^N F(n) = -\frac{1}{2} + O(N^{-1/3}\log N)$.

### 1.2 Hyperbola Caterpillar Forest (Girth $= \infty$) and Infinite-Order Multiplicative Independence (`LegendreConjecture/HyperbolaForest.lean`)

Define the bipartite divisor-hyperbola graph
$$\mathcal{H}_n \;:=\; \bigl\{(a, b) \in \mathbb{Z}^2 : 2 \le a \le b,\; n^2 < ab < (n+1)^2\bigr\}.$$

- **Theorem 1.4 (Hyperbola Caterpillar Forest, `hyperbola_bipartite_and_degree_le_two`, `hyperbola_right_deg_le_one`, `hyperbola_right_deg_le_two`, `hyperbola_bridge_unique`, `hyperbola_no_even_cycle`, `hyperbola_is_acyclic`):** For every $n \ge 1$:
  1. Every edge $(a, b) \in \mathcal{H}_n$ satisfies $a \in \{2, \dots, n\}$ and $b \ge n+1$ (automatic bipartition; no squares in $I_n$).
  2. Every right vertex $b \ge 2n$ has $\deg_{\mathcal{H}_n}(b) \le 1$; every $b \in [n+1, 2n-1]$ has $\deg_{\mathcal{H}_n}(b) \le 2$, and whenever $\deg_{\mathcal{H}_n}(b) = 2$ its two neighbors are **consecutive integers** $\{a, a+1\}$ with $a > n/2$.
  3. Each consecutive pair $\{a, a+1\}$ is bridged by **at most one** $b \in R$ (asymptotic count $(2\ln 2 - 1)n + O(\sqrt{n}) \approx 0.38629\,n$).
  4. Deleting degree-1 (pendant) right vertices and suppressing degree-2 right vertices embeds the remaining bridge core into the path graph $P_{n-1}$, so **$\mathcal{H}_n$ is 100% acyclic (`(hyperbolaGraph n).IsAcyclic`, girth $= \infty$)** — a forest of caterpillar trees with zero $C_{2k}$ for every $k \ge 2$.
  5. *Sharp span transition:* On $(n^2, n^2 + \Delta]$, $\mathcal{H}_n(\Delta)$ stays acyclic through $\Delta = 2n + 2$; the first $C_4$ appears at $\Delta = 2n + 3$ iff $n = d^2 + d + 1$.
- **Theorem 1.5 (Semiprime Star Forest, `semiprime_hyperbola_star_forest`):** For every $n \ge 4$, restricting to primes $p < q$ eliminates consecutive left vertices, so $\max \deg(q) \le 1$ and $\mathcal{H}_n^{\text{semi}}$ is a **disjoint union of stars** (diameter $\le 2$).
- **Theorem 1.6 (Infinite-Order Multiplicative Independence, `legendre_P2_multiplicatively_independent`, `legendre_P2_multiplicatively_independent_int`, `legendre_rough_two_thirds_multiplicatively_independent`, `legendre_rough_two_thirds_multiplicatively_independent_int`):** For every $n \ge 1$, both the prime-and-semiprime set $\mathbb{P}_2(I_n) = \{m \in I_n : \Omega(m) \le 2\}$ and the entire $n^{2/3}$-rough set $R_{n^{2/3}}(I_n) = \{m \in I_n : P^-(m) > n^{2/3}\}$ (even if $I_n$ contains a prime cube $p^3$) are **multiplicatively independent over $\mathbb{Z}$**:
  $$\prod_{m \in S} m^{c_m} = 1 \quad (c_m \in \mathbb{Z}) \implies c_m = 0 \text{ for all } m \in S.$$
  In particular, both sets are **$k$-fold multiplicative Sidon for every $k \ge 1$**. By contrast, $\Omega(m) \le 3$ loses 3-fold Sidon for the first time at $n = 211$ ($44589 \cdot 44654 \cdot 44929 = 44571 \cdot 44678 \cdot 44923$ in $I_{211}$), and full $I_n$ loses 3-fold Sidon at $n = 8$ ($65 \cdot 72 \cdot 77 = 66 \cdot 70 \cdot 78$). With $M := |I_n| = 2n$, trivial ordered triple collisions contribute exactly $6M^3 - 9M^2 + 4M = 48n^3 - 36n^2 + 8n$, while the nontrivial excess obeys heuristic/empirical Jacobian scaling $\Theta(n(\log n)^4)$ (checked up to $n = 360$) and universal sum rigidity $|(a+b+c)-(d+e+f)| \le 1$.
- **Theorem 1.7 (Adjacent-Interval Collisions & Private Primes):** On $I_n \cup I_{n+1}$, nontrivial unordered solutions to $ab = cd$ grow as $C_{\mathrm{adj}}\, n + O(\sqrt{n})$ with exact constant
  $$C_{\mathrm{adj}} = 4\ln(2+\sqrt{3}) - 2\sqrt{3} + 6\ln(\sqrt{2}+1) - 3\sqrt{2} + \frac{10}{3}\ln 3 - \frac{10}{3} \approx 3.178038.$$
  Inside $I_n$, every $m$ with $P^+(m) \ge 2n$ has a private prime factor dividing no other element of $I_n$, forcing every multiplicative relation of any order into the $2n$-smooth kernel $\Psi(I_n, 2n)$ (heuristically of Dickman size $\approx 2(1-\ln 2)n$, leaving $\approx (2\ln 2)n$ private-prime elements).

---

## 2. Empirical Discoveries & Exact Arithmetic Laws up to $n = 250{,}000$

Large-scale segmented sieving over all $n \le 250{,}000$ ($x \le 6.25 \times 10^{10}$, $2{,}624{,}708{,}019$ primes) and full factorization over $n \le 50{,}000$ ($2.5 \times 10^9$ integers) established six quantitative laws on $I_n$:

1. **Half-Poisson & Conductor-Shifted GUE Variance Law:** Sitting at the exact $\theta = \frac{1}{2}$ midpoint of the Montgomery–Soundararajan transition, every primitive character $\chi_q$ ($q = 1, 3, 4, 8$) obeys
   $$\frac{\operatorname{Var}(\sum_{p \in I_n} \chi_q(p) - \delta_{\chi,1}\operatorname{li}(I_n))}{\operatorname{li}(I_n)} \;\sim\; \frac{1}{2} - \frac{\log 2 + \gamma + \log(2\pi) - 1 - \log q}{2\log n}.$$
   At the magic conductor $q = 8$ ($\log 8 = 2.0794 \approx C_0 = 2.1082$), the $O(1/\log n)$ term cancels to $\approx -0.001$, locking $\operatorname{Var}(\chi_8)/\operatorname{li}(I_n) = 0.500 \pm 0.002$ from $n = 1{,}000$ to $250{,}000$. For Ramanujan's $\Delta$ ($a_p = \tau(p)/p^{11/2}$), $\operatorname{Var}(\sum_{p\in I_n} a_p)/\pi(I_n) \approx 0.585$ matches the degree-2 automorphic GUE prediction $1 - \frac{1}{4} - O(1/\log n)$.
2. **Scale-Invariant Square-Root Envelope:** Over all $2 \le n \le 250{,}000$,
   $$-0.94180 \;\le\; \frac{\pi(I_n) - \operatorname{li}(I_n)}{\sqrt{n}} \;\le\; +0.93315, \qquad -0.94054 \;\le\; \frac{\theta(I_n) - 2n}{2\sqrt{n}\log n} \;\le\; +0.93420,$$
   reflecting exact cancellation of $\log n$ and $2$ in the Gaussian extreme-value scale $\sqrt{2 \cdot \frac{n}{2\log n}\cdot \log n} = \sqrt{n}$.
3. **Lag-$k$ Prime Repulsion & Log-Hyperuniformity:** Adjacent Legendre intervals and Oppermann halves anti-correlate strongly: $\operatorname{Corr}(\Delta\pi(I_n), \Delta\pi(I_{n+1})) = -0.07460$ ($p = 3.3 \times 10^{-293}$), $\operatorname{Corr}(\Delta\pi(I_n^-), \Delta\pi(I_n^+)) = -0.06619$ ($p = 4.0 \times 10^{-231}$), matching the second-difference law $-\frac{(k+1)\log(k+1)-2k\log k+(k-1)\log(k-1)}{2(\log n - \log 2 - C_{\mathrm{MS}})}$ for all $k = 1, \dots, 10$. The power spectral density $S(\omega) = \frac{1}{2} + \frac{\log(\sin(\pi\omega)) + c}{2\log n}$ ($R = 0.9949$) plunges $43\times$ toward $\omega \to 1/N$ ($97\times$ below Poisson), establishing **log-hyperuniformity**.
4. **Singular-Series Dichotomy for $p \mid n$:** For $\pi(I_n)$, divisibility $p \mid n$ induces **zero** multiplicative bias (all small-$p$ $t$-statistics lie in $[-1.23, +1.97]$) because $M_p(n) = \frac{2n}{p} + O(1)$. For fixed-$n$ quadratic primes $n^2 + y^2 \in I_n$, $p \mid n$ creates an exact Hardy–Littlewood ratio $\frac{p-1}{p}$ ($p \equiv 3 \bmod 4$) vs. $\frac{p-1}{p-2}$ ($p \equiv 1 \bmod 4$) (empirical: $0.66740$ vs. $2/3$ for $p=3$; $1.33445$ vs. $4/3$ for $p=5$), explaining why 26 of all 33 exceptions — and 100% of all 12 exceptions $> 811$ (last $n = 3954$, zero exceptions on $[3955, 250{,}000]$) — are divisible by $3$.
5. **Exact Prime–Möbius Covariance Law & Unconditional Square-Exclusion Constants:**
   - Empirically $\operatorname{Cov}(\Delta\pi(I_n), M(I_n))/\operatorname{li}(I_n) = -1.0010$ (exact diagonal $-1$, zero off-diagonal), forcing composite Möbius anti-correlation $\operatorname{Cov}(\Delta\pi, M_{\mathrm{comp}})/\operatorname{li} = -(1 - \operatorname{Var}(\Delta\pi)/\operatorname{li}) \approx -0.60$.
   - Unconditionally proved by telescoping perfect-square exclusions:
     $$\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N\left(\sum_{m\in I_n}\frac{\sigma(m)}{m} - \frac{\pi^2}{3}n\right) = \frac{\pi^2}{6} - \frac{15}{\pi^2}\zeta(3) \approx -0.181973, \qquad \lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N\left(\sum_{m\in I_n}\frac{\varphi(m)}{m} - \frac{12}{\pi^2}n\right) = 0.$$
6. **4 : 2 : 1 Cramér Gap Hierarchy & Structured Primes:** Over $10 \le n \le 250{,}000$, $\max \Delta_{\max}(I_n)/(\log n)^2 = 3.1814$ (Cramér $4$), $\max g^+(n)/(\log n)^2 = 2.1665$ ($2$), $\max g^-(n)/(\log n)^2 = 1.8706$ ($2$), and $\max \min(g^+, g^-)/(\log n)^2 = 1.0583$ ($1$). Every $I_n$ ($1 \le n \le 250{,}000$) contains a squarefree-offset prime $n^2 + k$ and a prime at prime distance from its even square; twin primes occur in every $I_n$ for $123 \le n \le 250{,}000$, and Sophie Germain primes for $100 \le n \le 50{,}000$.

---

## 3. Unified 8-Wave Obstruction Map

Across 8 waves of analytic, combinatorial, spectral, algebraic, graph-theoretic, and information-theoretic attacks, we isolated the **exact mathematical barriers** blocking (A) full Legendre's Conjecture ($h = 2\sqrt{x}$) and (B) refuting the Alternative Hypothesis (AH).

### 3.1 Obstructions Blocking Full Legendre ($2\sqrt{x}$)

| Mechanism Tested | Best Proved / Sharp Threshold | Exact Structural Barrier |
|---|---|---|
| **Single-test-function RH explicit formula (`C^+(A)`)** | $\limsup \frac{p_{n+1}-p_n}{\sqrt{p_n}\log p_n} \le 0.82398$ (this repo) | CMS §4.5 dual bound $\mathcal{C}^+(A) \le \mathcal{C}^+(1) = 2$ imposes a hard method floor of $0.5\sqrt{x}\log x$ — still losing by $\log x$ to Legendre! |
| **Zero-density / Hilbert $L^2$ / Gallagher bootstrap** | Exact Gallagher constant $\kappa_2^{\mathrm{Gall}}(T) = 2T$ | $L^2$ Gallagher bound is 100% logically equivalent to the CMS $L^\infty$ bound ($0.0000$ gain); Montgomery–Vaughan Hilbert inequality is *strictly worse* ($\kappa_2^{\mathrm{MV}} = 3.039\,T$ on real zeros, $4.000\,T$ on AH) due to small zero gaps. |
| **Direct 4th moment $M_4(X, \alpha\sqrt{X}) < c_0 X^{5/2}$** | Sharp $c_0^* = \frac{8192}{3125} = 2.62144$ ($\alpha^* = 1.6$); $c_0^* = 3.99549$ with BT | For the actual Chebyshev function, the RH second-moment bound and the arithmetic upper bound $|\psi(x+h)-\psi(x)-h|\ll h$ already give $M_4\ll X^{5/2}\log^2 X$ on $X\le x\le 2X$, for $h\asymp\sqrt X$. Two logarithms and the leading constant still separate this estimate from the single-gap threshold. [Goldston–Yang, Lemma 6](https://arxiv.org/pdf/1601.06902#page=6) |
| **Hyperbola star-forest incidence & rough sieve** | Allowed composite multiplier $1.2606\times$ (trivial sieve) $\to 1.4114\times$ (Liu–Wu $D = n^{4/3}$) | **Adversarial Cofactor Barrier:** $|B_0| \sim 2\ln(1/\theta)n \ll \frac{n^{2-\theta}}{\log n}$, so no cardinality-only incidence/Turán/sum-product bound can rule out empty $I_n$. Even at full Elliott–Halberstam ($D = n^2$), the Buchstab DDE locks $U_{\mathrm{star}}(\theta; 2) \equiv L(\theta; 2)$ identically (**Selberg parity wall**). |
| **Multiplicative functions $g_\alpha(m) = S_n(m)^{-\alpha}$ & MR** | Exact variance $= \zeta(7)\operatorname{Var}(\pi)$ | $92.4\%$ of $g_3$'s mass sits on primes (zero factors $\le n$, killing Matomäki–Radziwiłł Ramaré factorization); even with the exact $L^2$ variance oracle, Chebyshev's exceptional set $|E| \le 0.7211\,n\log n$ misses pointwise Legendre ($|E| < n$) by exactly $\log n$. |
| **Algebraic, $p$-adic, elliptic, & 2D Gaussian-annulus** | $L^k$ filters $(\varphi/m)^k$, Hurwitz $H(4q-t^2)$, $\binom{n^2+2n}{2n}$, $\mathrm{lcm}(I_n)$, $x^2+Dy^2$ | $(\varphi/m)^k$ is an exact Eratosthenes sieve; Hurwitz measure *suppresses* primes ($0.506\times$–$0.560\times$); rough composites swallow $86\%+$ of $\log\mathrm{lcm}(I_n)$; 2D Gaussian-annulus lattice error **degrades** level of distribution from $x^{1/2}$ to $x^{1/3}$. |
| **Spectral divisibility, coprimality, & Boolean/entropy** | Exact perfection $\omega = \vartheta(\overline{G}) = \chi$ on $\Gamma_{\mathrm{cop}}(I_n)$; desert LP | Explicit 111-digit Quadratic Jacobsthal prime-free witness $M$ matches all global spectra, traces, Hoffman/Turán bounds, and Tier 0–3 Desert LPs ($\min |Z| = 0$). **Two-Scale CRT Chasm:** $|\Phi_n^{-1}(1)| \ge e^{(1-o(1))n}$ ($>10^{1083}$ at $n=5000$), so product-space hypercontractivity/KKL cannot distinguish the $N$-point real curve $n \mapsto (n^2 \bmod p)$. |

The fourth-moment estimate uses the arithmetic size of a prime increment. Brun–Titchmarsh bounds the contribution of primes to $\psi(x+h)-\psi(x)$ by $O(h)$ for $x\asymp X$ and $h\asymp\sqrt X$. For each exponent $j\ge2$, consecutive $j$-th powers in this range are separated by at least $2\sqrt X$, so proper prime powers contribute $O(\log^2 X)$. Write $E_h(x)=\psi(x+h)-\psi(x)-h$. The inequality $|E_h|^4\ll h^2|E_h|^2$ and the RH bound $\int_X^{2X}|E_h(x)|^2\,dx\ll Xh\log^2(4X/h)$ give the entry in the table. A construction using only constraints on zero ordinates must also respect this arithmetic estimate to yield a lower bound for the fourth moment of the actual prime measure. [Goldston–Yang, formula (6.4)](https://arxiv.org/pdf/1601.06902#page=6)

#### A necessary constant for the medium-prime sieve

Let $S_2(n)$ count prime pairs $(p,q)$ with $n^{2/3}<p\le n/2$ and $n^2<pq<(n+1)^2$. Any eventual upper bound $S_2(n)\le Cn/\log n$ requires $C\ge\log 2$. In particular, the coefficient $0.63$ in Laic's proposed proof fails for arbitrarily large $n$. [Laic, §3.2](https://doi.org/10.5281/zenodo.18470365)

To see this, write $D_N=\sum_{N\le n<2N}S_2(n)$ and, for fixed positive $a,b$ with $b\le1$, put

$$
T_N(a,b)=\sum_{\substack{aN^{2/3}<p\le bN\\p\ \mathrm{prime}}}
\left(\pi(4N^2/p)-\pi(N^2/p)\right).
$$

Each pair in this sum has $q>N^2/p\ge p$, so its product lies strictly between consecutive squares for exactly one $n\in[N,2N)$. The allowed range of $p$ for that $n$ contains $((2N)^{2/3},N/2]$ and lies inside $(N^{2/3},N]$. Thus $T_N(2^{2/3},1/2)\le D_N\le T_N(1,1)$.

The prime number theorem gives $\pi(4y)-\pi(y)=(3+o(1))y/\log y$ uniformly for $y\ge N$. Write $A=aN^{2/3}$ and $B=bN$. Applying the prime number theorem again by partial summation to the decreasing weight $1/(t\log(N^2/t))$ gives

$$
T_N(a,b)\sim 3N^2\int_A^B\frac{dt}{t\log t\log(N^2/t)}
\sim \frac{3N^2}{\log N}\int_{2/3}^1\frac{du}{u(2-u)}
=\frac{3\log 2}{2}\frac{N^2}{\log N}.
$$

Here $u=\log t/\log N$. Both bounds on $D_N$ have the same leading term. Since $\sum_{N\le n<2N} n/\log n\sim 3N^2/(2\log N)$, the ratio of the two block sums tends to $\log 2$.

For the remaining semiprimes with $p>n/2$, the Lean bound counts at most one pair per smaller prime plus one per twin-cofactor pair. Independently, the standard lower linear-sieve function vanishes for $s\le2$, which includes the parameter used for the first sieve in Laic's §2.2. A proof by this decomposition still needs a lower bound for survivors in each individual square interval. [Lean counting bound](../LegendreConjecture/HyperbolaForest.lean) · [Tao, Theorem 2](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)

#### What one empty square interval would imply

Put $X=n^2$. For every $x\in[X,X+n]$ the interval $(x,x+\sqrt{x}]$ lies inside $(n^2,(n+1)^2)$. If the square interval contained no prime, its total von Mangoldt weight would be $O(\log X\log\log X)$ by the bound on proper powers. Thus for all sufficiently large such $n$, every one of these starting points would belong to the exceptional set $\mathcal E_{1/2}(X,1/2)$ of Gafni and Tao. One exception to Legendre would give an exceptional set of measure at least $\sqrt X$. [Prime-power bound](../LegendreConjecture/PrimePowers.lean) · [Gafni and Tao, Definition 1.1](https://arxiv.org/html/2505.24017v1#S1.Thmdefinition1)

At $\theta=\sigma=1/2$, their values $A(1/2)=2$ and $A^*(1/2)=6$ give $\mu_{2,1/2}(1/2)=\mu_{4,1/2}(1/2)=1/2$. This $\sigma$ is included in the supremum of Theorem 1.3. A strict exponent saving below $1/2$ would exclude all sufficiently large empty square intervals. The upper-bound formula itself cannot deliver that saving, even with improved estimates for zeros to the right of the critical line. [Gafni and Tao, Theorem 1.3](https://arxiv.org/html/2505.24017v1#S1.Thmtheorem3)

An exact repetition of the divisibility pattern also cannot produce a second nearby starting square. Take any positive modulus $P$ such that every integer in $(n^2,(n+1)^2)$ shares a prime factor with $P$. For $n\ge817$, Lean proves $P>4n^2$. All squares $k^2$ with $0\le k\le2n$ are therefore distinct modulo $P$. Distinct patterns of divisors at other bases remain possible. [Covering-modulus bound](../LegendreConjecture/IntervalSieve.lean)

Allowing some offsets to survive also has a quantitative cost. Fix $C>0$ and let $P\le n^C$ be squarefree with $k$ prime factors. The $j$th factor is at least $j+1$, so $P\ge(k+1)!$ and $\prod_{p\mid P}(1-1/p)\ge1/(k+1)$. The factorial bound gives $k=o(\log n)$ uniformly in $P$. Inclusion–exclusion therefore leaves at least $2n/(k+1)-2^k$ offsets coprime to $P$, whose ratio to $n/\log n$ tends uniformly to infinity. These offsets require arithmetic information beyond divisibility by primes in $P$ before they can be counted as composite. [Finite inclusion–exclusion bound](../LegendreConjecture/IntervalSieve.lean)

### 3.2 Obstructions Blocking a Refutation of the Alternative Hypothesis (AH)

1. **Exact ACUE = CUE Quadrature Wall ($\theta = 1$, $\Lambda = \sum |\alpha_j| = 2$):** Across the entire Rudnick–Sarnak region $\sum_{j=1}^k |\alpha_j| < 2$, the AH determinantal point process agrees **identically** with GUE on every $k$-point correlation; for holomorphic mollifiers of length $Y = T^\theta$, $\mathbb{E}_{\mathrm{ACUE}}[|P_N^k M_L^r|^2] \equiv \mathbb{E}_{\mathrm{CUE}}[|P_N^k M_L^r|^2]$ whenever $r\theta \le 1 - k/N$. Conrey's $\theta = \frac{4}{7}$ breaks the off-diagonal $2\theta = 1$ wall via Deshouillers–Iwaniec Kloosterman sums, **not** the spectral $\alpha = \theta = 1$ wall.
2. **Exact $r\theta = 1$ Conservation Law for Multi-Power Moments $\int |\zeta|^{2k}|M_Y|^{2r}\,dt$:** Raising $M_Y$ to power $2r$ cuts the ACUE break threshold to $\theta = 1/r$, but simultaneously cuts every analytic ceiling in half ($X = Y^r = T^{r\theta}$): Pascadi (Nov 2026) gives $r\theta < \frac{207}{389}$, Conrey/PRZZ/Hooley $R^*$ give $r\theta < \frac{4}{7}$, BCR Conjecture 1 stops at $r\theta < 1$, Full GRH gives zero power saving past $r\theta = \frac{1}{2}$, and the Dirac spike $a_d = d^{it_0}$ **falsifies** the general-coefficient asymptotic for every $r\theta > 1$.
3. **Archimedean Phase-Locking Obstruction in CGG $\sum_\gamma |\zeta'(\rho) M_Y(\rho)|^2$:** Taking $x_a = a^{it_0}, c_m = m^{it_0}$ (and their $y$-smooth restrictions, which are completely multiplicative with $|x_a| = |c_m| = 1$ on $y$-smooth integers) locks stationary phase at $mna/b = cT$, forcing off-diagonal error $\asymp B T^{1/2} = T^{1/2+\vartheta} \gg T$ for all $\vartheta > \frac{1}{2}$ — blocking black-box arbitrary-coefficient or smooth-support Type-II bounds (Bettin–Chandee, Large Sieve, and Full GRH) from crossing $Y = T^{1/2}$ (while ACUE does not break until $Y = T^1$).
4. **Five-Layer Barrier in $R_3$ ($p_1 p_2 - p_3 = h$) and $R_4$ ($p_1 p_2 p_3 - p_4 = h$) Beyond $\Lambda = 2$:** Even under Full GRH, asymmetric AP splits hit the Selberg parity barrier on $\Lambda(p_3)\Lambda(qp_3 - h)$, dropping $\Lambda$ kills the $-\log H$ singular-series signal, the circle-method minor/resonant arcs carry a massive negative main term $-\frac{1}{2}\widetilde{W_3}(0)X\log X$ (larger than the signal and of opposite sign), Vaughan Type-II hits $X = T^{1+\delta} > T$, and non-particle-hole-symmetric AH processes can fake $K_3^{\mathrm{all}}$ at symmetric non-twin points.

**Synthesis:** Breaking through either barrier — proving Legendre's Conjecture or refuting AH — requires genuinely new arithmetic input beyond current RH/GRH black-box technology: specifically, either (i) **Farmer-type simultaneous Möbius–Kloosterman cancellation** past $\theta = 1$ (crossing $\sum|\alpha_j| = 2$ and breaking the $\alpha = 2$ AH spike in $M_4$), or (ii) **$\approx 37\%$ Type-II parity-barrier cancellation** on the acyclic hyperbola star-forest incidence sum $\sum_{n^\theta < p \le n} |R_{p-1}(J_p)|$.
