module

public import LegendreConjecture.HurwitzLagReciprocity
public import LegendreConjecture.BilinearSieveCovariance
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

/-!
# Farey Spectral Sieve Optimization, Smoothed Block Cumulants,
# Discrete Epanechnikov Kernel Inversion, and Jordan-Totient Gram Theory

This module builds on `LegendreConjecture.HurwitzLagReciprocity` and
`LegendreConjecture.BilinearSieveCovariance` to formalize:
1. **All-Denominator Dirichlet Factorization & Universal `4 ∣ q` Spectral Vanishing:**
   Normalized quadratic-residue Fourier coefficients `quadFracFourier (q * m) (m * a)` factor
   through the `q`-fiber conditional expectation `condExpFracSq q m` and decompose over odd
   squarefree divisors `e ∣ m` into real-valued Farey-character mode factors `fareyCharMode q a e`
   (for both odd and even squarefree cofactors `m` coprime to `q`). Whenever `4 ∣ q`, `Odd m`,
   and `Nat.Coprime a q`, both `quadFracFourier (q * m) (m * a)` and `fareyCharMode q a e` vanish
   identically by the half-period involution `u ↦ u + q / 2`.
2. **Universal Smoothed Block Variance & Indestructible Class-Number Floor:**
   For any block kernel `w : Fin K → ℝ` with mass `S₀ = ∑ j, w j`, first/second moments `M₁, M₂`,
   and boundary difference `δ = kernelDiff w`, Abel summation expresses the smoothed discrepancy
   as `∑ i, δ i * fracSq d (n + i)` and its periodic variance as
   `-(1 / 2) ∑_{i, j} δ i * δ j * windowVar d |i - j|`. For every odd squarefree `d ≥ 3` with
   `2 * K^2 < d` and `Nat.Coprime d (K!)`, the coefficient of `H_sum(d) / d^2` is identically
   `4 * S₀^2` — indestructible by linear smoothing — and for `d > (K^2 - 1)^2` the full cumulant
   expansion isolates `(1 / 12) ‖δ‖₂²` and `4 (S₀ M₂ - M₁^2) / d^2`.
3. **Discrete Epanechnikov Global Optimality & Regime-III Kernel Inversion:**
   Over all normalized kernels `w : Fin K → ℝ` (`∑ w = 1`, `K ≥ 1`), the boundary energy
   `(1 / 12) ‖Δ w‖₂²` is uniquely minimized by the discrete Epanechnikov kernel
   `epanWeight K j = 6 (j + 1) (K - j) / (K (K + 1) (K + 2))` with exact value
   `1 / (K (K + 1) (K + 2))` (beating Boxcar by `(K + 1)(K + 2) / (6 K)`). Conversely, `‖w‖₂²`
   is uniquely minimized by Boxcar (`1 / K`), while Epanechnikov attains
   `6 (K^2 + 2 K + 2) / (5 K (K + 1) (K + 2))`, strictly worse by the exact ratio tending to
   `6 / 5`. In Regime III (`K (2 n + K) ≤ d`), the pointwise multiple count satisfies exact
   orthogonality `(∑ w_j M_d(n + j))² = ∑ w_j² M_d(n + j)`.
4. **Principal Jordan-Totient Gram Kernel `Σ_prin` — Spectral Sum-of-Squares & PSD:**
   Jordan's second totient `J₂(g) = #{(a, b) ∈ [0, g)² : gcd(a, b, g) = 1}` satisfies
   `∑_{q ∣ g} J₂(q) = g²`, Möbius inversion, multiplicativity, and the Euler product
   `g² ∏_{p ∣ g} (1 - p⁻²)`. The principal Gram kernel
   `prinGram d₁ d₂ = (gcd(d₁, d₂)² - 1) / (6 d₁ d₂)` vanishes on coprime pairs, admits an exact
   sum-of-squares diagonalization weighted by `J₂(q)`, and is positive semidefinite.
5. **Exact Charnes–Cooper Convex-QP Bijection & Strict Feasibility:**
   For any finite sifting product `P ≥ 1` and sieve level `D`, every feasible homogenized point
   automatically satisfies `x 1 ≥ ∏_{p ∣ P} (1 - 1 / p)⁻¹` (strictly `> 1` for `P ≥ 2`), giving
   an exact `Equiv` between positive-main-term lower-bound sieves and homogenized convex-QP
   feasible points that transforms maximizing `G(λ) / √Q(λ)` equivalently into minimizing `Q(x)`.
-/

@[expose] public section

namespace LegendreConjecture.FareyKernelInversionSieve

open Finset LegendreConjecture.SieveHyperuniformity LegendreConjecture.HurwitzLagReciprocity
  LegendreConjecture.BilinearSieveCovariance
open scoped ArithmeticFunction.Moebius NumberTheorySymbols

/-! ### Section 1: All-Denominator Dirichlet Factorization & Universal `4 ∣ q` Vanishing -/

/-- Normalized quadratic-residue fractional-part Fourier coefficient
`(1 / d) * dftFracSq d h = (1 / d) ∑_{n=0}^{d-1} ({n² / d}) e(-h n / d)`. -/
noncomputable def quadFracFourier (d : ℕ) (h : ℤ) : ℂ :=
  dftFracSq d h / (d : ℂ)

/-- The Farey-character mode factor `Φ_{q, a}(e)`:
`Φ_{q, a}(1) = quadFracFourier q a`, and for `e ≠ 1`,
`Φ_{q, a}(e) = (χ_e(q) / q) ∑_{u=0}^{q-1} e(-a u / q) ∑_{j < c_{q,e}(u)} χ_e(j)`
with `c_{q,e}(u) = (q⁻¹ (u² mod q)) mod e`. -/
noncomputable def fareyCharMode (q a e : ℕ) : ℂ :=
  if e = 1 then quadFracFourier q a
  else
    ((jacobiSym (q : ℤ) e : ℝ) : ℂ) / (q : ℂ) *
      ∑ u ∈ range q,
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) *
          (∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
            ((jacobiSym (j : ℤ) e : ℝ) : ℂ))

private lemma sum_range_fibers' {A : Type*} [AddCommMonoid A] (g a : ℕ) (f : ℕ → A) :
    ∑ n ∈ range (g * a), f n = ∑ u ∈ range g, ∑ t ∈ range a, f (u + g * t) := by
  rw [Nat.mul_comm g a]
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [sum_comm, ← Fintype.sum_prod_type (fun x : Fin a × Fin g ↦ f (x.2 + g * x.1))]
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm

private lemma sum_range_zmod' {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) : ∑ n ∈ range N, f n = ∑ n : ZMod N, f n.val := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N => exact (Fin.sum_univ_eq_sum_range f (N + 1)).symm

private lemma exp_neg_two_pi_i_nat (k : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]
  refine ⟨-(k : ℤ), ?_⟩
  push_cast
  ring

private lemma exp_neg_pi_i_odd {a : ℕ} (ha : Odd a) :
    Complex.exp (-(Real.pi * Complex.I * (a : ℂ))) = -1 := by
  obtain ⟨k, rfl⟩ := ha
  have h1 : -(Real.pi * Complex.I * ((2 * k + 1 : ℕ) : ℂ)) =
      -(Real.pi * Complex.I) + (((-(k : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

private lemma sum_exp_half_period_zero {q a : ℕ} (hq4 : 4 ∣ q) (ha : Odd a)
    (g : ℕ → ℂ) (hg : ∀ u, g (u + q / 2) = g u) :
    ∑ u ∈ range q, g u *
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) = 0 := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  obtain ⟨m, rfl⟩ := hq4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  have hsplit : 4 * m = 2 * m + 2 * m := by omega
  have hmC : ((4 * m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq0
  rw [hsplit, sum_range_add, ← sum_add_distrib]
  apply sum_eq_zero
  intro u _
  have hgu : g (2 * m + u) = g u := by
    rw [add_comm, ← hhalf]
    exact hg u
  have hexp :
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * ((2 * m + u : ℕ) : ℂ) /
        ((4 * m : ℕ) : ℂ)) =
      -Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / ((4 * m : ℕ) : ℂ)) := by
    have hsplit_arg :
        -2 * Real.pi * Complex.I * (a : ℂ) * ((2 * m + u : ℕ) : ℂ) / ((4 * m : ℕ) : ℂ) =
        -(Real.pi * Complex.I * (a : ℂ)) +
          -2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / ((4 * m : ℕ) : ℂ) := by
      have hm0 : (m : ℂ) ≠ 0 := by
        intro h
        apply hq0
        have : m = 0 := by exact_mod_cast h
        omega
      push_cast
      field_simp [hm0]
      ring
    rw [hsplit_arg, Complex.exp_add, exp_neg_pi_i_odd ha, neg_one_mul]
  rw [← hsplit, hgu, hexp]
  ring

private lemma sq_add_half_mod_of_four_dvd {d : ℕ} (hd4 : 4 ∣ d) (n : ℕ) :
    (n + d / 2) ^ 2 % d = n ^ 2 % d := by
  obtain ⟨m, rfl⟩ := hd4
  have hhalf : 4 * m / 2 = 2 * m := by omega
  rw [hhalf]
  have heq : (n + 2 * m) ^ 2 = n ^ 2 + (4 * m) * (n + m) := by ring
  rw [heq, Nat.add_mul_mod_self_left]

/-- **Universal `4 ∣ d` Vanishing of the DFT `dftFracSq`:**
Whenever `4 ∣ d` and `ξ` is odd, `dftFracSq d ξ = 0` by the half-period involution
`n ↦ n + d / 2`. -/
theorem dftFracSq_four_dvd_eq_zero {d ξ : ℕ} (hd4 : 4 ∣ d) (hξ : Odd ξ) :
    dftFracSq d ξ = 0 := by
  unfold dftFracSq
  simp only [Int.cast_natCast]
  apply sum_exp_half_period_zero hd4 hξ
  intro n
  unfold fracSq
  rw [sq_add_half_mod_of_four_dvd hd4 n]

/-- **Universal `4 ∣ q` Spectral Vanishing (Theorem 1(b)):**
Whenever `4 ∣ q`, `Odd m`, and `Nat.Coprime a q`, the normalized Fourier coefficient
`quadFracFourier (q * m) (m * a)` vanishes identically. -/
theorem quadFracFourier_four_dvd_eq_zero {q m a : ℕ} (hq4 : 4 ∣ q) (hm : Odd m)
    (ha : Nat.Coprime a q) :
    quadFracFourier (q * m) (m * a : ℕ) = 0 := by
  have ha_odd : Odd a := Nat.coprime_two_right.mp (ha.coprime_dvd_right (dvd_trans (by decide) hq4))
  have h4qm : 4 ∣ q * m := dvd_mul_of_dvd_left hq4 m
  unfold quadFracFourier
  rw [dftFracSq_four_dvd_eq_zero h4qm (hm.mul ha_odd), zero_div]

/-- **Universal `4 ∣ q` Vanishing of Farey-Character Modes:**
Whenever `4 ∣ q` and `Nat.Coprime a q`, `fareyCharMode q a e = 0` for every `e : ℕ`. -/
theorem fareyCharMode_four_dvd_eq_zero {q a e : ℕ} (hq4 : 4 ∣ q) (ha : Nat.Coprime a q) :
    fareyCharMode q a e = 0 := by
  have ha_odd : Odd a := Nat.coprime_two_right.mp (ha.coprime_dvd_right (dvd_trans (by decide) hq4))
  unfold fareyCharMode
  split_ifs with he
  · unfold quadFracFourier
    rw [dftFracSq_four_dvd_eq_zero hq4 ha_odd, zero_div]
  · have hsum :
        ∑ u ∈ range q,
          (∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
            ((jacobiSym (j : ℤ) e : ℝ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) = 0 := by
      apply sum_exp_half_period_zero hq4 ha_odd
      intro u
      rw [sq_add_half_mod_of_four_dvd hq4 u]
    have hcomm :
        ∑ u ∈ range q,
          Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) *
            (∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
              ((jacobiSym (j : ℤ) e : ℝ) : ℂ)) = 0 := by
      simpa only [mul_comm] using hsum
    rw [hcomm, mul_zero]

/-- **CRT Fiber Reduction:**
For every `q ≥ 1`, `m ≥ 1`, and `a : ℕ`, `quadFracFourier (q * m) (m * a)` equals the
`q`-point DFT of the conditional expectation `condExpFracSq q m`. -/
theorem quadFracFourier_crt_fiber {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (a : ℕ) :
    quadFracFourier (q * m) (m * a : ℕ) =
      (∑ u ∈ range q, (condExpFracSq q m u : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ))) / (q : ℂ) := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold quadFracFourier dftFracSq condExpFracSq
  rw [sum_range_fibers' q m]
  have hinner (u : ℕ) :
      ∑ t ∈ range m, (fracSq (q * m) (u + q * t) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) *
          ((u + q * t : ℕ) : ℂ) / ((q * m : ℕ) : ℂ)) =
      (∑ t ∈ range m, (fracSq (q * m) (u + q * t) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro t _
    congr 1
    have harg :
        -2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * ((u + q * t : ℕ) : ℂ) /
          ((q * m : ℕ) : ℂ) =
        -2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ) +
          -2 * Real.pi * Complex.I * ((a * t : ℕ) : ℂ) := by
      push_cast
      field_simp [hqC, hmC]
      ring
    rw [harg, Complex.exp_add, exp_neg_two_pi_i_nat (a * t), mul_one]
  simp_rw [hinner, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    div_mul_eq_mul_div, ← sum_div, Nat.cast_mul]
  field_simp [hqC, hmC]

private lemma sum_exp_coprime_eq_zero {q a : ℕ} (hq : 2 ≤ q) (ha : Nat.Coprime a q) :
    ∑ u ∈ range q,
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) = 0 := by
  let z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ))
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hzpow : z ^ q = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : (q : ℂ) * (-2 * Real.pi * Complex.I * (a : ℂ) / (q : ℂ)) =
        -2 * Real.pi * Complex.I * (a : ℂ) := by
      field_simp [hqC]
    rw [harg]
    exact exp_neg_two_pi_i_nat a
  have hzne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    have hdiv : -(a : ℂ) / (q : ℂ) = (k : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hk
    have haq : -(a : ℂ) = (k : ℂ) * (q : ℂ) := (div_eq_iff hqC).mp hdiv
    have haqZ : -(a : ℤ) = k * (q : ℤ) := by exact_mod_cast haq
    have hqdvd : q ∣ a := Int.natCast_dvd_natCast.mp (dvd_neg.mp ⟨k, by linarith⟩)
    have hq1 : q ∣ 1 := ha.gcd_eq_one ▸ Nat.dvd_gcd hqdvd (dvd_refl q)
    exact absurd (Nat.le_of_dvd (by decide) hq1) (by omega)
  have hterm (u : ℕ) :
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) = z ^ u := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hgeom := geom_sum_mul z q
  rw [hzpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzne)

private lemma sum_range_crt' {A : Type*} [CommSemiring A] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (f h' : ℕ → A) :
    ∑ t ∈ range (a * b), f (t % a) * h' (t % b) =
      (∑ x ∈ range a, f x) * ∑ y ∈ range b, h' y := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero ha.ne' hb.ne'⟩
  rw [sum_range_zmod', sum_range_zmod', sum_range_zmod', sum_mul_sum,
    ← Fintype.sum_prod_type (fun x : ZMod a × ZMod b ↦ f x.1.val * h' x.2.val)]
  let e := ZMod.chineseRemainder h
  refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
  have h₁ : (e z).1.val = z.val % a := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact ZMod.val_natCast _ _
  have h₂ : (e z).2.val = z.val % b := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact ZMod.val_natCast _ _
  change _ = f (e z).1.val * h' (e z).2.val
  rw [h₁, h₂]

private lemma sum_jacobi_prime_zero' {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∑ r ∈ range p, jacobiSym (r : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
  rw [sum_range_zmod']
  have hcast : ∀ x : ZMod p, jacobiSym (x.val : ℤ) p = quadraticChar (ZMod p) x := by
    intro x
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp
  simp_rw [hcast]
  exact quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp2)

private lemma jacobi_mod_congr' {e x y : ℕ} (h : x ≡ y [MOD e]) :
    jacobiSym (x : ℤ) e = jacobiSym (y : ℤ) e := by
  apply jacobiSym.mod_left'
  unfold Nat.ModEq at h
  exact_mod_cast h

private lemma sum_jacobi_zero' {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e) :
    ∑ r ∈ range e, (jacobiSym (r : ℤ) e : ℝ) = 0 := by
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have hop := ho.of_dvd_nat (dvd_mul_right p m)
  have hom := ho.of_dvd_nat (dvd_mul_left m p)
  have hcop := hp.coprime_iff_not_dvd.mpr fun h ↦
    hp.not_isUnit (hs p (mul_dvd_mul_left p h))
  have h₀ : ∑ r ∈ range p, (jacobiSym (r : ℤ) p : ℝ) = 0 := by
    exact_mod_cast sum_jacobi_prime_zero' hp hop
  calc
    _ = ∑ r ∈ range (p * m), (jacobiSym ((r % p : ℕ) : ℤ) p : ℝ) *
        (jacobiSym ((r % m : ℕ) : ℤ) m : ℝ) := by
      apply sum_congr rfl
      intro r _
      rw [jacobiSym.mul_right' _ hp.ne_zero hom.pos.ne', Int.cast_mul,
        jacobi_mod_congr' (Nat.mod_modEq r p), jacobi_mod_congr' (Nat.mod_modEq r m)]
    _ = _ := by
      rw [sum_range_crt' hp.pos hom.pos hcop (fun r ↦ (jacobiSym (r : ℤ) p : ℝ))
        (fun r ↦ (jacobiSym (r : ℤ) m : ℝ)), h₀, zero_mul]

private lemma jacobi_prefix_mod' {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e)
    (k : ℕ) :
    ∑ j ∈ range k, (jacobiSym (j : ℤ) e : ℝ) =
      ∑ j ∈ range (k % e), (jacobiSym (j : ℤ) e : ℝ) := by
  let f (n : ℕ) := (jacobiSym (n : ℤ) e : ℝ)
  let t := k / e
  have hper (j r : ℕ) : f (j + e * r) = f j := by
    dsimp only [f]
    rw [jacobi_mod_congr' (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl j))]
  have hperiod : ∑ j ∈ range (e * t), f j = 0 := by
    rw [sum_range_fibers']
    simp_rw [hper, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    rw [show (∑ j ∈ range e, f j) = 0 from sum_jacobi_zero' he ho hs, mul_zero]
  change ∑ j ∈ range k, f j = ∑ j ∈ range (k % e), f j
  conv_lhs => rw [← Nat.div_add_mod k e, sum_range_add, hperiod, zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [Nat.add_comm (e * t), hper]

private lemma zmod_inv_mul_val_mod {q m e x : ℕ} (hm : 0 < m) (hcop : q.Coprime m)
    (hed : e ∣ m) :
    (((q : ZMod m)⁻¹ * (x : ZMod m)).val) % e = ((q : ZMod e)⁻¹ * (x : ZMod e)).val := by
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hm
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero e := ⟨he_pos.ne'⟩
  set v := ((q : ZMod m)⁻¹ * (x : ZMod m)).val
  have hqm : (q : ZMod m) * (v : ZMod m) = (x : ZMod m) := by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, ZMod.coe_mul_inv_eq_one q hcop, one_mul]
  have hcast := congrArg (ZMod.castHom hed (ZMod e)) hqm
  simp only [map_mul, map_natCast] at hcast
  have hcop_e : q.Coprime e := hcop.coprime_dvd_right hed
  have hqe : (v : ZMod e) = (q : ZMod e)⁻¹ * (x : ZMod e) := by
    calc
      (v : ZMod e) = ((q : ZMod e)⁻¹ * (q : ZMod e)) * (v : ZMod e) := by
        rw [mul_comm (q : ZMod e)⁻¹, ZMod.coe_mul_inv_eq_one q hcop_e, one_mul]
      _ = (q : ZMod e)⁻¹ * ((q : ZMod e) * (v : ZMod e)) := by ring
      _ = (q : ZMod e)⁻¹ * (x : ZMod e) := by rw [hcast]
  have hval := congrArg ZMod.val hqe
  simpa [ZMod.val_natCast] using hval

/-- **All-Denominator Dirichlet Factorization (Theorem 1(a), odd squarefree cofactor):**
For every `q ≥ 2`, `Nat.Coprime a q`, and odd squarefree `m` coprime to `q`,
`quadFracFourier (q * m) (m * a) = (1 / m) ∑_{e ∣ m} fareyCharMode q a e`. -/
theorem quadFracFourier_odd_squarefree_factorization {q m a : ℕ}
    (hq : 2 ≤ q) (ha : Nat.Coprime a q) (hcop : Nat.Coprime q m)
    (hm_odd : Odd m) (hm_sf : Squarefree m) :
    quadFracFourier (q * m) (m * a : ℕ) =
      (∑ e ∈ m.divisors, fareyCharMode q a e) / (m : ℂ) := by
  have hqpos : 0 < q := by omega
  have hmpos : 0 < m := hm_odd.pos
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
  rw [quadFracFourier_crt_fiber hqpos hmpos a]
  have hsub0 :
      ∑ u ∈ range q, (condExpFracSq q m u : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) =
      ∑ u ∈ range q, ((condExpFracSq q m u - condExpFracSq q m 0 : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
    simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum,
      sum_exp_coprime_eq_zero hq ha, mul_zero, sub_zero]
  rw [hsub0]
  have hcrt (u : ℕ) :
      ((condExpFracSq q m u - condExpFracSq q m 0 : ℝ) : ℂ) =
        ((fracSq q u : ℂ) +
          ∑ e ∈ m.divisors.erase 1,
            ((jacobiSym (q : ℤ) e : ℝ) : ℂ) *
              ∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
                ((jacobiSym (j : ℤ) e : ℝ) : ℂ)) / (m : ℂ) := by
    have h := condExpFracSq_odd_squarefree_crt hqpos hcop hm_odd hm_sf u
    dsimp only at h
    have hdiv_real :
        ∑ e ∈ m.divisors.erase 1, (jacobiSym (q : ℤ) e : ℝ) *
          ∑ j ∈ range (((q : ZMod m)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod m)).val),
            (jacobiSym (j : ℤ) e : ℝ) =
        ∑ e ∈ m.divisors.erase 1, (jacobiSym (q : ℤ) e : ℝ) *
          ∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
            (jacobiSym (j : ℤ) e : ℝ) := by
      apply sum_congr rfl
      intro e he
      have hed := Nat.dvd_of_mem_divisors (mem_erase.mp he).2
      have hne := (mem_erase.mp he).1
      have hoe := hm_odd.of_dvd_nat hed
      have he1 : 1 < e := by have := hoe.pos; omega
      rw [jacobi_prefix_mod' he1 hoe (hm_sf.squarefree_of_dvd hed),
        zmod_inv_mul_val_mod hmpos hcop hed]
    rw [hdiv_real] at h
    rw [h]
    unfold fracSq
    simp only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
      Complex.ofReal_natCast]
    field_simp [hqC, hmC]
  simp_rw [hcrt, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib]
  have h1 :
      (∑ u ∈ range q, (fracSq q u : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ))) / (q : ℂ) =
      fareyCharMode q a 1 := by
    simp [fareyCharMode, quadFracFourier, dftFracSq]
  have h2 :
      (∑ u ∈ range q,
        (∑ e ∈ m.divisors.erase 1, ((jacobiSym (q : ℤ) e : ℝ) : ℂ) *
          ∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
            ((jacobiSym (j : ℤ) e : ℝ) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ))) / (q : ℂ) =
      ∑ e ∈ m.divisors.erase 1, fareyCharMode q a e := by
    simp_rw [sum_mul]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro e he
    have hne : e ≠ 1 := (mem_erase.mp he).1
    unfold fareyCharMode
    rw [ite_eq_right hne, div_mul_eq_mul_div, mul_sum]
    congr 1
    apply sum_congr rfl
    intro u _
    ring
  rw [div_right_comm, add_div, h1, h2, ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr hmpos.ne')]

private lemma fracSq_double' {d : ℕ} (h : Odd d) (n : ℕ) :
    fracSq (2 * d) n + fracSq (2 * d) (n + d) = fracSq d n + 1 / 2 := by
  have hd : 0 < d := h.pos
  let x := n ^ 2 % (2 * d)
  let y := (n + d) ^ 2 % (2 * d)
  let r := n ^ 2 % d
  have hxd : x % d = r := Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)
  have hyd : y % d = r := by
    change ((n + d) ^ 2 % (2 * d)) % d = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)]
    exact ((Nat.modEq_add_modulus_iff).mpr (Nat.ModEq.refl n)).symm.pow 2
  have hsq2 (k : ℕ) : k ^ 2 % 2 = k % 2 := by
    rw [pow_two, Nat.mul_mod]
    have hk : k % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (k % 2) <;> decide
  have hx2 : x % 2 = n % 2 := by
    change (n ^ 2 % (2 * d)) % 2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d), hsq2]
  have hy2 : y % 2 = (n + d) % 2 := by
    change ((n + d) ^ 2 % (2 * d)) % 2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d), hsq2]
  have hxy : x ≠ y := by
    have hh := Nat.odd_iff.mp h
    omega
  have hx : x < 2 * d := Nat.mod_lt _ (by omega)
  have hy : y < 2 * d := Nat.mod_lt _ (by omega)
  have hcases (z : ℕ) (hz : z < 2 * d) : z = z % d ∨ z = z % d + d := by
    by_cases hz' : z < d
    · exact Or.inl (Nat.mod_eq_of_lt hz').symm
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ z), Nat.mod_eq_of_lt (by omega : z - d < d)]
      exact Or.inr (by omega)
  have hs : x + y = 2 * r + d := by
    obtain h₁ | h₁ := hcases x hx <;> obtain h₂ | h₂ := hcases y hy <;> omega
  have hsR : (x : ℝ) + y = 2 * (r : ℝ) + d := by exact_mod_cast hs
  have hdR : (d : ℝ) ≠ 0 := by positivity
  change (x : ℝ) / ↑(2 * d) + (y : ℝ) / ↑(2 * d) = (r : ℝ) / d + 1 / 2
  push_cast
  field_simp
  linarith

/-- **All-Denominator Dirichlet Factorization (Theorem 1(a), even squarefree cofactor):**
For odd `q ≥ 3`, `Nat.Coprime a q`, and odd squarefree `m` coprime to `q`, doubling the cofactor
halves `quadFracFourier`, yielding `(1 / (2 m)) ∑_{e ∣ m} fareyCharMode q a e`. -/
theorem quadFracFourier_even_squarefree_factorization {q m a : ℕ}
    (hq : 2 ≤ q) (hq_odd : Odd q) (ha : Nat.Coprime a q) (hcop : Nat.Coprime q m)
    (hm_odd : Odd m) (hm_sf : Squarefree m) :
    quadFracFourier (q * (2 * m)) ((2 * m) * a : ℕ) =
      (∑ e ∈ m.divisors, fareyCharMode q a e) / ((2 * m : ℕ) : ℂ) := by
  let d := q * m
  have hd_odd : Odd d := hq_odd.mul hm_odd
  have hd_pos : 0 < d := hd_odd.pos
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hqm_eq : q * (2 * m) = 2 * d := by dsimp [d]; ring
  have hma_eq : (2 * m) * a = 2 * (m * a) := by ring
  have hhalf_dft : dftFracSq (2 * d) (2 * (m * a) : ℕ) = dftFracSq d (m * a : ℕ) := by
    unfold dftFracSq
    rw [show 2 * d = d + d by ring, sum_range_add, ← sum_add_distrib]
    have hphase (n : ℕ) :
        Complex.exp (-2 * Real.pi * Complex.I * (((2 * (m * a) : ℕ) : ℤ) : ℂ) *
          ((d + n : ℕ) : ℂ) / ((d + d : ℕ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) / (d : ℂ)) := by
      have harg :
          -2 * Real.pi * Complex.I * (((2 * (m * a) : ℕ) : ℤ) : ℂ) *
            ((d + n : ℕ) : ℂ) / ((d + d : ℕ) : ℂ) =
          -2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) / (d : ℂ) +
            -2 * Real.pi * Complex.I * ((m * a : ℕ) : ℂ) := by
        push_cast
        field_simp [hdC]
        ring
      rw [harg, Complex.exp_add, exp_neg_two_pi_i_nat (m * a), mul_one]
    have hphase0 (n : ℕ) :
        Complex.exp (-2 * Real.pi * Complex.I * (((2 * (m * a) : ℕ) : ℤ) : ℂ) *
          (n : ℂ) / ((d + d : ℕ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) / (d : ℂ)) := by
      congr 1
      push_cast
      field_simp [hdC]
      ring
    have hcomb (n : ℕ) :
        (fracSq (d + d) n : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((2 * (m * a) : ℕ) : ℤ) : ℂ) *
            (n : ℂ) / ((d + d : ℕ) : ℂ)) +
        (fracSq (d + d) (d + n) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((2 * (m * a) : ℕ) : ℤ) : ℂ) *
            ((d + n : ℕ) : ℂ) / ((d + d : ℕ) : ℂ)) =
        ((fracSq d n : ℂ) + (1 / 2 : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) / (d : ℂ)) := by
      rw [hphase0, hphase, ← add_mul]
      congr 1
      have hdbl := fracSq_double' hd_odd n
      rw [show 2 * d = d + d by ring, add_comm n d] at hdbl
      have hdblC := congrArg Complex.ofReal hdbl
      simpa only [Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] using hdblC
    simp_rw [hcomb, add_mul, sum_add_distrib]
    have hzero :
        ∑ n ∈ range d, (1 / 2 : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) / (d : ℂ)) =
        0 := by
      rw [← mul_sum]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm_odd.pos.ne'
      have hfib :
          ∑ n ∈ range (q * m),
            Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * (n : ℂ) /
              ((q * m : ℕ) : ℂ)) =
          (m : ℂ) * ∑ u ∈ range q,
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
        rw [sum_range_fibers' q m, mul_sum]
        apply sum_congr rfl
        intro u _
        have hconst (t : ℕ) :
            Complex.exp (-2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) *
              ((u + q * t : ℕ) : ℂ) / ((q * m : ℕ) : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
          have harg :
              -2 * Real.pi * Complex.I * (((m * a : ℕ) : ℤ) : ℂ) * ((u + q * t : ℕ) : ℂ) /
                ((q * m : ℕ) : ℂ) =
              -2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ) +
                -2 * Real.pi * Complex.I * ((a * t : ℕ) : ℂ) := by
            push_cast
            field_simp [hqC, hmC]
            ring
          rw [harg, Complex.exp_add, exp_neg_two_pi_i_nat (a * t), mul_one]
        simp_rw [hconst, sum_const, card_range, nsmul_eq_mul]
      change (1 / 2 : ℂ) * ∑ n ∈ range (q * m), _ = 0
      rw [hfib, sum_exp_coprime_eq_zero hq ha, mul_zero, mul_zero]
    rw [hzero, add_zero]
  have hrel : quadFracFourier (q * (2 * m)) ((2 * m) * a : ℕ) =
      quadFracFourier (q * m) (m * a : ℕ) / 2 := by
    unfold quadFracFourier
    rw [hqm_eq, hma_eq, hhalf_dft]
    push_cast [d]
    ring
  rw [hrel, quadFracFourier_odd_squarefree_factorization hq ha hcop hm_odd hm_sf]
  push_cast
  ring

private lemma sum_real_even_exp_conj {q a : ℕ} (f : ℕ → ℝ)
    (heven : ∀ u, 1 ≤ u → u < q → f (q - u) = f u) :
    starRingEnd ℂ (∑ u ∈ range q,
        (f u : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ))) =
      ∑ u ∈ range q,
        (f u : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hqpos : 0 < q := by omega
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  rw [map_sum]
  have hsplit : ∀ g : ℕ → ℂ, ∑ u ∈ range q, g u = g 0 + ∑ u ∈ Ico 1 q, g u := fun g ↦ by
    rw [← sum_range_add_sum_Ico g hqpos, sum_range_one]
  rw [hsplit, hsplit]
  congr 1
  · simp
  · refine sum_bij (fun u _ ↦ q - u) ?_ ?_ ?_ ?_
    · intro u hu; simp only [mem_Ico] at hu ⊢; omega
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [mem_Ico] at hu₁ hu₂; omega
    · intro v hv; simp only [mem_Ico] at hv
      exact ⟨q - v, by simp only [mem_Ico]; omega, by omega⟩
    · intro u hu
      have hu' := mem_Ico.mp hu
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, heven u hu'.1 hu'.2]
      congr 1
      have hconj :
          starRingEnd ℂ (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) =
          -2 * Real.pi * Complex.I * (a : ℂ) * ((q - u : ℕ) : ℂ) / (q : ℂ) +
            ((a : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hsub : ((q - u : ℕ) : ℂ) = (q : ℂ) - (u : ℂ) := by
          rw [Nat.cast_sub hu'.2.le]
        rw [hsub]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          map_natCast]
        push_cast
        field_simp [hqC]
        ring
      rw [hconj, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Every Farey-character mode `fareyCharMode q a e` is real-valued. -/
theorem fareyCharMode_im_eq_zero (q a e : ℕ) : (fareyCharMode q a e).im = 0 := by
  have hsq : ∀ u, 1 ≤ u → u < q → (q - u) ^ 2 % q = u ^ 2 % q := by
    intro u _ hu
    have hcong : ((q - u : ℕ) : ℤ) ^ 2 ≡ (u : ℤ) ^ 2 [ZMOD (q : ℤ)] := by
      rw [Int.natCast_sub hu.le, Int.modEq_iff_dvd]
      exact ⟨2 * (u : ℤ) - (q : ℤ), by ring⟩
    have hm : (((q - u) ^ 2 % q : ℕ) : ℤ) = ((u ^ 2 % q : ℕ) : ℤ) := by
      simpa [Int.ModEq, ← Int.natCast_emod] using hcong
    exact_mod_cast hm
  have hconj : starRingEnd ℂ (fareyCharMode q a e) = fareyCharMode q a e := by
    unfold fareyCharMode
    split_ifs with he
    · unfold quadFracFourier dftFracSq
      rw [map_div₀, map_natCast]
      congr 1
      have := sum_real_even_exp_conj (q := q) (a := a) (fun u ↦ fracSq q u) (fun u h1 h2 ↦ by
        unfold fracSq; rw [hsq u h1 h2])
      simpa [Int.cast_natCast] using this
    · rw [map_mul, map_div₀, Complex.conj_ofReal, map_natCast]
      congr 1
      let f (u : ℕ) : ℝ :=
        ∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
          (jacobiSym (j : ℤ) e : ℝ)
      have h := sum_real_even_exp_conj (q := q) (a := a) f (fun u h1 h2 ↦ by
        dsimp [f]; rw [hsq u h1 h2])
      have hcomm :
          ∑ u ∈ range q,
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) *
              (∑ j ∈ range (((q : ZMod e)⁻¹ * ((u ^ 2 % q : ℕ) : ZMod e)).val),
                ((jacobiSym (j : ℤ) e : ℝ) : ℂ)) =
          ∑ u ∈ range q, (f u : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (u : ℂ) / (q : ℂ)) := by
        apply sum_congr rfl
        intro u _
        simp [f, mul_comm]
      rw [hcomm, h]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma quadFracFourier_squarefree_factorization {q m a : ℕ}
    (hq : 2 ≤ q) (ha : Nat.Coprime a q) (hcop : Nat.Coprime q m) (hm_sf : Squarefree m) :
    quadFracFourier (q * m) (m * a : ℕ) =
      (∑ e ∈ m.divisors with Odd e, fareyCharMode q a e) / (m : ℂ) := by
  rcases Nat.even_or_odd m with ⟨m', hm'⟩ | hm_odd
  · have hm_eq : m = 2 * m' := by omega
    have hm_ne0 : m ≠ 0 := hm_sf.ne_zero
    have hm'_odd : Odd m' := by
      rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | h
      · exfalso
        have h4 : 2 * 2 ∣ m := ⟨k, by omega⟩
        exact (by decide : ¬ IsUnit (2 : ℕ)) (hm_sf 2 h4)
      · exact h
    have hm'_sf : Squarefree m' := hm_sf.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m' 2)
    have hq_odd : Odd q := by
      have h2m : 2 ∣ m := ⟨m', hm_eq⟩
      have hq2 : Nat.Coprime q 2 := hcop.coprime_dvd_right h2m
      exact Nat.coprime_two_right.mp hq2
    have hcop' : Nat.Coprime q m' := hcop.coprime_dvd_right (hm_eq ▸ dvd_mul_left m' 2)
    have hdiv_odd : (m.divisors.filter Odd) = m'.divisors := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, ne_eq]
      constructor
      · rintro ⟨⟨hem, _⟩, he_odd⟩
        refine ⟨?_, hm'_odd.pos.ne'⟩
        rw [hm_eq] at hem
        exact (Nat.coprime_two_left.mpr he_odd).symm.dvd_of_dvd_mul_left hem
      · rintro ⟨hem', _⟩
        exact ⟨⟨dvd_trans hem' (hm_eq ▸ dvd_mul_left m' 2), hm_ne0⟩, hm'_odd.of_dvd_nat hem'⟩
    rw [hdiv_odd, hm_eq]
    exact quadFracFourier_even_squarefree_factorization hq hq_odd ha hcop' hm'_odd hm'_sf
  · have hdiv_odd : (m.divisors.filter Odd) = m.divisors := by
      ext e
      simp only [mem_filter, and_iff_left_iff_imp]
      intro he
      exact hm_odd.of_dvd_nat (Nat.dvd_of_mem_divisors he)
    rw [hdiv_odd]
    exact quadFracFourier_odd_squarefree_factorization hq ha hcop hm_odd hm_sf

/-- **Farey Dirichlet Deconvolution (Corollary 1(c)):**
For every squarefree denominator `q ≥ 2`, coprime numerator `a`, cutoff `D`, and arbitrary
weights `lam : ℕ → ℝ`, the squarefree-supported Farey mode amplitude at `a / q` deconvolves
into odd-divisor character modes `fareyCharMode q a e` times coprime tail sums. -/
theorem fareyModeAmp_dirichlet_deconvolution {q a D : ℕ} (hq : 2 ≤ q) (hq_sf : Squarefree q)
    (ha : Nat.Coprime a q) (lam : ℕ → ℝ) :
    ∑ d ∈ Icc 1 D with q ∣ d ∧ Squarefree d,
        (lam d : ℂ) * quadFracFourier d ((d / q) * a : ℕ) =
      ∑ e ∈ Icc 1 (D / q) with Odd e ∧ Squarefree e ∧ Nat.Coprime e q,
        (fareyCharMode q a e / (e : ℂ)) *
          ∑ r ∈ Icc 1 (D / (q * e)) with Squarefree r ∧ Nat.Coprime r (q * e),
            (lam (q * e * r) : ℂ) / (r : ℂ) := by
  have hqpos : 0 < q := by omega
  have hstep1 :
      ∑ d ∈ Icc 1 D with q ∣ d ∧ Squarefree d,
          (lam d : ℂ) * quadFracFourier d ((d / q) * a : ℕ) =
        ∑ m ∈ Icc 1 (D / q) with Squarefree m ∧ Nat.Coprime q m,
          ∑ e ∈ m.divisors with Odd e,
            (lam (q * m) : ℂ) * fareyCharMode q a e / (m : ℂ) := by
    have hbij :
        ∑ d ∈ Icc 1 D with q ∣ d ∧ Squarefree d,
            (lam d : ℂ) * quadFracFourier d ((d / q) * a : ℕ) =
          ∑ m ∈ Icc 1 (D / q) with Squarefree m ∧ Nat.Coprime q m,
            (lam (q * m) : ℂ) * quadFracFourier (q * m) (m * a : ℕ) := by
      symm
      refine Finset.sum_bij (fun m _ ↦ q * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmI, hm_sf, hcop⟩ := mem_filter.mp hm
        obtain ⟨hm1, hmD⟩ := mem_Icc.mp hmI
        have hqm_le : q * m ≤ D := by
          calc
            q * m ≤ q * (D / q) := Nat.mul_le_mul_left q hmD
            _ ≤ D := Nat.mul_div_le D q
        have hqm_sf : Squarefree (q * m) :=
          (Nat.squarefree_mul hcop).mpr ⟨hq_sf, hm_sf⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hqm_le⟩, dvd_mul_right q m, hqm_sf⟩
      · intro m₁ _ m₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hqpos heq
      · intro d hd
        obtain ⟨hdI, hqd, hd_sf⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
        set m := d / q
        have hqm : q * m = d := Nat.mul_div_cancel' hqd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hd1 hqd) hqpos
        have hmD : m ≤ D / q := Nat.div_le_div_right hdD
        have hcop : Nat.Coprime q m := by
          have hmul_sf : Squarefree (q * m) := hqm.symm ▸ hd_sf
          by_contra hncop
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd q m ≠ 1 from hncop)
          have hp2 : p * p ∣ q * m := mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left q m))
            (dvd_trans hpg (Nat.gcd_dvd_right q m))
          exact hp.not_isUnit (hmul_sf p hp2)
        have hm_sf : Squarefree m := hd_sf.squarefree_of_dvd ⟨q, by rw [mul_comm, hqm]⟩
        exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmD⟩, hm_sf, hcop⟩, hqm⟩
      · intro m _
        rw [Nat.mul_div_cancel_left m hqpos]
    rw [hbij]
    apply sum_congr rfl
    intro m hm
    obtain ⟨_, hm_sf, hcop⟩ := mem_filter.mp hm
    rw [quadFracFourier_squarefree_factorization hq ha hcop hm_sf, ← mul_div_assoc, mul_sum,
      sum_div]
  rw [hstep1]
  rw [Finset.sum_sigma' ((Icc 1 (D / q)).filter fun m ↦ Squarefree m ∧ Nat.Coprime q m)
    (fun m ↦ m.divisors.filter Odd)]
  have hrhs :
      ∑ e ∈ Icc 1 (D / q) with Odd e ∧ Squarefree e ∧ Nat.Coprime e q,
          (fareyCharMode q a e / (e : ℂ)) *
            ∑ r ∈ Icc 1 (D / (q * e)) with Squarefree r ∧ Nat.Coprime r (q * e),
              (lam (q * e * r) : ℂ) / (r : ℂ) =
        ∑ er ∈ ((Icc 1 (D / q)).filter fun e ↦ Odd e ∧ Squarefree e ∧ Nat.Coprime e q).sigma
            (fun e ↦ (Icc 1 (D / (q * e))).filter fun r ↦ Squarefree r ∧ Nat.Coprime r (q * e)),
          (fareyCharMode q a er.1 / (er.1 : ℂ)) * ((lam (q * er.1 * er.2) : ℂ) / (er.2 : ℂ)) := by
    simp_rw [mul_sum]
    exact Finset.sum_sigma' _ _ _
  rw [hrhs]
  refine Finset.sum_bij (fun me _ ↦ ⟨me.2, me.1 / me.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨m, e⟩ hme
    obtain ⟨hm, he⟩ := mem_sigma.mp hme
    obtain ⟨hmI, hm_sf, hcop_qm⟩ := mem_filter.mp hm
    obtain ⟨hm1, hmD⟩ := mem_Icc.mp hmI
    obtain ⟨hed_mem, he_odd⟩ := mem_filter.mp he
    have hem : e ∣ m := Nat.dvd_of_mem_divisors hed_mem
    have hepos : 0 < e := Nat.pos_of_mem_divisors hed_mem
    have he_sf : Squarefree e := hm_sf.squarefree_of_dvd hem
    have hcop_eq : Nat.Coprime e q := (hcop_qm.coprime_dvd_right hem).symm
    have heD : e ≤ D / q := le_trans (Nat.le_of_dvd hm1 hem) hmD
    set r := m / e
    have her : e * r = m := Nat.mul_div_cancel' hem
    have hr1 : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hm1 hem) hepos
    have hrD : r ≤ D / (q * e) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hqpos hepos)]
      calc
        r * (q * e) = q * (e * r) := by ring
        _ = q * m := by rw [her]
        _ ≤ q * (D / q) := Nat.mul_le_mul_left q hmD
        _ ≤ D := Nat.mul_div_le D q
    have hr_sf : Squarefree r := hm_sf.squarefree_of_dvd ⟨e, by rw [mul_comm, her]⟩
    have hcop_er : Nat.Coprime e r := by
      have hmul_sf : Squarefree (e * r) := her.symm ▸ hm_sf
      by_contra hncop
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show Nat.gcd e r ≠ 1 from hncop)
      have hp2 : p * p ∣ e * r := mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left e r))
        (dvd_trans hpg (Nat.gcd_dvd_right e r))
      exact hp.not_isUnit (hmul_sf p hp2)
    have hcop_rq : Nat.Coprime r q := (hcop_qm.coprime_dvd_right ⟨e, by rw [mul_comm, her]⟩).symm
    have hcop_rqe : Nat.Coprime r (q * e) := hcop_rq.mul_right hcop_er.symm
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hepos, heD⟩, he_odd, he_sf, hcop_eq⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, hrD⟩, hr_sf, hcop_rqe⟩⟩
  · intro ⟨m₁, e₁⟩ h₁ ⟨m₂, e₂⟩ h₂ heq
    obtain ⟨_, he₁⟩ := mem_sigma.mp h₁
    obtain ⟨_, he₂⟩ := mem_sigma.mp h₂
    simp only [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, hq'⟩
    have hq'' : m₁ / e₁ = m₂ / e₁ := eq_of_heq hq'
    have hm₁ : m₁ = e₁ * (m₁ / e₁) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp he₁).1)).symm
    have hm₂ : m₂ = e₁ * (m₂ / e₁) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_filter.mp he₂).1)).symm
    rw [hm₁, hm₂, hq'']
  · intro ⟨e, r⟩ her
    obtain ⟨he, hr⟩ := mem_sigma.mp her
    obtain ⟨heI, he_odd, he_sf, hcop_eq⟩ := mem_filter.mp he
    obtain ⟨he1, _⟩ := mem_Icc.mp heI
    obtain ⟨hrI, hr_sf, hcop_rqe⟩ := mem_filter.mp hr
    obtain ⟨hr1, hrD⟩ := mem_Icc.mp hrI
    have hcop_rq : Nat.Coprime r q := hcop_rqe.coprime_dvd_right (dvd_mul_right q e)
    have hcop_re : Nat.Coprime r e := hcop_rqe.coprime_dvd_right (dvd_mul_left e q)
    have hm1 : 1 ≤ e * r := by nlinarith
    have hmD : e * r ≤ D / q := by
      rw [Nat.le_div_iff_mul_le hqpos]
      have h1 : r * (q * e) ≤ D := (Nat.le_div_iff_mul_le (Nat.mul_pos hqpos he1)).mp hrD
      linarith
    have hm_sf : Squarefree (e * r) := (Nat.squarefree_mul hcop_re.symm).mpr ⟨he_sf, hr_sf⟩
    have hcop_qm : Nat.Coprime q (e * r) := hcop_eq.symm.mul_right hcop_rq.symm
    refine ⟨⟨e * r, e⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmD⟩, hm_sf, hcop_qm⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right e r, by positivity⟩, he_odd⟩⟩, ?_⟩
    simp [Nat.mul_div_cancel_left r he1]
  · intro ⟨m, e⟩ hme
    obtain ⟨_, he⟩ := mem_sigma.mp hme
    have hem : e ∣ m := Nat.dvd_of_mem_divisors (mem_filter.mp he).1
    have hme_eq : m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
    have hmeC : (m : ℂ) = (e : ℂ) * ((m / e : ℕ) : ℂ) := by exact_mod_cast hme_eq
    have hqme : q * m = q * e * (m / e) := by rw [mul_assoc, ← hme_eq]
    rw [hqme, hmeC]
    ring

/-! ### Section 2: Universal Smoothed Block Variance & Indestructible Class-Number Floor -/

/-- Zero-padded extension of a kernel `w : Fin K → ℝ` to `ℕ`. -/
def padWeight {K : ℕ} (w : Fin K → ℝ) (i : ℕ) : ℝ :=
  if h : i < K then w ⟨i, h⟩ else 0

/-- Boundary difference vector `δ : Fin (K + 1) → ℝ` of `w : Fin K → ℝ`:
`δ 0 = w 0`, `δ j = w j - w (j - 1)` for `1 ≤ j < K`, and `δ K = -w (K - 1)`. -/
def kernelDiff {K : ℕ} (w : Fin K → ℝ) (i : Fin (K + 1)) : ℝ :=
  match i.1 with
  | 0 => padWeight w 0
  | m + 1 => padWeight w (m + 1) - padWeight w m

/-- Total kernel mass `S₀ = ∑ j, w j`. -/
def kernelMass {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, w j

/-- First kernel moment `M₁ = ∑ j, j * w j`. -/
def kernelMoment1 {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, (j.1 : ℝ) * w j

/-- Second kernel moment `M₂ = ∑ j, j² * w j`. -/
def kernelMoment2 {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, (j.1 : ℝ) ^ 2 * w j

/-- Squared `ℓ²` norm `‖w‖₂² = ∑ j, w j²`. -/
def kernelL2Sq {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin K, w j ^ 2

/-- Leading periodic boundary energy `(1 / 12) ‖Δ w‖₂² = (1 / 12) ∑ i, (kernelDiff w i)²`. -/
noncomputable def boundaryEnergy {K : ℕ} (w : Fin K → ℝ) : ℝ :=
  (∑ i : Fin (K + 1), kernelDiff w i ^ 2) / 12

/-- The `w`-smoothed block discrepancy `R_w(d, n) = ∑ j : Fin K, w j * disc d (n + j)`. -/
noncomputable def smoothedDisc {K : ℕ} (w : Fin K → ℝ) (d n : ℕ) : ℝ :=
  ∑ j : Fin K, w j * disc d (n + j.1)

/-- The periodic variance `Var_w(d) = (1 / d) ∑_{n < d} R_w(d, n)²`. -/
noncomputable def smoothedVar {K : ℕ} (w : Fin K → ℝ) (d : ℕ) : ℝ :=
  (∑ n ∈ range d, smoothedDisc w d n ^ 2) / d

/-- The modulus class-number sum `H_sum(d) = ∑_{e ∣ d, e ≡ 3 (mod 4)} H(e)`. -/
noncomputable def classNumberSum (d : ℕ) : ℝ :=
  ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e

/-- Symmetric distance `|a - b|` on `ℕ`. -/
def natDist (a b : ℕ) : ℕ :=
  a - b + (b - a)

@[simp]
private lemma natDist_self (a : ℕ) : natDist a a = 0 := by
  simp [natDist]

/-- General Abel summation identity for `kernelDiff w`. -/
theorem sum_kernelDiff_mul {K : ℕ} (w : Fin K → ℝ) (g : ℕ → ℝ) :
    ∑ i : Fin (K + 1), kernelDiff w i * g i.1 =
      ∑ j : Fin K, w j * (g j.1 - g (j.1 + 1)) := by
  unfold kernelDiff
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
      (match i with
        | 0 => padWeight w 0
        | m + 1 => padWeight w (m + 1) - padWeight w m) * g i) (K + 1)]
  rw [sum_range_succ']
  simp only [sub_mul, sum_sub_distrib]
  have hfirst :
      ∑ k ∈ range K, padWeight w (k + 1) * g (k + 1) + padWeight w 0 * g 0 =
        ∑ k ∈ range K, padWeight w k * g k := by
    have hK : padWeight w K = 0 := by simp [padWeight]
    have h1 := sum_range_succ' (fun k ↦ padWeight w k * g k) K
    have h2 := sum_range_succ (fun k ↦ padWeight w k * g k) K
    rw [hK, zero_mul, add_zero] at h2
    linarith
  have hrew :
      (∑ k ∈ range K, padWeight w (k + 1) * g (k + 1) -
        ∑ k ∈ range K, padWeight w k * g (k + 1)) + padWeight w 0 * g 0 =
      ∑ k ∈ range K, padWeight w k * (g k - g (k + 1)) := by
    rw [show (∑ k ∈ range K, padWeight w (k + 1) * g (k + 1) -
          ∑ k ∈ range K, padWeight w k * g (k + 1)) + padWeight w 0 * g 0 =
        (∑ k ∈ range K, padWeight w (k + 1) * g (k + 1) + padWeight w 0 * g 0) -
          ∑ k ∈ range K, padWeight w k * g (k + 1) by ring,
      hfirst, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hrew, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp [padWeight, j.isLt]

/-- **Abel Summation Identity for Smoothed Discrepancy:**
`R_w(d, n) = ∑_{i=0}^{K} δ_i * fracSq d (n + i)`. -/
theorem smoothedDisc_eq_abel {K : ℕ} (w : Fin K → ℝ) (d n : ℕ) :
    smoothedDisc w d n = ∑ i : Fin (K + 1), kernelDiff w i * fracSq d (n + i.1) := by
  rw [sum_kernelDiff_mul w (fun i ↦ fracSq d (n + i))]
  unfold smoothedDisc disc
  apply sum_congr rfl
  intro j _
  rw [add_assoc]

/-- Zeroth moment of `kernelDiff w` vanishes identically. -/
theorem sum_kernelDiff_eq_zero {K : ℕ} (w : Fin K → ℝ) :
    ∑ i : Fin (K + 1), kernelDiff w i = 0 := by
  have h := sum_kernelDiff_mul w (fun _ ↦ 1)
  simpa using h

private lemma sum_kernelDiff_moment1 {K : ℕ} (w : Fin K → ℝ) :
    ∑ i : Fin (K + 1), (i.1 : ℝ) * kernelDiff w i = -kernelMass w := by
  have h := sum_kernelDiff_mul w (fun i ↦ (i : ℝ))
  simp_rw [mul_comm (kernelDiff w _)] at h
  rw [h]
  unfold kernelMass
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private lemma sum_kernelDiff_moment2 {K : ℕ} (w : Fin K → ℝ) :
    ∑ i : Fin (K + 1), (i.1 : ℝ) ^ 2 * kernelDiff w i =
      -2 * kernelMoment1 w - kernelMass w := by
  have h := sum_kernelDiff_mul w (fun i ↦ (i : ℝ) ^ 2)
  simp_rw [mul_comm (kernelDiff w _)] at h
  rw [h]
  unfold kernelMoment1 kernelMass
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private lemma sum_kernelDiff_moment3 {K : ℕ} (w : Fin K → ℝ) :
    ∑ i : Fin (K + 1), (i.1 : ℝ) ^ 3 * kernelDiff w i =
      -3 * kernelMoment2 w - 3 * kernelMoment1 w - kernelMass w := by
  have h := sum_kernelDiff_mul w (fun i ↦ (i : ℝ) ^ 3)
  simp_rw [mul_comm (kernelDiff w _)] at h
  rw [h]
  unfold kernelMoment2 kernelMoment1 kernelMass
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private lemma kernelDiff_offdiag_sum {K : ℕ} (w : Fin K → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        (if i = j then 0 else kernelDiff w i * kernelDiff w j) =
      (1 / 2 : ℝ) * ∑ i : Fin (K + 1), kernelDiff w i ^ 2 := by
  have hsplit :
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        (if i = j then 0 else kernelDiff w i * kernelDiff w j) =
      (∑ i : Fin (K + 1), kernelDiff w i) * (∑ j : Fin (K + 1), kernelDiff w j) -
        ∑ i : Fin (K + 1), kernelDiff w i ^ 2 := by
    rw [sum_mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hdiag :
        ∑ j : Fin (K + 1), (if i = j then 0 else kernelDiff w i * kernelDiff w j) =
          (∑ j : Fin (K + 1), kernelDiff w i * kernelDiff w j) - kernelDiff w i ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ i)]
      simp only [↓reduceIte, zero_add]
      conv_rhs => rw [← add_sum_erase _ _ (mem_univ i)]
      have hrest :
          ∑ j ∈ univ.erase i, (if i = j then 0 else kernelDiff w i * kernelDiff w j) =
            ∑ j ∈ univ.erase i, kernelDiff w i * kernelDiff w j := by
        apply sum_congr rfl
        intro j hj
        rw [ite_eq_right (ne_comm.mp (mem_erase.mp hj).1)]
      rw [hrest]
      ring
    exact hdiag
  rw [hsplit, sum_kernelDiff_eq_zero, zero_mul, zero_sub]
  ring

private lemma kernelDiff_dist_sq_sum {K : ℕ} (w : Fin K → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 =
      kernelMass w ^ 2 := by
  have hdist (i j : Fin (K + 1)) :
      ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
    unfold natDist
    rcases le_total i.1 j.1 with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
      ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  simp_rw [hdist]
  have hexp :
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          kernelDiff w i * kernelDiff w j * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 =
        2 * (∑ i : Fin (K + 1), (i.1 : ℝ) ^ 2 * kernelDiff w i) *
            (∑ j : Fin (K + 1), kernelDiff w j) -
        2 * (∑ i : Fin (K + 1), (i.1 : ℝ) * kernelDiff w i) ^ 2 := by
    have h1 (i j : Fin (K + 1)) :
        kernelDiff w i * kernelDiff w j * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 =
          ((i.1 : ℝ) ^ 2 * kernelDiff w i) * kernelDiff w j +
          kernelDiff w i * ((j.1 : ℝ) ^ 2 * kernelDiff w j) -
          2 * (((i.1 : ℝ) * kernelDiff w i) * ((j.1 : ℝ) * kernelDiff w j)) := by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [hexp, sum_kernelDiff_eq_zero, sum_kernelDiff_moment1]
  ring

private lemma kernelDiff_dist_pow4_sum {K : ℕ} (w : Fin K → ℝ) :
    -(1 / 2 : ℝ) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 4 =
      12 * (kernelMass w * kernelMoment2 w - kernelMoment1 w ^ 2) + kernelMass w ^ 2 := by
  have hdist (i j : Fin (K + 1)) :
      ((natDist i.1 j.1 : ℕ) : ℝ) ^ 4 = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 4 := by
    have hsq : ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 2 := by
      unfold natDist
      rcases le_total i.1 j.1 with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
      · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
    calc
      ((natDist i.1 j.1 : ℕ) : ℝ) ^ 4 = (((natDist i.1 j.1 : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ = (((i.1 : ℝ) - (j.1 : ℝ)) ^ 2) ^ 2 := by rw [hsq]
      _ = ((i.1 : ℝ) - (j.1 : ℝ)) ^ 4 := by ring
  simp_rw [hdist]
  let D₀ := ∑ i : Fin (K + 1), kernelDiff w i
  let D₁ := ∑ i : Fin (K + 1), (i.1 : ℝ) * kernelDiff w i
  let D₂ := ∑ i : Fin (K + 1), (i.1 : ℝ) ^ 2 * kernelDiff w i
  let D₃ := ∑ i : Fin (K + 1), (i.1 : ℝ) ^ 3 * kernelDiff w i
  let D₄ := ∑ i : Fin (K + 1), (i.1 : ℝ) ^ 4 * kernelDiff w i
  have hexp :
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          kernelDiff w i * kernelDiff w j * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 4 =
        2 * D₄ * D₀ - 8 * D₃ * D₁ + 6 * D₂ ^ 2 := by
    have h1 (i j : Fin (K + 1)) :
        kernelDiff w i * kernelDiff w j * ((i.1 : ℝ) - (j.1 : ℝ)) ^ 4 =
          ((i.1 : ℝ) ^ 4 * kernelDiff w i) * kernelDiff w j +
          kernelDiff w i * ((j.1 : ℝ) ^ 4 * kernelDiff w j) -
          4 * (((i.1 : ℝ) ^ 3 * kernelDiff w i) * ((j.1 : ℝ) * kernelDiff w j)) -
          4 * (((i.1 : ℝ) * kernelDiff w i) * ((j.1 : ℝ) ^ 3 * kernelDiff w j)) +
          6 * (((i.1 : ℝ) ^ 2 * kernelDiff w i) * ((j.1 : ℝ) ^ 2 * kernelDiff w j)) := by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    dsimp only [D₀, D₁, D₂, D₃, D₄]
    ring
  rw [hexp]
  have hD0 : D₀ = 0 := sum_kernelDiff_eq_zero w
  have hD1 : D₁ = -kernelMass w := sum_kernelDiff_moment1 w
  have hD2 : D₂ = -2 * kernelMoment1 w - kernelMass w := sum_kernelDiff_moment2 w
  have hD3 : D₃ = -3 * kernelMoment2 w - 3 * kernelMoment1 w - kernelMass w :=
    sum_kernelDiff_moment3 w
  rw [hD0, hD1, hD2, hD3]
  ring

private lemma sum_shift_periodic' {G : Type*} [AddCommMonoid G] {d : ℕ} (hd : 1 ≤ d)
    (f : ℕ → G) (hper : ∀ n, f (n % d) = f n) (k : ℕ) :
    ∑ n ∈ range d, f (n + k) = ∑ n ∈ range d, f n := by
  have : NeZero d := ⟨by omega⟩
  rw [sum_range_zmod', sum_range_zmod']
  refine Fintype.sum_equiv (Equiv.addRight (k : ZMod d)) _ _ fun x ↦ ?_
  change f (x.val + k) = f (x + (k : ZMod d)).val
  have hval : (x + (k : ZMod d)).val = (x.val + k) % d := by
    have hx : x + (k : ZMod d) = ((x.val + k : ℕ) : ZMod d) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hx, ZMod.val_natCast]
  rw [hval, hper]

private lemma fracSq_mod_eq (d n : ℕ) : fracSq d (n % d) = fracSq d n := by
  simp [fracSq, Nat.pow_mod]

private lemma sum_fracSq_diff_sq_eq_windowVar {d : ℕ} (hd : 1 ≤ d) (a b : ℕ) :
    (∑ n ∈ range d, (fracSq d (n + a) - fracSq d (n + b)) ^ 2) / (d : ℝ) =
      windowVar d (natDist a b) := by
  unfold windowVar
  congr 1
  rcases le_total a b with h | h
  · have hdist : natDist a b = b - a := by
      unfold natDist; rw [Nat.sub_eq_zero_of_le h, zero_add]
    rw [hdist]
    have hrew (n : ℕ) :
        (fracSq d (n + a) - fracSq d (n + b)) ^ 2 =
          (fracSq d (n + a) - fracSq d ((n + a) + (b - a))) ^ 2 := by
      rw [show (n + a) + (b - a) = n + b by omega]
    simp_rw [hrew]
    exact sum_shift_periodic' hd (fun n ↦ (fracSq d n - fracSq d (n + (b - a))) ^ 2) (fun n ↦ by
      rw [fracSq_mod_eq]
      congr 2
      rw [← fracSq_mod_eq, Nat.add_mod (n % d), Nat.mod_mod, ← Nat.add_mod, fracSq_mod_eq]) a
  · have hdist : natDist a b = a - b := by
      unfold natDist; rw [Nat.sub_eq_zero_of_le h, add_zero]
    rw [hdist]
    have hrew (n : ℕ) :
        (fracSq d (n + a) - fracSq d (n + b)) ^ 2 =
          (fracSq d (n + b) - fracSq d ((n + b) + (a - b))) ^ 2 := by
      rw [show (n + b) + (a - b) = n + a by omega]
      ring
    simp_rw [hrew]
    exact sum_shift_periodic' hd (fun n ↦ (fracSq d n - fracSq d (n + (a - b))) ^ 2) (fun n ↦ by
      rw [fracSq_mod_eq]
      congr 2
      rw [← fracSq_mod_eq, Nat.add_mod (n % d), Nat.mod_mod, ← Nat.add_mod, fracSq_mod_eq]) b

/-- **Exact Smoothed Block Variance Formula (Window-Variance Quadratic Form):**
For every `d ≥ 1` and every kernel `w : Fin K → ℝ`,
`Var_w(d) = -(1 / 2) ∑_{i, j} δ_i δ_j W_{|i - j|}(d)`. -/
theorem smoothedVar_eq_windowVar_form {K d : ℕ} (w : Fin K → ℝ) (hd : 1 ≤ d) :
    smoothedVar w d =
      -(1 / 2 : ℝ) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        kernelDiff w i * kernelDiff w j * windowVar d (natDist i.1 j.1) := by
  unfold smoothedVar
  simp_rw [smoothedDisc_eq_abel, sq, sum_mul_sum]
  have h1 :
      (∑ n ∈ range d, ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (kernelDiff w i * fracSq d (n + i.1)) * (kernelDiff w j * fracSq d (n + j.1))) =
      -(1 / 2 : ℝ) * ∑ n ∈ range d, ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          kernelDiff w i * kernelDiff w j * (fracSq d (n + i.1) - fracSq d (n + j.1)) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hexp :
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            kernelDiff w i * kernelDiff w j * (fracSq d (n + i.1) - fracSq d (n + j.1)) ^ 2 =
          (∑ i : Fin (K + 1), kernelDiff w i * fracSq d (n + i.1) ^ 2) *
            (∑ j : Fin (K + 1), kernelDiff w j) +
          (∑ i : Fin (K + 1), kernelDiff w i) *
            (∑ j : Fin (K + 1), kernelDiff w j * fracSq d (n + j.1) ^ 2) -
          2 * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
            (kernelDiff w i * fracSq d (n + i.1)) * (kernelDiff w j * fracSq d (n + j.1)) := by
      have ht (i j : Fin (K + 1)) :
          kernelDiff w i * kernelDiff w j * (fracSq d (n + i.1) - fracSq d (n + j.1)) ^ 2 =
            (kernelDiff w i * fracSq d (n + i.1) ^ 2) * kernelDiff w j +
            kernelDiff w i * (kernelDiff w j * fracSq d (n + j.1) ^ 2) -
            2 * ((kernelDiff w i * fracSq d (n + i.1)) * (kernelDiff w j * fracSq d (n + j.1))) :=
        by ring
      simp_rw [ht, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [hexp, sum_kernelDiff_eq_zero, mul_zero, zero_mul, add_zero, zero_sub]
    ring
  rw [h1, mul_div_assoc]
  congr 1
  rw [sum_comm]
  have h2 :
      (∑ i : Fin (K + 1), ∑ n ∈ range d, ∑ j : Fin (K + 1),
          kernelDiff w i * kernelDiff w j * (fracSq d (n + i.1) - fracSq d (n + j.1)) ^ 2) / d =
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        kernelDiff w i * kernelDiff w j *
          ((∑ n ∈ range d, (fracSq d (n + i.1) - fracSq d (n + j.1)) ^ 2) / (d : ℝ)) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, mul_div_assoc]
  rw [h2]
  simp_rw [sum_fracSq_diff_sq_eq_windowVar hd]

private lemma windowVar_prewrap_odd_sqf {d k : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) (hcop : Nat.Coprime k d) (h2k : 2 * k ^ 2 < d) :
    windowVar d k =
      ((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2) -
      2 * (k : ℝ) ^ 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 +
      2 * thirdTermSum d k / (d : ℝ) ^ 2 +
      (4 * (k : ℝ) ^ 2 / (d : ℝ) ^ 2) * classNumberSum d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have huk : (2 * k ^ 2) % d = 2 * k ^ 2 := Nat.mod_eq_of_lt h2k
  have hU := windowSqSum_universal (by omega : 1 ≤ d) k
  have hg : Nat.gcd (2 * k) d = 1 := (Nat.coprime_two_left.mpr hodd).mul_left hcop
  dsimp only at hU
  rw [hg, huk] at hU
  simp only [Nat.mod_one, Nat.cast_one, Nat.cast_zero, one_pow, mul_zero, zero_mul, add_zero] at hU
  have hUR : 6 * ((d : ℝ) ^ 3 * windowVar d k) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) -
      12 * (2 * (k : ℝ) ^ 2) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℝ)) +
      12 * (d : ℝ) * thirdTermSum d k := by
    have h := congrArg (Int.cast (R := ℝ)) hU
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow] at h
    unfold thirdTermSum
    rw [huk]
    rwa [windowSqSum_eq_cube_mul_windowVar (by omega)] at h
  have hA := sum_sq_mod_odd_squarefree hd hodd hsf
  unfold classNumberSum
  linear_combination (norm := (field_simp [hd0]; ring))
    (hUR - 24 * (k : ℝ) ^ 2 * hA) / (6 * (d : ℝ) ^ 3)

private lemma dist_pos_le_K {K : ℕ} {i j : Fin (K + 1)} (hij : i ≠ j) :
    1 ≤ natDist i.1 j.1 ∧ natDist i.1 j.1 ≤ K := by
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  unfold natDist
  omega

/-- **Indestructible Class-Number Floor (Theorem 3(a)):**
For every odd squarefree `d ≥ 3` with `2 * K² < d` and `Nat.Coprime d (K!)`, and every
kernel `w : Fin K → ℝ`, the coefficient of `H_sum(d) / d²` in `smoothedVar w d` is identically
`4 * (kernelMass w)²`, completely independent of the shape of `w`. -/
theorem smoothedVar_prewrap_classNumber_floor {K d : ℕ} (w : Fin K → ℝ)
    (hd3 : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d)
    (hbound : 2 * K ^ 2 < d) (hcop : Nat.Coprime d (Nat.factorial K)) :
    smoothedVar w d - (4 * kernelMass w ^ 2 / (d : ℝ) ^ 2) * classNumberSum d =
      (∑ i : Fin (K + 1), kernelDiff w i ^ 2) * ((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2) -
      2 * kernelMass w ^ 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 -
      (1 / (d : ℝ) ^ 2) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        if i = j then 0 else
          kernelDiff w i * kernelDiff w j * thirdTermSum d (natDist i.1 j.1) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [smoothedVar_eq_windowVar_form w (by omega)]
  have hterm (i j : Fin (K + 1)) :
      kernelDiff w i * kernelDiff w j * windowVar d (natDist i.1 j.1) =
        (if i = j then 0 else kernelDiff w i * kernelDiff w j) *
          (((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2)) -
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 *
          (2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) +
        (if i = j then 0 else
          kernelDiff w i * kernelDiff w j * thirdTermSum d (natDist i.1 j.1)) *
          (2 / (d : ℝ) ^ 2) +
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 *
          ((4 / (d : ℝ) ^ 2) * classNumberSum d) := by
    by_cases hij : i = j
    · subst hij
      simp [windowVar, natDist_self]
    · obtain ⟨hk1, hkK⟩ := dist_pos_le_K hij
      have hdvd : natDist i.1 j.1 ∣ Nat.factorial K := Nat.dvd_factorial hk1 hkK
      have hck : Nat.Coprime (natDist i.1 j.1) d := (hcop.coprime_dvd_right hdvd).symm
      have h2k : 2 * (natDist i.1 j.1) ^ 2 < d :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hkK 2)) hbound
      rw [ite_eq_right hij, ite_eq_right hij, windowVar_prewrap_odd_sqf hd3 hodd hsf hck h2k]
      ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have hA := kernelDiff_offdiag_sum w
  have hB := kernelDiff_dist_sq_sum w
  linear_combination
    (((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2)) * hA -
    (2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2) * hB +
    ((4 / (d : ℝ) ^ 2) * classNumberSum d) * hB

/-- For any two normalized kernels `w₁ : Fin K₁ → ℝ`, `w₂ : Fin K₂ → ℝ`, their periodic
smoothed variance difference cancels `classNumberSum d` identically whenever `d > 2 K_i²`
and `Nat.Coprime d (K_i!)`. -/
theorem smoothedVar_sub_normalized_classNumber_free {K₁ K₂ d : ℕ}
    (w₁ : Fin K₁ → ℝ) (w₂ : Fin K₂ → ℝ) (hw₁ : kernelMass w₁ = 1) (hw₂ : kernelMass w₂ = 1)
    (hd3 : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d)
    (hb₁ : 2 * K₁ ^ 2 < d) (hb₂ : 2 * K₂ ^ 2 < d)
    (hc₁ : Nat.Coprime d (Nat.factorial K₁)) (hc₂ : Nat.Coprime d (Nat.factorial K₂)) :
    smoothedVar w₁ d - smoothedVar w₂ d =
      ((∑ i : Fin (K₁ + 1), kernelDiff w₁ i ^ 2) - (∑ i : Fin (K₂ + 1), kernelDiff w₂ i ^ 2)) *
        ((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2) -
      (1 / (d : ℝ) ^ 2) *
        ((∑ i : Fin (K₁ + 1), ∑ j : Fin (K₁ + 1),
            if i = j then 0 else kernelDiff w₁ i * kernelDiff w₁ j *
              thirdTermSum d (natDist i.1 j.1)) -
         (∑ i : Fin (K₂ + 1), ∑ j : Fin (K₂ + 1),
            if i = j then 0 else kernelDiff w₂ i * kernelDiff w₂ j *
              thirdTermSum d (natDist i.1 j.1))) := by
  have h1 := smoothedVar_prewrap_classNumber_floor w₁ hd3 hodd hsf hb₁ hc₁
  have h2 := smoothedVar_prewrap_classNumber_floor w₂ hd3 hodd hsf hb₂ hc₂
  rw [hw₁] at h1
  rw [hw₂] at h2
  linear_combination h1 - h2

/-- Zero-sum differencing kernels (`kernelMass w = 0`) cancel `classNumberSum d` identically
in the pre-wraparound regime `2 * K² < d`. -/
theorem smoothedVar_zero_mass_classNumber_free {K d : ℕ} (w : Fin K → ℝ)
    (hzero : kernelMass w = 0) (hd3 : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d)
    (hbound : 2 * K ^ 2 < d) (hcop : Nat.Coprime d (Nat.factorial K)) :
    smoothedVar w d =
      (∑ i : Fin (K + 1), kernelDiff w i ^ 2) * ((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2) -
      (1 / (d : ℝ) ^ 2) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        if i = j then 0 else
          kernelDiff w i * kernelDiff w j * thirdTermSum d (natDist i.1 j.1) := by
  have h := smoothedVar_prewrap_classNumber_floor w hd3 hodd hsf hbound hcop
  rw [hzero] at h
  simpa using h

/-- **Exact Cumulant Expansion for Smoothed Block Variance (Theorem 3(b)):**
For every odd squarefree `d ≥ 3` with `(K² - 1)² < d` and `Nat.Coprime d (K!)`,
`smoothedVar w d` expands exactly into boundary energy `(1 / 12) ‖δ‖₂²`, Hurwitz `1 / d`
slope, and `((7 / 3) S₀² + 4 (S₀ M₂ - M₁²) + 4 S₀² H_sum(d)) / d²`. -/
theorem smoothedVar_cumulant_expansion {K d : ℕ} (w : Fin K → ℝ)
    (hd3 : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d)
    (hbound : (K ^ 2 - 1) ^ 2 < d) (hcop : Nat.Coprime d (Nat.factorial K)) :
    smoothedVar w d =
      boundaryEnergy w -
      (1 / (2 * (d : ℝ))) * ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        (if i = j then 0 else
          kernelDiff w i * kernelDiff w j *
            (2 * lagAlpha d (natDist i.1 j.1) - 2 * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2)) +
      (1 / (d : ℝ) ^ 2) *
        ((7 / 3 : ℝ) * kernelMass w ^ 2 +
          4 * (kernelMass w * kernelMoment2 w - kernelMoment1 w ^ 2) +
          4 * kernelMass w ^ 2 * classNumberSum d) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  rw [smoothedVar_eq_windowVar_form w (by omega)]
  have hterm (i j : Fin (K + 1)) :
      kernelDiff w i * kernelDiff w j * windowVar d (natDist i.1 j.1) =
        (if i = j then 0 else kernelDiff w i * kernelDiff w j) * (1 / 6 : ℝ) +
        (if i = j then 0 else
          kernelDiff w i * kernelDiff w j *
            (2 * lagAlpha d (natDist i.1 j.1) - 2 * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2)) *
          (1 / (d : ℝ)) +
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 4 *
          (1 / (3 * (d : ℝ) ^ 2)) +
        kernelDiff w i * kernelDiff w j * ((natDist i.1 j.1 : ℕ) : ℝ) ^ 2 *
          (2 / (d : ℝ) ^ 2 + (4 / (d : ℝ) ^ 2) * classNumberSum d) := by
    by_cases hij : i = j
    · subst hij
      simp [windowVar, natDist_self]
    · obtain ⟨hk1, hkK⟩ := dist_pos_le_K hij
      have hdvd : natDist i.1 j.1 ∣ Nat.factorial K := Nat.dvd_factorial hk1 hkK
      have hck : Nat.Coprime (natDist i.1 j.1) d := (hcop.coprime_dvd_right hdvd).symm
      have hbk : ((natDist i.1 j.1) ^ 2 - 1) ^ 2 < d := by
        have hle : ((natDist i.1 j.1) ^ 2 - 1) ^ 2 ≤ (K ^ 2 - 1) ^ 2 :=
          Nat.pow_le_pow_left (Nat.sub_le_sub_right (Nat.pow_le_pow_left hkK 2) 1) 2
        omega
      rw [ite_eq_right hij, ite_eq_right hij,
        windowVar_odd_squarefree_general_lag hd3 hodd hsf hk1 hck hbk]
      unfold classNumberSum
      field_simp [hd0]
      ring
  simp_rw [hterm, sum_add_distrib, ← sum_mul]
  have hA := kernelDiff_offdiag_sum w
  have hB := kernelDiff_dist_sq_sum w
  have hC := kernelDiff_dist_pow4_sum w
  unfold boundaryEnergy
  linear_combination (1 / 6 : ℝ) * hA + (1 / (3 * (d : ℝ) ^ 2)) * hC +
    (2 / (d : ℝ) ^ 2 + (4 / (d : ℝ) ^ 2) * classNumberSum d) * hB

/-! ### Section 3: Discrete Epanechnikov Global Optimality & Regime-III Kernel Inversion -/

/-- The discrete Epanechnikov (parabolic) smoothing kernel on `Fin K`:
`w*_j = 6 (j + 1) (K - j) / (K (K + 1) (K + 2))`. -/
noncomputable def epanWeight (K : ℕ) (j : Fin K) : ℝ :=
  6 * ((j.1 : ℝ) + 1) * ((K : ℝ) - (j.1 : ℝ)) /
    ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2))

/-- The uniform Boxcar smoothing kernel `w_j = 1 / K` on `Fin K`. -/
noncomputable def boxcarWeight (K : ℕ) (_j : Fin K) : ℝ :=
  1 / (K : ℝ)

private lemma sum_epan_poly (K : ℕ) :
    6 * ∑ j ∈ range K, ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hsplit :
        ∑ j ∈ range K, ((j : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) - (j : ℝ)) =
          ∑ j ∈ range K, ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) +
          ∑ j ∈ range K, ((j : ℝ) + 1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    have hlin : 2 * ∑ j ∈ range K, ((j : ℝ) + 1) = (K : ℝ) * ((K : ℝ) + 1) := by
      clear ih hsplit
      induction K with
      | zero => simp
      | succ K ih2 =>
        rw [sum_range_succ]
        push_cast at ih2 ⊢
        linarith
    rw [hsplit, mul_add, mul_add, ih]
    push_cast
    linarith

/-- The discrete Epanechnikov kernel is normalized (`∑ j, epanWeight K j = 1`) for `K ≥ 1`. -/
theorem kernelMass_epanWeight {K : ℕ} (hK : 1 ≤ K) :
    kernelMass (epanWeight K) = 1 := by
  have hden : (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) ≠ 0 := by positivity
  unfold kernelMass epanWeight
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ 6 * ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) /
    ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2))) K, ← sum_div]
  have h := sum_epan_poly K
  have hmul : ∑ j ∈ range K, 6 * ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) =
      6 * ∑ j ∈ range K, ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hmul, h, div_self hden]

/-- The uniform Boxcar kernel is normalized (`∑ j, boxcarWeight K j = 1`) for `K ≥ 1`. -/
theorem kernelMass_boxcarWeight {K : ℕ} (hK : 1 ≤ K) :
    kernelMass (boxcarWeight K) = 1 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  unfold kernelMass boxcarWeight
  simp [hK0]

private lemma discrete_green_identity {K : ℕ} (a b : Fin K → ℝ) :
    ∑ i : Fin (K + 1), kernelDiff a i * kernelDiff b i =
      ∑ j : Fin K, b j *
        (2 * a j - padWeight a (j.1 + 1) - (if j.1 = 0 then 0 else padWeight a (j.1 - 1))) := by
  have hstep :
      ∑ i : Fin (K + 1), kernelDiff a i * kernelDiff b i =
        ∑ j : Fin K, b j * (kernelDiff a ⟨j.1, by omega⟩ - kernelDiff a ⟨j.1 + 1, by omega⟩) := by
    have h := sum_kernelDiff_mul b (fun i ↦
      if hi : i < K + 1 then kernelDiff a ⟨i, hi⟩ else 0)
    have hL :
        ∑ i : Fin (K + 1), kernelDiff a i * kernelDiff b i =
          ∑ i : Fin (K + 1), kernelDiff b i *
            (if hi : i.1 < K + 1 then kernelDiff a ⟨i.1, hi⟩ else 0) := by
      apply sum_congr rfl
      intro i _
      rw [dite_eq_left i.isLt, mul_comm]
    rw [hL, h]
    apply sum_congr rfl
    intro j _
    rw [dite_eq_left (by omega : j.1 < K + 1), dite_eq_left (by omega : j.1 + 1 < K + 1)]
  rw [hstep]
  apply sum_congr rfl
  intro j _
  congr 1
  obtain ⟨v, hv⟩ := j
  cases v with
  | zero =>
    have hja : padWeight a 0 = a ⟨0, hv⟩ := by
      unfold padWeight
      rw [dite_eq_left hv]
    simp only [kernelDiff, ↓reduceIte, sub_zero, hja]
    ring
  | succ m =>
    have hja : padWeight a (m + 1) = a ⟨m + 1, hv⟩ := by
      unfold padWeight
      rw [dite_eq_left hv]
    simp only [kernelDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hja]
    ring

private lemma epan_laplacian_const {K : ℕ} (j : Fin K) :
    2 * epanWeight K j - padWeight (epanWeight K) (j.1 + 1) -
        (if j.1 = 0 then 0 else padWeight (epanWeight K) (j.1 - 1)) =
      12 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  set C : ℝ := 6 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2))
  have hform (m : ℕ) (hm : m < K) :
      epanWeight K ⟨m, hm⟩ = C * ((m : ℝ) + 1) * ((K : ℝ) - (m : ℝ)) := by
    unfold epanWeight
    dsimp [C]
    ring
  have hnext :
      padWeight (epanWeight K) (j.1 + 1) =
        C * (((j.1 : ℝ) + 1) + 1) * ((K : ℝ) - ((j.1 : ℝ) + 1)) := by
    unfold padWeight
    split_ifs with h
    · rw [hform (j.1 + 1) h]
      push_cast
      ring
    · have hjeq : j.1 + 1 = K := by omega
      have hcast : (K : ℝ) - ((j.1 : ℝ) + 1) = 0 := by
        have : ((j.1 + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hjeq
        push_cast at this
        linarith
      rw [hcast, mul_zero]
  have hprev :
      (if j.1 = 0 then 0 else padWeight (epanWeight K) (j.1 - 1)) =
        C * (j.1 : ℝ) * ((K : ℝ) - (j.1 : ℝ) + 1) := by
    split_ifs with h0
    · rw [h0]; simp
    · have hlt : j.1 - 1 < K := by omega
      unfold padWeight
      rw [dite_eq_left hlt, hform (j.1 - 1) hlt, Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
      ring
  have hcur : epanWeight K j = C * ((j.1 : ℝ) + 1) * ((K : ℝ) - (j.1 : ℝ)) := by
    simpa using hform j.1 j.isLt
  rw [hcur, hnext, hprev]
  dsimp [C]
  ring

private lemma kernelDiff_sub {K : ℕ} (a b : Fin K → ℝ) (i : Fin (K + 1)) :
    kernelDiff (fun j ↦ a j - b j) i = kernelDiff a i - kernelDiff b i := by
  have hpad (m : ℕ) : padWeight (fun j ↦ a j - b j) m = padWeight a m - padWeight b m := by
    unfold padWeight
    split_ifs <;> ring
  obtain ⟨v, hv⟩ := i
  cases v with
  | zero => simp [kernelDiff, hpad 0]
  | succ m => simp [kernelDiff, hpad (m + 1), hpad m]; ring

/-- **Exact Completing-the-Square Decomposition Around Discrete Epanechnikov:**
For every `K ≥ 1` and every normalized kernel `w : Fin K → ℝ` (`kernelMass w = 1`),
`boundaryEnergy w = 1 / (K (K + 1) (K + 2)) + boundaryEnergy (w - epanWeight K)`. -/
theorem boundaryEnergy_decompose_epan {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ}
    (hw : kernelMass w = 1) :
    boundaryEnergy w =
      1 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) +
      boundaryEnergy (fun j ↦ w j - epanWeight K j) := by
  let h : Fin K → ℝ := fun j ↦ w j - epanWeight K j
  have hmass : kernelMass h = 0 := by
    unfold kernelMass h
    rw [sum_sub_distrib]
    change kernelMass w - kernelMass (epanWeight K) = 0
    rw [hw, kernelMass_epanWeight hK, sub_self]
  have hcross : ∑ i : Fin (K + 1), kernelDiff (epanWeight K) i * kernelDiff h i = 0 := by
    rw [discrete_green_identity]
    simp_rw [epan_laplacian_const, ← sum_mul]
    change kernelMass h * _ = 0
    rw [hmass, zero_mul]
  have hepan_sq :
      ∑ i : Fin (K + 1), kernelDiff (epanWeight K) i ^ 2 =
        12 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
    simp_rw [sq]
    rw [discrete_green_identity]
    simp_rw [epan_laplacian_const, ← sum_mul]
    change kernelMass (epanWeight K) * _ = _
    rw [kernelMass_epanWeight hK, one_mul]
  have hsum :
      ∑ i : Fin (K + 1), kernelDiff w i ^ 2 =
        ∑ i : Fin (K + 1), kernelDiff (epanWeight K) i ^ 2 +
        2 * ∑ i : Fin (K + 1), kernelDiff (epanWeight K) i * kernelDiff h i +
        ∑ i : Fin (K + 1), kernelDiff h i ^ 2 := by
    have hpt (i : Fin (K + 1)) :
        kernelDiff w i ^ 2 =
          kernelDiff (epanWeight K) i ^ 2 +
          2 * (kernelDiff (epanWeight K) i * kernelDiff h i) +
          kernelDiff h i ^ 2 := by
      have hd : kernelDiff w i = kernelDiff (epanWeight K) i + kernelDiff h i := by
        have := kernelDiff_sub w (epanWeight K) i
        dsimp [h]
        linarith
      rw [hd]
      ring
    simp_rw [hpt, sum_add_distrib, ← mul_sum]
  unfold boundaryEnergy
  rw [hsum, hcross, hepan_sq]
  ring

/-- Exact boundary energy of the discrete Epanechnikov kernel. -/
theorem boundaryEnergy_epanWeight {K : ℕ} (hK : 1 ≤ K) :
    boundaryEnergy (epanWeight K) = 1 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  have h := boundaryEnergy_decompose_epan hK (kernelMass_epanWeight hK)
  have h0 (i : Fin (K + 1)) : kernelDiff (fun _ : Fin K ↦ (0 : ℝ)) i = 0 := by
    obtain ⟨v, hv⟩ := i
    cases v <;> simp [kernelDiff, padWeight]
  have hzero : boundaryEnergy (fun j ↦ epanWeight K j - epanWeight K j) = 0 := by
    unfold boundaryEnergy
    simp only [sub_self, h0, zero_pow two_ne_zero, sum_const_zero, zero_div]
  rw [hzero, add_zero] at h
  exact h

/-- **Discrete Epanechnikov Global Optimality (Theorem 3(c), lower bound):**
Every normalized kernel `w : Fin K → ℝ` (`K ≥ 1`) satisfies
`(1 / 12) ‖Δ w‖₂² ≥ 1 / (K (K + 1) (K + 2))`. -/
theorem boundaryEnergy_ge_epan {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ} (hw : kernelMass w = 1) :
    1 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) ≤ boundaryEnergy w := by
  rw [boundaryEnergy_decompose_epan hK hw]
  have hnn : 0 ≤ boundaryEnergy (fun j ↦ w j - epanWeight K j) := by
    unfold boundaryEnergy
    positivity
  linarith

/-- **Discrete Epanechnikov Global Strict Uniqueness (Theorem 3(c)):**
Equality `(1 / 12) ‖Δ w‖₂² = 1 / (K (K + 1) (K + 2))` holds for a normalized kernel `w`
if and only if `w = epanWeight K`. -/
theorem boundaryEnergy_eq_epan_iff {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ}
    (hw : kernelMass w = 1) :
    boundaryEnergy w = 1 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) ↔ w = epanWeight K := by
  constructor
  · intro heq
    have hdec := boundaryEnergy_decompose_epan hK hw
    have h0 : boundaryEnergy (fun j ↦ w j - epanWeight K j) = 0 := by linarith
    unfold boundaryEnergy at h0
    have hsum0 : ∑ i : Fin (K + 1), kernelDiff (fun j ↦ w j - epanWeight K j) i ^ 2 = 0 := by
      linarith
    have hall : ∀ i : Fin (K + 1), kernelDiff (fun j ↦ w j - epanWeight K j) i = 0 := by
      intro i
      have hsq0 : kernelDiff (fun j ↦ w j - epanWeight K j) i ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum0 i (mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    have hpad0 : ∀ m : ℕ, m < K → padWeight (fun j ↦ w j - epanWeight K j) m = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa [kernelDiff] using hall ⟨0, by omega⟩
      | succ m ih =>
        intro hm
        have hstep := hall ⟨m + 1, by omega⟩
        simp only [kernelDiff] at hstep
        have hm' := ih (by omega)
        linarith
    ext j
    have hj := hpad0 j.1 j.isLt
    simp only [padWeight, j.isLt, ↓reduceDIte] at hj
    linarith
  · rintro rfl
    exact boundaryEnergy_epanWeight hK

/-- Exact boundary energy of the uniform Boxcar kernel: `(1 / 12) ‖Δ w_Box‖₂² = 1 / (6 K²)`. -/
theorem boundaryEnergy_boxcarWeight {K : ℕ} (hK : 1 ≤ K) :
    boundaryEnergy (boxcarWeight K) = 1 / (6 * (K : ℝ) ^ 2) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  unfold boundaryEnergy
  let i0 : Fin (K + 1) := ⟨0, by omega⟩
  let iK : Fin (K + 1) := ⟨K, by omega⟩
  have hne : iK ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, iK] at this
    omega
  rw [← add_sum_erase _ _ (mem_univ i0),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hne, mem_univ iK⟩)]
  have hrest :
      ∑ i ∈ (univ.erase i0).erase iK, kernelDiff (boxcarWeight K) i ^ 2 = 0 := by
    apply sum_eq_zero
    intro i hi
    have hiK : i ≠ iK := (mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (mem_erase.mp (mem_erase.mp hi).2).1
    have hgt0 : 0 < i.1 := by
      have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      omega
    have hltK : i.1 < K := by
      have hiLt := i.isLt
      have hneK : i.1 ≠ K := fun h ↦ hiK (Fin.ext h)
      omega
    obtain ⟨m, hm⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
    have hmK : m < K := by omega
    have hm1K : m + 1 < K := by omega
    simp [kernelDiff, hm, padWeight, hmK, hm1K, boxcarWeight]
  have hv0 : kernelDiff (boxcarWeight K) i0 = 1 / (K : ℝ) := by
    simp [i0, kernelDiff, padWeight, show 0 < K by omega, boxcarWeight]
  have hvK : kernelDiff (boxcarWeight K) iK = -(1 / (K : ℝ)) := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have h1 : padWeight (boxcarWeight K) (m + 1) = 0 := by simp [padWeight, hm]
    have h2 : padWeight (boxcarWeight K) m = 1 / (K : ℝ) := by
      simp [padWeight, show m < K by omega, boxcarWeight]
    simp [iK, kernelDiff, hm, h1, h2]
  rw [hrest, hv0, hvK]
  field_simp [hK0]
  ring

/-- Exact Regime-I boundary-energy advantage of Epanechnikov over Boxcar:
`boundaryEnergy (boxcarWeight K) / boundaryEnergy (epanWeight K) = (K + 1)(K + 2) / (6 K)`. -/
theorem boundaryEnergy_boxcar_div_epan {K : ℕ} (hK : 1 ≤ K) :
    boundaryEnergy (boxcarWeight K) / boundaryEnergy (epanWeight K) =
      ((K : ℝ) + 1) * ((K : ℝ) + 2) / (6 * (K : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  rw [boundaryEnergy_boxcarWeight hK, boundaryEnergy_epanWeight hK]
  field_simp [hK0]

/-- **Completing-the-Square Decomposition for `‖w‖₂²` Around Boxcar (Regime III):**
For every `K ≥ 1` and normalized kernel `w : Fin K → ℝ`,
`‖w‖₂² = 1 / K + ∑ j, (w j - 1 / K)²`. -/
theorem kernelL2Sq_decompose_boxcar {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ}
    (hw : kernelMass w = 1) :
    kernelL2Sq w = 1 / (K : ℝ) + ∑ j : Fin K, (w j - boxcarWeight K j) ^ 2 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  unfold kernelL2Sq boxcarWeight
  have hexp :
      ∑ j : Fin K, (w j - 1 / (K : ℝ)) ^ 2 =
        (∑ j : Fin K, w j ^ 2) - 2 / (K : ℝ) * (∑ j : Fin K, w j) +
        (K : ℝ) * (1 / (K : ℝ)) ^ 2 := by
    have hpt (j : Fin K) :
        (w j - 1 / (K : ℝ)) ^ 2 =
          w j ^ 2 - (2 / (K : ℝ)) * w j + (1 / (K : ℝ)) ^ 2 := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hexp]
  change ∑ j : Fin K, w j ^ 2 =
    1 / (K : ℝ) + ((∑ j : Fin K, w j ^ 2) - 2 / (K : ℝ) * kernelMass w +
      (K : ℝ) * (1 / (K : ℝ)) ^ 2)
  rw [hw]
  field_simp [hK0]
  ring

/-- Exact squared `ℓ²` norm of the uniform Boxcar kernel: `‖w_Box‖₂² = 1 / K`. -/
theorem kernelL2Sq_boxcarWeight {K : ℕ} (hK : 1 ≤ K) :
    kernelL2Sq (boxcarWeight K) = 1 / (K : ℝ) := by
  have h := kernelL2Sq_decompose_boxcar hK (kernelMass_boxcarWeight hK)
  simpa using h

/-- **Regime-III Boxcar Global Optimality & Strict Uniqueness (Theorem 4(b)):**
For every `K ≥ 1` and normalized kernel `w : Fin K → ℝ`, `‖w‖₂² ≥ 1 / K`, with equality
if and only if `w = boxcarWeight K`. -/
theorem kernelL2Sq_ge_boxcar {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ} (hw : kernelMass w = 1) :
    1 / (K : ℝ) ≤ kernelL2Sq w := by
  rw [kernelL2Sq_decompose_boxcar hK hw]
  have hnn : 0 ≤ ∑ j : Fin K, (w j - boxcarWeight K j) ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Strict uniqueness of Boxcar for `‖w‖₂²` over normalized kernels. -/
theorem kernelL2Sq_eq_boxcar_iff {K : ℕ} (hK : 1 ≤ K) {w : Fin K → ℝ}
    (hw : kernelMass w = 1) :
    kernelL2Sq w = 1 / (K : ℝ) ↔ w = boxcarWeight K := by
  constructor
  · intro heq
    have hdec := kernelL2Sq_decompose_boxcar hK hw
    have hsum0 : ∑ j : Fin K, (w j - boxcarWeight K j) ^ 2 = 0 := by linarith
    ext j
    have hsq0 : (w j - boxcarWeight K j) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)).mp hsum0 j (mem_univ j)
    linarith [sq_eq_zero_iff.mp hsq0]
  · rintro rfl
    exact kernelL2Sq_boxcarWeight hK

private lemma sum_epan_sq_poly (K : ℕ) :
    30 * ∑ j ∈ range K, (((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2 =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) * ((K : ℝ) ^ 2 + 2 * (K : ℝ) + 2) := by
  have hfaul (n : ℕ) :
      6 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hcube (n : ℕ) :
      4 * ∑ j ∈ range n, ((j : ℝ) + 1) ^ 3 = ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hsplit :
        ∑ j ∈ range K, (((j : ℝ) + 1) * (((K + 1 : ℕ) : ℝ) - (j : ℝ))) ^ 2 =
          ∑ j ∈ range K, (((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2 +
          2 * ((K : ℝ) + 1) * ∑ j ∈ range K, ((j : ℝ) + 1) ^ 2 -
          2 * ∑ j ∈ range K, ((j : ℝ) + 1) ^ 3 +
          ∑ j ∈ range K, ((j : ℝ) + 1) ^ 2 := by
      simp_rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hsplit, mul_add, mul_add, mul_sub, mul_add, ih]
    have h2 := hfaul K
    have h3 := hcube K
    push_cast
    linear_combination (5 * (2 * ((K : ℝ) + 1) + 1)) * h2 - 15 * h3

/-- Exact squared `ℓ²` norm of the discrete Epanechnikov kernel:
`‖w_Ep‖₂² = 6 (K² + 2 K + 2) / (5 K (K + 1) (K + 2))`. -/
theorem kernelL2Sq_epanWeight {K : ℕ} (hK : 1 ≤ K) :
    kernelL2Sq (epanWeight K) =
      6 * ((K : ℝ) ^ 2 + 2 * (K : ℝ) + 2) /
        (5 * (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  have hden : (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) ≠ 0 := by positivity
  unfold kernelL2Sq epanWeight
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (6 * ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) /
    ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2))) ^ 2) K]
  have hfactor :
      ∑ j ∈ range K, (6 * ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ)) /
        ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2))) ^ 2 =
      (36 / ((K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2)) ^ 2) *
        ∑ j ∈ range K, (((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [div_pow, show (6 * ((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2 =
      36 * (((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2 by ring, div_mul_eq_mul_div]
  rw [hfactor]
  set S : ℝ := ∑ j ∈ range K, (((j : ℝ) + 1) * ((K : ℝ) - (j : ℝ))) ^ 2
  have hpoly : 30 * S =
      (K : ℝ) * ((K : ℝ) + 1) * ((K : ℝ) + 2) * ((K : ℝ) ^ 2 + 2 * (K : ℝ) + 2) :=
    sum_epan_sq_poly K
  field_simp [hden]
  linear_combination 6 * hpoly

/-- **Exact Regime-III Kernel Inversion Ratio (Theorem 4(b)):**
`‖w_Ep‖₂² / ‖w_Box‖₂² = 6 (K² + 2 K + 2) / (5 (K + 1) (K + 2))`,
strictly `> 1` for every `K ≥ 3` and strictly `< 6 / 5` for every `K ≥ 1`. -/
theorem kernelL2Sq_epan_div_boxcar {K : ℕ} (hK : 1 ≤ K) :
    kernelL2Sq (epanWeight K) / kernelL2Sq (boxcarWeight K) =
      6 * ((K : ℝ) ^ 2 + 2 * (K : ℝ) + 2) / (5 * ((K : ℝ) + 1) * ((K : ℝ) + 2)) := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  have hK2 : (K : ℝ) + 2 ≠ 0 := by positivity
  rw [kernelL2Sq_epanWeight hK, kernelL2Sq_boxcarWeight hK]
  field_simp [hK0, hK1, hK2]

/-- For every `K ≥ 3`, Epanechnikov is strictly worse than Boxcar in Regime III,
yet bounded strictly below the asymptotic `6 / 5` inversion limit. -/
theorem kernelL2Sq_inversion_bounds {K : ℕ} (hK : 3 ≤ K) :
    1 < kernelL2Sq (epanWeight K) / kernelL2Sq (boxcarWeight K) ∧
    kernelL2Sq (epanWeight K) / kernelL2Sq (boxcarWeight K) < 6 / 5 := by
  rw [kernelL2Sq_epan_div_boxcar (by omega)]
  have hden : 0 < 5 * ((K : ℝ) + 1) * ((K : ℝ) + 2) := by positivity
  have hKR : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  constructor
  · rw [one_lt_div hden]
    nlinarith
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 5)]
    nlinarith

/-- **Regime-III Pointwise Multiple Exclusivity Identity (Core of Theorem 4(b)):**
Whenever `K * (2 * n + K) ≤ d`, the contiguous span `(n², (n + K)²]` has length at most `d`,
so at most one multiple of `d` falls in the entire `K`-block and for EVERY kernel `w : Fin K → ℝ`,
`(∑ j, w j * M_d(n + j))² = ∑ j, w j² * M_d(n + j)`. -/
theorem regimeIII_multiples_sq_eq {K d n : ℕ} (hd : 1 ≤ d) (hspan : K * (2 * n + K) ≤ d)
    (w : Fin K → ℝ) :
    (∑ j : Fin K, w j * (multiplesInInterval d (n + j.1) : ℝ)) ^ 2 =
      ∑ j : Fin K, w j ^ 2 * (multiplesInInterval d (n + j.1) : ℝ) := by
  have hatmost :
      ∀ {a b : ℕ}, a ∈ Ioc (n ^ 2) ((n + K) ^ 2) → b ∈ Ioc (n ^ 2) ((n + K) ^ 2) →
        d ∣ a → d ∣ b → a = b := by
    intro a b ha hb hda hdb
    obtain ⟨ha1, ha2⟩ := mem_Ioc.mp ha
    obtain ⟨hb1, hb2⟩ := mem_Ioc.mp hb
    have hlen : (n + K) ^ 2 - n ^ 2 = K * (2 * n + K) := by
      have hsq : (n + K) ^ 2 = n ^ 2 + K * (2 * n + K) := by ring
      omega
    obtain ⟨ka, rfl⟩ := hda
    obtain ⟨kb, rfl⟩ := hdb
    have hle : d * ka ≤ d * kb ∨ d * kb ≤ d * ka := le_total _ _
    rcases hle with h | h
    · have hle_k : ka ≤ kb := Nat.le_of_mul_le_mul_left h hd
      have hlt : d * kb - d * ka < d := by omega
      have hdif : d * (kb - ka) = d * kb - d * ka := Nat.mul_sub_left_distrib d kb ka
      have h0 : kb - ka = 0 := by nlinarith
      have : ka = kb := by omega
      rw [this]
    · have hle_k : kb ≤ ka := Nat.le_of_mul_le_mul_left h hd
      have hlt : d * ka - d * kb < d := by omega
      have hdif : d * (ka - kb) = d * ka - d * kb := Nat.mul_sub_left_distrib d ka kb
      have h0 : ka - kb = 0 := by nlinarith
      have : ka = kb := by omega
      rw [this]
  have hsub (j : Fin K) :
      Ioc ((n + j.1) ^ 2) ((n + j.1 + 1) ^ 2) ⊆ Ioc (n ^ 2) ((n + K) ^ 2) := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
    refine mem_Ioc.mpr ⟨lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) h1,
      le_trans h2 (Nat.pow_le_pow_left (by have := j.isLt; omega) 2)⟩
  have hcard_le (j : Fin K) : multiplesInInterval d (n + j.1) ≤ 1 := by
    unfold multiplesInInterval
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haI, had⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbd⟩ := mem_filter.mp hb
    exact hatmost (hsub j haI) (hsub j hbI) had hbd
  have hdisj (i j : Fin K) (hij : i ≠ j) :
      multiplesInInterval d (n + i.1) * multiplesInInterval d (n + j.1) = 0 := by
    by_contra hne
    have hi_pos : 0 < multiplesInInterval d (n + i.1) :=
      Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hj_pos : 0 < multiplesInInterval d (n + j.1) :=
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hi_pos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hj_pos
    obtain ⟨haI, had⟩ := mem_filter.mp ha
    obtain ⟨hbI, hbd⟩ := mem_filter.mp hb
    have hab : a = b := hatmost (hsub i haI) (hsub j hbI) had hbd
    subst hab
    obtain ⟨ha1, ha2⟩ := mem_Ioc.mp haI
    obtain ⟨hb1, hb2⟩ := mem_Ioc.mp hbI
    have hne' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (n + i.1 + 1) ^ 2 ≤ (n + j.1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    · have : (n + j.1 + 1) ^ 2 ≤ (n + i.1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  rw [sq, sum_mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · have hle := hcard_le i
    have hsq : ((multiplesInInterval d (n + i.1) : ℝ)) ^ 2 =
        (multiplesInInterval d (n + i.1) : ℝ) := by
      have : multiplesInInterval d (n + i.1) = 0 ∨ multiplesInInterval d (n + i.1) = 1 := by omega
      rcases this with h | h <;> simp [h]
    linear_combination w i ^ 2 * hsq
  · intro j _ hji
    have h0 : multiplesInInterval d (n + i.1) * multiplesInInterval d (n + j.1) = 0 :=
      hdisj i j hji.symm
    have h0R : (multiplesInInterval d (n + i.1) : ℝ) * (multiplesInInterval d (n + j.1) : ℝ) = 0 :=
      by exact_mod_cast h0
    linear_combination w i * w j * h0R
  · intro hi; exact absurd (mem_univ i) hi

/-! ### Section 4: Principal Jordan-Totient Gram Kernel `Σ_prin` — PSD & CRT Factorization -/

/-- Jordan's second totient function `J₂(g) = #{(a, b) ∈ [0, g)² : gcd(a, b, g) = 1}`. -/
def jordanTotient2 (g : ℕ) : ℕ :=
  #{p ∈ range g ×ˢ range g | Nat.gcd (Nat.gcd p.1 p.2) g = 1}

/-- The principal multiplicative Gram kernel
`Σ_prin(d₁, d₂) = (gcd(d₁, d₂)² - 1) / (6 d₁ d₂)`. -/
noncomputable def prinGram (d₁ d₂ : ℕ) : ℝ :=
  ((Nat.gcd d₁ d₂ : ℝ) ^ 2 - 1) / (6 * (d₁ : ℝ) * (d₂ : ℝ))

@[simp]
theorem jordanTotient2_zero : jordanTotient2 0 = 0 := by decide

@[simp]
theorem jordanTotient2_one : jordanTotient2 1 = 1 := by decide

/-- Divisor-sum identity for Jordan's second totient: `∑_{q ∣ g} J₂(q) = g²` for every `g ≥ 1`. -/
theorem sum_divisors_jordanTotient2 {g : ℕ} (hg : 1 ≤ g) :
    ∑ q ∈ g.divisors, jordanTotient2 q = g ^ 2 := by
  have hcard : (range g ×ˢ range g).card = g ^ 2 := by
    rw [card_product, card_range, sq]
  rw [← hcard]
  have hmaps : ∀ p ∈ range g ×ˢ range g, g / Nat.gcd (Nat.gcd p.1 p.2) g ∈ g.divisors := by
    intro p _
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), by omega⟩
  have hfilt : (range g ×ˢ range g).filter
      (fun p ↦ g / Nat.gcd (Nat.gcd p.1 p.2) g ∈ g.divisors) = range g ×ˢ range g :=
    filter_true_of_mem hmaps
  rw [← hfilt, ← Finset.sum_card_fiberwise_eq_card_filter (range g ×ˢ range g) g.divisors
    (fun p ↦ g / Nat.gcd (Nat.gcd p.1 p.2) g)]
  apply sum_congr rfl
  intro q hq
  have hqg : q ∣ g := Nat.dvd_of_mem_divisors hq
  have hqpos : 0 < q := Nat.pos_of_mem_divisors hq
  set d := g / q
  have hdg : d * q = g := by rw [mul_comm]; exact Nat.mul_div_cancel' hqg
  have hdpos : 0 < d := Nat.div_pos (Nat.le_of_dvd hg hqg) hqpos
  unfold jordanTotient2
  refine Finset.card_bij (fun p _ ↦ (d * p.1, d * p.2)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    obtain ⟨hxy, hcop⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    have hxq : x < q := mem_range.mp hx
    have hyq : y < q := mem_range.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
    · rw [← hdg]; exact Nat.mul_lt_mul_of_pos_left hxq hdpos
    · rw [← hdg]; exact Nat.mul_lt_mul_of_pos_left hyq hdpos
    · have hgcd : Nat.gcd (Nat.gcd (d * x) (d * y)) g = d := by
        rw [← hdg, Nat.gcd_mul_left, Nat.gcd_mul_left, hcop, mul_one]
      rw [hgcd, ← hdg, Nat.mul_div_cancel_left q hdpos]
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hdpos heq.1)
      (Nat.eq_of_mul_eq_mul_left hdpos heq.2)
  · intro ⟨a, b⟩ hab
    obtain ⟨hmem, hdivq⟩ := mem_filter.mp hab
    obtain ⟨ha, hb⟩ := mem_product.mp hmem
    have hag : a < g := mem_range.mp ha
    have hbg : b < g := mem_range.mp hb
    set m := Nat.gcd (Nat.gcd a b) g
    have hmg : m ∣ g := Nat.gcd_dvd_right _ _
    have hm_eq : m = d := by
      have h1 : m * q = g := by
        rw [← hdivq]
        exact Nat.mul_div_cancel' hmg
      exact Nat.eq_of_mul_eq_mul_right hqpos (h1.trans hdg.symm)
    have hda : d ∣ a := hm_eq ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left a b)
    have hdb : d ∣ b := hm_eq ▸ dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right a b)
    refine ⟨(a / d, b / d), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, hdg]; exact hag)
      · exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, hdg]; exact hbg)
      · have h1 : d * Nat.gcd (Nat.gcd (a / d) (b / d)) q = d * 1 := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hda,
            Nat.mul_div_cancel' hdb, hdg, mul_one]
          exact hm_eq
        exact Nat.eq_of_mul_eq_mul_left hdpos h1
    · exact Prod.ext (Nat.mul_div_cancel' hda) (Nat.mul_div_cancel' hdb)

/-- Möbius inversion formula for Jordan's second totient:
`J₂(g) = ∑_{d ∣ g} μ(g / d) * d²` for every `g ≥ 1`. -/
theorem jordanTotient2_eq_sum_moebius {g : ℕ} (hg : 1 ≤ g) :
    (jordanTotient2 g : ℤ) = ∑ d ∈ g.divisors, μ (g / d) * (d : ℤ) ^ 2 := by
  have hsum : ∀ n : ℕ, n > 0 → ∑ q ∈ n.divisors, (jordanTotient2 q : ℤ) = (n : ℤ) ^ 2 := by
    intro n hn
    exact_mod_cast sum_divisors_jordanTotient2 hn
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) g hg
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ μ x * (y : ℤ) ^ 2)] at hinv
  exact hinv.symm

/-- Multiplicativity of Jordan's second totient on coprime moduli. -/
theorem jordanTotient2_mul_coprime {g₁ g₂ : ℕ} (hcop : g₁.Coprime g₂) :
    jordanTotient2 (g₁ * g₂) = jordanTotient2 g₁ * jordanTotient2 g₂ := by
  by_cases h₁ : g₁ = 0
  · subst h₁; simp
  by_cases h₂ : g₂ = 0
  · subst h₂; simp
  have hg₁ : 0 < g₁ := Nat.pos_of_ne_zero h₁
  have hg₂ : 0 < g₂ := Nat.pos_of_ne_zero h₂
  have : NeZero g₁ := ⟨h₁⟩
  have : NeZero g₂ := ⟨h₂⟩
  have : NeZero (g₁ * g₂) := ⟨Nat.mul_ne_zero h₁ h₂⟩
  let e : ZMod (g₁ * g₂) ≃+* ZMod g₁ × ZMod g₂ := ZMod.chineseRemainder hcop
  have hgcd_mod (a b m : ℕ) : Nat.gcd (Nat.gcd (a % m) (b % m)) m = Nat.gcd (Nat.gcd a b) m := by
    have h1 (x : ℕ) : Nat.gcd (x % m) m = Nat.gcd x m := by
      rw [← Nat.gcd_rec m x, Nat.gcd_comm]
    rw [Nat.gcd_assoc, h1 b, ← Nat.gcd_assoc, Nat.gcd_comm (a % m) b, Nat.gcd_assoc, h1 a,
      ← Nat.gcd_assoc, Nat.gcd_comm b a]
  unfold jordanTotient2
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p _ ↦ ((p.1 % g₁, p.2 % g₁), (p.1 % g₂, p.2 % g₂))) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    obtain ⟨hab, hgcd⟩ := mem_filter.mp hp
    have hcop_ab : Nat.Coprime (Nat.gcd a b) (g₁ * g₂) := hgcd
    obtain ⟨hc1, hc2⟩ := Nat.coprime_mul_iff_right.mp hcop_ab
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt a hg₁), mem_range.mpr (Nat.mod_lt b hg₁)⟩, ?_⟩,
      mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt a hg₂), mem_range.mpr (Nat.mod_lt b hg₂)⟩, ?_⟩⟩
    · rw [hgcd_mod]; exact hc1
    · rw [hgcd_mod]; exact hc2
  · intro ⟨a₁, b₁⟩ h₁' ⟨a₂, b₂⟩ h₂' heq
    obtain ⟨ha₁, hb₁⟩ := mem_product.mp (mem_filter.mp h₁').1
    obtain ⟨ha₂, hb₂⟩ := mem_product.mp (mem_filter.mp h₂').1
    simp only [Prod.mk.injEq] at heq
    have ha_mod : a₁ ≡ a₂ [MOD g₁ * g₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1.1, heq.2.1⟩
    have hb_mod : b₁ ≡ b₂ [MOD g₁ * g₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1.2, heq.2.2⟩
    unfold Nat.ModEq at ha_mod hb_mod
    rw [Nat.mod_eq_of_lt (mem_range.mp ha₁), Nat.mod_eq_of_lt (mem_range.mp ha₂)] at ha_mod
    rw [Nat.mod_eq_of_lt (mem_range.mp hb₁), Nat.mod_eq_of_lt (mem_range.mp hb₂)] at hb_mod
    exact Prod.ext ha_mod hb_mod
  · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    obtain ⟨hmem1, hcop1⟩ := mem_filter.mp hp1
    obtain ⟨hmem2, hcop2⟩ := mem_filter.mp hp2
    obtain ⟨ha₁, hb₁⟩ := mem_product.mp hmem1
    obtain ⟨ha₂, hb₂⟩ := mem_product.mp hmem2
    let a := (e.symm ((a₁ : ZMod g₁), (a₂ : ZMod g₂))).val
    let b := (e.symm ((b₁ : ZMod g₁), (b₂ : ZMod g₂))).val
    have ha_mod1 : a % g₁ = a₁ := by
      have h := congrArg (fun x : ZMod g₁ × ZMod g₂ ↦ x.1.val)
        (e.apply_symm_apply ((a₁ : ZMod g₁), (a₂ : ZMod g₂)))
      dsimp only at h
      have hl : (e (e.symm ((a₁ : ZMod g₁), (a₂ : ZMod g₂)))).1.val = a % g₁ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast]
        exact ZMod.val_natCast _ _
      rw [hl, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha₁)] at h
      exact h
    have ha_mod2 : a % g₂ = a₂ := by
      have h := congrArg (fun x : ZMod g₁ × ZMod g₂ ↦ x.2.val)
        (e.apply_symm_apply ((a₁ : ZMod g₁), (a₂ : ZMod g₂)))
      dsimp only at h
      have hl : (e (e.symm ((a₁ : ZMod g₁), (a₂ : ZMod g₂)))).2.val = a % g₂ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast]
        exact ZMod.val_natCast _ _
      rw [hl, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp ha₂)] at h
      exact h
    have hb_mod1 : b % g₁ = b₁ := by
      have h := congrArg (fun x : ZMod g₁ × ZMod g₂ ↦ x.1.val)
        (e.apply_symm_apply ((b₁ : ZMod g₁), (b₂ : ZMod g₂)))
      dsimp only at h
      have hl : (e (e.symm ((b₁ : ZMod g₁), (b₂ : ZMod g₂)))).1.val = b % g₁ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast]
        exact ZMod.val_natCast _ _
      rw [hl, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hb₁)] at h
      exact h
    have hb_mod2 : b % g₂ = b₂ := by
      have h := congrArg (fun x : ZMod g₁ × ZMod g₂ ↦ x.2.val)
        (e.apply_symm_apply ((b₁ : ZMod g₁), (b₂ : ZMod g₂)))
      dsimp only at h
      have hl : (e (e.symm ((b₁ : ZMod g₁), (b₂ : ZMod g₂)))).2.val = b % g₂ := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (e.symm _), map_natCast]
        exact ZMod.val_natCast _ _
      rw [hl, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hb₂)] at h
      exact h
    refine ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr (ZMod.val_lt _), mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩, ?_⟩
    · apply Nat.coprime_mul_iff_right.mpr
      constructor
      · change Nat.gcd (Nat.gcd a b) g₁ = 1
        rw [← hgcd_mod, ha_mod1, hb_mod1]
        exact hcop1
      · change Nat.gcd (Nat.gcd a b) g₂ = 1
        rw [← hgcd_mod, ha_mod2, hb_mod2]
        exact hcop2
    · simp only [ha_mod1, ha_mod2, hb_mod1, hb_mod2]

/-- Prime-power formula for Jordan's second totient:
`J₂(p^k) = p^(2 k) - p^(2 (k - 1))` for prime `p` and `k ≥ 1`. -/
theorem jordanTotient2_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    jordanTotient2 (p ^ k) = p ^ (2 * k) - p ^ (2 * (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h1 := sum_divisors_jordanTotient2 (g := p ^ (m + 1)) (pow_pos hp.pos _)
  have h2 := sum_divisors_jordanTotient2 (g := p ^ m) (pow_pos hp.pos _)
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h1 h2
  simp only [Function.Embedding.coeFn_mk] at h1 h2
  rw [sum_range_succ, h2] at h1
  have hp1 : (p ^ (m + 1)) ^ 2 = p ^ (2 * (m + 1)) := by rw [← pow_mul, mul_comm]
  have hp2 : (p ^ m) ^ 2 = p ^ (2 * m) := by rw [← pow_mul, mul_comm]
  rw [hp1] at h1
  rw [hp2] at h1
  simp only [Nat.add_sub_cancel]
  omega

/-- Euler product formula for Jordan's second totient:
`J₂(g) = g² ∏_{p ∣ g} (1 - 1 / p²)` for every `g ≥ 1`. -/
theorem jordanTotient2_euler_product {g : ℕ} (hg : 1 ≤ g) :
    (jordanTotient2 g : ℝ) =
      (g : ℝ) ^ 2 * ∏ p ∈ g.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases hg1 : g = 1
    · subst hg1; simp
    · obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
      let k := g.factorization p
      let m := g / p ^ k
      have hk : 1 ≤ k := by
        have hmem : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg, by omega⟩
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
      have hpk_dvd : p ^ k ∣ g := Nat.ordProj_dvd g p
      have hgm : p ^ k * m = g := Nat.mul_div_cancel' hpk_dvd
      have hnot_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hg hpk_dvd) (pow_pos hp.pos _)
      have hm_lt : m < g := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc
          m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt hm_pos
          _ = g := hgm
      have hpf_eq : g.primeFactors = insert p m.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, mem_insert, ne_eq]
        constructor
        · rintro ⟨hq, hqg, _⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right
            refine ⟨hq, ?_, by omega⟩
            rw [← hgm] at hqg
            have hqcop : q.Coprime (p ^ k) :=
              ((Nat.coprime_primes hq hp).mpr hqp).pow_right k
            exact hqcop.dvd_of_dvd_mul_left hqg
        · rintro (rfl | ⟨hq, hqm, _⟩)
          · exact ⟨hp, hpg, by omega⟩
          · exact ⟨hq, dvd_trans hqm (hgm ▸ dvd_mul_left m _), by omega⟩
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact hnot_dvd (Nat.dvd_of_mem_primeFactors hmem)
      have hmul : jordanTotient2 g = jordanTotient2 (p ^ k) * jordanTotient2 m := by
        rw [← hgm, jordanTotient2_mul_coprime hcop]
      have hpk_formula :
          (jordanTotient2 (p ^ k) : ℝ) = ((p ^ k : ℕ) : ℝ) ^ 2 * (1 - 1 / (p : ℝ) ^ 2) := by
        rw [jordanTotient2_prime_pow hp hk]
        have hle : p ^ (2 * (k - 1)) ≤ p ^ (2 * k) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        rw [Nat.cast_sub hle]
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have h2k : 2 * k = 2 * (k - 1) + 2 := by omega
        push_cast
        have hp2k : (p : ℝ) ^ (2 * k) = (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ 2 := by
          rw [h2k, pow_add]
        have hpk2 : ((p : ℝ) ^ k) ^ 2 = (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ 2 := by
          rw [← pow_mul, mul_comm, hp2k]
        rw [hp2k, hpk2]
        field_simp [hpR]
      rw [hmul, Nat.cast_mul, hpk_formula, ih m hm_lt hm_pos, hpf_eq,
        Finset.prod_insert hp_not_mem, ← hgm, Nat.cast_mul]
      ring

/-- **Exact Coprime Vanishing of `prinGram`:**
Whenever `Nat.Coprime d₁ d₂`, `prinGram d₁ d₂ = 0`. -/
theorem prinGram_coprime_eq_zero {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    prinGram d₁ d₂ = 0 := by
  unfold prinGram
  rw [hcop.gcd_eq_one]
  norm_num

/-- Exact diagonal value of `prinGram`: `prinGram d d = (1 - 1 / d²) / 6` for `d ≥ 1`. -/
theorem prinGram_diag {d : ℕ} (hd : 1 ≤ d) :
    prinGram d d = (1 - 1 / (d : ℝ) ^ 2) / 6 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold prinGram
  rw [Nat.gcd_self]
  field_simp [hd0]

/-- **Jordan-Totient Spectral Decomposition of `prinGram` (Theorem 5(a)):**
For all positive `d₁, d₂`,
`prinGram d₁ d₂ = (1 / (6 d₁ d₂)) ∑_{q ∣ gcd(d₁, d₂), q > 1} J₂(q)`. -/
theorem prinGram_eq_sum_jordanTotient2 {d₁ d₂ : ℕ} (h₁ : 1 ≤ d₁) (_h₂ : 1 ≤ d₂) :
    prinGram d₁ d₂ =
      (1 / (6 * (d₁ : ℝ) * (d₂ : ℝ))) *
        ∑ q ∈ (Nat.gcd d₁ d₂).divisors.erase 1, (jordanTotient2 q : ℝ) := by
  set g := Nat.gcd d₁ d₂
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ h₁
  have hsum := congrArg (Nat.cast (R := ℝ)) (sum_divisors_jordanTotient2 hg)
  rw [Nat.cast_sum, Nat.cast_pow,
    ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega)), jordanTotient2_one,
    Nat.cast_one] at hsum
  have hsub : ∑ q ∈ g.divisors.erase 1, (jordanTotient2 q : ℝ) = (g : ℝ) ^ 2 - 1 := by linarith
  rw [hsub]
  unfold prinGram
  ring

/-- **Exact Sum-of-Squares Diagonalization of `prinGram` (Theorem 5(a)):**
For every cutoff `D` and every weight function `w : ℕ → ℝ`,
`∑_{d₁, d₂ ∈ [1, D]} w d₁ * w d₂ * prinGram d₁ d₂ = (1/6) ∑_{q=2}^D J₂(q) (∑_{q∣d≤D} w d / d)²`. -/
theorem prinGram_quadratic_eq_sum_sq (D : ℕ) (w : ℕ → ℝ) :
    ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, w d₁ * w d₂ * prinGram d₁ d₂ =
      (1 / 6 : ℝ) * ∑ q ∈ Icc 2 D, (jordanTotient2 q : ℝ) *
        (∑ d ∈ Icc 1 D with q ∣ d, w d / (d : ℝ)) ^ 2 := by
  have hrew (d₁ d₂ : ℕ) (hd₁ : d₁ ∈ Icc 1 D) (hd₂ : d₂ ∈ Icc 1 D) :
      w d₁ * w d₂ * prinGram d₁ d₂ =
        (1 / 6 : ℝ) * ∑ q ∈ Icc 2 D,
          if q ∣ d₁ ∧ q ∣ d₂ then (jordanTotient2 q : ℝ) * (w d₁ / d₁) * (w d₂ / d₂) else 0 := by
    have h₁ : 1 ≤ d₁ := (mem_Icc.mp hd₁).1
    have h₂ : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
    have hD₁ : d₁ ≤ D := (mem_Icc.mp hd₁).2
    rw [prinGram_eq_sum_jordanTotient2 h₁ h₂]
    have hfilt :
        (Icc 2 D).filter (fun q ↦ q ∣ d₁ ∧ q ∣ d₂) = (Nat.gcd d₁ d₂).divisors.erase 1 := by
      ext q
      simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors, ne_eq]
      constructor
      · rintro ⟨⟨hq2, _⟩, hq1, hq2'⟩
        exact ⟨by omega, Nat.dvd_gcd hq1 hq2', (Nat.gcd_pos_of_pos_left d₂ h₁).ne'⟩
      · rintro ⟨hqne, hqg, _⟩
        have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqg (Nat.gcd_pos_of_pos_left d₂ h₁)
        have hq1 : q ∣ d₁ := dvd_trans hqg (Nat.gcd_dvd_left d₁ d₂)
        have hq2' : q ∣ d₂ := dvd_trans hqg (Nat.gcd_dvd_right d₁ d₂)
        have hqD : q ≤ D := le_trans (Nat.le_of_dvd h₁ hq1) hD₁
        exact ⟨⟨by omega, hqD⟩, hq1, hq2'⟩
    rw [← sum_filter, hfilt]
    have hmul :
        ∑ q ∈ (Nat.gcd d₁ d₂).divisors.erase 1,
            (jordanTotient2 q : ℝ) * (w d₁ / (d₁ : ℝ)) * (w d₂ / (d₂ : ℝ)) =
          (w d₁ / (d₁ : ℝ)) * (w d₂ / (d₂ : ℝ)) *
            ∑ q ∈ (Nat.gcd d₁ d₂).divisors.erase 1, (jordanTotient2 q : ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring
    rw [hmul]
    ring
  calc
    ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, w d₁ * w d₂ * prinGram d₁ d₂
        = ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D,
            (1 / 6 : ℝ) * ∑ q ∈ Icc 2 D,
              if q ∣ d₁ ∧ q ∣ d₂ then
                (jordanTotient2 q : ℝ) * (w d₁ / d₁) * (w d₂ / d₂)
              else 0 := by
          apply sum_congr rfl
          intro d₁ hd₁
          exact sum_congr rfl fun d₂ hd₂ ↦ hrew d₁ d₂ hd₁ hd₂
    _ = (1 / 6 : ℝ) * ∑ q ∈ Icc 2 D, ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D,
          if q ∣ d₁ ∧ q ∣ d₂ then
            (jordanTotient2 q : ℝ) * (w d₁ / d₁) * (w d₂ / d₂)
          else 0 := by
          simp_rw [← mul_sum]
          congr 1
          calc
            ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, ∑ q ∈ Icc 2 D,
                (if q ∣ d₁ ∧ q ∣ d₂ then
                  (jordanTotient2 q : ℝ) * (w d₁ / d₁) * (w d₂ / d₂)
                else 0)
                = ∑ d₁ ∈ Icc 1 D, ∑ q ∈ Icc 2 D, ∑ d₂ ∈ Icc 1 D,
                    (if q ∣ d₁ ∧ q ∣ d₂ then
                      (jordanTotient2 q : ℝ) * (w d₁ / d₁) * (w d₂ / d₂)
                    else 0) :=
                  sum_congr rfl fun _ _ ↦ sum_comm
            _ = _ := sum_comm
    _ = (1 / 6 : ℝ) * ∑ q ∈ Icc 2 D, (jordanTotient2 q : ℝ) *
          (∑ d ∈ Icc 1 D with q ∣ d, w d / (d : ℝ)) ^ 2 := by
          congr 1
          apply sum_congr rfl
          intro q _
          rw [sq, sum_mul_sum, mul_sum]
          simp_rw [mul_sum, sum_filter]
          apply sum_congr rfl
          intro d₁ _
          by_cases hq1 : q ∣ d₁
          · simp only [hq1, true_and, ↓reduceIte]
            apply sum_congr rfl
            intro d₂ _
            split_ifs <;> ring
          · simp [hq1]

/-- **Positive Semidefiniteness of `prinGram` (Theorem 5(a)):**
For every cutoff `D` and every weight vector `w : ℕ → ℝ`, the quadratic form of `prinGram`
is nonnegative. -/
theorem prinGram_posSemidef (D : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, w d₁ * w d₂ * prinGram d₁ d₂ := by
  rw [prinGram_quadratic_eq_sum_sq]
  apply mul_nonneg (by norm_num)
  apply sum_nonneg
  intro q _
  positivity

/-! ### Section 5: Exact Charnes–Cooper Convex-QP Bijection & Strict Feasibility -/

/-- Active sieve divisor support `ℳ = {d ∣ P : 2 ≤ d ≤ D}`. -/
def sieveSupport (P D : ℕ) : Finset ℕ :=
  P.divisors.filter (fun d ↦ 2 ≤ d ∧ d ≤ D)

/-- Linear sieve main-term density `G(λ) = ∑_{d ∣ P} λ(d) / d`. -/
noncomputable def sieveMainTerm (P : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ P.divisors, lam d / (d : ℝ)

/-- Valid lower-bound sieve weight cone `ℒ_low(P, D)`:
`λ(1) = 1`, supported on `{1} ∪ sieveSupport P D`, and `∑_{d ∣ g} λ(d) ≤ 0` for all `1 < g ∣ P`. -/
def IsLowerSieve (P D : ℕ) (lam : ℕ → ℝ) : Prop :=
  lam 1 = 1 ∧
  (∀ d, d ≠ 1 → d ∉ sieveSupport P D → lam d = 0) ∧
  ∀ g ∈ P.divisors.erase 1, ∑ d ∈ g.divisors, lam d ≤ 0

/-- Feasible polyhedron for the homogenized Charnes–Cooper convex QP:
`x` is supported on `{1} ∪ sieveSupport P D` (with `x 1` playing the role of `x₀`),
`sieveMainTerm P x = 1`, and `∑_{d ∣ g} x(d) ≤ 0` for all `1 < g ∣ P`. -/
def IsHomogQPFeasible (P D : ℕ) (x : ℕ → ℝ) : Prop :=
  (∀ d, d ≠ 1 → d ∉ sieveSupport P D → x d = 0) ∧
  sieveMainTerm P x = 1 ∧
  ∀ g ∈ P.divisors.erase 1, ∑ d ∈ g.divisors, x d ≤ 0

/-- 2-homogeneity predicate for a quadratic sieve variance functional `Q`. -/
def IsQuadHomog2 (Q : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (f : ℕ → ℝ), Q (fun d ↦ c * f d) = c ^ 2 * Q f

/-- Euler product identity for the Möbius reciprocal divisor sum:
`∑_{h ∣ m} μ(h) / h = ∏_{p ∣ m} (1 - 1 / p)` for every `m ≥ 1`. -/
theorem sum_divisors_moebius_div {m : ℕ} (hm : 1 ≤ m) :
    ∑ h ∈ m.divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) =
      ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1; simp
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      let k := m.factorization p
      let r := m / p ^ k
      have hk : 1 ≤ k :=
        Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩))
      have hpk_dvd : p ^ k ∣ m := Nat.ordProj_dvd m p
      have hmr : p ^ k * r = m := Nat.mul_div_cancel' hpk_dvd
      have hnot_dvd : ¬ p ∣ r := Nat.not_dvd_ordCompl hp (by omega)
      have hcop : (p ^ k).Coprime r := (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left k
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hm hpk_dvd) (pow_pos hp.pos _)
      have hr_lt : r < m := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc
          r = 1 * r := (one_mul r).symm
          _ < p ^ k * r := Nat.mul_lt_mul_of_pos_right hpk_gt hr_pos
          _ = m := hmr
      have hdiv_factor :
          ∑ h ∈ m.divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) =
            (∑ a ∈ (p ^ k).divisors, ((μ a : ℤ) : ℝ) / (a : ℝ)) *
            (∑ b ∈ r.divisors, ((μ b : ℤ) : ℝ) / (b : ℝ)) := by
        rw [sum_mul_sum]
        symm
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun ab _ ↦ ab.1 * ab.2) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          exact Nat.mem_divisors.mpr
            ⟨hmr ▸ mul_dvd_mul (Nat.dvd_of_mem_divisors ha) (Nat.dvd_of_mem_divisors hb),
              by omega⟩
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          obtain ⟨ha₁, hb₁⟩ := mem_product.mp h₁
          obtain ⟨ha₂, hb₂⟩ := mem_product.mp h₂
          have ha₁_dvd := Nat.dvd_of_mem_divisors ha₁
          have ha₂_dvd := Nat.dvd_of_mem_divisors ha₂
          have hb₁_dvd := Nat.dvd_of_mem_divisors hb₁
          have hb₂_dvd := Nat.dvd_of_mem_divisors hb₂
          have hcop12 : a₁.Coprime b₂ := hcop.coprime_dvd_left ha₁_dvd |>.coprime_dvd_right hb₂_dvd
          have hcop21 : a₂.Coprime b₁ := hcop.coprime_dvd_left ha₂_dvd |>.coprime_dvd_right hb₁_dvd
          have ha_eq : a₁ = a₂ := Nat.dvd_antisymm
            (hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
            (hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
          subst ha_eq
          have ha_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
          exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha_pos heq)
        · intro h hh
          have hhm : h ∣ p ^ k * r := hmr.symm ▸ Nat.dvd_of_mem_divisors hh
          refine ⟨(Nat.gcd h (p ^ k), Nat.gcd h r),
            mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, (pow_pos hp.pos _).ne'⟩,
              Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, ?_⟩
          have hcop_g : (Nat.gcd h (p ^ k)).Coprime (Nat.gcd h r) :=
            hcop.coprime_dvd_left (Nat.gcd_dvd_right _ _) |>.coprime_dvd_right
              (Nat.gcd_dvd_right _ _)
          apply Nat.dvd_antisymm
          · exact hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
          · set g1 := Nat.gcd h (p ^ k)
            have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_right h (pow_pos hp.pos _)
            have hg1h : g1 ∣ h := Nat.gcd_dvd_left h (p ^ k)
            have hg1p : g1 ∣ p ^ k := Nat.gcd_dvd_right h (p ^ k)
            have htcop : (h / g1).Coprime (p ^ k / g1) := Nat.coprime_div_gcd_div_gcd hg1_pos
            have htdvd : h / g1 ∣ (p ^ k / g1) * r := by
              have hmul : g1 * (h / g1) ∣ g1 * ((p ^ k / g1) * r) := by
                rw [Nat.mul_div_cancel' hg1h, ← mul_assoc, Nat.mul_div_cancel' hg1p]
                exact hhm
              exact (mul_dvd_mul_iff_left hg1_pos.ne').mp hmul
            have htr : h / g1 ∣ r := htcop.dvd_of_dvd_mul_left htdvd
            have hth : h / g1 ∣ h := Nat.div_dvd_of_dvd hg1h
            have htg2 : h / g1 ∣ Nat.gcd h r := Nat.dvd_gcd hth htr
            calc
              h = g1 * (h / g1) := (Nat.mul_div_cancel' hg1h).symm
              _ ∣ g1 * Nat.gcd h r := mul_dvd_mul_left g1 htg2
        · intro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := mem_product.mp hab
          have hab_cop : a.Coprime b :=
            hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha) |>.coprime_dvd_right
              (Nat.dvd_of_mem_divisors hb)
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab_cop]
          push_cast
          ring
      have hpk_sum : ∑ a ∈ (p ^ k).divisors, ((μ a : ℤ) : ℝ) / (a : ℝ) = 1 - 1 / (p : ℝ) := by
        rw [Nat.divisors_prime_pow hp, Finset.sum_map]
        simp only [Function.Embedding.coeFn_mk]
        obtain ⟨t, ht⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
        rw [ht, sum_range_succ', pow_zero, ArithmeticFunction.moebius_apply_one, Int.cast_one,
          Nat.cast_one, div_one, sum_range_succ', pow_one,
          ArithmeticFunction.moebius_apply_prime hp]
        have htail : ∑ x ∈ range t, ((μ (p ^ (x + 1 + 1)) : ℤ) : ℝ) / ((p ^ (x + 1 + 1) : ℕ) : ℝ) =
            0 := by
          apply sum_eq_zero
          intro x _
          rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega),
            ite_eq_right (by omega : x + 1 + 1 ≠ 1)]
          simp
        rw [htail, zero_add]
        push_cast
        ring
      have hpf_eq : m.primeFactors = insert p r.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, mem_insert, ne_eq]
        constructor
        · rintro ⟨hq, hqm, _⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right
            refine ⟨hq, ?_, by omega⟩
            rw [← hmr] at hqm
            exact (((Nat.coprime_primes hq hp).mpr hqp).pow_right k).dvd_of_dvd_mul_left hqm
        · rintro (rfl | ⟨hq, hqr, _⟩)
          · exact ⟨hp, hpm, by omega⟩
          · exact ⟨hq, dvd_trans hqr (hmr ▸ dvd_mul_left r _), by omega⟩
      have hp_not_mem : p ∉ r.primeFactors := fun hmem ↦
        hnot_dvd (Nat.dvd_of_mem_primeFactors hmem)
      rw [hdiv_factor, hpk_sum, ih r hr_lt hr_pos, hpf_eq, Finset.prod_insert hp_not_mem]

private lemma prod_one_sub_inv_pos (m : ℕ) :
    0 < ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlt : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
  linarith

/-- **Automatic Strict Lower Bound on the Homogenization Variable `x 1` (Theorem 6):**
For every `P ≥ 1`, every sieve level `D`, and every feasible point `x` of the homogenized
Charnes–Cooper QP, `∏_{p ∣ P} (1 - 1 / p)⁻¹ ≤ x 1` automatically — ruling out `x 1 = 0`. -/
theorem homogQP_x0_lower_bound {P D : ℕ} (hP : 1 ≤ P) {x : ℕ → ℝ}
    (hx : IsHomogQPFeasible P D x) :
    ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ x 1 := by
  let s (g : ℕ) : ℝ := ∑ d ∈ g.divisors, x d
  have hinv : ∀ d, 0 < d → x d = ∑ g ∈ d.divisors, ((μ (d / g) : ℤ) : ℝ) * s g := by
    have hsum : ∀ n > 0, ∑ d ∈ n.divisors, x d = s n := fun _ _ ↦ rfl
    intro d hd
    have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) d hd
    rw [Nat.sum_divisorsAntidiagonal' (f := fun a b ↦ ((μ a : ℤ) : ℝ) * s b)] at h
    exact h.symm
  have hmain_rew :
      sieveMainTerm P x =
        ∑ g ∈ P.divisors, (s g / (g : ℝ)) *
          ∑ h ∈ (P / g).divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) := by
    unfold sieveMainTerm
    have hsub :
        ∑ d ∈ P.divisors, x d / (d : ℝ) =
          ∑ d ∈ P.divisors, ∑ g ∈ d.divisors, ((μ (d / g) : ℤ) : ℝ) * s g / (d : ℝ) := by
      apply sum_congr rfl
      intro d hd
      rw [hinv d (Nat.pos_of_mem_divisors hd), sum_div]
    rw [hsub]
    rw [Finset.sum_sigma' P.divisors (fun d ↦ d.divisors)]
    have hrhs :
        ∑ g ∈ P.divisors, (s g / (g : ℝ)) *
            ∑ h ∈ (P / g).divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) =
          ∑ gh ∈ P.divisors.sigma (fun g ↦ (P / g).divisors),
            (s gh.1 / (gh.1 : ℝ)) * (((μ gh.2 : ℤ) : ℝ) / (gh.2 : ℝ)) := by
      simp_rw [mul_sum]
      exact Finset.sum_sigma' P.divisors (fun g ↦ (P / g).divisors) _
    rw [hrhs]
    refine Finset.sum_bij (fun dg _ ↦ ⟨dg.2, dg.1 / dg.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, g⟩ hdg
      obtain ⟨hd, hg⟩ := mem_sigma.mp hdg
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      have hgd : g ∣ d := Nat.dvd_of_mem_divisors hg
      have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
      have hgP : g ∣ P := dvd_trans hgd hdP
      have hquot : d / g ∣ P / g := by
        obtain ⟨k, hk⟩ := hdP
        obtain ⟨m, hm⟩ := hgd
        refine ⟨k, ?_⟩
        have h1 : g * (m * k) = P := by rw [← mul_assoc, ← hm, ← hk]
        have h2 : P / g = m * k := by rw [← h1, Nat.mul_div_cancel_left _ hgpos]
        have h3 : d / g = m := by rw [hm, Nat.mul_div_cancel_left _ hgpos]
        rw [h2, h3]
      exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hgP, by omega⟩,
        Nat.mem_divisors.mpr ⟨hquot, (Nat.div_pos (Nat.le_of_dvd hP hgP) hgpos).ne'⟩⟩
    · intro ⟨d₁, g₁⟩ h₁ ⟨d₂, g₂⟩ h₂ heq
      obtain ⟨_, hg₁⟩ := mem_sigma.mp h₁
      obtain ⟨_, hg₂⟩ := mem_sigma.mp h₂
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨rfl, hq⟩
      have hq' : d₁ / g₁ = d₂ / g₁ := eq_of_heq hq
      have hd₁ : d₁ = g₁ * (d₁ / g₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg₁)).symm
      have hd₂ : d₂ = g₁ * (d₂ / g₁) := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg₂)).symm
      rw [hd₁, hd₂, hq']
    · intro ⟨g, h⟩ hgh
      obtain ⟨hg, hh⟩ := mem_sigma.mp hgh
      have hgP : g ∣ P := Nat.dvd_of_mem_divisors hg
      have hgpos : 0 < g := Nat.pos_of_mem_divisors hg
      have hhPg : h ∣ P / g := Nat.dvd_of_mem_divisors hh
      have hghP : g * h ∣ P := by
        obtain ⟨k, hk⟩ := hhPg
        refine ⟨k, ?_⟩
        have h1 : g * (P / g) = P := Nat.mul_div_cancel' hgP
        rw [hk] at h1
        linarith
      refine ⟨⟨g * h, g⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hghP, by omega⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right g h,
          Nat.mul_ne_zero hgpos.ne' (Nat.pos_of_mem_divisors hh).ne'⟩⟩, ?_⟩
      simp [Nat.mul_div_cancel_left h hgpos]
    · intro ⟨d, g⟩ hdg
      obtain ⟨_, hg⟩ := mem_sigma.mp hdg
      have hd_eq : (d : ℝ) = (g : ℝ) * ((d / g : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)).symm
      rw [hd_eq]
      ring
  have h1 := hx.2.1
  rw [hmain_rew, ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (by omega))] at h1
  have hrest_le :
      ∑ g ∈ P.divisors.erase 1, (s g / (g : ℝ)) *
        ∑ h ∈ (P / g).divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) ≤ 0 := by
    apply sum_nonpos
    intro g hg
    have hsg : s g ≤ 0 := hx.2.2 g hg
    have hgP : g ∣ P := Nat.dvd_of_mem_divisors (mem_erase.mp hg).2
    have hgpos : 0 < g := Nat.pos_of_mem_divisors (mem_erase.mp hg).2
    have hPg_pos : 1 ≤ P / g := Nat.div_pos (Nat.le_of_dvd hP hgP) hgpos
    have hfac_pos : 0 < ∑ h ∈ (P / g).divisors, ((μ h : ℤ) : ℝ) / (h : ℝ) := by
      rw [sum_divisors_moebius_div hPg_pos]
      exact prod_one_sub_inv_pos (P / g)
    have hdiv_nonpos : s g / (g : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hsg (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hdiv_nonpos hfac_pos.le
  have hs1 : s 1 = x 1 := by simp [s]
  rw [hs1, Nat.cast_one, div_one, Nat.div_one, sum_divisors_moebius_div hP] at h1
  have hle : 1 ≤ (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) * x 1 := by linarith
  have hprod_pos : 0 < ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_pos P
  rw [Finset.prod_inv_distrib]
  exact (inv_le_iff_one_le_mul₀' hprod_pos).mpr hle

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    nlinarith

/-- Every feasible homogenized point automatically satisfies `1 ≤ x 1` for `P ≥ 1`
(and strictly `1 < x 1` for `P ≥ 2`). -/
theorem homogQP_x0_ge_one {P D : ℕ} (hP : 1 ≤ P) {x : ℕ → ℝ} (hx : IsHomogQPFeasible P D x) :
    1 ≤ x 1 := by
  have hlb := homogQP_x0_lower_bound hP hx
  have h1 : 1 ≤ ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    apply one_le_prod_real
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
      linarith
    have hinv_pos : 0 < 1 / (p : ℝ) := by positivity
    exact (one_le_inv₀ hpos).mpr (by linarith)
  linarith

/-- For any nontrivial sifting modulus `P ≥ 2`, every feasible homogenized point satisfies
strictly `1 < x 1`. -/
theorem homogQP_x0_gt_one {P D : ℕ} (hP : 2 ≤ P) {x : ℕ → ℝ} (hx : IsHomogQPFeasible P D x) :
    1 < x 1 := by
  have hlb := homogQP_x0_lower_bound (by omega) hx
  obtain ⟨q, hq, hqP⟩ := Nat.exists_prime_and_dvd (by omega : P ≠ 1)
  have hqmem : q ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqP, by omega⟩
  have hprod_gt : 1 < ∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
    rw [← Finset.mul_prod_erase _ _ hqmem]
    have hq_gt : 1 < (1 - 1 / (q : ℝ))⁻¹ := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hpos : 0 < 1 - 1 / (q : ℝ) := by
        have : 1 / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by linarith)
        linarith
      have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
      exact (one_lt_inv₀ hpos).mpr (by linarith)
    have hrest : 1 ≤ ∏ p ∈ P.primeFactors.erase q, (1 - 1 / (p : ℝ))⁻¹ := by
      apply one_le_prod_real
      intro p hp
      have hp' := mem_erase.mp hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp'.2).two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by linarith)
        linarith
      have hinv_pos : 0 < 1 / (p : ℝ) := by positivity
      exact (one_le_inv₀ hpos).mpr (by linarith)
    nlinarith
  linarith

/-- **Exact Charnes–Cooper Bijection (Theorem 6):**
For every `P ≥ 1` and sieve level `D`, homogenization `λ ↦ λ / G(λ)` with inverse
`x ↦ x / x(1)` is a bijection between positive-main-term lower-bound sieves and feasible
points of the homogenized convex QP. -/
noncomputable def charnesCooperEquiv {P D : ℕ} (hP : 1 ≤ P) :
    {lam : ℕ → ℝ // IsLowerSieve P D lam ∧ 0 < sieveMainTerm P lam} ≃
      {x : ℕ → ℝ // IsHomogQPFeasible P D x} where
  toFun := fun ⟨lam, hlow, hG⟩ ↦
    ⟨fun d ↦ lam d / sieveMainTerm P lam, by
      refine ⟨?_, ?_, ?_⟩
      · intro d hd1 hdM
        dsimp only
        rw [hlow.2.1 d hd1 hdM, zero_div]
      · unfold sieveMainTerm
        have hG0 : sieveMainTerm P lam ≠ 0 := hG.ne'
        calc
          ∑ d ∈ P.divisors, (lam d / sieveMainTerm P lam) / (d : ℝ)
              = (∑ d ∈ P.divisors, lam d / (d : ℝ)) / sieveMainTerm P lam := by
                rw [sum_div]
                exact sum_congr rfl fun d _ ↦ by ring
          _ = 1 := div_self hG0
      · intro g hg
        rw [← sum_div]
        exact div_nonpos_of_nonpos_of_nonneg (hlow.2.2 g hg) hG.le⟩
  invFun := fun ⟨x, hx⟩ ↦
    ⟨fun d ↦ x d / x 1, by
      have hx1 : 0 < x 1 := lt_of_lt_of_le zero_lt_one (homogQP_x0_ge_one hP hx)
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact div_self hx1.ne'
      · intro d hd1 hdM
        dsimp only
        rw [hx.1 d hd1 hdM, zero_div]
      · intro g hg
        rw [← sum_div]
        exact div_nonpos_of_nonpos_of_nonneg (hx.2.2 g hg) hx1.le
      · unfold sieveMainTerm
        have hrew : ∑ d ∈ P.divisors, (x d / x 1) / (d : ℝ) = sieveMainTerm P x / x 1 := by
          unfold sieveMainTerm
          rw [sum_div]
          exact sum_congr rfl fun d _ ↦ by ring
        rw [hrew, hx.2.1]
        positivity⟩
  left_inv := fun ⟨lam, hlow, hG⟩ ↦ by
    apply Subtype.ext
    funext d
    have hG0 : sieveMainTerm P lam ≠ 0 := hG.ne'
    simp only [hlow.1]
    field_simp [hG0]
  right_inv := fun ⟨x, hx⟩ ↦ by
    apply Subtype.ext
    funext d
    have hx1 : x 1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (homogQP_x0_ge_one hP hx)).ne'
    have hmain : sieveMainTerm P (fun d ↦ x d / x 1) = 1 / x 1 := by
      unfold sieveMainTerm
      rw [← hx.2.1]
      unfold sieveMainTerm
      rw [sum_div]
      exact sum_congr rfl fun k _ ↦ by ring
    simp only [hmain]
    field_simp [hx1]

/-- **Charnes–Cooper SNR-to-QP Identity (Theorem 6):**
For any 2-homogeneous variance functional `Q`, the homogenized image `x = λ / G(λ)` satisfies
`0 < Q x` and `(G(λ) / √Q(λ))² = (Q x)⁻¹`. -/
theorem charnesCooper_snr_sq_inv {P D : ℕ} (hP : 1 ≤ P) {Q : (ℕ → ℝ) → ℝ}
    (hQ : IsQuadHomog2 Q) (lam : {f : ℕ → ℝ // IsLowerSieve P D f ∧ 0 < sieveMainTerm P f})
    (hQpos : 0 < Q lam.1) :
    0 < Q (charnesCooperEquiv hP lam).1 ∧
    (sieveMainTerm P lam.1 / Real.sqrt (Q lam.1)) ^ 2 =
      (Q (charnesCooperEquiv hP lam).1)⁻¹ := by
  have hGpos : 0 < sieveMainTerm P lam.1 := lam.2.2
  have hfun : (charnesCooperEquiv hP lam).1 = fun d ↦ (sieveMainTerm P lam.1)⁻¹ * lam.1 d := by
    funext d
    simp [charnesCooperEquiv, div_eq_inv_mul]
  have hQeq : Q (charnesCooperEquiv hP lam).1 = Q lam.1 / sieveMainTerm P lam.1 ^ 2 := by
    rw [hfun, hQ]
    ring
  rw [hQeq]
  constructor
  · positivity
  · rw [div_pow, Real.sq_sqrt hQpos.le, inv_div]

/-- **Exact Charnes–Cooper Global Optimality Equivalence (Theorem 6):**
A positive-variance lower-bound sieve `lam*` maximizes the fractional SNR `G(λ) / √Q(λ)` over
all positive-variance lower-bound sieves in `ℒ_low(P, D)` if and only if its Charnes–Cooper image
`x* = λ* / G(λ*)` minimizes `Q(x)` over all positive-variance homogenized feasible points. -/
theorem charnesCooper_opt_iff {P D : ℕ} (hP : 1 ≤ P) {Q : (ℕ → ℝ) → ℝ}
    (hQ : IsQuadHomog2 Q)
    (lamStar : {f : ℕ → ℝ // IsLowerSieve P D f ∧ 0 < sieveMainTerm P f})
    (hQstar : 0 < Q lamStar.1) :
    (∀ lam : {f : ℕ → ℝ // IsLowerSieve P D f ∧ 0 < sieveMainTerm P f}, 0 < Q lam.1 →
        sieveMainTerm P lam.1 / Real.sqrt (Q lam.1) ≤
          sieveMainTerm P lamStar.1 / Real.sqrt (Q lamStar.1)) ↔
    (∀ x : {f : ℕ → ℝ // IsHomogQPFeasible P D f}, 0 < Q x.1 →
        Q (charnesCooperEquiv hP lamStar).1 ≤ Q x.1) := by
  have hstar := charnesCooper_snr_sq_inv hP hQ lamStar hQstar
  constructor
  · intro hmax x hQx
    let lam := (charnesCooperEquiv hP).symm x
    have hlam_img : charnesCooperEquiv hP lam = x := (charnesCooperEquiv hP).apply_symm_apply x
    have hQlam_pos : 0 < Q lam.1 := by
      have hG : 0 < sieveMainTerm P lam.1 := lam.2.2
      have hsc : Q x.1 = (sieveMainTerm P lam.1)⁻¹ ^ 2 * Q lam.1 := by
        rw [← hlam_img]
        simpa [charnesCooperEquiv, div_eq_inv_mul] using hQ (sieveMainTerm P lam.1)⁻¹ lam.1
      have hinv_pos : 0 < (sieveMainTerm P lam.1)⁻¹ ^ 2 := by positivity
      nlinarith
    have hsnr := hmax lam hQlam_pos
    have hlam := charnesCooper_snr_sq_inv hP hQ lam hQlam_pos
    rw [hlam_img] at hlam
    have hnn : 0 ≤ sieveMainTerm P lam.1 / Real.sqrt (Q lam.1) :=
      div_nonneg lam.2.2.le (Real.sqrt_nonneg _)
    have hsq : (sieveMainTerm P lam.1 / Real.sqrt (Q lam.1)) ^ 2 ≤
        (sieveMainTerm P lamStar.1 / Real.sqrt (Q lamStar.1)) ^ 2 :=
      pow_le_pow_left₀ hnn hsnr 2
    rw [hlam.2, hstar.2] at hsq
    exact (inv_le_inv₀ hQx hstar.1).mp hsq
  · intro hmin lam hQlam
    have hlam := charnesCooper_snr_sq_inv hP hQ lam hQlam
    have hle : Q (charnesCooperEquiv hP lamStar).1 ≤ Q (charnesCooperEquiv hP lam).1 :=
      hmin (charnesCooperEquiv hP lam) hlam.1
    have hinv : (Q (charnesCooperEquiv hP lam).1)⁻¹ ≤
        (Q (charnesCooperEquiv hP lamStar).1)⁻¹ :=
      (inv_le_inv₀ hlam.1 hstar.1).mpr hle
    rw [← hlam.2, ← hstar.2] at hinv
    have hnn1 : 0 ≤ sieveMainTerm P lam.1 / Real.sqrt (Q lam.1) :=
      div_nonneg lam.2.2.le (Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ sieveMainTerm P lamStar.1 / Real.sqrt (Q lamStar.1) :=
      div_nonneg lamStar.2.2.le (Real.sqrt_nonneg _)
    nlinarith

/-- Any bilinear Gram quadratic form `∑_{d₁, d₂ ∈ [1, D]} w d₁ * w d₂ * K d₁ d₂` is
2-homogeneous (instantiating Theorem 6 for both `crossCov` and `prinGram`). -/
theorem gramQuad_isQuadHomog2 (D : ℕ) (K : ℕ → ℕ → ℝ) :
    IsQuadHomog2 (fun w ↦ ∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, w d₁ * w d₂ * K d₁ d₂) := by
  intro c f
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro d₁ _
  apply sum_congr rfl
  intro d₂ _
  ring

end LegendreConjecture.FareyKernelInversionSieve
