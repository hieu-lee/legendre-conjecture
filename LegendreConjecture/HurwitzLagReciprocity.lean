module

public import LegendreConjecture.SieveHyperuniformity
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic

/-!
# Hurwitz Class-Number Reciprocity, Universal All-Lag Invariance, and the
# Even-Moment Quadratic Bernoulli–Dedekind Hierarchy of the Legendre Sieve

This module builds on `LegendreConjecture.SieveHyperuniformity` to formalize:
1. **Universal All-Lag Window Variance Identity & Complementary Duality:**
   For every modulus `d ≥ 1` and lag `k : ℕ`, the rescaled window variance sum
   `windowSqSum d k = d³ * windowVar d k` satisfies an exact universal identity with
   `g = gcd(2k, d)`, `c = k² mod g`, and `u_k = (2k²) mod d`, together with its
   complementary `v_k = d - u_k` dual for odd `d` coprime to `k`, exact closed forms
   for the dual prime families `p = 2k² + 1` (`k` odd) and `p = 2k² - 1` (`k` even) with
   `p ≡ 3 (mod 4)`, and for `k ≥ 1` the discrete second-difference law
   `2 * sieveCov d k = windowVar d (k + 1) - 2 * windowVar d k + windowVar d (k - 1)`.
2. **Exact Third-Term Linear Expansion, Universal Class-Number Invariance, & Lag-2/3 Laws:**
   For odd `d ≥ 3` with `d > (k² - 1)²` and `gcd(k, d) = 1`, the boundary sum `T_k(d)` is an
   exact linear function `α(d, k) * d + (2k⁴ + 1) / 12`, yielding the general-lag window variance
   law, universal class-number invariance of `sieveCov d k₁ - sieveCov d k₂`, explicit closed
   forms for `sieveCov d 2` and `sieveCov d 3`, the double cancellation law
   `2 * sieveCov d 2 + sieveCov d 3`, and the global all-lag average `avg_windowVar_prime`.
3. **Odd-Moment Vanishing, Direct Bernoulli Moments, and the `M₄(d)` / `M₆(d)` Hierarchy:**
   Reflection antisymmetry `disc d (d - 1 - n) = -disc d n` forces all odd moments to vanish;
   the universal binary-carry power identity yields exact closed forms for `sieveMoment d 4`
   and `sieveMoment d 6` on all odd squarefree `d ≥ 3` in terms of `jacobiMoment`,
   `quadBernoulliDedekind2`, and `quadBernoulliDedekind4`, alongside the exact prime direct
   Bernoulli moment identity `(1/p) ∑ B_m({n²/p}) = (B_m + B_{m, χ_p}) / p^m`.
-/

@[expose] public section

namespace LegendreConjecture.HurwitzLagReciprocity

open Finset LegendreConjecture.SieveHyperuniformity
open scoped NumberTheorySymbols

/-! ### Core definitions -/

/-- The periodic lag-`k` window variance
`W_k(d) = (1 / d) ∑_{n=0}^{d-1} ({n² / d} - {(n + k)² / d})²`. -/
noncomputable def windowVar (d k : ℕ) : ℝ :=
  (∑ n ∈ range d, (fracSq d n - fracSq d (n + k)) ^ 2) / d

/-- The rescaled integer window variance sum
`S_k(d) = d³ W_k(d) = ∑_{n=0}^{d-1} ((n² mod d) - ((n + k)² mod d))²`. -/
def windowSqSum (d k : ℕ) : ℤ :=
  ∑ n ∈ range d, (((n ^ 2 % d : ℕ) : ℤ) - (((n + k) ^ 2 % d : ℕ) : ℤ)) ^ 2

/-- The boundary residue sum
`T_k(d) = ∑_{n < d, (2kn + k²) mod d < (2k²) mod d} (n² mod d)`. -/
noncomputable def thirdTermSum (d k : ℕ) : ℝ :=
  ∑ n ∈ range d with (2 * k * n + k ^ 2) % d < (2 * k ^ 2) % d, ((n ^ 2 % d : ℕ) : ℝ)

/-- The periodic slope `α(d, k) = (1 / (8 k²)) ∑_{j=0}^{4k²-1} ((-j² d⁻¹) mod (4k²))`
controlling the `1 / d` coefficient of `W_k(d)` for `d > (k² - 1)²`. -/
noncomputable def lagAlpha (d k : ℕ) : ℝ :=
  (1 / (8 * (k : ℝ) ^ 2)) *
    ∑ j ∈ range (4 * k ^ 2),
      ((((-((j : ZMod (4 * k ^ 2)) ^ 2) * ((d : ZMod (4 * k ^ 2))⁻¹)).val : ℕ) : ℝ))

/-- The explicit class-number-free rational part of `sieveCov d k` in the pre-wraparound regime
`2 (k + 1)² < d` under the neighboring-lag coprimality condition (`Nat.Coprime (k * (k ^ 2 - 1)) d`
for `k ≥ 2`, `Nat.Coprime 2 d` for `k = 1`). -/
noncomputable def covClassNumberFree (d k : ℕ) : ℝ :=
  match k with
  | 0 => ((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2) - 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 +
      2 * thirdTermSum d 1 / (d : ℝ) ^ 2
  | 1 => -(((d : ℝ) ^ 2 - 1) / (12 * (d : ℝ) ^ 2)) - 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 +
      (thirdTermSum d 2 - 2 * thirdTermSum d 1) / (d : ℝ) ^ 2
  | k => -2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 +
      (thirdTermSum d (k + 1) - 2 * thirdTermSum d k + thirdTermSum d (k - 1)) / (d : ℝ) ^ 2

/-- Evaluation of the `m`-th Bernoulli polynomial `B_m(x)` on `ℝ`. -/
noncomputable def bernoulliEval (m : ℕ) (x : ℝ) : ℝ :=
  (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli m)).eval x

/-- The generalized Bernoulli number `B_{m, χ_p} = p^{m-1} ∑_{x=0}^{p-1} J(x | p) B_m(x / p)`
associated to the Legendre/Jacobi character modulo `p`. -/
noncomputable def genBernoulliQuad (m p : ℕ) : ℝ :=
  (p : ℝ) ^ (m - 1) *
    ∑ x ∈ range p, (jacobiSym (x : ℤ) p : ℝ) * bernoulliEval m ((x : ℝ) / p)

/-- The `m`-th periodic discrepancy moment `M_m(d) = (1 / d) ∑_{n=0}^{d-1} r_d(n)^m`. -/
noncomputable def sieveMoment (d m : ℕ) : ℝ :=
  (∑ n ∈ range d, disc d n ^ m) / d

/-- The quadratic Bernoulli–Dedekind sum of weight 2:
`D_{2,1}^{(2)}(d) = ∑_{n=0}^{d-1} B_2({2n / d}) ({n² / d} - 1 / 2)`. -/
noncomputable def quadBernoulliDedekind2 (d : ℕ) : ℝ :=
  ∑ n ∈ range d, bernoulliEval 2 (((2 * n % d : ℕ) : ℝ) / d) * (fracSq d n - 1 / 2)

/-- The quadratic Bernoulli–Dedekind sum of weight 4:
`D_{4,1}^{(2)}(d) = ∑_{n=0}^{d-1} B_4({2n / d}) ({n² / d} - 1 / 2)`. -/
noncomputable def quadBernoulliDedekind4 (d : ℕ) : ℝ :=
  ∑ n ∈ range d, bernoulliEval 4 (((2 * n % d : ℕ) : ℝ) / d) * (fracSq d n - 1 / 2)

/-! ### Elementary helper lemmas -/

private lemma fracSq_mod' (d n : ℕ) : fracSq d (n % d) = fracSq d n := by
  simp [fracSq, Nat.pow_mod]

private lemma fracSq_add_mod' (d n : ℕ) : fracSq d (n + d) = fracSq d n := by
  rw [← fracSq_mod', Nat.add_mod_right, fracSq_mod']

private lemma sum_range_eq_sum_zmod' {d : ℕ} [NeZero d] {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) :
    ∑ n ∈ range d, f n = ∑ x : ZMod d, f x.val := by
  have h1 : ∑ x : ZMod d, f x.val = ∑ x : Fin d, f x.val := by
    cases d with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => rfl
  rw [h1, Fin.sum_univ_eq_sum_range]

private lemma sum_shift_periodic {G : Type*} [AddCommMonoid G] {d : ℕ} (hd : 1 ≤ d)
    (f : ℕ → G) (hper : ∀ n, f (n % d) = f n) (k : ℕ) :
    ∑ n ∈ range d, f (n + k) = ∑ n ∈ range d, f n := by
  have : NeZero d := ⟨by omega⟩
  rw [sum_range_eq_sum_zmod', sum_range_eq_sum_zmod']
  refine Fintype.sum_equiv (Equiv.addRight (k : ZMod d)) _ _ fun x ↦ ?_
  change f (x.val + k) = f (x + (k : ZMod d)).val
  have hval : (x + (k : ZMod d)).val = (x.val + k) % d := by
    have hx : x + (k : ZMod d) = ((x.val + k : ℕ) : ZMod d) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hx, ZMod.val_natCast]
  rw [hval, hper]

private lemma mod_add_sub_sq' {d a r : ℕ} (ha : a < d) (hr : r < d) :
    ((((a + r) % d : ℕ) : ℤ) - (a : ℤ)) ^ 2 =
      (r : ℤ) * ((d : ℤ) - (r : ℤ)) +
      ((a : ℤ) - (((a + r) % d : ℕ) : ℤ)) * ((d : ℤ) - 2 * (r : ℤ)) := by
  by_cases h : a + r < d
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hge : d ≤ a + r := Nat.le_of_not_lt h
    have hlt2 : a + r - d < d := by omega
    have hmod : (a + r) % d = a + r - d := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hmod, Int.natCast_sub hge]
    push_cast
    ring

private lemma sq_mod_symm' {d k : ℕ} (hk : k ≤ d) : (d - k) ^ 2 % d = k ^ 2 % d := by
  have hcong : ((d - k : ℕ) : ℤ) ^ 2 ≡ (k : ℤ) ^ 2 [ZMOD (d : ℤ)] := by
    rw [Int.natCast_sub hk]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * (k : ℤ) - (d : ℤ), ?_⟩
    ring
  have hmod : (((d - k) ^ 2 % d : ℕ) : ℤ) = ((k ^ 2 % d : ℕ) : ℤ) := by
    simpa [Int.ModEq, ← Int.natCast_emod] using hcong
  exact_mod_cast hmod

/-! ### Section 1: Universal All-Lag Window Variance Identity & Complementary Duality -/

/-- The integer sum `windowSqSum d k` equals `d³ * windowVar d k`. -/
theorem windowSqSum_eq_cube_mul_windowVar {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (windowSqSum d k : ℝ) = (d : ℝ) ^ 3 * windowVar d k := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold windowSqSum windowVar fracSq
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_natCast]
  rw [mul_comm ((d : ℝ) ^ 3), div_mul_eq_mul_div, mul_div_assoc, sum_mul]
  apply sum_congr rfl
  intro n _
  field_simp [hd0]

private lemma sum_ap_quad_poly (g c m : ℕ) :
    6 * (g : ℤ) * ∑ j ∈ range m,
        (((g : ℤ) * (j : ℤ) + (c : ℤ)) * ((g : ℤ) * (m : ℤ) - ((g : ℤ) * (j : ℤ) + (c : ℤ)))) =
      (g : ℤ) * (m : ℤ) * (((g : ℤ) * (m : ℤ)) ^ 2 - (g : ℤ) ^ 2) +
        6 * ((g : ℤ) * (m : ℤ)) * (c : ℤ) * ((g : ℤ) - (c : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ j ∈ range m,
        ((g : ℤ) * (j : ℤ) + (c : ℤ)) *
            ((g : ℤ) * ((m + 1 : ℕ) : ℤ) - ((g : ℤ) * (j : ℤ) + (c : ℤ))) =
          ((g : ℤ) * (j : ℤ) + (c : ℤ)) *
            ((g : ℤ) * (m : ℤ) - ((g : ℤ) * (j : ℤ) + (c : ℤ))) +
          (g : ℤ) * ((g : ℤ) * (j : ℤ) + (c : ℤ)) := by
      intro j _
      push_cast
      ring
    have hlin : 2 * ∑ j ∈ range m, ((g : ℤ) * (j : ℤ) + (c : ℤ)) =
        (g : ℤ) * (m : ℤ) * ((m : ℤ) - 1) + 2 * (c : ℤ) * (m : ℤ) := by
      clear ih hsplit
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [sum_range_succ, mul_add, ihm]
        push_cast
        ring
    rw [sum_range_succ, sum_congr rfl hsplit, sum_add_distrib, ← mul_sum, mul_add, mul_add, ih]
    have hterm : 6 * (g : ℤ) * ((g : ℤ) * ∑ j ∈ range m, ((g : ℤ) * (j : ℤ) + (c : ℤ))) =
        3 * (g : ℤ) ^ 2 * (2 * ∑ j ∈ range m, ((g : ℤ) * (j : ℤ) + (c : ℤ))) := by ring
    rw [hterm, hlin]
    push_cast
    ring

private lemma sum_affine_step_quad {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    let g := Nat.gcd (2 * k) d
    let c := k ^ 2 % g
    6 * ∑ n ∈ range d,
        (((2 * k * n + k ^ 2) % d : ℕ) : ℤ) * ((d : ℤ) - (((2 * k * n + k ^ 2) % d : ℕ) : ℤ)) =
      (d : ℤ) * ((d : ℤ) ^ 2 - (g : ℤ) ^ 2) + 6 * (d : ℤ) * (c : ℤ) * ((g : ℤ) - (c : ℤ)) := by
  intro g c
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * k) hd
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right (2 * k) d
  have hg_dvd_2k : g ∣ 2 * k := Nat.gcd_dvd_left (2 * k) d
  set m := d / g
  set b := 2 * k / g
  have hdm : d = g * m := (Nat.mul_div_cancel' hg_dvd_d).symm
  have h2kb : 2 * k = g * b := (Nat.mul_div_cancel' hg_dvd_2k).symm
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hcop_bm : Nat.Coprime b m := Nat.coprime_div_gcd_div_gcd hg_pos
  set q₀ := k ^ 2 / g
  have hk2 : k ^ 2 = g * q₀ + c := (Nat.div_add_mod (k ^ 2) g).symm
  have hc_lt : c < g := Nat.mod_lt (k ^ 2) hg_pos
  have hr_eq : ∀ n : ℕ, (2 * k * n + k ^ 2) % d = g * ((b * n + q₀) % m) + c := by
    intro n
    have h1 : 2 * k * n + k ^ 2 = g * (b * n + q₀) + c := by
      rw [h2kb, hk2]
      ring
    set r' := (b * n + q₀) % m
    set t' := (b * n + q₀) / m
    have hqr : m * t' + r' = b * n + q₀ := Nat.div_add_mod (b * n + q₀) m
    have hr'_lt : r' < m := Nat.mod_lt _ hm_pos
    have h2 : 2 * k * n + k ^ 2 = d * t' + (g * r' + c) := by
      rw [h1, hdm, ← hqr]
      ring
    have hlt : g * r' + c < d := by
      rw [hdm]
      nlinarith
    rw [h2, mul_comm d t', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hbij : ∑ n ∈ range d,
        (((2 * k * n + k ^ 2) % d : ℕ) : ℤ) * ((d : ℤ) - (((2 * k * n + k ^ 2) % d : ℕ) : ℤ)) =
      ∑ ts ∈ range g ×ˢ range m,
        (((2 * k * (ts.1 * m + ts.2) + k ^ 2) % d : ℕ) : ℤ) *
          ((d : ℤ) - (((2 * k * (ts.1 * m + ts.2) + k ^ 2) % d : ℕ) : ℤ)) := by
    refine (Finset.sum_bij (fun ts _ ↦ ts.1 * m + ts.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨t, s⟩ hts
      simp only [mem_product, mem_range] at hts ⊢
      rw [hdm]
      nlinarith
    · intro ⟨t₁, s₁⟩ h₁ ⟨t₂, s₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      have ht : t₁ = t₂ := by
        have hd1 : (t₁ * m + s₁) / m = t₁ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt h₁.2, zero_add]
        have hd2 : (t₂ * m + s₂) / m = t₂ := by
          rw [add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt h₂.2, zero_add]
        rw [← hd1, heq, hd2]
      subst ht
      change t₁ * m + s₁ = t₁ * m + s₂ at heq
      exact Prod.ext rfl (Nat.add_left_cancel heq)
    · intro n hn
      simp only [mem_range] at hn
      refine ⟨(n / m, n % m), ?_, ?_⟩
      · simp only [mem_product, mem_range]
        exact ⟨by rw [Nat.div_lt_iff_lt_mul hm_pos, ← hdm]; exact hn,
               Nat.mod_lt n hm_pos⟩
      · rw [mul_comm, Nat.div_add_mod]
    · intro ⟨t, s⟩ _; rfl
  rw [hbij, Finset.sum_product]
  have hinner : ∀ t ∈ range g,
      ∑ s ∈ range m,
        (((2 * k * (t * m + s) + k ^ 2) % d : ℕ) : ℤ) *
          ((d : ℤ) - (((2 * k * (t * m + s) + k ^ 2) % d : ℕ) : ℤ)) =
      ∑ j ∈ range m,
        (((g : ℤ) * (j : ℤ) + (c : ℤ)) * ((g : ℤ) * (m : ℤ) - ((g : ℤ) * (j : ℤ) + (c : ℤ)))) := by
    intro t _
    have hsimp : ∀ s ∈ range m,
        (2 * k * (t * m + s) + k ^ 2) % d = g * ((b * s + q₀) % m) + c := by
      intro s _
      rw [hr_eq]
      congr 2
      have : b * (t * m + s) + q₀ = (b * t) * m + (b * s + q₀) := by ring
      rw [this, Nat.mul_add_mod_self_right]
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hperm : ∑ s ∈ range m,
        (((g * ((b * s + q₀) % m) + c : ℕ) : ℤ) *
          ((d : ℤ) - ((g * ((b * s + q₀) % m) + c : ℕ) : ℤ))) =
      ∑ j ∈ range m,
        (((g * j + c : ℕ) : ℤ) * ((d : ℤ) - ((g * j + c : ℕ) : ℤ))) := by
      rw [sum_range_eq_sum_zmod', sum_range_eq_sum_zmod']
      let u := ZMod.unitOfCoprime b hcop_bm
      let aff : ZMod m ≃ ZMod m := u.mulLeft.trans (Equiv.addRight (q₀ : ZMod m))
      refine Fintype.sum_equiv aff _ _ fun s ↦ ?_
      have hval : (aff s).val = (b * s.val + q₀) % m := by
        change ((u : ZMod m) * s + (q₀ : ZMod m)).val = _
        rw [ZMod.coe_unitOfCoprime b hcop_bm]
        have : (b : ZMod m) * s + (q₀ : ZMod m) = ((b * s.val + q₀ : ℕ) : ZMod m) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast]
      rw [hval]
    calc
      _ = ∑ s ∈ range m,
          (((g * ((b * s + q₀) % m) + c : ℕ) : ℤ) *
            ((d : ℤ) - ((g * ((b * s + q₀) % m) + c : ℕ) : ℤ))) := by
        apply sum_congr rfl
        intro s hs
        rw [hsimp s hs]
      _ = ∑ j ∈ range m,
          (((g * j + c : ℕ) : ℤ) * ((d : ℤ) - ((g * j + c : ℕ) : ℤ))) := hperm
      _ = _ := by
        apply sum_congr rfl
        intro j _
        rw [hdm]
        push_cast
        ring
  rw [sum_congr rfl hinner, sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
  have hpoly := sum_ap_quad_poly g c m
  have hdmZ : (d : ℤ) = (g : ℤ) * (m : ℤ) := by exact_mod_cast hdm
  rw [hdmZ]
  exact hpoly

/-- **Universal All-Lag Window Variance Identity:**
For ALL `d ≥ 1` and ALL `k : ℕ`, with `g = gcd(2k, d)`, `c = k² mod g`, `u_k = (2k²) mod d`:
`6 S_k(d) = d (d² - g²) + 6 d c (g - c) - 12 u_k ∑_{n<d} a_n + 12 d ∑_{r_n < u_k} a_n`. -/
theorem windowSqSum_universal {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    let g : ℕ := Nat.gcd (2 * k) d
    let c : ℕ := k ^ 2 % g
    let u_k : ℕ := (2 * k ^ 2) % d
    6 * windowSqSum d k =
      (d : ℤ) * ((d : ℤ) ^ 2 - (g : ℤ) ^ 2) +
      6 * (d : ℤ) * (c : ℤ) * ((g : ℤ) - (c : ℤ)) -
      12 * (u_k : ℤ) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) +
      12 * (d : ℤ) *
        (∑ n ∈ range d with (2 * k * n + k ^ 2) % d < u_k, ((n ^ 2 % d : ℕ) : ℤ)) := by
  intro g c u_k
  let a (n : ℕ) : ℤ := ((n ^ 2 % d : ℕ) : ℤ)
  let r (n : ℕ) : ℕ := (2 * k * n + k ^ 2) % d
  have ha_per : ∀ n, a (n % d) = a n := fun n ↦ by simp [a, Nat.pow_mod]
  have hr_per : ∀ n, r (n % d) = r n := fun n ↦ by
    simp only [r]
    rw [Nat.add_mod (2 * k * (n % d)), Nat.mul_mod (2 * k), Nat.mod_mod, ← Nat.mul_mod,
      ← Nat.add_mod]
  have hstep : windowSqSum d k =
      (∑ n ∈ range d, (r n : ℤ) * ((d : ℤ) - (r n : ℤ))) +
      ∑ n ∈ range d, (a n - a (n + k)) * ((d : ℤ) - 2 * (r n : ℤ)) := by
    unfold windowSqSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    have hsq : (n + k) ^ 2 % d = ((n ^ 2 % d) + r n) % d := by
      have h1 : (n + k) ^ 2 = n ^ 2 + (2 * k * n + k ^ 2) := by ring
      rw [h1, Nat.add_mod]
    have hkey := mod_add_sub_sq' (Nat.mod_lt (n ^ 2) hd) (Nat.mod_lt (2 * k * n + k ^ 2) hd)
    dsimp only [a]
    rw [hsq]
    linear_combination hkey
  have hsum_shift_a : ∑ n ∈ range d, a (n + k) = ∑ n ∈ range d, a n :=
    sum_shift_periodic hd a ha_per k
  have hsum_shift_ar : ∑ n ∈ range d, a (n + k) * (r (n + k) : ℤ) =
      ∑ n ∈ range d, a n * (r n : ℤ) :=
    sum_shift_periodic hd (fun n ↦ a n * (r n : ℤ))
      (fun n ↦ by rw [ha_per, hr_per]) k
  have hsecond : ∑ n ∈ range d, (a n - a (n + k)) * ((d : ℤ) - 2 * (r n : ℤ)) =
      2 * ∑ n ∈ range d, a (n + k) * ((r n : ℤ) - (r (n + k) : ℤ)) := by
    have h1 : ∑ n ∈ range d, (a n - a (n + k)) * ((d : ℤ) - 2 * (r n : ℤ)) =
        (d : ℤ) * (∑ n ∈ range d, a n) - (d : ℤ) * (∑ n ∈ range d, a (n + k)) -
        2 * (∑ n ∈ range d, a n * (r n : ℤ)) + 2 * (∑ n ∈ range d, a (n + k) * (r n : ℤ)) := by
      simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro n _
      ring
    rw [h1, hsum_shift_a, sub_self, zero_sub, ← hsum_shift_ar, mul_sum, mul_sum, mul_sum]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    ring
  have hr_diff : ∀ n : ℕ,
      (r n : ℤ) - (r (n + k) : ℤ) =
        -(u_k : ℤ) + if r (n + k) < u_k then (d : ℤ) else 0 := by
    intro n
    have hmod_next : r (n + k) = (r n + u_k) % d := by
      dsimp only [r, u_k]
      have h1 : 2 * k * (n + k) + k ^ 2 = (2 * k * n + k ^ 2) + 2 * k ^ 2 := by ring
      rw [h1, Nat.add_mod]
    have hrn_lt : r n < d := Nat.mod_lt _ hd
    have huk_lt : u_k < d := Nat.mod_lt _ hd
    by_cases hlt : r n + u_k < d
    · have hval : r (n + k) = r n + u_k := by rw [hmod_next, Nat.mod_eq_of_lt hlt]
      rw [hval, ite_eq_right (by omega)]
      push_cast
      ring
    · have hge : d ≤ r n + u_k := Nat.le_of_not_lt hlt
      have hsub_lt : r n + u_k - d < d := by omega
      have hval : r (n + k) = r n + u_k - d := by
        rw [hmod_next, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub_lt]
      rw [hval, ite_eq_left (by omega), Int.natCast_sub hge]
      push_cast
      ring
  have hsecond2 : ∑ n ∈ range d, a (n + k) * ((r n : ℤ) - (r (n + k) : ℤ)) =
      -(u_k : ℤ) * (∑ n ∈ range d, a n) +
      (d : ℤ) * ∑ n ∈ range d with r n < u_k, a n := by
    simp_rw [hr_diff, mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, ← sum_mul, hsum_shift_a]
    congr 1
    · ring
    · have hite : ∀ n : ℕ, a (n + k) * (if r (n + k) < u_k then (d : ℤ) else 0) =
          (d : ℤ) * (if r (n + k) < u_k then a (n + k) else 0) := by
        intro n; split_ifs <;> ring
      simp_rw [hite, ← mul_sum]
      congr 1
      have hsh := sum_shift_periodic hd (fun n ↦ if r n < u_k then a n else 0)
        (fun n ↦ by rw [hr_per, ha_per]) k
      rw [hsh, Finset.sum_filter]
  have hquad := sum_affine_step_quad hd k
  rw [hstep, mul_add, hquad, hsecond, hsecond2]
  ring

private lemma thirdTermSum_coprime_odd {d k : ℕ} (hodd : Odd d) (hcop : Nat.Coprime k d) :
    (∑ n ∈ range d with (2 * k * n + k ^ 2) % d < (2 * k ^ 2) % d, ((n ^ 2 % d : ℕ) : ℤ)) =
      ∑ r ∈ range ((2 * k ^ 2) % d),
        ((((((r : ZMod d) - (k : ZMod d) ^ 2) * ((2 * k : ZMod d)⁻¹)) ^ 2).val : ℕ) : ℤ) := by
  have hd : 1 ≤ d := hodd.pos
  have : NeZero d := ⟨by omega⟩
  have h2cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have h2kcop : Nat.Coprime (2 * k) d := h2cop.mul_left hcop
  have h2k_unit : IsUnit ((2 * k : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (2 * k) d).mpr h2kcop
  have h2k_inv : ((2 * k : ZMod d) * (2 * k : ZMod d)⁻¹) = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using ZMod.mul_inv_of_unit ((2 * k : ℕ) : ZMod d) h2k_unit
  have h2k_inv' : ((2 * k : ZMod d)⁻¹ * (2 * k : ZMod d)) = 1 := by
    rw [mul_comm, h2k_inv]
  refine Finset.sum_bij (fun n _ ↦ (2 * k * n + k ^ 2) % d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact hn.2
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter, mem_range] at hn₁ hn₂
    have hz : ((2 * k * n₁ + k ^ 2 : ℕ) : ZMod d) = ((2 * k * n₂ + k ^ 2 : ℕ) : ZMod d) := by
      rw [← ZMod.natCast_mod (2 * k * n₁ + k ^ 2) d, ← ZMod.natCast_mod (2 * k * n₂ + k ^ 2) d,
        heq]
    have hz' : (2 * k : ZMod d) * (n₁ : ZMod d) = (2 * k : ZMod d) * (n₂ : ZMod d) := by
      push_cast at hz
      linear_combination hz
    have hneq : (n₁ : ZMod d) = (n₂ : ZMod d) := by
      calc (n₁ : ZMod d) = ((2 * k : ZMod d)⁻¹ * (2 * k : ZMod d)) * (n₁ : ZMod d) := by
            rw [h2k_inv', one_mul]
        _ = (2 * k : ZMod d)⁻¹ * ((2 * k : ZMod d) * (n₁ : ZMod d)) := by ring
        _ = (2 * k : ZMod d)⁻¹ * ((2 * k : ZMod d) * (n₂ : ZMod d)) := by rw [hz']
        _ = ((2 * k : ZMod d)⁻¹ * (2 * k : ZMod d)) * (n₂ : ZMod d) := by ring
        _ = (n₂ : ZMod d) := by rw [h2k_inv', one_mul]
    have hv := congrArg ZMod.val hneq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hn₁.1, Nat.mod_eq_of_lt hn₂.1] at hv
    exact hv
  · intro r hr
    simp only [mem_range] at hr
    set z : ZMod d := ((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹
    refine ⟨z.val, ?_, ?_⟩
    · have hmod : (2 * k * z.val + k ^ 2) % d = r := by
        have hlt : r < d := lt_trans hr (Nat.mod_lt _ hd)
        have hzeq : ((2 * k * z.val + k ^ 2 : ℕ) : ZMod d) = (r : ZMod d) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          dsimp only [z]
          calc (2 : ZMod d) * (k : ZMod d) * (((r : ZMod d) - (k : ZMod d) ^ 2) *
                ((2 : ZMod d) * (k : ZMod d))⁻¹) + (k : ZMod d) ^ 2
              = ((r : ZMod d) - (k : ZMod d) ^ 2) *
                (((2 : ZMod d) * (k : ZMod d)) * ((2 : ZMod d) * (k : ZMod d))⁻¹) +
                (k : ZMod d) ^ 2 := by ring
            _ = ((r : ZMod d) - (k : ZMod d) ^ 2) * 1 + (k : ZMod d) ^ 2 := by rw [h2k_inv]
            _ = (r : ZMod d) := by ring
        have hv := congrArg ZMod.val hzeq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
        exact hv
      simp only [mem_filter, mem_range]
      exact ⟨ZMod.val_lt z, hmod.symm ▸ hr⟩
    · have hlt : r < d := lt_trans hr (Nat.mod_lt _ hd)
      have hzeq : ((2 * k * z.val + k ^ 2 : ℕ) : ZMod d) = (r : ZMod d) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [z]
        calc (2 : ZMod d) * (k : ZMod d) * (((r : ZMod d) - (k : ZMod d) ^ 2) *
              ((2 : ZMod d) * (k : ZMod d))⁻¹) + (k : ZMod d) ^ 2
            = ((r : ZMod d) - (k : ZMod d) ^ 2) *
              (((2 : ZMod d) * (k : ZMod d)) * ((2 : ZMod d) * (k : ZMod d))⁻¹) +
              (k : ZMod d) ^ 2 := by ring
          _ = ((r : ZMod d) - (k : ZMod d) ^ 2) * 1 + (k : ZMod d) ^ 2 := by rw [h2k_inv]
          _ = (r : ZMod d) := by ring
      have hv := congrArg ZMod.val hzeq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
      exact hv
  · intro n _
    have hcast : ((((2 * k * n + k ^ 2) % d : ℕ) : ZMod d) - (k : ZMod d) ^ 2) *
        (2 * k : ZMod d)⁻¹ = (n : ZMod d) := by
      rw [ZMod.natCast_mod]
      push_cast
      calc ((2 : ZMod d) * (k : ZMod d) * (n : ZMod d) + (k : ZMod d) ^ 2 - (k : ZMod d) ^ 2) *
            ((2 : ZMod d) * (k : ZMod d))⁻¹
          = (n : ZMod d) * (((2 : ZMod d) * (k : ZMod d)) *
              ((2 : ZMod d) * (k : ZMod d))⁻¹) := by ring
        _ = (n : ZMod d) := by rw [h2k_inv, mul_one]
    rw [hcast]
    have hsq : ((n : ZMod d) ^ 2).val = n ^ 2 % d := by
      rw [← Nat.cast_pow, ZMod.val_natCast]
    rw [hsq]

/-- Coprime odd-modulus form of the universal all-lag window variance identity (`u_k` form). -/
theorem windowSqSum_coprime_odd {d k : ℕ} (hodd : Odd d) (hcop : Nat.Coprime k d) :
    let u_k : ℕ := (2 * k ^ 2) % d
    6 * windowSqSum d k =
      (d : ℤ) * ((d : ℤ) ^ 2 - 1) -
      12 * (u_k : ℤ) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) +
      12 * (d : ℤ) *
        ∑ r ∈ range u_k,
          ((((((r : ZMod d) - (k : ZMod d) ^ 2) * ((2 * k : ZMod d)⁻¹)) ^ 2).val : ℕ) : ℤ) := by
  intro u_k
  have hd : 1 ≤ d := hodd.pos
  have h2k : Nat.Coprime (2 * k) d := (Nat.coprime_two_left.mpr hodd).mul_left hcop
  have hg : Nat.gcd (2 * k) d = 1 := h2k
  have hu := windowSqSum_universal hd k
  rw [hg] at hu
  simp only [Nat.mod_one, Nat.cast_one, Nat.cast_zero, one_pow, mul_zero, zero_mul, add_zero] at hu
  rw [hu, thirdTermSum_coprime_odd hodd hcop]

/-- Complementary dual form of `windowSqSum_coprime_odd` in terms of `v_k = d - u_k`,
replacing the `-2 u_k ∑ a_n` term with `+2 v_k ∑ a_n - 2 d ∑_{r = d - v_k}^{d - 1} ...`. -/
theorem windowSqSum_dual_complement {d k : ℕ} (hodd : Odd d) (hcop : Nat.Coprime k d) :
    let u_k := (2 * k ^ 2) % d
    let v_k := d - u_k
    6 * windowSqSum d k =
      (d : ℤ) * ((d : ℤ) ^ 2 - 1) +
      12 * (v_k : ℤ) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) -
      12 * (d : ℤ) *
        ∑ r ∈ Ico (d - v_k) d,
          ((((((r : ZMod d) - (k : ZMod d) ^ 2) * ((2 * k : ZMod d)⁻¹)) ^ 2).val : ℕ) : ℤ) := by
  intro u_k v_k
  have hd : 1 ≤ d := hodd.pos
  have : NeZero d := ⟨by omega⟩
  have huk_lt : u_k < d := Nat.mod_lt _ hd
  have hdv : d - v_k = u_k := by omega
  have h2k : Nat.Coprime (2 * k) d := (Nat.coprime_two_left.mpr hodd).mul_left hcop
  let f (r : ℕ) : ℤ :=
    ((((((r : ZMod d) - (k : ZMod d) ^ 2) * ((2 * k : ZMod d)⁻¹)) ^ 2).val : ℕ) : ℤ)
  have htotal : ∑ r ∈ range d, f r = ∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ) := by
    rw [sum_range_eq_sum_zmod', sum_range_eq_sum_zmod']
    let u := ZMod.unitOfCoprime (2 * k) h2k
    let inv_aff : ZMod d ≃ ZMod d :=
      (Equiv.subRight ((k : ZMod d) ^ 2)).trans u⁻¹.mulRight
    refine Fintype.sum_equiv inv_aff _ _ fun r ↦ ?_
    have hu_coe : (u : ZMod d) = (2 * k : ZMod d) := by
      rw [ZMod.coe_unitOfCoprime (2 * k) h2k, Nat.cast_mul, Nat.cast_ofNat]
    have hinv_coe : ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = (2 * k : ZMod d)⁻¹ := by
      have h1 : (2 * k : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = 1 := by
        rw [← hu_coe]; exact Units.mul_inv u
      have h2 : IsUnit (2 * k : ZMod d) := by
        rw [← hu_coe]; exact u.isUnit
      calc ((u⁻¹ : (ZMod d)ˣ) : ZMod d)
          = (2 * k : ZMod d)⁻¹ * ((2 * k : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) := by
            rw [← mul_assoc, ZMod.inv_mul_of_unit _ h2, one_mul]
        _ = (2 * k : ZMod d)⁻¹ := by rw [h1, mul_one]
    have haff : inv_aff r = (r - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹ := by
      change (r - (k : ZMod d) ^ 2) * ((u⁻¹ : (ZMod d)ˣ) : ZMod d) = _
      rw [hinv_coe]
    dsimp only [f]
    rw [ZMod.natCast_zmod_val, ← haff]
    have hsq : ((inv_aff r) ^ 2).val = (inv_aff r).val ^ 2 % d := by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [hsq]
  have hsplit : ∑ r ∈ range u_k, f r + ∑ r ∈ Ico u_k d, f r = ∑ r ∈ range d, f r :=
    Finset.sum_range_add_sum_Ico f huk_lt.le
  have hmain := windowSqSum_coprime_odd hodd hcop
  change 6 * windowSqSum d k =
    (d : ℤ) * ((d : ℤ) ^ 2 - 1) -
    12 * (u_k : ℤ) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) +
    12 * (d : ℤ) * ∑ r ∈ range u_k, f r at hmain
  have hv_cast : (v_k : ℤ) = (d : ℤ) - (u_k : ℤ) := Int.natCast_sub huk_lt.le
  rw [hdv]
  change 6 * windowSqSum d k = _
  rw [htotal] at hsplit
  linear_combination hmain + 12 * (d : ℤ) * hsplit -
    12 * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) * hv_cast

/-- Exact closed form for the dual prime family `p = 2 k² + 1` (`k` odd):
`W_k(p) = 1/6 + 1/(4p) - 11/(12 p²) - 2 H(p) / p²`, exhibiting the negative `-2 H(p) / p²`
complementary class-number sign right below the wraparound threshold `2 k² = p - 1`. -/
theorem windowVar_two_sq_add_one {p k : ℕ} (hp : p.Prime) (hk : Odd k) (heq : p = 2 * k ^ 2 + 1) :
    windowVar p k = 1 / 6 + 1 / (4 * (p : ℝ)) - 11 / (12 * (p : ℝ) ^ 2) -
      2 * jacobiMoment p / (p : ℝ) ^ 2 := by
  have hk_pos : 1 ≤ k := hk.pos
  have hp3 : 3 ≤ p := by nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hodd_p : Odd p := ⟨k ^ 2, heq⟩
  have hcop : Nat.Coprime k p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd k p ∣ 1 := by
      have h1 : Nat.gcd k p ∣ k := Nat.gcd_dvd_left k p
      have h2 : Nat.gcd k p ∣ 2 * k ^ 2 + 1 := heq ▸ Nat.gcd_dvd_right k p
      have h3 : Nat.gcd k p ∣ 2 * k ^ 2 := dvd_mul_of_dvd_right (dvd_pow h1 two_ne_zero) 2
      exact (Nat.dvd_add_right h3).mp h2
    exact Nat.eq_one_of_dvd_one hdvd
  have hmod8 : p % 8 = 3 := by
    obtain ⟨t, rfl⟩ := hk
    have : 2 * (2 * t + 1) ^ 2 + 1 = 8 * (t ^ 2 + t) + 3 := by ring
    omega
  have hmod4 : p % 4 = 3 := by omega
  have huk : (2 * k ^ 2) % p = p - 1 := by
    rw [show 2 * k ^ 2 = p - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have hvk : p - (2 * k ^ 2) % p = 1 := by omega
  have hdual := windowSqSum_dual_complement hodd_p hcop
  dsimp only at hdual
  rw [hvk, show p - 1 = p - 1 from rfl] at hdual
  have hIco : Ico (p - 1) p = {p - 1} := by
    ext x
    simp only [mem_Ico, mem_singleton]
    omega
  rw [hIco, sum_singleton] at hdual
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2k_cop : Nat.Coprime (2 * k) p := (Nat.coprime_two_left.mpr hodd_p).mul_left hcop
  have h2k_unit : IsUnit ((2 * k : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime (2 * k) p).mpr h2k_cop
  have h2k_inv : (2 * k : ZMod p) * (2 * k : ZMod p)⁻¹ = 1 := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using ZMod.mul_inv_of_unit ((2 * k : ℕ) : ZMod p) h2k_unit
  set s := p / 8
  have hps : p = 8 * s + 3 := by omega
  have hval_pt : ((((((p - 1 : ℕ) : ZMod p) - (k : ZMod p) ^ 2) *
      (2 * k : ZMod p)⁻¹) ^ 2).val : ℕ) = 3 * s + 1 := by
    have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
    have h2k2 : (2 : ZMod p) * (k : ZMod p) ^ 2 = -1 := by
      have h0 : ((2 * k ^ 2 + 1 : ℕ) : ZMod p) = 0 := by rw [← heq, ZMod.natCast_self]
      push_cast at h0
      linear_combination h0
    have h8eq : (8 : ZMod p) * ((3 * s + 1 : ℕ) : ZMod p) = -1 := by
      have h0 : ((3 * p : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
      have h3p : 8 * (3 * s + 1) + 1 = 3 * p := by omega
      have hcast : ((8 * (3 * s + 1) + 1 : ℕ) : ZMod p) = 0 := by rw [h3p, h0]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      linear_combination hcast
    have hz : ((((p - 1 : ℕ) : ZMod p) - (k : ZMod p) ^ 2) * (2 * k : ZMod p)⁻¹) ^ 2 =
        ((3 * s + 1 : ℕ) : ZMod p) := by
      have hmul : (8 : ZMod p) *
          (((((p - 1 : ℕ) : ZMod p) - (k : ZMod p) ^ 2) * (2 * k : ZMod p)⁻¹) ^ 2) = -1 := by
        rw [hpm1]
        have hnum : (-1 - (k : ZMod p) ^ 2) = (k : ZMod p) ^ 2 := by
          linear_combination -h2k2
        rw [hnum]
        calc (8 : ZMod p) * ((k : ZMod p) ^ 2 * (2 * k : ZMod p)⁻¹) ^ 2
            = (2 : ZMod p) * (k : ZMod p) ^ 2 *
                (((2 * k : ZMod p) * (2 * k : ZMod p)⁻¹) ^ 2) := by ring
          _ = -1 * 1 ^ 2 := by rw [h2k2, h2k_inv]
          _ = -1 := by ring
      have h8cop : Nat.Coprime 8 p := by
        have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd_p
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2p.pow_left 3
      have h8inv : (8 : ZMod p)⁻¹ * (8 : ZMod p) = 1 := by
        rw [mul_comm]
        simpa using ZMod.mul_inv_of_unit ((8 : ℕ) : ZMod p)
          ((ZMod.isUnit_iff_coprime 8 p).mpr h8cop)
      calc _ = (8 : ZMod p)⁻¹ * ((8 : ZMod p) *
            (((((p - 1 : ℕ) : ZMod p) - (k : ZMod p) ^ 2) * (2 * k : ZMod p)⁻¹) ^ 2)) := by
              rw [← mul_assoc, h8inv, one_mul]
        _ = (8 : ZMod p)⁻¹ * ((8 : ZMod p) * ((3 * s + 1 : ℕ) : ZMod p)) := by rw [hmul, h8eq]
        _ = ((3 * s + 1 : ℕ) : ZMod p) := by rw [← mul_assoc, h8inv, one_mul]
    rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hval_pt] at hdual
  have hdualR : 6 * ((p : ℝ) ^ 3 * windowVar p k) =
      (p : ℝ) * ((p : ℝ) ^ 2 - 1) +
      12 * (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ)) -
      12 * (p : ℝ) * ((3 * s + 1 : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hdual
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_one] at h
    rwa [windowSqSum_eq_cube_mul_windowVar (by omega)] at h
  have hA := sum_sq_mod_odd_squarefree hp3 hodd_p hp.squarefree
  have hsing : (p.divisors.filter fun e ↦ e % 4 = 3) = {p} := by
    rw [hp.divisors]
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hmod4⟩
  rw [hsing, sum_singleton] at hA
  have h8s : 8 * ((3 * s + 1 : ℕ) : ℝ) = 3 * (p : ℝ) - 1 := by
    have : 8 * (3 * s + 1) + 1 = 3 * p := by omega
    have hR := congrArg (Nat.cast (R := ℝ)) this
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat] at hR
    linarith
  linear_combination (norm := (field_simp [hp0]; ring))
    (hdualR + 12 * hA - (3 / 2 : ℝ) * (p : ℝ) * h8s) / (6 * (p : ℝ) ^ 3)

/-- Exact closed form for the dual prime family `p = 2 k² - 1` (`k` even):
`W_k(p) = 1/6 - 3/(4p) + 13/(12 p²) + 2 H(p) / p²`, exhibiting the positive `+2 H(p) / p²`
class-number sign right above the wraparound threshold `2 k² = p + 1`. -/
theorem windowVar_two_sq_sub_one {p k : ℕ} (hp : p.Prime) (hk : Even k)
    (heq : p = 2 * k ^ 2 - 1) :
    windowVar p k = 1 / 6 - 3 / (4 * (p : ℝ)) + 13 / (12 * (p : ℝ) ^ 2) +
      2 * jacobiMoment p / (p : ℝ) ^ 2 := by
  obtain ⟨t, rfl⟩ := hk
  have ht_pos : 1 ≤ t := by
    have := hp.two_le
    by_contra h
    have ht0 : t = 0 := by omega
    subst ht0
    omega
  have hp_add : p + 1 = 2 * (t + t) ^ 2 := by
    have : 1 ≤ 2 * (t + t) ^ 2 := by nlinarith
    omega
  have hp3 : 3 ≤ p := by nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hodd_p : Odd p := ⟨4 * t ^ 2 - 1, by
    have h8 : p + 1 = 8 * t ^ 2 := by nlinarith
    have h1 : 1 ≤ 4 * t ^ 2 := by nlinarith
    omega⟩
  have hcop : Nat.Coprime (t + t) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd (t + t) p ∣ 1 := by
      have h1 : Nat.gcd (t + t) p ∣ t + t := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (t + t) p ∣ p := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (t + t) p ∣ p + 1 :=
        hp_add ▸ dvd_mul_of_dvd_right (dvd_pow h1 two_ne_zero) 2
      exact (Nat.dvd_add_right h2).mp h3
    exact Nat.eq_one_of_dvd_one hdvd
  have hmod8 : p % 8 = 7 := by
    have : p + 1 = 8 * t ^ 2 := by nlinarith
    omega
  have hmod4 : p % 4 = 3 := by omega
  have huk : (2 * (t + t) ^ 2) % p = 1 := by
    rw [← hp_add, add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hcop_id := windowSqSum_coprime_odd hodd_p hcop
  dsimp only at hcop_id
  rw [huk, sum_range_one] at hcop_id
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2k_cop : Nat.Coprime (2 * (t + t)) p := (Nat.coprime_two_left.mpr hodd_p).mul_left hcop
  have h2k_inv : (2 * ((t + t : ℕ) : ZMod p)) * (2 * ((t + t : ℕ) : ZMod p))⁻¹ = 1 := by
    have hu := (ZMod.isUnit_iff_coprime (2 * (t + t)) p).mpr h2k_cop
    simpa [Nat.cast_mul, Nat.cast_ofNat] using ZMod.mul_inv_of_unit ((2 * (t + t) : ℕ) : ZMod p) hu
  have hval_pt : ((((((0 : ℕ) : ZMod p) - ((t + t : ℕ) : ZMod p) ^ 2) *
      (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2).val : ℕ) = t ^ 2 := by
    have h2k2 : (2 : ZMod p) * ((t + t : ℕ) : ZMod p) ^ 2 = 1 := by
      have h0 : ((p + 1 : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
      rw [hp_add] at h0
      push_cast at h0 ⊢
      exact h0
    have h8eq : (8 : ZMod p) * ((t ^ 2 : ℕ) : ZMod p) = 1 := by
      have h0 : ((p + 1 : ℕ) : ZMod p) = 1 := by
        rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
      have h8t : p + 1 = 8 * t ^ 2 := by nlinarith
      rw [h8t] at h0
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h0
    have hz : ((((0 : ℕ) : ZMod p) - ((t + t : ℕ) : ZMod p) ^ 2) *
        (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2 = ((t ^ 2 : ℕ) : ZMod p) := by
      have hmul : (8 : ZMod p) * (((((0 : ℕ) : ZMod p) - ((t + t : ℕ) : ZMod p) ^ 2) *
          (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2) = 1 := by
        calc (8 : ZMod p) * (((((0 : ℕ) : ZMod p) - ((t + t : ℕ) : ZMod p) ^ 2) *
              (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2)
            = (2 : ZMod p) * ((t + t : ℕ) : ZMod p) ^ 2 *
                ((2 * ((t + t : ℕ) : ZMod p)) * (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2 := by
              simp only [Nat.cast_zero, zero_sub]
              ring
          _ = 1 * 1 ^ 2 := by rw [h2k2, h2k_inv]
          _ = 1 := by ring
      have h8cop : Nat.Coprime 8 p := by
        have h2p : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd_p
        simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2p.pow_left 3
      have h8inv : (8 : ZMod p)⁻¹ * (8 : ZMod p) = 1 := by
        rw [mul_comm]
        simpa using ZMod.mul_inv_of_unit ((8 : ℕ) : ZMod p)
          ((ZMod.isUnit_iff_coprime 8 p).mpr h8cop)
      calc _ = (8 : ZMod p)⁻¹ * ((8 : ZMod p) *
            (((((0 : ℕ) : ZMod p) - ((t + t : ℕ) : ZMod p) ^ 2) *
              (2 * ((t + t : ℕ) : ZMod p))⁻¹) ^ 2)) := by
              rw [← mul_assoc, h8inv, one_mul]
        _ = (8 : ZMod p)⁻¹ * ((8 : ZMod p) * ((t ^ 2 : ℕ) : ZMod p)) := by rw [hmul, h8eq]
        _ = ((t ^ 2 : ℕ) : ZMod p) := by rw [← mul_assoc, h8inv, one_mul]
    rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith)]
  rw [hval_pt] at hcop_id
  have hcopR : 6 * ((p : ℝ) ^ 3 * windowVar p (t + t)) =
      (p : ℝ) * ((p : ℝ) ^ 2 - 1) -
      12 * (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ)) +
      12 * (p : ℝ) * ((t ^ 2 : ℕ) : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hcop_id
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_one, mul_one] at h
    rwa [windowSqSum_eq_cube_mul_windowVar (by omega)] at h
  have hA := sum_sq_mod_odd_squarefree hp3 hodd_p hp.squarefree
  have hsing : (p.divisors.filter fun e ↦ e % 4 = 3) = {p} := by
    rw [hp.divisors]
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · omega
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hmod4⟩
  rw [hsing, sum_singleton] at hA
  have h8t : 8 * ((t ^ 2 : ℕ) : ℝ) = (p : ℝ) + 1 := by
    have : 8 * t ^ 2 = p + 1 := by nlinarith
    have hR := congrArg (Nat.cast (R := ℝ)) this
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hR
    linarith
  linear_combination (norm := (field_simp [hp0]; ring))
    (hcopR - 12 * hA + (3 / 2 : ℝ) * (p : ℝ) * h8t) / (6 * (p : ℝ) ^ 3)

/-- Discrete second-difference link between autocovariance and window variance:
for all `d` and all `k ≥ 1`, `2 C_k(d) = W_{k+1}(d) - 2 W_k(d) + W_{k-1}(d)`. -/
theorem cov_eq_second_diff_windowVar (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * sieveCov d k = windowVar d (k + 1) - 2 * windowVar d k + windowVar d (k - 1) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [sieveCov, windowVar]
  have hd : 1 ≤ d := by omega
  have hshift (j : ℕ) : ∑ n ∈ range d, fracSq d (n + j) ^ 2 = ∑ n ∈ range d, fracSq d n ^ 2 :=
    sum_shift_periodic hd (fun n ↦ fracSq d n ^ 2) (fun n ↦ by rw [fracSq_mod']) j
  have hprod_shift (j : ℕ) :
      ∑ n ∈ range d, fracSq d (n + 1) * fracSq d (n + 1 + j) =
        ∑ n ∈ range d, fracSq d n * fracSq d (n + j) :=
    sum_shift_periodic hd (fun n ↦ fracSq d n * fracSq d (n + j)) (fun n ↦ by
      rw [fracSq_mod']
      congr 1
      rw [← fracSq_mod', Nat.add_mod (n % d), Nat.mod_mod, ← Nat.add_mod, fracSq_mod']) 1
  have hW (j : ℕ) :
      ∑ n ∈ range d, (fracSq d n - fracSq d (n + j)) ^ 2 =
        2 * (∑ n ∈ range d, fracSq d n ^ 2) -
        2 * ∑ n ∈ range d, fracSq d n * fracSq d (n + j) := by
    have h1 : ∀ n, (fracSq d n - fracSq d (n + j)) ^ 2 =
        fracSq d n ^ 2 + fracSq d (n + j) ^ 2 -
        2 * (fracSq d n * fracSq d (n + j)) := fun n ↦ by ring
    simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, hshift]
    ring
  have hC : ∑ n ∈ range d, disc d n * disc d (n + k) =
      2 * (∑ n ∈ range d, fracSq d n * fracSq d (n + k)) -
      (∑ n ∈ range d, fracSq d n * fracSq d (n + (k + 1))) -
      (∑ n ∈ range d, fracSq d n * fracSq d (n + (k - 1))) := by
    have h1 : ∀ n, disc d n * disc d (n + k) =
        fracSq d n * fracSq d (n + k) - fracSq d n * fracSq d (n + (k + 1)) -
        fracSq d (n + 1) * fracSq d (n + 1 + (k - 1)) +
        fracSq d (n + 1) * fracSq d (n + 1 + k) := by
      intro n
      unfold disc
      rw [show n + 1 + (k - 1) = n + k by omega, show n + 1 + k = n + k + 1 by omega,
        show n + (k + 1) = n + k + 1 by omega]
      ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, hprod_shift]
    ring
  unfold sieveCov windowVar
  rw [hC, hW (k + 1), hW k, hW (k - 1)]
  ring

/-! ### Section 2: Third-Term Linear Expansion, Universal Class-Number Invariance,
    Lag-2 / Lag-3 Laws, and Global All-Lag Average -/

private lemma sum_sq_symm_int (K : ℕ) :
    3 * (∑ j ∈ range K, (j : ℝ) ^ 2 + ∑ j ∈ range (K + 1), (j : ℝ) ^ 2) =
      (K : ℝ) * (2 * (K : ℝ) ^ 2 + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ]
    push_cast at ih ⊢
    linear_combination ih

private lemma neg_k4_mul_inv_bound {d k : ℕ} (hodd : Odd d) (hk : 1 ≤ k)
    (hcop : Nat.Coprime k d) (h2k2 : 2 * k ^ 2 < d) :
    let N := 4 * k ^ 2
    let R := (-((-(k : ℤ) ^ 2 : ZMod N) ^ 2) * (d : ZMod N)⁻¹).val
    ((k : ℤ) ^ 2) ^ 2 < ((N : ℤ) - (R : ℤ)) * (d : ℤ) := by
  intro N R
  have hN_pos : 0 < N := by positivity
  have : NeZero N := ⟨by omega⟩
  have h2cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have hN_cop_d : Nat.Coprime N d := by
    have : N = (2 * k) ^ 2 := by ring
    rw [this]; exact (h2cop.mul_left hcop).pow_left 2
  have hd_inv_N : (d : ZMod N) * (d : ZMod N)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (d : ZMod N) ((ZMod.isUnit_iff_coprime d N).mpr hN_cop_d.symm)
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hR0 : R = 0 := by
      dsimp only [R]
      have h0 : (-((t + t : ℕ) : ZMod N) ^ 2) ^ 2 = 0 := by
        have hdvd : (N : ℤ) ∣ (-((t + t : ℕ) : ℤ) ^ 2) ^ 2 := by
          refine ⟨(t : ℤ) ^ 2, ?_⟩
          dsimp only [N]; push_cast; ring
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
        simpa only [Int.cast_pow, Int.cast_neg, Int.cast_natCast] using h
      have h0' : (-(((t + t : ℕ) : ℤ) : ZMod N) ^ 2) ^ 2 = 0 := by
        simpa only [Int.cast_natCast] using h0
      rw [h0', neg_zero, zero_mul, ZMod.val_zero]
    rw [hR0]
    dsimp only [N]
    push_cast
    have h2 : 2 * ((t : ℤ) + (t : ℤ)) ^ 2 < (d : ℤ) := by exact_mod_cast h2k2
    nlinarith
  · set kk := (2 * t + 1) ^ 2
    have hN_eq : N = 4 * kk := rfl
    have hj2_zmod : ((-(↑(2 * t + 1) : ZMod N) ^ 2) ^ 2) = (kk : ZMod N) := by
      have hdvd : (N : ℤ) ∣ ((-(↑(2 * t + 1) : ℤ) ^ 2) ^ 2 - (kk : ℤ)) := by
        refine ⟨(t : ℤ) ^ 2 + (t : ℤ), ?_⟩
        dsimp only [N, kk]; push_cast; ring
      have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
      simp only [Int.cast_sub, Int.cast_pow, Int.cast_neg, Int.cast_natCast] at h0
      linear_combination h0
    have hR_le : R ≤ 3 * kk := by
      have hd_mod4 : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨s, hs⟩ := hodd; omega
      rcases hd_mod4 with h1 | h3
      · have hval : (-((-(↑(2 * t + 1) : ZMod N) ^ 2) ^ 2) * (d : ZMod N)⁻¹) =
            ((3 * kk : ℕ) : ZMod N) := by
          rw [hj2_zmod]
          have hmul : (d : ZMod N) * ((3 * kk : ℕ) : ZMod N) = -(kk : ZMod N) := by
            have hdvd : (N : ℤ) ∣ ((d : ℤ) * (3 * (kk : ℤ)) + (kk : ℤ)) := by
              obtain ⟨s, hs⟩ : ∃ s : ℕ, d = 4 * s + 1 := ⟨d / 4, by omega⟩
              refine ⟨3 * (s : ℤ) + 1, ?_⟩
              rw [hN_eq, hs]; push_cast; ring
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
            push_cast at h0 ⊢
            linear_combination h0
          calc -(kk : ZMod N) * (d : ZMod N)⁻¹
              = ((d : ZMod N) * ((3 * kk : ℕ) : ZMod N)) * (d : ZMod N)⁻¹ := by rw [hmul]
            _ = ((3 * kk : ℕ) : ZMod N) * ((d : ZMod N) * (d : ZMod N)⁻¹) := by ring
            _ = ((3 * kk : ℕ) : ZMod N) := by rw [hd_inv_N, mul_one]
        dsimp only [R]
        rw [show (-(-(((2 * t + 1 : ℕ) : ℤ) : ZMod N) ^ 2) ^ 2 * (d : ZMod N)⁻¹) =
            ((3 * kk : ℕ) : ZMod N) by simpa using hval,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      · have hval : (-((-(↑(2 * t + 1) : ZMod N) ^ 2) ^ 2) * (d : ZMod N)⁻¹) =
            (kk : ZMod N) := by
          rw [hj2_zmod]
          have hmul : (d : ZMod N) * (kk : ZMod N) = -(kk : ZMod N) := by
            have hdvd : (N : ℤ) ∣ ((d : ℤ) * (kk : ℤ) + (kk : ℤ)) := by
              obtain ⟨s, hs⟩ : ∃ s : ℕ, d = 4 * s + 3 := ⟨d / 4, by omega⟩
              refine ⟨(s : ℤ) + 1, ?_⟩
              rw [hN_eq, hs]; push_cast; ring
            have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
            push_cast at h0 ⊢
            linear_combination h0
          calc -(kk : ZMod N) * (d : ZMod N)⁻¹
              = ((d : ZMod N) * (kk : ZMod N)) * (d : ZMod N)⁻¹ := by rw [hmul]
            _ = (kk : ZMod N) * ((d : ZMod N) * (d : ZMod N)⁻¹) := by ring
            _ = (kk : ZMod N) := by rw [hd_inv_N, mul_one]
        dsimp only [R]
        rw [show (-(-(((2 * t + 1 : ℕ) : ℤ) : ZMod N) ^ 2) ^ 2 * (d : ZMod N)⁻¹) =
            (kk : ZMod N) by simpa using hval,
          ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact Nat.le_mul_of_pos_left kk (by decide)
    have hkk_eq : ((2 * t + 1 : ℕ) : ℤ) ^ 2 = (kk : ℤ) := (Nat.cast_pow (2 * t + 1) 2).symm
    have hR_leZ : (R : ℤ) ≤ 3 * (kk : ℤ) := by exact_mod_cast hR_le
    have hN_Z : (N : ℤ) = 4 * (kk : ℤ) := by rw [hN_eq]; push_cast; ring
    have h2kk : 2 * (kk : ℤ) < (d : ℤ) := by exact_mod_cast h2k2
    have hkk_pos : (0 : ℤ) < (kk : ℤ) := by dsimp [kk]; positivity
    rw [hkk_eq]
    nlinarith

/-- **Exact Third-Term Linear Expansion:**
For every odd `d ≥ 3` and lag `k ≥ 1` with `Nat.Coprime k d` and `(k² - 1)² < d`,
the boundary residue sum `T_k(d)` is an exact linear function of `d`:
`thirdTermSum d k = lagAlpha d k * d + (2 k⁴ + 1) / 12`. -/
theorem third_term_linear_expansion {d k : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hk : 1 ≤ k)
    (hcop : Nat.Coprime k d) (hbound : (k ^ 2 - 1) ^ 2 < d) :
    thirdTermSum d k = lagAlpha d k * (d : ℝ) + (2 * (k : ℝ) ^ 4 + 1) / 12 := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  set N : ℕ := 4 * k ^ 2
  have hN_pos : 0 < N := by positivity
  have : NeZero N := ⟨by omega⟩
  have h2k2_lt_d : 2 * k ^ 2 < d := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · omega
    · have h1 : 1 ≤ k ^ 2 := by nlinarith
      have h4 : 4 ≤ k ^ 2 := by nlinarith
      have h3 : 2 * k ^ 2 ≤ (k ^ 2 - 1) ^ 2 := by zify [h1]; nlinarith
      omega
  have huk : (2 * k ^ 2) % d = 2 * k ^ 2 := Nat.mod_eq_of_lt h2k2_lt_d
  have h2cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
  have h2k_cop : Nat.Coprime (2 * k) d := h2cop.mul_left hcop
  have hN_cop_d : Nat.Coprime N d := by
    have : N = (2 * k) ^ 2 := by ring
    rw [this]
    exact h2k_cop.pow_left 2
  have hd_cop_N : Nat.Coprime d N := hN_cop_d.symm
  have hd_inv_N : (d : ZMod N) * (d : ZMod N)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (d : ZMod N) ((ZMod.isUnit_iff_coprime d N).mpr hd_cop_N)
  have hN_inv_d : (N : ZMod d) * (N : ZMod d)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit (N : ZMod d) ((ZMod.isUnit_iff_coprime N d).mpr hN_cop_d)
  have h2k_inv_d : (2 * k : ZMod d) * (2 * k : ZMod d)⁻¹ = 1 := by
    have hu := (ZMod.isUnit_iff_coprime (2 * k) d).mpr h2k_cop
    simpa [Nat.cast_mul, Nat.cast_ofNat] using ZMod.mul_inv_of_unit ((2 * k : ℕ) : ZMod d) hu
  let R (j : ℤ) : ℕ := (-((j : ZMod N) ^ 2) * (d : ZMod N)⁻¹).val
  have hterm : ∀ r ∈ range (2 * k ^ 2),
      (((((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹) ^ 2).val : ℝ) =
        ((R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ) * (d : ℝ) + ((r : ℝ) - (k : ℝ) ^ 2) ^ 2) / (N : ℝ) := by
    intro r hr
    have hr_lt : r < 2 * k ^ 2 := mem_range.mp hr
    set j : ℤ := (r : ℤ) - (k : ℤ) ^ 2
    have hRN_lt : R j < N := ZMod.val_lt _
    have hdivZ : (N : ℤ) ∣ (R j : ℤ) * (d : ℤ) + j ^ 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hRval : ((R j : ℕ) : ZMod N) = -((j : ZMod N) ^ 2) * (d : ZMod N)⁻¹ := by
        dsimp only [R]
        exact ZMod.natCast_zmod_val _
      rw [hRval]
      calc -((j : ZMod N) ^ 2) * (d : ZMod N)⁻¹ * (d : ZMod N) + (j : ZMod N) ^ 2
          = -((j : ZMod N) ^ 2) * ((d : ZMod N) * (d : ZMod N)⁻¹) + (j : ZMod N) ^ 2 := by ring
        _ = -((j : ZMod N) ^ 2) * 1 + (j : ZMod N) ^ 2 := by rw [hd_inv_N]
        _ = 0 := by ring
    obtain ⟨xZ, hxZ⟩ := hdivZ
    have hx_nonneg : 0 ≤ xZ := by
      have hnum : 0 ≤ (R j : ℤ) * (d : ℤ) + j ^ 2 := by positivity
      nlinarith
    have hj_sq_lt : j ^ 2 < ((N : ℤ) - (R j : ℤ)) * (d : ℤ) := by
      by_cases hr0 : r = 0
      · subst hr0
        have hj_eq : j = -(k : ℤ) ^ 2 := by dsimp [j]; ring
        have h0 := neg_k4_mul_inv_bound hodd hk hcop h2k2_lt_d
        have hRj : R j = (-((-(k : ℤ) ^ 2 : ZMod N) ^ 2) * (d : ZMod N)⁻¹).val := by
          dsimp only [R]; rw [hj_eq]; push_cast; rfl
        rw [hRj, hj_eq, neg_sq]
        exact h0
      · have hj_le : j ^ 2 ≤ ((k : ℤ) ^ 2 - 1) ^ 2 := by
          have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
          have hr2 : (r : ℤ) ≤ 2 * (k : ℤ) ^ 2 - 1 := by
            have : (r : ℤ) < 2 * (k : ℤ) ^ 2 := by exact_mod_cast hr_lt
            linarith
          have h1 : -((k : ℤ) ^ 2 - 1) ≤ j := by dsimp [j]; linarith
          have h2 : j ≤ (k : ℤ) ^ 2 - 1 := by dsimp [j]; linarith
          nlinarith
        have hbdZ : ((k : ℤ) ^ 2 - 1) ^ 2 < (d : ℤ) := by
          have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
          have hlt : (((k ^ 2 - 1) ^ 2 : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast hbound
          rw [Nat.cast_pow, Int.natCast_sub hk2_ge, Nat.cast_pow, Nat.cast_one] at hlt
          exact hlt
        have hNR : (1 : ℤ) ≤ (N : ℤ) - (R j : ℤ) := by omega
        nlinarith
    have hx_lt : xZ < (d : ℤ) := by nlinarith
    set xN : ℕ := xZ.toNat
    have hxN_eq : (xN : ℤ) = xZ := Int.toNat_of_nonneg hx_nonneg
    have hxN_lt : xN < d := by omega
    have hz_eq : (((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹) ^ 2 = (xN : ZMod d) := by
      have hmul_lhs : (N : ZMod d) *
          ((((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹) ^ 2) = (j : ZMod d) ^ 2 := by
        have hN_cast : (N : ZMod d) = (2 * k : ZMod d) ^ 2 := by
          dsimp only [N]; push_cast; ring
        have hj_cast : (j : ZMod d) = (r : ZMod d) - (k : ZMod d) ^ 2 := by
          dsimp only [j]; push_cast; ring
        rw [hN_cast, hj_cast]
        calc (2 * (k : ZMod d)) ^ 2 * (((r : ZMod d) - (k : ZMod d) ^ 2) *
              (2 * (k : ZMod d))⁻¹) ^ 2
            = ((r : ZMod d) - (k : ZMod d) ^ 2) ^ 2 *
              ((2 * (k : ZMod d)) * (2 * (k : ZMod d))⁻¹) ^ 2 := by ring
          _ = ((r : ZMod d) - (k : ZMod d) ^ 2) ^ 2 * 1 ^ 2 := by rw [h2k_inv_d]
          _ = ((r : ZMod d) - (k : ZMod d) ^ 2) ^ 2 := by ring
      have hmul_rhs : (N : ZMod d) * (xN : ZMod d) = (j : ZMod d) ^ 2 := by
        have hcast := congrArg (Int.cast (R := ZMod d)) hxZ
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
          ZMod.natCast_self, mul_zero, zero_add] at hcast
        rw [← hxN_eq, Int.cast_natCast] at hcast
        exact hcast.symm
      calc _ = (N : ZMod d)⁻¹ * ((N : ZMod d) *
            ((((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹) ^ 2)) := by
              rw [← mul_assoc, mul_comm (N : ZMod d)⁻¹, hN_inv_d, one_mul]
        _ = (N : ZMod d)⁻¹ * ((N : ZMod d) * (xN : ZMod d)) := by rw [hmul_lhs, hmul_rhs]
        _ = (xN : ZMod d) := by rw [← mul_assoc, mul_comm (N : ZMod d)⁻¹, hN_inv_d, one_mul]
    rw [hz_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hxN_lt]
    have hNR0 : (N : ℝ) ≠ 0 := by positivity
    have hxR : (N : ℝ) * (xN : ℝ) = (R j : ℝ) * (d : ℝ) + ((r : ℝ) - (k : ℝ) ^ 2) ^ 2 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hxZ
      rw [← hxN_eq] at hcast
      push_cast [j] at hcast
      linarith
    field_simp [hNR0]
    linarith
  -- Now sum hterm over r ∈ range (2k²)!
  have hT_rew : thirdTermSum d k =
      ∑ r ∈ range (2 * k ^ 2),
        (((((r : ZMod d) - (k : ZMod d) ^ 2) * (2 * k : ZMod d)⁻¹) ^ 2).val : ℝ) := by
    unfold thirdTermSum
    have hZ := thirdTermSum_coprime_odd hodd hcop
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    simp only [Int.cast_sum, Int.cast_natCast] at hR
    rw [huk] at hR ⊢
    exact hR
  rw [hT_rew, sum_congr rfl hterm, ← sum_div, sum_add_distrib, ← sum_mul]
  -- Evaluate the two pieces: ∑ R(r - k²) and ∑ (r - k²)²!
  have hR_per : ∀ m : ℕ, R ((m : ℤ) + 2 * (k : ℤ) ^ 2) = R (m : ℤ) := by
    intro m
    dsimp only [R]
    congr 3
    have hdvd : (N : ℤ) ∣ (((m : ℤ) + 2 * (k : ℤ) ^ 2) ^ 2 - (m : ℤ) ^ 2) := by
      refine ⟨(m : ℤ) + (k : ℤ) ^ 2, ?_⟩
      dsimp only [N]
      push_cast
      ring
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
    simp only [Int.cast_sub, Int.cast_pow] at h0
    exact sub_eq_zero.mp h0
  have hsum_R_double : ∑ j ∈ range N, (R (j : ℤ) : ℝ) = 2 * ∑ r ∈ range (2 * k ^ 2),
      (R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ) := by
    have hsplit : ∑ j ∈ range N, (R (j : ℤ) : ℝ) =
        (∑ j ∈ range (2 * k ^ 2), (R (j : ℤ) : ℝ)) +
        ∑ j ∈ range (2 * k ^ 2), (R (((2 * k ^ 2 + j : ℕ) : ℤ)) : ℝ) := by
      rw [show N = 2 * k ^ 2 + 2 * k ^ 2 by dsimp [N]; ring, sum_range_add]
    have hshift2 : ∑ j ∈ range (2 * k ^ 2), (R (((2 * k ^ 2 + j : ℕ) : ℤ)) : ℝ) =
        ∑ j ∈ range (2 * k ^ 2), (R (j : ℤ) : ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [show ((2 * k ^ 2 + j : ℕ) : ℤ) = (j : ℤ) + 2 * (k : ℤ) ^ 2 by push_cast; ring, hR_per]
    have hshift_k2 : ∑ r ∈ range (2 * k ^ 2), (R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ) =
        ∑ j ∈ range (2 * k ^ 2), (R (j : ℤ) : ℝ) := by
      have h1 : ∑ r ∈ range (2 * k ^ 2), (R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ) =
          (∑ r ∈ range (k ^ 2), (R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ)) +
          ∑ r ∈ range (k ^ 2), (R (((k ^ 2 + r : ℕ) : ℤ) - (k : ℤ) ^ 2) : ℝ) := by
        rw [show 2 * k ^ 2 = k ^ 2 + k ^ 2 by ring, sum_range_add]
      have h2 : ∑ j ∈ range (2 * k ^ 2), (R (j : ℤ) : ℝ) =
          (∑ j ∈ range (k ^ 2), (R (j : ℤ) : ℝ)) +
          ∑ j ∈ range (k ^ 2), (R (((k ^ 2 + j : ℕ) : ℤ)) : ℝ) := by
        rw [show 2 * k ^ 2 = k ^ 2 + k ^ 2 by ring, sum_range_add]
      have ha : ∑ r ∈ range (k ^ 2), (R ((r : ℤ) - (k : ℤ) ^ 2) : ℝ) =
          ∑ j ∈ range (k ^ 2), (R (((k ^ 2 + j : ℕ) : ℤ)) : ℝ) := by
        apply sum_congr rfl
        intro r _
        have hper_neg : R ((r : ℤ) - (k : ℤ) ^ 2) = R (((k ^ 2 + r : ℕ) : ℤ)) := by
          dsimp only [R]
          congr 3
          have hdvd : (N : ℤ) ∣ (((k ^ 2 + r : ℕ) : ℤ) ^ 2 - ((r : ℤ) - (k : ℤ) ^ 2) ^ 2) := by
            refine ⟨(r : ℤ), ?_⟩
            dsimp only [N]; push_cast; ring
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr hdvd
          simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast] at h0 ⊢
          exact (sub_eq_zero.mp h0).symm
        rw [hper_neg]
      have hb : ∑ r ∈ range (k ^ 2), (R (((k ^ 2 + r : ℕ) : ℤ) - (k : ℤ) ^ 2) : ℝ) =
          ∑ j ∈ range (k ^ 2), (R (j : ℤ) : ℝ) := by
        apply sum_congr rfl
        intro r _
        rw [show ((k ^ 2 + r : ℕ) : ℤ) - (k : ℤ) ^ 2 = (r : ℤ) by push_cast; ring]
      rw [h1, h2, ha, hb, add_comm]
    rw [hsplit, hshift2, hshift_k2, ← two_mul]
  have hsum_j2 : 3 * ∑ r ∈ range (2 * k ^ 2), ((r : ℝ) - (k : ℝ) ^ 2) ^ 2 =
      (k : ℝ) ^ 2 * (2 * (k : ℝ) ^ 4 + 1) := by
    have hsplit : ∑ r ∈ range (2 * k ^ 2), ((r : ℝ) - (k : ℝ) ^ 2) ^ 2 =
        (∑ r ∈ range (k ^ 2 + 1), ((r : ℝ) - (k : ℝ) ^ 2) ^ 2) +
        ∑ j ∈ range (k ^ 2 - 1), (((k ^ 2 + 1 + j : ℕ) : ℝ) - (k : ℝ) ^ 2) ^ 2 := by
      have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
      rw [show 2 * k ^ 2 = (k ^ 2 + 1) + (k ^ 2 - 1) by omega, sum_range_add]
    have hleft : ∑ r ∈ range (k ^ 2 + 1), ((r : ℝ) - (k : ℝ) ^ 2) ^ 2 =
        ∑ j ∈ range (k ^ 2 + 1), (j : ℝ) ^ 2 := by
      refine Finset.sum_bij (fun r _ ↦ k ^ 2 - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [mem_range] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_range] at hr₁ hr₂; omega
      · intro j hj; simp only [mem_range] at hj
        exact ⟨k ^ 2 - j, by simp only [mem_range]; omega, by omega⟩
      · intro r hr
        have hle : r ≤ k ^ 2 := Nat.le_of_lt_succ (mem_range.mp hr)
        rw [Nat.cast_sub hle, Nat.cast_pow]
        ring
    have hright : ∑ j ∈ range (k ^ 2 - 1), (((k ^ 2 + 1 + j : ℕ) : ℝ) - (k : ℝ) ^ 2) ^ 2 =
        ∑ j ∈ range (k ^ 2), (j : ℝ) ^ 2 := by
      have hk2_ge : 1 ≤ k ^ 2 := by nlinarith
      have h1 : ∑ j ∈ range (k ^ 2), (j : ℝ) ^ 2 =
          ∑ j ∈ range (k ^ 2 - 1), ((j + 1 : ℕ) : ℝ) ^ 2 := by
        rw [show k ^ 2 = (k ^ 2 - 1) + 1 by omega, sum_range_succ']
        simp
      rw [h1]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [hsplit, hleft, hright, add_comm]
    have hs := sum_sq_symm_int (k ^ 2)
    push_cast at hs
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hN_R : (N : ℝ) = 4 * (k : ℝ) ^ 2 := by dsimp [N]; push_cast; ring
  have halpha_eq : lagAlpha d k = (1 / (8 * (k : ℝ) ^ 2)) * ∑ j ∈ range N, (R (j : ℤ) : ℝ) := by
    unfold lagAlpha
    congr 1
    apply sum_congr rfl
    intro j _
    simp [R, N]
  rw [hN_R, halpha_eq, hsum_R_double]
  field_simp [hk0]
  linarith

/-- **General-Lag Window Variance Law for Odd Squarefree Moduli:**
For every odd squarefree `d ≥ 3` and lag `k ≥ 1` with `Nat.Coprime k d` and `(k² - 1)² < d`:
`W_k(d) = 1/6 + (2 α(d, k) - 2 k²) / d + (k⁴ + 6 k²) / (3 d²) + (4 k² / d²) ∑ H(e)`. -/
theorem windowVar_odd_squarefree_general_lag {d k : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) (hk : 1 ≤ k) (hcop : Nat.Coprime k d) (hbound : (k ^ 2 - 1) ^ 2 < d) :
    windowVar d k = 1 / 6 + (2 * lagAlpha d k - 2 * (k : ℝ) ^ 2) / (d : ℝ) +
      ((k : ℝ) ^ 4 + 6 * (k : ℝ) ^ 2) / (3 * (d : ℝ) ^ 2) +
      (4 * (k : ℝ) ^ 2 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have h2k2_lt_d : 2 * k ^ 2 < d := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · omega
    · have h1 : 1 ≤ k ^ 2 := by nlinarith
      have h4 : 4 ≤ k ^ 2 := by nlinarith
      have h3 : 2 * k ^ 2 ≤ (k ^ 2 - 1) ^ 2 := by zify [h1]; nlinarith
      omega
  have huk : (2 * k ^ 2) % d = 2 * k ^ 2 := Nat.mod_eq_of_lt h2k2_lt_d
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
  have hT := third_term_linear_expansion hd hodd hk hcop hbound
  linear_combination (norm := (field_simp [hd0]; ring))
    (hUR - 24 * (k : ℝ) ^ 2 * hA + 12 * (d : ℝ) * hT) / (6 * (d : ℝ) ^ 3)

private lemma windowVar_zero (d : ℕ) : windowVar d 0 = 0 := by
  simp [windowVar]

private lemma windowVar_prewrap_coprime {d j : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) (hcop : Nat.Coprime j d) (h2j : 2 * j ^ 2 < d) :
    windowVar d j =
      ((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2) -
      2 * (j : ℝ) ^ 2 * ((d : ℝ) - 1) / (d : ℝ) ^ 2 +
      2 * thirdTermSum d j / (d : ℝ) ^ 2 +
      (4 * (j : ℝ) ^ 2 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have huk : (2 * j ^ 2) % d = 2 * j ^ 2 := Nat.mod_eq_of_lt h2j
  have hU := windowSqSum_universal (by omega : 1 ≤ d) j
  have hg : Nat.gcd (2 * j) d = 1 := (Nat.coprime_two_left.mpr hodd).mul_left hcop
  dsimp only at hU
  rw [hg, huk] at hU
  simp only [Nat.mod_one, Nat.cast_one, Nat.cast_zero, one_pow, mul_zero, zero_mul, add_zero] at hU
  have hUR : 6 * ((d : ℝ) ^ 3 * windowVar d j) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) -
      12 * (2 * (j : ℝ) ^ 2) * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℝ)) +
      12 * (d : ℝ) * thirdTermSum d j := by
    have h := congrArg (Int.cast (R := ℝ)) hU
    simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow] at h
    unfold thirdTermSum
    rw [huk]
    rwa [windowSqSum_eq_cube_mul_windowVar (by omega)] at h
  have hA := sum_sq_mod_odd_squarefree hd hodd hsf
  linear_combination (norm := (field_simp [hd0]; ring))
    (hUR - 24 * (j : ℝ) ^ 2 * hA) / (6 * (d : ℝ) ^ 3)

private lemma coprime_neighbors_of_mul {k d : ℕ} (hk : 2 ≤ k)
    (hcop : Nat.Coprime (k * (k ^ 2 - 1)) d) :
    Nat.Coprime (k - 1) d ∧ Nat.Coprime k d ∧ Nat.Coprime (k + 1) d := by
  have hfac : k ^ 2 - 1 = (k - 1) * (k + 1) := by
    have hk1 : 1 ≤ k := by omega
    have hk2 : 1 ≤ k ^ 2 := by nlinarith
    zify [hk1, hk2]
    ring
  rw [hfac] at hcop
  obtain ⟨hk_cop, hprod⟩ := Nat.coprime_mul_iff_left.mp hcop
  obtain ⟨hkm, hkp⟩ := Nat.coprime_mul_iff_left.mp hprod
  exact ⟨hkm, hk_cop, hkp⟩

/-- For every odd squarefree `d ≥ 3` and lag `k` in the pre-wraparound regime `2(k + 1)² < d`
(with `Nat.Coprime (k * (k² - 1)) d` whenever `k ≥ 2`), subtracting the universal class-number
term `(4 / d²) ∑_{e ∣ d, e ≡ 3(4)} H(e)` from `sieveCov d k` yields the explicit
class-number-free rational expression `covClassNumberFree d k`. -/
theorem sieveCov_sub_classNumber_eq {d k : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d)
    (hbound : 2 * (k + 1) ^ 2 < d)
    (hcop : k ≤ 1 ∨ Nat.Coprime (k * (k ^ 2 - 1)) d) :
    sieveCov d k -
        (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e =
      covClassNumberFree d k := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  match k with
  | 0 =>
    have hcov0 : sieveCov d 0 = windowVar d 1 := by
      unfold sieveCov windowVar disc
      simp [pow_two]
    have hW1 := windowVar_prewrap_coprime hd hodd hsf (Nat.coprime_one_left d) (by omega)
    rw [hcov0, hW1]
    unfold covClassNumberFree
    simp only [Nat.cast_one, one_pow, mul_one]
    ring
  | 1 =>
    have hW0 : windowVar d 0 = 0 := windowVar_zero d
    have hW1 := windowVar_prewrap_coprime hd hodd hsf (Nat.coprime_one_left d) (by omega)
    have hW2 := windowVar_prewrap_coprime hd hodd hsf (Nat.coprime_two_left.mpr hodd) (by omega)
    have hdiff := cov_eq_second_diff_windowVar d (k := 1) (by omega)
    rw [hW0, hW1, hW2] at hdiff
    unfold covClassNumberFree
    simp only [Nat.cast_one, Nat.cast_ofNat] at hdiff ⊢
    linear_combination (norm := (field_simp [hd0]; ring)) hdiff / 2
  | k + 2 =>
    have hk_cop : Nat.Coprime ((k + 2) * ((k + 2) ^ 2 - 1)) d :=
      hcop.resolve_left (by omega)
    obtain ⟨hc1, hc2, hc3⟩ := coprime_neighbors_of_mul (by omega : 2 ≤ k + 2) hk_cop
    have hbm : 2 * (k + 2 - 1) ^ 2 < d :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)) hbound
    have hb0 : 2 * (k + 2) ^ 2 < d :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2)) hbound
    have hWm := windowVar_prewrap_coprime hd hodd hsf hc1 hbm
    have hW0 := windowVar_prewrap_coprime hd hodd hsf hc2 hb0
    have hWp := windowVar_prewrap_coprime hd hodd hsf hc3 hbound
    have hdiff := cov_eq_second_diff_windowVar d (k := k + 2) (by omega)
    rw [hWp, hW0, hWm] at hdiff
    unfold covClassNumberFree
    have hcast : (((k + 2 - 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
      rw [show k + 2 - 1 = k + 1 by omega]; push_cast; ring
    rw [hcast] at hdiff
    push_cast at hdiff ⊢
    linear_combination (norm := (field_simp [hd0]; ring)) hdiff / 2

/-- **Universal All-Lag Class-Number Invariance:**
For every odd squarefree `d ≥ 3` and ANY two lags `k₁, k₂` in the pre-wraparound regime
`2 (k_i + 1)² < d` (coprime when `k_i ≥ 2`), the covariance difference
`sieveCov d k₁ - sieveCov d k₂` cancels `∑_{e ∣ d, e ≡ 3(4)} H(e)` identically. -/
theorem universal_class_number_invariance {d k₁ k₂ : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d)
    (hb₁ : 2 * (k₁ + 1) ^ 2 < d) (hb₂ : 2 * (k₂ + 1) ^ 2 < d)
    (hc₁ : k₁ ≤ 1 ∨ Nat.Coprime (k₁ * (k₁ ^ 2 - 1)) d)
    (hc₂ : k₂ ≤ 1 ∨ Nat.Coprime (k₂ * (k₂ ^ 2 - 1)) d) :
    sieveCov d k₁ - sieveCov d k₂ = covClassNumberFree d k₁ - covClassNumberFree d k₂ := by
  have h1 := sieveCov_sub_classNumber_eq hd hodd hsf hb₁ hc₁
  have h2 := sieveCov_sub_classNumber_eq hd hodd hsf hb₂ hc₂
  linarith

/-- General-lag covariance law for `k ≥ 2` and odd squarefree `d > ((k + 1)² - 1)²`
with `Nat.Coprime (k * (k² - 1)) d`. -/
theorem covariance_odd_squarefree_general_lag {d k : ℕ} (hodd : Odd d) (hsf : Squarefree d)
    (hk : 2 ≤ k) (hcop : Nat.Coprime (k * (k ^ 2 - 1)) d)
    (hbound : ((k + 1) ^ 2 - 1) ^ 2 < d) :
    sieveCov d k =
      (lagAlpha d (k + 1) - 2 * lagAlpha d k + lagAlpha d (k - 1) - 2) / (d : ℝ) +
      (6 * (k : ℝ) ^ 2 + 7) / (3 * (d : ℝ) ^ 2) +
      (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hd3 : 3 ≤ d := by
    have : 64 ≤ ((k + 1) ^ 2 - 1) ^ 2 := by
      have h9 : 9 ≤ (k + 1) ^ 2 := by nlinarith
      zify [show 1 ≤ (k + 1) ^ 2 by omega]
      nlinarith
    omega
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  obtain ⟨hc1, hc2, hc3⟩ := coprime_neighbors_of_mul hk hcop
  have hb_k : (k ^ 2 - 1) ^ 2 < d := by
    have : (k ^ 2 - 1) ^ 2 ≤ ((k + 1) ^ 2 - 1) ^ 2 := by
      apply Nat.pow_le_pow_left
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 2) 1
    omega
  have hb_km : ((k - 1) ^ 2 - 1) ^ 2 < d := by
    have : ((k - 1) ^ 2 - 1) ^ 2 ≤ (k ^ 2 - 1) ^ 2 := by
      apply Nat.pow_le_pow_left
      exact Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 2) 1
    omega
  have hWp := windowVar_odd_squarefree_general_lag hd3 hodd hsf (by omega) hc3 hbound
  have hW0 := windowVar_odd_squarefree_general_lag hd3 hodd hsf (by omega) hc2 hb_k
  have hWm := windowVar_odd_squarefree_general_lag hd3 hodd hsf (by omega) hc1 hb_km
  have hdiff := cov_eq_second_diff_windowVar d (k := k) (by omega)
  rw [hWp, hW0, hWm] at hdiff
  have hcast_m : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hcast_m] at hdiff
  push_cast at hdiff
  linear_combination (norm := (field_simp [hd0]; ring)) hdiff / 2

/-! ### Explicit `lagAlpha` evaluations for `k = 1, 2, 3, 4` and Lag-2 / Lag-3 Laws -/

private lemma sum_zmod_neg_sq_eq_nat {N d : ℕ} [NeZero N] :
    (∑ j ∈ range N, (-(j : ZMod N) ^ 2 * (d : ZMod N)⁻¹).val) =
      ∑ j ∈ range N, (N - (j ^ 2 * ((d : ZMod N)⁻¹).val) % N) % N := by
  apply sum_congr rfl
  intro j _
  set u := ((d : ZMod N)⁻¹).val
  have hN_pos : 0 < N := NeZero.pos N
  have hrew : -((j : ZMod N) ^ 2) * (d : ZMod N)⁻¹ =
      ((N - (j ^ 2 * u) % N : ℕ) : ZMod N) := by
    have hu : (u : ZMod N) = (d : ZMod N)⁻¹ := ZMod.natCast_zmod_val _
    have hlt : (j ^ 2 * u) % N ≤ N := (Nat.mod_lt _ hN_pos).le
    rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
    push_cast
    rw [hu]
    ring
  rw [hrew, ZMod.val_natCast]

private lemma sum_neg_sq_4 {u : ℕ} (hu : u % 2 = 1) :
    ∑ j ∈ range 4, (4 - (j ^ 2 * u) % 4) % 4 = if u % 4 = 1 then 6 else 2 := by
  have hmod : ∀ j, (j ^ 2 * u) % 4 = (j ^ 2 * (u % 4)) % 4 := fun j ↦ by
    rw [Nat.mul_mod, Nat.mul_mod (j ^ 2) (u % 4), Nat.mod_mod]
  simp_rw [hmod]
  have hr : u % 4 = 1 ∨ u % 4 = 3 := by omega
  rcases hr with h | h <;> rw [h] <;> decide

private lemma sum_neg_sq_16 {u : ℕ} (hu : u % 2 = 1) :
    ∑ j ∈ range 16, (16 - (j ^ 2 * u) % 16) % 16 =
      if u % 8 = 1 then 136
      else if u % 8 = 3 then 88
      else if u % 8 = 5 then 104
      else 56 := by
  have hsplit : ∑ j ∈ range 16, (16 - (j ^ 2 * u) % 16) % 16 =
      ∑ a ∈ range 4, ∑ b ∈ range 4, (16 - ((4 * a + b) ^ 2 * u) % 16) % 16 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun ab _ ↦ 4 * ab.1 + ab.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨a, b⟩ hab; simp only [mem_product, mem_range] at hab ⊢; omega
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro j hj; simp only [mem_range] at hj
      exact ⟨(j / 4, j % 4), by simp only [mem_product, mem_range]; omega, by omega⟩
    · intro ⟨a, b⟩ _; rfl
  have hmod : ∀ a b : ℕ, ((4 * a + b) ^ 2 * u) % 16 =
      ((8 * a * b + b ^ 2) * (u % 16)) % 16 := by
    intro a b
    have h1 : (4 * a + b) ^ 2 = 16 * a ^ 2 + (8 * a * b + b ^ 2) := by ring
    rw [h1, add_mul, mul_assoc 16, Nat.mul_add_mod_self_left,
      Nat.mul_mod, Nat.mul_mod (8 * a * b + b ^ 2) (u % 16), Nat.mod_mod]
  rw [hsplit]
  simp_rw [hmod]
  have hr : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  rcases hr with h | h | h | h | h | h | h | h <;>
    (have h8 : u % 8 = (u % 16) % 8 := by omega
     rw [h8, h]
     decide)

private lemma sum_neg_sq_36 {u : ℕ} (hcop : Nat.Coprime u 6) :
    ∑ j ∈ range 36, (36 - (j ^ 2 * u) % 36) % 36 =
      if u % 12 = 1 then 678
      else if u % 12 = 5 then 582
      else if u % 12 = 7 then 498
      else 402 := by
  have hsplit : ∑ j ∈ range 36, (36 - (j ^ 2 * u) % 36) % 36 =
      ∑ b ∈ range 6, ∑ a ∈ range 6, (36 - ((6 * a + b) ^ 2 * u) % 36) % 36 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun ba _ ↦ 6 * ba.2 + ba.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨b, a⟩ hba; simp only [mem_product, mem_range] at hba ⊢; omega
    · intro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro j hj; simp only [mem_range] at hj
      exact ⟨(j % 6, j / 6), by simp only [mem_product, mem_range]; omega, by omega⟩
    · intro ⟨b, a⟩ _; rfl
  have hmod : ∀ a b : ℕ, ((6 * a + b) ^ 2 * u) % 36 =
      ((12 * a * b + b ^ 2) * (u % 36)) % 36 := by
    intro a b
    have h1 : (6 * a + b) ^ 2 = 36 * a ^ 2 + (12 * a * b + b ^ 2) := by ring
    rw [h1, add_mul, mul_assoc 36, Nat.mul_add_mod_self_left,
      Nat.mul_mod, Nat.mul_mod (12 * a * b + b ^ 2) (u % 36), Nat.mod_mod]
  rw [hsplit]
  simp_rw [hmod]
  have hu2 : u % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop))
  have hu3 : u % 3 ≠ 0 := by
    intro h3
    have hdvd : 3 ∣ Nat.gcd u 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
    rw [hcop] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have hr : u % 36 = 1 ∨ u % 36 = 5 ∨ u % 36 = 7 ∨ u % 36 = 11 ∨
      u % 36 = 13 ∨ u % 36 = 17 ∨ u % 36 = 19 ∨ u % 36 = 23 ∨
      u % 36 = 25 ∨ u % 36 = 29 ∨ u % 36 = 31 ∨ u % 36 = 35 := by omega
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;>
    (have h12 : u % 12 = (u % 36) % 12 := by omega
     rw [h12, h]
     decide)

private lemma sum_neg_sq_64 {u : ℕ} (hu : u % 2 = 1) :
    ∑ j ∈ range 64, (64 - (j ^ 2 * u) % 64) % 64 =
      if u % 8 = 1 then 2208
      else if u % 8 = 3 then 1760
      else if u % 8 = 5 then 1824
      else 1376 := by
  have hsplit : ∑ j ∈ range 64, (64 - (j ^ 2 * u) % 64) % 64 =
      ∑ b ∈ range 8, ∑ a ∈ range 8, (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun ba _ ↦ 8 * ba.2 + ba.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨b, a⟩ hba; simp only [mem_product, mem_range] at hba ⊢; omega
    · intro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      exact Prod.ext (by omega) (by omega)
    · intro j hj; simp only [mem_range] at hj
      exact ⟨(j % 8, j / 8), by simp only [mem_product, mem_range]; omega, by omega⟩
    · intro ⟨b, a⟩ _; rfl
  have hinner_odd : ∀ b : ℕ, b % 2 = 1 →
      ∑ a ∈ range 8, (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 =
        8 * ((16 - (b ^ 2 * (u % 16)) % 16) % 16) + 192 := by
    intro b hb
    have hstep (a : ℕ) : (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 =
        (16 - (b ^ 2 * (u % 16)) % 16) % 16 +
        16 * ((3 - ((a * b * u + (b ^ 2 * u) / 16) % 4)) % 4) := by
      have h1 : (8 * a + b) ^ 2 * u = 64 * (a ^ 2 * u) + (16 * a * b * u + b ^ 2 * u) := by ring
      rw [h1, Nat.mul_add_mod_self_left]
      set q := (b ^ 2 * u) / 16
      set r := (b ^ 2 * u) % 16
      have hqr : 16 * q + r = b ^ 2 * u := Nat.div_add_mod (b ^ 2 * u) 16
      have hr_lt : r < 16 := Nat.mod_lt _ (by omega)
      have hr_pos : 0 < r := by
        have hodd_bu : (b ^ 2 * u) % 2 = 1 := by
          have : b ^ 2 % 2 = 1 := by
            have := Nat.odd_iff.mpr hb
            exact Nat.odd_iff.mp (this.pow)
          rw [Nat.mul_mod, this, hu]
        omega
      have hr_mod : r = (b ^ 2 * (u % 16)) % 16 := by
        dsimp only [r]
        rw [Nat.mul_mod, Nat.mul_mod (b ^ 2) (u % 16), Nat.mod_mod]
      have h2 : 16 * a * b * u + b ^ 2 * u = 16 * (a * b * u + q) + r := by linarith
      set s := (a * b * u + q) % 4
      set t := (a * b * u + q) / 4
      have hst : 4 * t + s = a * b * u + q := Nat.div_add_mod _ 4
      have hs_lt : s < 4 := Nat.mod_lt _ (by omega)
      have h3 : 16 * (a * b * u + q) + r = 64 * t + (16 * s + r) := by linarith
      rw [h2, h3, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : 16 * s + r < 64)]
      rw [← hr_mod]
      omega
    simp_rw [hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hcycle : ∑ a ∈ range 8, (3 - (a * b * u + b ^ 2 * u / 16) % 4) % 4 = 12 := by
      have hmod4 (a : ℕ) : (a * b * u + b ^ 2 * u / 16) % 4 =
          (a * ((b * u) % 4) + (b ^ 2 * u / 16) % 4) % 4 := by
        rw [Nat.add_mod, Nat.mul_assoc, Nat.mul_mod a (b * u),
          Nat.add_mod (a * ((b * u) % 4)), Nat.mul_mod a ((b * u) % 4), Nat.mod_mod, Nat.mod_mod]
      simp_rw [hmod4]
      have hbu : (b * u) % 4 = 1 ∨ (b * u) % 4 = 3 := by
        have hodd_bu : (b * u) % 2 = 1 := by rw [Nat.mul_mod, hb, hu]
        omega
      have hq : (b ^ 2 * u / 16) % 4 = 0 ∨ (b ^ 2 * u / 16) % 4 = 1 ∨
          (b ^ 2 * u / 16) % 4 = 2 ∨ (b ^ 2 * u / 16) % 4 = 3 := by omega
      rcases hbu with h1 | h1 <;> rcases hq with h2 | h2 | h2 | h2 <;> rw [h1, h2] <;> decide
    rw [hcycle]
    rfl
  have hinner_two : ∀ b : ℕ, b = 2 ∨ b = 6 →
      ∑ a ∈ range 8, (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 =
        8 * ((32 - (4 * (u % 8)) % 32) % 32) + 128 := by
    intro b hb
    have hstep (a : ℕ) : (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 =
        (32 - (4 * (u % 8)) % 32) % 32 +
        32 * ((1 - ((a + (if b = 2 then 0 else 1) + (4 * (u % 16)) / 32) % 2)) % 2) := by
      have h1 : ((8 * a + b) ^ 2 * u) % 64 =
          (32 * (a + if b = 2 then 0 else 1) + 4 * (u % 16)) % 64 := by
        rcases hb with rfl | rfl
        · simp only [ite_true, add_zero]
          have h2 : (8 * a + 2) ^ 2 * u = 64 * (a ^ 2 * u + a * (u / 2) + u / 16) +
              (32 * a * (u % 2) + 4 * (u % 16)) := by
            have hu2 : 2 * (u / 2) + u % 2 = u := Nat.div_add_mod u 2
            have hu16 : 16 * (u / 16) + u % 16 = u := Nat.div_add_mod u 16
            nlinarith
          rw [h2, hu, mul_one, Nat.mul_add_mod_self_left]
        · simp only [show ¬(6 = 2) by decide, ite_false]
          have h2 : (8 * a + 6) ^ 2 * u =
              64 * (a ^ 2 * u + a * u + a * (u / 2) + u / 2 + u / 16) +
              (32 * (a + 1) * (u % 2) + 4 * (u % 16)) := by
            have hu2 : 2 * (u / 2) + u % 2 = u := Nat.div_add_mod u 2
            have hu16 : 16 * (u / 16) + u % 16 = u := Nat.div_add_mod u 16
            nlinarith
          rw [h2, hu, mul_one, Nat.mul_add_mod_self_left]
      rw [h1]
      have hu16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
          u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
      have h32 : (32 * (a + if b = 2 then 0 else 1) + 4 * (u % 16)) % 64 =
          (32 * ((a + if b = 2 then 0 else 1) % 2) + 4 * (u % 16)) % 64 := by
        have hq : 2 * ((a + if b = 2 then 0 else 1) / 2) + (a + if b = 2 then 0 else 1) % 2 =
            a + if b = 2 then 0 else 1 := Nat.div_add_mod _ 2
        have heq : 32 * (a + if b = 2 then 0 else 1) + 4 * (u % 16) =
            64 * ((a + if b = 2 then 0 else 1) / 2) +
            (32 * ((a + if b = 2 then 0 else 1) % 2) + 4 * (u % 16)) := by linarith
        rw [heq, Nat.mul_add_mod_self_left]
      rw [h32]
      have hu8 : u % 8 = (u % 16) % 8 := by omega
      rw [hu8]
      rcases hb with rfl | rfl <;>
        rcases hu16 with h | h | h | h | h | h | h | h <;>
        rw [h] <;> omega
    simp_rw [hstep, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hcyc : ∑ a ∈ range 8,
        (1 - (a + (if b = 2 then 0 else 1) + 4 * (u % 16) / 32) % 2) % 2 = 4 := by
      have hpar : ((if b = 2 then 0 else 1) + 4 * (u % 16) / 32) % 2 = 0 ∨
          ((if b = 2 then 0 else 1) + 4 * (u % 16) / 32) % 2 = 1 := by omega
      have hrew (a : ℕ) : (a + (if b = 2 then 0 else 1) + 4 * (u % 16) / 32) % 2 =
          (a + (((if b = 2 then 0 else 1) + 4 * (u % 16) / 32) % 2)) % 2 := by
        set c := (if b = 2 then 0 else 1) + 4 * (u % 16) / 32
        rw [add_assoc, Nat.add_mod a c, Nat.add_mod a (c % 2), Nat.mod_mod]
      simp_rw [hrew]
      rcases hpar with h | h <;> rw [h] <;> decide
    rw [hcyc]
    rfl
  have hinner_0 : ∑ a ∈ range 8, (64 - ((8 * a + 0) ^ 2 * u) % 64) % 64 = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have : (8 * a + 0) ^ 2 * u = 64 * (a ^ 2 * u) := by ring
    rw [this, Nat.mul_mod_right]
    decide
  have hinner_4 : ∑ a ∈ range 8, (64 - ((8 * a + 4) ^ 2 * u) % 64) % 64 =
      128 * ((4 - u % 4) % 4) := by
    have hterm (a : ℕ) : (64 - ((8 * a + 4) ^ 2 * u) % 64) % 64 =
        16 * ((4 - u % 4) % 4) := by
      have h1 : (8 * a + 4) ^ 2 * u = 64 * (a ^ 2 * u + a * u + u / 4) + 16 * (u % 4) := by
        have hq : 4 * (u / 4) + u % 4 = u := Nat.div_add_mod u 4
        nlinarith
      rw [h1, Nat.mul_add_mod_self_left]
      have : u % 4 = 1 ∨ u % 4 = 3 := by omega
      rcases this with h | h <;> rw [h]
    simp_rw [hterm, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [hsplit]
  have h8sum : ∑ b ∈ range 8, ∑ a ∈ range 8, (64 - ((8 * a + b) ^ 2 * u) % 64) % 64 =
      (∑ a ∈ range 8, (64 - ((8 * a + 0) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 1) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 2) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 3) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 4) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 5) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 6) ^ 2 * u) % 64) % 64) +
      (∑ a ∈ range 8, (64 - ((8 * a + 7) ^ 2 * u) % 64) % 64) := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [h8sum, hinner_0, hinner_4,
    hinner_odd 1 rfl, hinner_odd 3 rfl, hinner_odd 5 rfl, hinner_odd 7 rfl,
    hinner_two 2 (Or.inl rfl), hinner_two 6 (Or.inr rfl)]
  have hu16 : u % 16 = 1 ∨ u % 16 = 3 ∨ u % 16 = 5 ∨ u % 16 = 7 ∨
      u % 16 = 9 ∨ u % 16 = 11 ∨ u % 16 = 13 ∨ u % 16 = 15 := by omega
  have hu8 : u % 8 = (u % 16) % 8 := by omega
  have hu4 : u % 4 = (u % 16) % 4 := by omega
  rw [hu8, hu4]
  rcases hu16 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private lemma inv_val_mod_eq_self_4 {d : ℕ} (hodd : Odd d) :
    (((d : ZMod 4)⁻¹).val) % 4 = d % 4 := by
  have hcop : Nat.Coprime d 4 := (Nat.coprime_two_right.mpr hodd).pow_right 2
  have hinv := ZMod.mul_inv_of_unit (d : ZMod 4) ((ZMod.isUnit_iff_coprime d 4).mpr hcop)
  have hmul : (d * ((d : ZMod 4)⁻¹).val) % 4 = 1 := by
    have hv := congrArg ZMod.val hinv
    rw [ZMod.val_one'' (by decide), ← ZMod.natCast_zmod_val (d : ZMod 4)⁻¹, ← Nat.cast_mul,
      ZMod.val_natCast] at hv
    exact hv
  have hr : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨t, rfl⟩ := hodd; omega
  have hmul' : ((d % 4) * (((d : ZMod 4)⁻¹).val % 4)) % 4 = 1 := by
    rwa [← Nat.mul_mod]
  rcases hr with h | h <;> (rw [h] at hmul' ⊢; omega)

private lemma inv_val_mod_eq_self_8 {N d : ℕ} [NeZero N] (h8 : 8 ∣ N) (hodd : Odd d)
    (hcop : Nat.Coprime d N) :
    (((d : ZMod N)⁻¹).val) % 8 = d % 8 := by
  have hinv := ZMod.mul_inv_of_unit (d : ZMod N) ((ZMod.isUnit_iff_coprime d N).mpr hcop)
  have hmul : (d * ((d : ZMod N)⁻¹).val) % N = 1 % N := by
    have hv := congrArg ZMod.val hinv
    rw [← ZMod.natCast_zmod_val (d : ZMod N)⁻¹, ← Nat.cast_mul, ZMod.val_natCast,
      show (1 : ZMod N) = ((1 : ℕ) : ZMod N) from Nat.cast_one.symm, ZMod.val_natCast] at hv
    exact hv
  have hmul8 : (d * ((d : ZMod N)⁻¹).val) % 8 = 1 := by
    have h1 := Nat.mod_mod_of_dvd (d * ((d : ZMod N)⁻¹).val) h8
    have h2 := Nat.mod_mod_of_dvd 1 h8
    rw [← h1, hmul, h2]
  have hmul8' : ((d % 8) * (((d : ZMod N)⁻¹).val % 8)) % 8 = 1 := by
    rwa [← Nat.mul_mod]
  have hr : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by obtain ⟨t, rfl⟩ := hodd; omega
  rcases hr with h | h | h | h <;> (rw [h] at hmul8' ⊢; omega)

private lemma inv_val_mod_eq_self_12 {d : ℕ} (hcop : Nat.Coprime d 6) :
    (((d : ZMod 36)⁻¹).val) % 12 = d % 12 := by
  have hcop36 : Nat.Coprime d 36 := by
    simpa [show (36 : ℕ) = 6 ^ 2 by norm_num] using hcop.pow_right 2
  have hinv := ZMod.mul_inv_of_unit (d : ZMod 36) ((ZMod.isUnit_iff_coprime d 36).mpr hcop36)
  have hmul : (d * ((d : ZMod 36)⁻¹).val) % 36 = 1 := by
    have hv := congrArg ZMod.val hinv
    rw [ZMod.val_one'' (by decide), ← ZMod.natCast_zmod_val (d : ZMod 36)⁻¹, ← Nat.cast_mul,
      ZMod.val_natCast] at hv
    exact hv
  have hmul12 : ((d % 12) * (((d : ZMod 36)⁻¹).val % 12)) % 12 = 1 := by
    rw [← Nat.mul_mod]
    have h1 := Nat.mod_mod_of_dvd (d * ((d : ZMod 36)⁻¹).val) (by decide : 12 ∣ 36)
    rw [← h1, hmul]
  have hd2 : d % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop))
  have hd3 : d % 3 ≠ 0 := by
    intro h3
    have hdvd : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
    rw [hcop] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  have hr : d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
  rcases hr with h | h | h | h <;> (rw [h] at hmul12 ⊢; omega)

private lemma lagAlpha_one {d : ℕ} (hodd : Odd d) :
    lagAlpha d 1 = if d % 4 = 1 then 3 / 4 else 1 / 4 := by
  unfold lagAlpha
  rw [show 4 * 1 ^ 2 = 4 by norm_num]
  have hsum := sum_zmod_neg_sq_eq_nat (N := 4) (d := d)
  have hu : (((d : ZMod 4)⁻¹).val) % 4 = d % 4 := inv_val_mod_eq_self_4 hodd
  have hu2 : (((d : ZMod 4)⁻¹).val) % 2 = 1 := by obtain ⟨t, rfl⟩ := hodd; omega
  have hnat := sum_neg_sq_4 hu2
  rw [hu] at hnat
  have hR : (∑ j ∈ range 4, ((-(j : ZMod 4) ^ 2 * (d : ZMod 4)⁻¹).val : ℝ)) =
      if d % 4 = 1 then 6 else 2 := by
    rw [← Nat.cast_sum, hsum, hnat]
    split_ifs <;> norm_num
  rw [hR]
  split_ifs <;> norm_num

private lemma lagAlpha_two {d : ℕ} (hodd : Odd d) :
    lagAlpha d 2 =
      if d % 8 = 1 then 17 / 4
      else if d % 8 = 3 then 11 / 4
      else if d % 8 = 5 then 13 / 4
      else 7 / 4 := by
  unfold lagAlpha
  rw [show 4 * 2 ^ 2 = 16 by norm_num]
  have hcop : Nat.Coprime d 16 := (Nat.coprime_two_right.mpr hodd).pow_right 4
  have hsum := sum_zmod_neg_sq_eq_nat (N := 16) (d := d)
  have hu : (((d : ZMod 16)⁻¹).val) % 8 = d % 8 :=
    inv_val_mod_eq_self_8 (by decide : 8 ∣ 16) hodd hcop
  have hu2 : (((d : ZMod 16)⁻¹).val) % 2 = 1 := by obtain ⟨t, rfl⟩ := hodd; omega
  have hnat := sum_neg_sq_16 hu2
  rw [hu] at hnat
  have hR : (∑ j ∈ range 16, ((-(j : ZMod 16) ^ 2 * (d : ZMod 16)⁻¹).val : ℝ)) =
      if d % 8 = 1 then 136
      else if d % 8 = 3 then 88
      else if d % 8 = 5 then 104
      else 56 := by
    rw [← Nat.cast_sum, hsum, hnat]
    split_ifs <;> norm_num
  rw [hR]
  split_ifs <;> norm_num

private lemma lagAlpha_three {d : ℕ} (hcop : Nat.Coprime d 6) :
    lagAlpha d 3 =
      if d % 12 = 1 then 113 / 12
      else if d % 12 = 5 then 97 / 12
      else if d % 12 = 7 then 83 / 12
      else 67 / 12 := by
  unfold lagAlpha
  rw [show 4 * 3 ^ 2 = 36 by norm_num]
  have hsum := sum_zmod_neg_sq_eq_nat (N := 36) (d := d)
  have hu : (((d : ZMod 36)⁻¹).val) % 12 = d % 12 := inv_val_mod_eq_self_12 hcop
  have hu6 : Nat.Coprime (((d : ZMod 36)⁻¹).val) 6 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmod : (((d : ZMod 36)⁻¹).val) % 6 = d % 6 := by omega
    have hg1 : Nat.gcd (((d : ZMod 36)⁻¹).val) 6 = Nat.gcd ((((d : ZMod 36)⁻¹).val) % 6) 6 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    have hg2 : Nat.gcd d 6 = Nat.gcd (d % 6) 6 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hg1, hmod, ← hg2, hcop]
  have hnat := sum_neg_sq_36 hu6
  rw [hu] at hnat
  have hR : (∑ j ∈ range 36, ((-(j : ZMod 36) ^ 2 * (d : ZMod 36)⁻¹).val : ℝ)) =
      if d % 12 = 1 then 678
      else if d % 12 = 5 then 582
      else if d % 12 = 7 then 498
      else 402 := by
    rw [← Nat.cast_sum, hsum, hnat]
    split_ifs <;> norm_num
  rw [hR]
  split_ifs <;> norm_num

private lemma lagAlpha_four {d : ℕ} (hodd : Odd d) :
    lagAlpha d 4 =
      if d % 8 = 1 then 69 / 4
      else if d % 8 = 3 then 55 / 4
      else if d % 8 = 5 then 57 / 4
      else 43 / 4 := by
  unfold lagAlpha
  rw [show 4 * 4 ^ 2 = 64 by norm_num]
  have hcop : Nat.Coprime d 64 := (Nat.coprime_two_right.mpr hodd).pow_right 6
  have hsum := sum_zmod_neg_sq_eq_nat (N := 64) (d := d)
  have hu : (((d : ZMod 64)⁻¹).val) % 8 = d % 8 :=
    inv_val_mod_eq_self_8 (by decide : 8 ∣ 64) hodd hcop
  have hu2 : (((d : ZMod 64)⁻¹).val) % 2 = 1 := by obtain ⟨t, rfl⟩ := hodd; omega
  have hnat := sum_neg_sq_64 hu2
  rw [hu] at hnat
  have hR : (∑ j ∈ range 64, ((-(j : ZMod 64) ^ 2 * (d : ZMod 64)⁻¹).val : ℝ)) =
      if d % 8 = 1 then 2208
      else if d % 8 = 3 then 1760
      else if d % 8 = 5 then 1824
      else 1376 := by
    rw [← Nat.cast_sum, hsum, hnat]
    split_ifs <;> norm_num
  rw [hR]
  split_ifs <;> norm_num

private lemma jacobiSym_neg_three_eq {d : ℕ} (hcop : Nat.Coprime d 6) :
    jacobiSym (-3) d = if d % 3 = 1 then 1 else -1 := by
  have hodd : Odd d := Nat.coprime_two_right.mp
    (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hcop)
  have hd3 : d % 3 ≠ 0 := by
    intro h3
    have hdvd : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
    rw [hcop] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
  rw [jacobiSym.neg 3 hodd]
  have hqr : jacobiSym 3 d = ZMod.χ₄ d * jacobiSym d 3 := by
    have h4 : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨t, ht⟩ := hodd; omega
    rcases h4 with h | h
    · have hrec := jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) h
      rw [ZMod.χ₄_nat_one_mod_four h, one_mul]
      simpa using hrec
    · have hrec := jacobiSym.quadratic_reciprocity_three_mod_four (by decide : 3 % 4 = 3) h
      rw [ZMod.χ₄_nat_three_mod_four h, neg_one_mul]
      simpa using hrec
  rw [hqr, ← mul_assoc]
  have hχsq : ZMod.χ₄ d * ZMod.χ₄ d = 1 := by
    have h4 : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨t, ht⟩ := hodd; omega
    rcases h4 with h | h
    · rw [ZMod.χ₄_nat_one_mod_four h]; norm_num
    · rw [ZMod.χ₄_nat_three_mod_four h]; norm_num
  rw [hχsq, one_mul, jacobiSym.mod_left (d : ℤ) 3]
  have hd3' : d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hd3' with h | h
  · rw [show (d : ℤ) % (3 : ℕ) = 1 by omega, jacobiSym.one_left, ite_eq_left h]
  · rw [show (d : ℤ) % (3 : ℕ) = 2 by omega, jacobiSym.at_two (by decide : Odd 3),
      ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (show ¬ d % 3 = 1 by omega)]
    norm_num

private lemma jacobiSym_neg_two_eq {d : ℕ} (hodd : Odd d) :
    jacobiSym (-2) d = if d % 8 = 1 ∨ d % 8 = 3 then 1 else -1 := by
  rw [jacobiSym.at_neg_two hodd, ZMod.χ₈'_nat_eq_if_mod_eight]
  have h2 : d % 2 = 1 := Nat.odd_iff.mp hodd
  have h8 : d % 8 = 1 ∨ d % 8 = 3 ∨ d % 8 = 5 ∨ d % 8 = 7 := by
    obtain ⟨t, ht⟩ := hodd; omega
  rw [h2]
  rcases h8 with h | h | h | h <;> rw [h] <;> norm_num

/-- **Exact Lag-2 Covariance Law:**
For every odd squarefree `d > 64` with `Nat.Coprime d 6`,
`C_2(d) = ((2/3) J(-3 | d) - J(-2 | d)) / d + 31 / (3 d²) + (4 / d²) ∑_{e ∣ d, e ≡ 3(4)} H(e)`.
Notice that `χ_{-4}(d)` cancels completely! -/
theorem covariance_lag_two_odd_squarefree {d : ℕ} (hd : 64 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcop : Nat.Coprime d 6) :
    sieveCov d 2 =
      ((2 / 3 : ℝ) * (jacobiSym (-3) d : ℝ) - (jacobiSym (-2) d : ℝ)) / (d : ℝ) +
      31 / (3 * (d : ℝ) ^ 2) +
      (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hcop6 : Nat.Coprime (2 * (2 ^ 2 - 1)) d := hcop.symm
  have hgen := covariance_odd_squarefree_general_lag hodd hsf (k := 2) le_rfl hcop6 (by omega)
  rw [hgen, show 2 + 1 = 3 by rfl, show 2 - 1 = 1 by rfl,
    lagAlpha_three hcop, lagAlpha_two hodd, lagAlpha_one hodd,
    jacobiSym_neg_three_eq hcop, jacobiSym_neg_two_eq hodd]
  have h24 : d % 24 = 1 ∨ d % 24 = 5 ∨ d % 24 = 7 ∨ d % 24 = 11 ∨
      d % 24 = 13 ∨ d % 24 = 17 ∨ d % 24 = 19 ∨ d % 24 = 23 := by
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp hodd
    have hd3 : d % 3 ≠ 0 := by
      intro h3
      have hdvd : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
      rw [hcop] at hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
    omega
  have h4 : d % 4 = (d % 24) % 4 := by omega
  have h8 : d % 8 = (d % 24) % 8 := by omega
  have h12 : d % 12 = (d % 24) % 12 := by omega
  have h3 : d % 3 = (d % 24) % 3 := by omega
  rw [h4, h8, h12, h3]
  rcases h24 with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- **Exact Lag-3 Covariance Law:**
For every odd squarefree `d > 225` with `Nat.Coprime d 6`,
`C_3(d) = (2 J(-2 | d) - (4/3) J(-3 | d)) / d + 61 / (3 d²) + (4 / d²) ∑_{e ∣ d, e ≡ 3(4)} H(e)`. -/
theorem covariance_lag_three_odd_squarefree {d : ℕ} (hd : 225 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcop : Nat.Coprime d 6) :
    sieveCov d 3 =
      (2 * (jacobiSym (-2) d : ℝ) - (4 / 3 : ℝ) * (jacobiSym (-3) d : ℝ)) / (d : ℝ) +
      61 / (3 * (d : ℝ) ^ 2) +
      (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hcop24 : Nat.Coprime (3 * (3 ^ 2 - 1)) d := by
    have h2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
    have h3 : Nat.Coprime 3 d := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hcop).symm
    have h8 : Nat.Coprime 8 d := by simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2.pow_left 3
    simpa [show 3 * (3 ^ 2 - 1) = 3 * 8 by norm_num] using h3.mul_left h8
  have hgen := covariance_odd_squarefree_general_lag hodd hsf (k := 3) (by omega) hcop24 (by omega)
  rw [hgen, show 3 + 1 = 4 by rfl, show 3 - 1 = 2 by rfl,
    lagAlpha_four hodd, lagAlpha_three hcop, lagAlpha_two hodd,
    jacobiSym_neg_three_eq hcop, jacobiSym_neg_two_eq hodd]
  have h24 : d % 24 = 1 ∨ d % 24 = 5 ∨ d % 24 = 7 ∨ d % 24 = 11 ∨
      d % 24 = 13 ∨ d % 24 = 17 ∨ d % 24 = 19 ∨ d % 24 = 23 := by
    have hd2 : d % 2 = 1 := Nat.odd_iff.mp hodd
    have hd3 : d % 3 ≠ 0 := by
      intro h3
      have hdvd : 3 ∣ Nat.gcd d 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3) (by decide)
      rw [hcop] at hdvd
      exact absurd (Nat.le_of_dvd (by decide) hdvd) (by decide)
    omega
  have h8 : d % 8 = (d % 24) % 8 := by omega
  have h12 : d % 12 = (d % 24) % 12 := by omega
  have h3 : d % 3 = (d % 24) % 3 := by omega
  rw [h8, h12, h3]
  rcases h24 with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

/-- **Double-Cancellation Law for Lags 2 and 3:**
For every odd squarefree `d > 225` with `Nat.Coprime d 6`, BOTH quadratic characters
`J(-3 | d)` and `J(-2 | d)` cancel identically in `2 C_2(d) + C_3(d)`, leaving zero `1 / d` term:
`2 C_2(d) + C_3(d) = 41 / d² + (12 / d²) ∑_{e ∣ d, e ≡ 3(4)} H(e)`. -/
theorem double_cancellation_lag_two_three {d : ℕ} (hd : 225 < d) (hodd : Odd d)
    (hsf : Squarefree d) (hcop : Nat.Coprime d 6) :
    2 * sieveCov d 2 + sieveCov d 3 =
      41 / (d : ℝ) ^ 2 +
      (12 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have h2 := covariance_lag_two_odd_squarefree (by omega) hodd hsf hcop
  have h3 := covariance_lag_three_odd_squarefree hd hodd hsf hcop
  rw [h2, h3]
  ring

/-! ### Bernoulli evaluation helpers and Global All-Lag Average -/

private lemma bernoulliEval_two (x : ℝ) : bernoulliEval 2 x = x ^ 2 - x + 1 / 6 := by
  unfold bernoulliEval
  rw [Polynomial.bernoulli_def]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, show 2 - 1 = 1 by rfl,
    bernoulli_zero, bernoulli_one, bernoulli_two]
  norm_num
  ring

private lemma card_sqrts_prime' {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p) (x : ℕ) :
    (#{n : ZMod p | n ^ 2 = (x : ZMod p)} : ℤ) = 1 + jacobiSym (x : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  have h := legendreSym.card_sqrts p hp2 (x : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym] at h
  have hset : #{n : ZMod p | n ^ 2 = (x : ZMod p)} =
      {n : ZMod p | n ^ 2 = ((x : ℤ) : ZMod p)}.toFinset.card := by
    congr 1; ext n; simp
  rw [hset, h]
  ring

private lemma sum_jacobiSym_prime_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∑ x ∈ range p, jacobiSym (x : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  rw [sum_range_eq_sum_zmod']
  have hcast : ∀ x : ZMod p, jacobiSym (x.val : ℤ) p = quadraticChar (ZMod p) x := by
    intro x
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp
  simp_rw [hcast]
  exact quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp2)

private lemma sum_fn_sq_mod_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (f : ℕ → ℝ) :
    ∑ n ∈ range p, f (n ^ 2 % p) =
      ∑ x ∈ range p, f x * (1 + (jacobiSym (x : ℤ) p : ℝ)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [sum_range_eq_sum_zmod']
  have hval : ∀ n : ZMod p, f (n.val ^ 2 % p) = f (n ^ 2 : ZMod p).val := by
    intro n
    congr 1
    rw [← ZMod.val_natCast (n := p) (n.val ^ 2), Nat.cast_pow, ZMod.natCast_zmod_val]
  simp_rw [hval]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ZMod p ↦ n ^ 2)
    (t := (Finset.univ : Finset (ZMod p))) (fun _ _ ↦ mem_univ _)]
  rw [sum_range_eq_sum_zmod']
  apply sum_congr rfl
  intro x _
  have hconst : ∑ n ∈ univ with n ^ 2 = x, f (n ^ 2 : ZMod p).val =
      ∑ _n ∈ univ with _n ^ 2 = x, f x.val :=
    sum_congr rfl fun n hn ↦ by rw [(mem_filter.mp hn).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hc := congrArg (Int.cast (R := ℝ)) (card_sqrts_prime' hp hodd x.val)
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val] at hc
  exact hc

private lemma sum_range_sq_real (p : ℕ) :
    6 * ∑ x ∈ range p, (x : ℝ) ^ 2 = (p : ℝ) * ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_id_real (p : ℕ) :
    2 * ∑ x ∈ range p, (x : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- **Global All-Lag Average Identity for Odd Primes:**
For every odd prime `p`:
- if `p ≡ 1 (mod 4)`, `(1 / p) ∑_{k=0}^{p-1} W_k(p) = (p² - 1) / (6 p²) + 2 B_{2, χ_p} / p²`;
- if `p ≡ 3 (mod 4)`, `(1 / p) ∑_{k=0}^{p-1} W_k(p) = (p² - 1) / (6 p²) - 2 (H(p) + H(p)²) / p²`. -/
theorem avg_windowVar_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (1 / (p : ℝ)) * ∑ k ∈ range p, windowVar p k =
      ((p : ℝ) ^ 2 - 1) / (6 * (p : ℝ) ^ 2) +
      if p % 4 = 1 then 2 * genBernoulliQuad 2 p / (p : ℝ) ^ 2
      else -2 * (jacobiMoment p + jacobiMoment p ^ 2) / (p : ℝ) ^ 2 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; obtain ⟨t, ht⟩ := hodd; omega
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  -- Express (1/p) ∑_k W_k(p) in terms of ∑ a_n and ∑ a_n²!
  have hshift (n : ℕ) : ∑ k ∈ range p, fracSq p (n + k) = ∑ k ∈ range p, fracSq p k := by
    have h1 := sum_shift_periodic (by omega : 1 ≤ p) (fun k ↦ fracSq p k) (fracSq_mod' p) n
    simpa [add_comm] using h1
  have hshift2 (n : ℕ) :
      ∑ k ∈ range p, fracSq p (n + k) ^ 2 = ∑ k ∈ range p, fracSq p k ^ 2 := by
    have h1 := sum_shift_periodic (by omega : 1 ≤ p) (fun k ↦ fracSq p k ^ 2)
      (fun k ↦ by rw [fracSq_mod']) n
    simpa [add_comm] using h1
  have havg : (1 / (p : ℝ)) * ∑ k ∈ range p, windowVar p k =
      (2 / (p : ℝ) ^ 4) *
        ((p : ℝ) * (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ) ^ 2) -
          (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ)) ^ 2) := by
    unfold windowVar
    rw [← sum_div, sum_comm]
    have hinner (n : ℕ) :
        ∑ k ∈ range p, (fracSq p n - fracSq p (n + k)) ^ 2 =
          (p : ℝ) * fracSq p n ^ 2 + (∑ k ∈ range p, fracSq p k ^ 2) -
          2 * fracSq p n * (∑ k ∈ range p, fracSq p k) := by
      have h1 : ∀ k, (fracSq p n - fracSq p (n + k)) ^ 2 =
          fracSq p n ^ 2 + fracSq p (n + k) ^ 2 - 2 * fracSq p n * fracSq p (n + k) :=
        fun k ↦ by ring
      simp_rw [h1, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
        ← mul_sum, hshift, hshift2]
    simp_rw [hinner, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_range,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    have hf1 : ∑ n ∈ range p, fracSq p n = (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ)) / p := by
      simp [fracSq, sum_div]
    have hf2 : ∑ n ∈ range p, fracSq p n ^ 2 =
        (∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ) ^ 2) / (p : ℝ) ^ 2 := by
      simp [fracSq, div_pow, sum_div]
    rw [hf1, hf2]
    field_simp [hp0]
    ring
  rw [havg]
  have hsumJ0 : ∑ x ∈ range p, (jacobiSym (x : ℤ) p : ℝ) = 0 := by
    exact_mod_cast sum_jacobiSym_prime_zero hp hodd
  have hA1 := sum_sq_mod_odd_squarefree hp3 hodd hp.squarefree
  have hA2 : ∑ n ∈ range p, ((n ^ 2 % p : ℕ) : ℝ) ^ 2 =
      (p : ℝ) * ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) / 6 +
      ∑ x ∈ range p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) := by
    have hf := sum_fn_sq_mod_prime hp hodd (fun x ↦ (x : ℝ) ^ 2)
    rw [hf]
    simp_rw [mul_add, mul_one, sum_add_distrib]
    have hsq := sum_range_sq_real p
    linarith
  split_ifs with h1
  · -- p ≡ 1 (mod 4)
    have hempty : (p.divisors.filter fun e ↦ e % 4 = 3) = ∅ := by
      rw [hp.divisors]
      ext e
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> omega
    rw [hempty, sum_empty, mul_zero, sub_zero] at hA1
    have hsum_xJ : ∑ x ∈ range p, (x : ℝ) * (jacobiSym (x : ℤ) p : ℝ) = 0 := by
      have hf := sum_fn_sq_mod_prime hp hodd (fun x ↦ (x : ℝ))
      simp_rw [mul_add, mul_one, sum_add_distrib] at hf
      have hid := sum_range_id_real p
      linarith
    have hB2 : genBernoulliQuad 2 p =
        (1 / (p : ℝ)) * ∑ x ∈ range p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) := by
      unfold genBernoulliQuad
      simp only [show 2 - 1 = 1 by rfl, pow_one, bernoulliEval_two]
      have hrew : ∀ x ∈ range p,
          (jacobiSym (x : ℤ) p : ℝ) * (((x : ℝ) / p) ^ 2 - (x : ℝ) / p + 1 / 6) =
            (1 / (p : ℝ) ^ 2) * ((x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ)) -
            (1 / (p : ℝ)) * ((x : ℝ) * (jacobiSym (x : ℤ) p : ℝ)) +
            (1 / 6 : ℝ) * (jacobiSym (x : ℤ) p : ℝ) := by
        intro x _; ring
      rw [sum_congr rfl hrew, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        hsum_xJ, hsumJ0]
      field_simp [hp0]
      ring
    rw [hA1, hA2]
    linear_combination (norm := (field_simp [hp0]; ring)) (-2 / (p : ℝ) ^ 2) * hB2
  · -- p ≡ 3 (mod 4)
    have h3 : p % 4 = 3 := by obtain ⟨t, ht⟩ := hodd; omega
    have hsing : (p.divisors.filter fun e ↦ e % 4 = 3) = {p} := by
      rw [hp.divisors]
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hm⟩
        · omega
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, h3⟩
    rw [hsing, sum_singleton] at hA1
    have hsum_xJ : ∑ x ∈ Ico 1 p, (x : ℝ) * (jacobiSym (x : ℤ) p : ℝ) =
        -(p : ℝ) * jacobiMoment p := by
      unfold jacobiMoment
      field_simp [hp0]
    have hsum_J_ico : ∑ x ∈ Ico 1 p, (jacobiSym (x : ℤ) p : ℝ) = 0 := by
      rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ p), sum_range_one] at hsumJ0
      simpa [jacobiSym.zero_left (by omega : 1 < p)] using hsumJ0
    have hsum_x2J : ∑ x ∈ range p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) =
        -(p : ℝ) ^ 2 * jacobiMoment p := by
      have hsplit : ∑ x ∈ range p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) =
          ∑ x ∈ Ico 1 p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) := by
        rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ p), sum_range_one]
        simp
      have hrefl : ∑ x ∈ Ico 1 p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) =
          ∑ x ∈ Ico 1 p, ((p - x : ℕ) : ℝ) ^ 2 * (jacobiSym ((p - x : ℕ) : ℤ) p : ℝ) := by
        refine Finset.sum_bij (fun x _ ↦ p - x) ?_ ?_ ?_ ?_
        · intro x hx; simp only [mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; simp only [mem_Ico] at hx₁ hx₂; omega
        · intro y hy; simp only [mem_Ico] at hy
          exact ⟨p - y, by simp only [mem_Ico]; omega, by omega⟩
        · intro x hx
          have hxlt : x < p := (mem_Ico.mp hx).2
          rw [show p - (p - x) = x by omega]
      have hneg : ∑ x ∈ Ico 1 p, ((p - x : ℕ) : ℝ) ^ 2 * (jacobiSym ((p - x : ℕ) : ℤ) p : ℝ) =
          -(p : ℝ) ^ 2 * (∑ x ∈ Ico 1 p, (jacobiSym (x : ℤ) p : ℝ)) +
          2 * (p : ℝ) * (∑ x ∈ Ico 1 p, (x : ℝ) * (jacobiSym (x : ℤ) p : ℝ)) -
          ∑ x ∈ Ico 1 p, (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) := by
        have hterm : ∀ x ∈ Ico 1 p,
            ((p - x : ℕ) : ℝ) ^ 2 * (jacobiSym ((p - x : ℕ) : ℤ) p : ℝ) =
              -(p : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) +
              2 * (p : ℝ) * ((x : ℝ) * (jacobiSym (x : ℤ) p : ℝ)) -
              (x : ℝ) ^ 2 * (jacobiSym (x : ℤ) p : ℝ) := by
          intro x hx
          have hxle : x ≤ p := (mem_Ico.mp hx).2.le
          have hj : jacobiSym ((p - x : ℕ) : ℤ) p = -jacobiSym (x : ℤ) p := by
            rw [Int.natCast_sub hxle]
            have hmod : ((p : ℤ) - (x : ℤ)) % (p : ℤ) = (-(x : ℤ)) % (p : ℤ) := by
              rw [show (p : ℤ) - (x : ℤ) = -(x : ℤ) + (p : ℤ) by ring, Int.add_emod_right]
            rw [jacobiSym.mod_left' hmod, jacobiSym.neg (x : ℤ) hodd,
              ZMod.χ₄_nat_three_mod_four h3]
            ring
          rw [hj, Nat.cast_sub hxle]
          push_cast
          ring
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      rw [hsplit]
      rw [hsum_J_ico, hsum_xJ] at hneg
      linarith [hrefl, hneg]
    rw [hA1, hA2, hsum_x2J]
    field_simp [hp0]
    ring

/-! ### Section 3: Odd-Moment Vanishing, Binary-Carry Identity, Direct Bernoulli Moments,
    and the `M₄(d)` / `M₆(d)` Quadratic Bernoulli–Dedekind Hierarchy -/

/-- Exact reflection antisymmetry of the sieve discrepancy:
for every `d` and `n < d`, `disc d (d - 1 - n) = -disc d n`. -/
theorem disc_reflect {d n : ℕ} (hn : n < d) :
    disc d (d - 1 - n) = -disc d n := by
  unfold disc fracSq
  rw [show d - 1 - n + 1 = d - n by omega, show d - 1 - n = d - (n + 1) by omega,
    sq_mod_symm' (by omega : n + 1 ≤ d), sq_mod_symm' (by omega : n ≤ d)]
  ring

/-- **Exact Odd-Moment Vanishing:**
For every `d ≥ 1` and every `m : ℕ`, the odd discrepancy moment `M_{2m+1}(d)` vanishes
identically. -/
theorem sieveMoment_odd_eq_zero {d : ℕ} (_hd : 1 ≤ d) (m : ℕ) :
    sieveMoment d (2 * m + 1) = 0 := by
  unfold sieveMoment
  have hS : ∑ n ∈ range d, disc d n ^ (2 * m + 1) = 0 := by
    have hrefl : ∑ n ∈ range d, disc d n ^ (2 * m + 1) =
        ∑ n ∈ range d, disc d (d - 1 - n) ^ (2 * m + 1) := by
      refine Finset.sum_bij (fun n _ ↦ d - 1 - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_range] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [mem_range] at hn₁ hn₂; omega
      · intro k hk; simp only [mem_range] at hk
        exact ⟨d - 1 - k, by simp only [mem_range]; omega, by omega⟩
      · intro n hn
        have hnlt : n < d := mem_range.mp hn
        rw [show d - 1 - (d - 1 - n) = n by omega]
    have hneg : ∑ n ∈ range d, disc d (d - 1 - n) ^ (2 * m + 1) =
        -(∑ n ∈ range d, disc d n ^ (2 * m + 1)) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro n hn
      rw [disc_reflect (mem_range.mp hn), Odd.neg_pow ⟨m, rfl⟩]
    linarith
  rw [hS, zero_div]

/-- **Universal Binary-Carry Power Identity:**
For every `d ≥ 1`, `a < d`, `r < d`, and exponent `m : ℕ`:
`((a + r) mod d - a)^m = r^m + ((r - d)^m - r^m) / d * (r + a - (a + r) mod d)`. -/
theorem carry_pow_identity {d a r : ℕ} (hd : 1 ≤ d) (ha : a < d) (hr : r < d) (m : ℕ) :
    ((((a + r) % d : ℕ) : ℝ) - (a : ℝ)) ^ m =
      (r : ℝ) ^ m +
      (((r : ℝ) - (d : ℝ)) ^ m - (r : ℝ) ^ m) / (d : ℝ) *
        ((r : ℝ) + (a : ℝ) - (((a + r) % d : ℕ) : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  by_cases hlt : a + r < d
  · rw [Nat.mod_eq_of_lt hlt, Nat.cast_add]
    field_simp [hd0]
    ring
  · have hge : d ≤ a + r := Nat.le_of_not_lt hlt
    have hsub : a + r - d < d := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub, Nat.cast_sub hge, Nat.cast_add]
    have h1 : (a : ℝ) + (r : ℝ) - (d : ℝ) - (a : ℝ) = (r : ℝ) - (d : ℝ) := by ring
    have h2 : (r : ℝ) + (a : ℝ) - ((a : ℝ) + (r : ℝ) - (d : ℝ)) = (d : ℝ) := by ring
    rw [h1, h2, div_mul_cancel₀ _ hd0]
    ring

/-! ### Raabe Multiplication Theorem and Direct Prime Bernoulli Moments -/

private def formalInt (f : Polynomial ℚ) : ℚ :=
  f.sum fun i a ↦ a / ((i + 1 : ℕ) : ℚ)

private lemma formalInt_add (f g : Polynomial ℚ) :
    formalInt (f + g) = formalInt f + formalInt g := by
  unfold formalInt
  exact Polynomial.sum_add_index f g _ (fun _ ↦ zero_div _) (fun _ _ _ ↦ add_div _ _ _)

private lemma formalInt_sub (f g : Polynomial ℚ) :
    formalInt (f - g) = formalInt f - formalInt g := by
  have h : f = (f - g) + g := by ring
  have h1 := formalInt_add (f - g) g
  rw [← h] at h1
  linarith

private lemma formalInt_C (c : ℚ) : formalInt (Polynomial.C c) = c := by
  unfold formalInt
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.sum_C_index (zero_div _)]
    norm_num

private lemma formalInt_smul (c : ℚ) (f : Polynomial ℚ) :
    formalInt (c • f) = c * formalInt f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [smul_add, formalInt_add, formalInt_add, hp, hq, mul_add]
  | monomial n a =>
    unfold formalInt
    rw [Polynomial.smul_monomial, smul_eq_mul,
      Polynomial.sum_monomial_index (hf := zero_div _),
      Polynomial.sum_monomial_index (hf := zero_div _)]
    ring

private lemma formalInt_derivative (f : Polynomial ℚ) :
    formalInt (Polynomial.derivative f) = f.eval 1 - f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, formalInt_add, Polynomial.eval_add, Polynomial.eval_add, hp, hq]
    ring
  | monomial n a =>
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial]
    cases n with
    | zero =>
      simp [formalInt]
    | succ n =>
      unfold formalInt
      rw [Nat.add_sub_cancel, Polynomial.sum_monomial_index (hf := zero_div _)]
      have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero]
      field_simp [hne]

private lemma poly_eq_C_of_comp_one_add {Q : Polynomial ℚ}
    (hshift : Q.comp (1 + Polynomial.X) = Q) :
    Q = Polynomial.C (Q.eval 0) := by
  set R : Polynomial ℚ := Q - Polynomial.C (Q.eval 0)
  have hR_eval : ∀ k : ℕ, R.eval (k : ℚ) = 0 := by
    intro k
    have hQ : Q.eval (k : ℚ) = Q.eval 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := congrArg (Polynomial.eval (k : ℚ)) hshift
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X] at h1
        rw [Nat.cast_succ, add_comm, h1, ih]
    simp [R, hQ]
  by_contra hne
  have hRne : R ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (range (R.natDegree + 1)).image (Nat.cast : ℕ → ℚ) ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRne, Polynomial.IsRoot.def]
    exact hR_eval k
  have hcard1 : ((range (R.natDegree + 1)).image (Nat.cast : ℕ → ℚ)).card = R.natDegree + 1 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hcard2 : R.roots.toFinset.card ≤ R.natDegree :=
    (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  have hle := card_le_card hsub
  omega

private lemma raabe_poly {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ((p : ℚ) ^ m / (p : ℚ)) •
        ∑ x ∈ range p,
          (Polynomial.bernoulli m).comp
            ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹)) =
      Polynomial.bernoulli m := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  let P (n : ℕ) : Polynomial ℚ :=
    ((p : ℚ) ^ n / (p : ℚ)) •
      ∑ x ∈ range p,
        (Polynomial.bernoulli n).comp
          ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹))
  change P m = Polynomial.bernoulli m
  -- Step 1: P_n(1 + X) - P_n(X) = n • X^(n - 1) for n ≥ 1.
  have hdiff : ∀ n ≥ 1, (P n).comp (1 + Polynomial.X) - P n =
      (Polynomial.bernoulli n).comp (1 + Polynomial.X) - Polynomial.bernoulli n := by
    intro n hn
    rw [Polynomial.bernoulli_comp_one_add_X, add_sub_cancel_left]
    dsimp only [P]
    rw [Polynomial.smul_comp, Polynomial.sum_comp, ← smul_sub, ← sum_sub_distrib]
    have hcomp_shift : ∀ x : ℕ,
        ((Polynomial.bernoulli n).comp
            ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹))).comp
          (1 + Polynomial.X) =
        (Polynomial.bernoulli n).comp
          ((Polynomial.X + Polynomial.C ((x + 1 : ℕ) : ℚ)) * Polynomial.C ((p : ℚ)⁻¹)) := by
      intro x
      rw [Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring
    simp_rw [hcomp_shift]
    rw [Finset.sum_range_sub (fun x ↦ (Polynomial.bernoulli n).comp
      ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹))) p]
    have htop : (Polynomial.X + Polynomial.C (p : ℚ)) * Polynomial.C ((p : ℚ)⁻¹) =
        (1 + Polynomial.X).comp (Polynomial.X * Polynomial.C ((p : ℚ)⁻¹)) := by
      rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp,
        add_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hp0, Polynomial.C_1, add_comm]
    rw [htop, ← Polynomial.comp_assoc, Polynomial.bernoulli_comp_one_add_X, Polynomial.add_comp]
    simp only [Nat.cast_zero, map_zero, add_zero, add_sub_cancel_left]
    rw [Polynomial.smul_comp, Polynomial.X_pow_comp, mul_pow, ← Polynomial.C_pow,
      Polynomial.smul_eq_C_mul, nsmul_eq_mul, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
    have hpow : (p : ℚ) ^ n / (p : ℚ) * ((p : ℚ)⁻¹) ^ (n - 1) = 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + k - 1 = k by omega, pow_add, pow_one, mul_div_cancel_left₀ _ hp0,
        inv_pow, mul_inv_cancel₀ (pow_ne_zero k hp0)]
    calc Polynomial.C ((p : ℚ) ^ n / (p : ℚ)) *
          (Polynomial.C (n : ℚ) *
            (Polynomial.X ^ (n - 1) * Polynomial.C ((p : ℚ)⁻¹ ^ (n - 1))))
        = Polynomial.C ((p : ℚ) ^ n / (p : ℚ) * ((p : ℚ)⁻¹) ^ (n - 1)) *
          (Polynomial.C (n : ℚ) * Polynomial.X ^ (n - 1)) := by
            rw [Polynomial.C_mul]; ring
      _ = Polynomial.C 1 * (Polynomial.C (n : ℚ) * Polynomial.X ^ (n - 1)) := by rw [hpow]
      _ = Polynomial.C (n : ℚ) * Polynomial.X ^ (n - 1) := by rw [Polynomial.C_1, one_mul]
  -- Step 2: derivative (P (n + 1)) = (n + 1) • P n
  have hderiv : ∀ n : ℕ, Polynomial.derivative (P (n + 1)) = ((n + 1 : ℕ) : ℚ) • P n := by
    intro n
    dsimp only [P]
    rw [Polynomial.derivative_smul, Polynomial.derivative_sum]
    have hterm : ∀ x ∈ range p,
        Polynomial.derivative
          ((Polynomial.bernoulli (n + 1)).comp
            ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹))) =
        (((n + 1 : ℕ) : ℚ) * (p : ℚ)⁻¹) •
          ((Polynomial.bernoulli n).comp
            ((Polynomial.X + Polynomial.C (x : ℚ)) * Polynomial.C ((p : ℚ)⁻¹))) := by
      intro x _
      rw [Polynomial.derivative_comp, Polynomial.derivative_bernoulli_add_one,
        Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, one_mul, Polynomial.derivative_C, mul_zero, add_zero]
      rw [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.natCast_comp, Polynomial.one_comp,
        Polynomial.smul_eq_C_mul, Polynomial.C_mul, Nat.cast_add, Nat.cast_one]
      simp only [Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast]
      ring
    rw [sum_congr rfl hterm, ← smul_sum, smul_smul, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp [hp0]
  -- Step 3: conclude for m = 0 directly and for m ≥ 1 via formalInt!
  cases m with
  | zero =>
    dsimp only [P]
    simp only [Polynomial.bernoulli_zero, Polynomial.one_comp, sum_const, card_range,
      nsmul_eq_mul, mul_one, pow_zero, one_div]
    rw [Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast, ← Polynomial.C_mul,
      inv_mul_cancel₀ hp0, Polynomial.C_1]
  | succ k =>
    have hshift : (P (k + 1) - Polynomial.bernoulli (k + 1)).comp (1 + Polynomial.X) =
        P (k + 1) - Polynomial.bernoulli (k + 1) := by
      rw [Polynomial.sub_comp]
      have hd := hdiff (k + 1) (by omega)
      linear_combination hd
    have hC := poly_eq_C_of_comp_one_add hshift
    set c := (P (k + 1) - Polynomial.bernoulli (k + 1)).eval 0
    have hint_zero : formalInt (P (k + 1) - Polynomial.bernoulli (k + 1)) = 0 := by
      have hderiv_sub : Polynomial.derivative (P (k + 2) - Polynomial.bernoulli (k + 2)) =
          ((k + 2 : ℕ) : ℚ) • (P (k + 1) - Polynomial.bernoulli (k + 1)) := by
        rw [map_sub, hderiv (k + 1), Polynomial.derivative_bernoulli_add_one, smul_sub]
        simp only [Polynomial.smul_eq_C_mul, Polynomial.C_eq_natCast]
        push_cast
        ring
      have h1 := formalInt_derivative (P (k + 2) - Polynomial.bernoulli (k + 2))
      rw [hderiv_sub, formalInt_smul] at h1
      have hval1 : (P (k + 2) - Polynomial.bernoulli (k + 2)).eval 1 -
          (P (k + 2) - Polynomial.bernoulli (k + 2)).eval 0 = 0 := by
        have hsh2 : (P (k + 2) - Polynomial.bernoulli (k + 2)).comp (1 + Polynomial.X) =
            P (k + 2) - Polynomial.bernoulli (k + 2) := by
          rw [Polynomial.sub_comp]
          linear_combination hdiff (k + 2) (by omega)
        have h0 := congrArg (Polynomial.eval 0) hsh2
        simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one,
          Polynomial.eval_X, add_zero] at h0
        linarith
      rw [hval1] at h1
      have hk2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_left hk2
    have hc0 : c = 0 := by
      have := congrArg formalInt hC
      rw [hint_zero, formalInt_C] at this
      exact this.symm
    rw [hc0, map_zero] at hC
    exact sub_eq_zero.mp hC

/-- Raabe multiplication formula for `bernoulliEval` on `ℝ`:
for every `d ≥ 1` and `m : ℕ`, `(1 / d) ∑_{x=0}^{d-1} B_m(x / d) = B_m / d^m`. -/
theorem sum_bernoulliEval_div {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    (1 / (d : ℝ)) * ∑ x ∈ range d, bernoulliEval m ((x : ℝ) / d) =
      (_root_.bernoulli m : ℝ) / (d : ℝ) ^ m := by
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have hdR0 : (d : ℝ) ≠ 0 := by positivity
  have hQ := congrArg (Polynomial.eval 0) (raabe_poly hd m)
  simp only [Polynomial.eval_smul, Polynomial.eval_finsetSum, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add,
    Polynomial.bernoulli_eval_zero, smul_eq_mul] at hQ
  have hR := congrArg (algebraMap ℚ ℝ) hQ
  simp only [map_mul, map_div₀, map_pow, map_sum, map_natCast] at hR
  have hterm : ∀ x ∈ range d,
      (algebraMap ℚ ℝ) ((Polynomial.bernoulli m).eval ((x : ℚ) * (d : ℚ)⁻¹)) =
        bernoulliEval m ((x : ℝ) / d) := by
    intro x _
    unfold bernoulliEval
    rw [← Polynomial.eval_map_apply (algebraMap ℚ ℝ)]
    simp only [map_mul, map_inv₀, map_natCast, div_eq_mul_inv]
  rw [sum_congr rfl hterm, eq_ratCast] at hR
  field_simp [hdR0] at hR ⊢
  linarith

/-- **Direct Prime Bernoulli Moment Identity:**
For every odd prime `p` and every `m ≥ 1`:
`(1 / p) ∑_{n=0}^{p-1} B_m((n² mod p) / p) = (B_m + B_{m, χ_p}) / p^m`. -/
theorem direct_bernoulli_moment_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) {m : ℕ}
    (hm : 1 ≤ m) :
    (1 / (p : ℝ)) * ∑ n ∈ range p, bernoulliEval m (((n ^ 2 % p : ℕ) : ℝ) / p) =
      ((_root_.bernoulli m : ℝ) + genBernoulliQuad m p) / (p : ℝ) ^ m := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hf := sum_fn_sq_mod_prime hp hodd (fun x ↦ bernoulliEval m ((x : ℝ) / p))
  rw [hf]
  simp_rw [mul_add, mul_one, sum_add_distrib, mul_add]
  rw [sum_bernoulliEval_div hp.one_le m]
  unfold genBernoulliQuad
  have hcomm : ∑ x ∈ range p, bernoulliEval m ((x : ℝ) / p) * (jacobiSym (x : ℤ) p : ℝ) =
      ∑ x ∈ range p, (jacobiSym (x : ℤ) p : ℝ) * bernoulliEval m ((x : ℝ) / p) :=
    sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hcomm]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega, pow_add, pow_one]
  field_simp [hp0]

/-! ### Exact `M₄(d)` and `M₆(d)` Quadratic Bernoulli–Dedekind Hierarchy -/

private lemma bernoulli_three_eq : _root_.bernoulli 3 = 0 :=
  bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_one_right, bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq] at h
  norm_num [Nat.choose] at h
  linarith

private lemma bernoulliEval_four (x : ℝ) :
    bernoulliEval 4 x = x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30 := by
  unfold bernoulliEval
  rw [Polynomial.bernoulli_def]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three_eq, bernoulli_four_eq]
  norm_num [Nat.choose]
  ring

private lemma odd_pow_sum_1 (m : ℕ) :
    ∑ n ∈ range m, (2 * (n : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma odd_pow_sum_2 (m : ℕ) :
    3 * ∑ n ∈ range m, (2 * (n : ℝ) + 1) ^ 2 = (m : ℝ) * (4 * (m : ℝ) ^ 2 - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma odd_pow_sum_3 (m : ℕ) :
    ∑ n ∈ range m, (2 * (n : ℝ) + 1) ^ 3 = (m : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2 - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma odd_pow_sum_4 (m : ℕ) :
    15 * ∑ n ∈ range m, (2 * (n : ℝ) + 1) ^ 4 =
      (m : ℝ) * (48 * (m : ℝ) ^ 4 - 40 * (m : ℝ) ^ 2 + 7) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma odd_pow_sum_5 (m : ℕ) :
    3 * ∑ n ∈ range m, (2 * (n : ℝ) + 1) ^ 5 =
      (m : ℝ) ^ 2 * (16 * (m : ℝ) ^ 4 - 20 * (m : ℝ) ^ 2 + 7) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma odd_pow_sum_6 (m : ℕ) :
    21 * ∑ n ∈ range m, (2 * (n : ℝ) + 1) ^ 6 =
      (m : ℝ) * (192 * (m : ℝ) ^ 6 - 336 * (m : ℝ) ^ 4 + 196 * (m : ℝ) ^ 2 - 31) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_by_parts_real (a w : ℕ → ℝ) (h0 : a 0 = 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ range m, (a n - a (n + 1)) * w n =
      -w (m - 1) * a m + ∑ n ∈ Ico 1 m, a n * (w n - w (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simp [h0, mul_comm]
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, sum_range_succ, ih,
      sum_Ico_succ_top (show 1 ≤ 1 + k by omega)]
    simp only [Nat.add_sub_cancel]
    ring

private lemma even_moment_half_sum_pos {d : ℕ} (hodd : Odd d) {k : ℕ} (hk : 1 ≤ k) :
    let m := (d - 1) / 2
    let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
    ∑ n ∈ range d, (a (n + 1) - a n) ^ (2 * k) =
      2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ (2 * k) := by
  obtain ⟨m, rfl⟩ := hodd
  let d := 2 * m + 1
  let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  change ∑ n ∈ range d, (a (n + 1) - a n) ^ (2 * k) =
    2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ (2 * k)
  have hsplit : ∑ n ∈ range d, (a (n + 1) - a n) ^ (2 * k) =
      (∑ n ∈ range m, (a (n + 1) - a n) ^ (2 * k)) +
      (a (m + 1) - a m) ^ (2 * k) +
      ∑ n ∈ Ico (m + 1) d, (a (n + 1) - a n) ^ (2 * k) := by
    rw [← sum_range_add_sum_Ico _ (by omega : m ≤ d),
      sum_eq_sum_Ico_succ_bot (by omega : m < d)]
    ring
  have hmid : a (m + 1) = a m := by
    dsimp only [a]
    rw [show m + 1 = d - m by omega, sq_mod_symm' (by omega)]
  have hright : ∑ n ∈ Ico (m + 1) d, (a (n + 1) - a n) ^ (2 * k) =
      ∑ n ∈ range m, (a (n + 1) - a n) ^ (2 * k) := by
    refine Finset.sum_bij (fun n _ ↦ d - 1 - n) ?_ ?_ ?_ ?_
    · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [mem_Ico] at hn₁ hn₂; omega
    · intro j hj; simp only [mem_range] at hj
      exact ⟨d - 1 - j, by simp only [mem_Ico]; omega, by omega⟩
    · intro n hn
      simp only [mem_Ico] at hn
      have h1 : a n = a (d - 1 - n + 1) := by
        dsimp only [a]
        rw [show d - 1 - n + 1 = d - n by omega, sq_mod_symm' (by omega)]
      have h2 : a (n + 1) = a (d - 1 - n) := by
        dsimp only [a]
        rw [show d - 1 - n = d - (n + 1) by omega, sq_mod_symm' (by omega)]
      rw [h1, h2, show a (d - 1 - n) - a (d - 1 - n + 1) = -(a (d - 1 - n + 1) - a (d - 1 - n)) by
        ring, Even.neg_pow ⟨k, by ring⟩]
  rw [hsplit, hmid, sub_self, zero_pow (by omega : 2 * k ≠ 0), add_zero, hright, ← two_mul]

private lemma midpoint_sq_mod_odd_real {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    4 * ((((d - 1) / 2) ^ 2 % d : ℕ) : ℝ) =
      if d % 4 = 1 then 3 * (d : ℝ) + 1 else (d : ℝ) + 1 := by
  split_ifs with h1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * k + 5 := ⟨d / 4 - 1, by omega⟩
    rw [show (4 * k + 5 - 1) / 2 = 2 * k + 2 by omega,
      show (2 * k + 2) ^ 2 = k * (4 * k + 5) + (3 * k + 4) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 * k + 4 < 4 * k + 5)]
    push_cast
    ring
  · have h3 : d % 4 = 3 := by obtain ⟨k, hk⟩ := hodd; omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * k + 3 := ⟨d / 4, by omega⟩
    rw [show (4 * k + 3 - 1) / 2 = 2 * k + 1 by omega,
      show (2 * k + 1) ^ 2 = k * (4 * k + 3) + (k + 1) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : k + 1 < 4 * k + 3)]
    push_cast
    ring

private lemma sum_bernoulli_even_symm {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {j : ℕ}
    (hj : j = 2 ∨ j = 4) :
    let m := (d - 1) / 2
    let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
    2 * ∑ n ∈ Ico 1 m, bernoulliEval j (2 * (n : ℝ) / (d : ℝ)) * a n =
      (d : ℝ) *
        (∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * (fracSq d n - 1 / 2)) +
      (d : ℝ) / 2 * ((_root_.bernoulli j : ℝ) / (d : ℝ) ^ (j - 1)) -
      2 * bernoulliEval j (1 / (d : ℝ)) * a m := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  let d := 2 * m + 1
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
  rw [show (2 * m + 1 - 1) / 2 = m by omega]
  change 2 * ∑ n ∈ Ico 1 m, bernoulliEval j (2 * (n : ℝ) / (d : ℝ)) * a n =
    (d : ℝ) *
      (∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * (fracSq d n - 1 / 2)) +
    (d : ℝ) / 2 * ((_root_.bernoulli j : ℝ) / (d : ℝ) ^ (j - 1)) -
    2 * bernoulliEval j (1 / (d : ℝ)) * a m
  -- Symmetry B_j(1 - t) = B_j(t) for j ∈ {2, 4}
  have hB_symm (t : ℝ) : bernoulliEval j (1 - t) = bernoulliEval j t := by
    rcases hj with rfl | rfl
    · rw [bernoulliEval_two, bernoulliEval_two]; ring
    · rw [bernoulliEval_four, bernoulliEval_four]; ring
  -- Step 1: ∑_{n < d} B_j((2n % d)/d) = B_j / d^(j-1) (since n ↦ 2n % d permutes range d)
  have hsum_B : ∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) =
      (_root_.bernoulli j : ℝ) / (d : ℝ) ^ (j - 1) := by
    have : NeZero d := ⟨by omega⟩
    have hperm : ∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) =
        ∑ x ∈ range d, bernoulliEval j ((x : ℝ) / d) := by
      rw [sum_range_eq_sum_zmod', sum_range_eq_sum_zmod']
      have h2cop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr ⟨m, rfl⟩
      let u := ZMod.unitOfCoprime 2 h2cop
      refine Fintype.sum_equiv u.mulLeft _ _ fun n ↦ ?_
      have hval : (u.mulLeft n).val = 2 * n.val % d := by
        change ((u : ZMod d) * n).val = _
        rw [ZMod.coe_unitOfCoprime 2 h2cop]
        conv_lhs => rw [← ZMod.natCast_zmod_val n, ← Nat.cast_ofNat, ← Nat.cast_mul,
          ZMod.val_natCast]
        simp only [Nat.cast_ofNat]
      rw [hval]
    rw [hperm]
    have hraabe := sum_bernoulliEval_div (by omega : 1 ≤ d) j
    have hj1 : 1 ≤ j := by rcases hj with rfl | rfl <;> omega
    have hpow : (d : ℝ) ^ j = (d : ℝ) * (d : ℝ) ^ (j - 1) := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    rw [hpow] at hraabe
    field_simp [hd0] at hraabe ⊢
    linarith
  -- Step 2: ∑_{n < d} B_j((2n % d)/d) * a_n = d * D + (d/2) * ∑ B_j
  have hD_link : ∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
      (d : ℝ) * (∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) *
        (fracSq d n - 1 / 2)) +
      (d : ℝ) / 2 * ((_root_.bernoulli j : ℝ) / (d : ℝ) ^ (j - 1)) := by
    rw [← hsum_B, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold fracSq
    dsimp only [a]
    field_simp [hd0]
    ring
  -- Step 3: Split ∑_{n < d} B_j((2n % d)/d) * a_n into n=0, 1..m-1, m, m+1..d-1!
  have hsplit : ∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
      2 * bernoulliEval j (1 / (d : ℝ)) * a m +
      2 * ∑ n ∈ Ico 1 m, bernoulliEval j (2 * (n : ℝ) / (d : ℝ)) * a n := by
    have hs1 : ∑ n ∈ range d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
        (∑ n ∈ range (m + 1), bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n) +
        ∑ n ∈ Ico (m + 1) d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n := by
      rw [sum_range_add_sum_Ico _ (by omega : m + 1 ≤ d)]
    have hleft : ∑ n ∈ range (m + 1), bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
        bernoulliEval j (1 / (d : ℝ)) * a m +
        ∑ n ∈ Ico 1 m, bernoulliEval j (2 * (n : ℝ) / (d : ℝ)) * a n := by
      rw [sum_range_succ, ← sum_range_add_sum_Ico _ hm, sum_range_one]
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0, mul_zero, zero_add]
      have h2m : bernoulliEval j (((2 * m % d : ℕ) : ℝ) / d) = bernoulliEval j (1 / (d : ℝ)) := by
        rw [Nat.mod_eq_of_lt (by omega : 2 * m < d),
          show ((2 * m : ℕ) : ℝ) / (d : ℝ) = 1 - 1 / (d : ℝ) by
            dsimp [d]; push_cast; field_simp [hd0]; ring,
          hB_symm]
      rw [h2m, add_comm]
      congr 1
      apply sum_congr rfl
      intro n hn
      have hnlt : n < m := (mem_Ico.mp hn).2
      rw [Nat.mod_eq_of_lt (by omega : 2 * n < d)]
      push_cast
      rfl
    have hright : ∑ n ∈ Ico (m + 1) d, bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
        ∑ n ∈ Ico 1 (m + 1), bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n := by
      refine Finset.sum_bij (fun n _ ↦ d - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [mem_Ico] at hn₁ hn₂; omega
      · intro k hk; simp only [mem_Ico] at hk
        exact ⟨d - k, by simp only [mem_Ico]; omega, by omega⟩
      · intro n hn
        simp only [mem_Ico] at hn
        have ha_eq : a n = a (d - n) := by
          dsimp only [a]; rw [sq_mod_symm' (by omega)]
        have h2n_pos : 0 < 2 * (d - n) % d := by
          have hlt : 2 * (d - n) < d := by omega
          rw [Nat.mod_eq_of_lt hlt]
          omega
        have h2n_mod : 2 * n % d = d - 2 * (d - n) % d := by
          have hlt : 2 * (d - n) < d := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have h1 : 2 * n = d + (d - 2 * (d - n)) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2n_mod, Nat.cast_sub (Nat.mod_lt _ (by omega)).le, sub_div, div_self hd0, hB_symm,
          ha_eq]
    have hright2 : ∑ n ∈ Ico 1 (m + 1), bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n =
        ∑ n ∈ range (m + 1), bernoulliEval j (((2 * n % d : ℕ) : ℝ) / d) * a n := by
      rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ m + 1), sum_range_one]
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0, mul_zero, zero_add]
    rw [hs1, hright, hright2, hleft]
    ring
  linarith

/-- **Exact Fourth-Moment Quadratic Bernoulli–Dedekind Law:**
For EVERY odd squarefree `d ≥ 3`:
`M_4(d) = 1/15 - (if d % 4 = 1 then 1 else 3) / (2 d) + 7 / (3 d²) - 6 / d³ + 41 / (10 d⁴)`
`+ ((4 d² + 8) / d⁴) ∑_{e ∣ d, e ≡ 3(4)} H(e) - (24 / d²) D_{2,1}^{(2)}(d)`. -/
theorem moment_four_odd_squarefree {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d) :
    sieveMoment d 4 =
      1 / 15 - (if d % 4 = 1 then (1 : ℝ) else 3) / (2 * (d : ℝ)) +
      7 / (3 * (d : ℝ) ^ 2) - 6 / (d : ℝ) ^ 3 + 41 / (10 * (d : ℝ) ^ 4) +
      ((4 * (d : ℝ) ^ 2 + 8) / (d : ℝ) ^ 4) *
        (∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e) -
      (24 / (d : ℝ) ^ 2) * quadBernoulliDedekind2 d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set m := (d - 1) / 2
  have hm : 1 ≤ m := by omega
  have hd_eq : d = 2 * m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have hd_eqR : (d : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hd_eq
  let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
  -- Express d^5 * M_4(d) as 2 * ∑_{n < m} (a(n+1) - a n)^4
  have hM4 : (d : ℝ) ^ 5 * sieveMoment d 4 = 2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ 4 := by
    have hhalf := even_moment_half_sum_pos hodd (k := 2) (by decide)
    dsimp only at hhalf
    rw [← hhalf]
    unfold sieveMoment disc fracSq
    rw [mul_div_assoc', mul_comm ((d : ℝ) ^ 5), mul_div_assoc,
      show (d : ℝ) ^ 5 / (d : ℝ) = (d : ℝ) ^ 4 by field_simp [hd0], sum_mul]
    apply sum_congr rfl
    intro n _
    field_simp [hd0]
    ring
  -- Apply binary-carry power identity with m = 4 on each n < m!
  let P4 (r : ℝ) : ℝ := -4 * r ^ 3 + 6 * (d : ℝ) * r ^ 2 - 4 * (d : ℝ) ^ 2 * r + (d : ℝ) ^ 3
  have hP4_eq (r : ℝ) : ((r - (d : ℝ)) ^ 4 - r ^ 4) / (d : ℝ) = P4 r := by
    dsimp only [P4]; field_simp [hd0]; ring
  have hcarry : ∑ n ∈ range m, (a (n + 1) - a n) ^ 4 =
      (∑ n ∈ range m, ((2 * (n : ℝ) + 1) ^ 4 + P4 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1))) +
      ∑ n ∈ range m, (a n - a (n + 1)) * P4 (2 * (n : ℝ) + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hnm : n < m := mem_range.mp hn
    have hstep_mod : (n + 1) ^ 2 % d = (n ^ 2 % d + (2 * n + 1)) % d := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < d)]
    have hkey := carry_pow_identity (by omega : 1 ≤ d) (Nat.mod_lt (n ^ 2) (by omega))
      (by omega : 2 * n + 1 < d) 4
    dsimp only [a]
    rw [hstep_mod, hkey]
    push_cast
    rw [hP4_eq]
    ring
  -- Evaluate the pure polynomial sum!
  have hpoly : 30 * (2 * ∑ n ∈ range m,
        ((2 * (n : ℝ) + 1) ^ 4 + P4 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1))) =
      2 * (d : ℝ) ^ 5 - 5 * (d : ℝ) ^ 3 + 3 * (d : ℝ) := by
    have hexp : ∀ n : ℕ,
        (2 * (n : ℝ) + 1) ^ 4 + P4 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) =
          -3 * (2 * (n : ℝ) + 1) ^ 4 + 6 * (d : ℝ) * (2 * (n : ℝ) + 1) ^ 3 -
          4 * (d : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ^ 2 + (d : ℝ) ^ 3 * (2 * (n : ℝ) + 1) := by
      intro n; dsimp only [P4]; ring
    rw [sum_congr rfl (fun n _ ↦ hexp n), sum_add_distrib, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    have s1 := odd_pow_sum_1 m
    have s2 := odd_pow_sum_2 m
    have s3 := odd_pow_sum_3 m
    have s4 := odd_pow_sum_4 m
    rw [hd_eqR]
    linear_combination -12 * s4 + 360 * (2 * (m : ℝ) + 1) * s3 -
      80 * (2 * (m : ℝ) + 1) ^ 2 * s2 + 60 * (2 * (m : ℝ) + 1) ^ 3 * s1
  -- Apply summation by parts to the second sum!
  have ha0 : a 0 = 0 := by simp [a]
  have hsbp := sum_by_parts_real a (fun n ↦ P4 (2 * (n : ℝ) + 1)) ha0 hm
  -- Express P4(2n+1) - P4(2n-1) in terms of B_2(2n/d) and constant!
  have hQ4 : ∀ n ∈ Ico 1 m,
      a n * (P4 (2 * (n : ℝ) + 1) - P4 (2 * ((n - 1 : ℕ) : ℝ) + 1)) =
        -24 * (d : ℝ) ^ 2 * (bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n) -
        (4 * (d : ℝ) ^ 2 + 8) * a n := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
    rw [Nat.cast_sub hn1, Nat.cast_one, bernoulliEval_two]
    dsimp only [P4]
    field_simp [hd0]
    ring
  rw [sum_congr rfl hQ4, sum_sub_distrib, ← mul_sum, ← mul_sum] at hsbp
  -- Relate 2 ∑_{1 ≤ n < m} a n to A_0(d) - 2 a_m!
  have hA_split : 2 * ∑ n ∈ Ico 1 m, a n = (∑ n ∈ range d, a n) - 2 * a m := by
    have hs1 : ∑ n ∈ range d, a n = (∑ n ∈ range (m + 1), a n) + ∑ n ∈ Ico (m + 1) d, a n := by
      rw [sum_range_add_sum_Ico _ (by omega : m + 1 ≤ d)]
    have hleft : ∑ n ∈ range (m + 1), a n = (∑ n ∈ Ico 1 m, a n) + a m := by
      rw [sum_range_succ, ← sum_range_add_sum_Ico _ hm, sum_range_one, ha0, zero_add]
    have hright : ∑ n ∈ Ico (m + 1) d, a n = (∑ n ∈ Ico 1 m, a n) + a m := by
      rw [← hleft]
      have h1 : ∑ n ∈ range (m + 1), a n = ∑ n ∈ Ico 1 (m + 1), a n := by
        rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ m + 1), sum_range_one, ha0, zero_add]
      rw [h1]
      refine Finset.sum_bij (fun n _ ↦ d - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [mem_Ico] at hn₁ hn₂; omega
      · intro j hj; simp only [mem_Ico] at hj
        exact ⟨d - j, by simp only [mem_Ico]; omega, by omega⟩
      · intro n hn; simp only [mem_Ico] at hn
        dsimp only [a]; rw [sq_mod_symm' (by omega)]
    linarith
  have hB2_sum := sum_bernoulli_even_symm hd hodd (j := 2) (Or.inl rfl)
  dsimp only at hB2_sum
  change 2 * ∑ n ∈ Ico 1 m, bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n =
    (d : ℝ) * quadBernoulliDedekind2 d + (d : ℝ) / 2 * ((_root_.bernoulli 2 : ℝ) / (d : ℝ) ^ 1) -
    2 * bernoulliEval 2 (1 / (d : ℝ)) * a m at hB2_sum
  rw [bernoulli_two, pow_one, bernoulliEval_two] at hB2_sum
  norm_num at hB2_sum
  have hA : ∑ n ∈ range d, a n =
      (d : ℝ) * ((d : ℝ) - 1) / 2 -
      (d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e :=
    sum_sq_mod_odd_squarefree hd hodd hsf
  have hmid := midpoint_sq_mod_odd_real hd hodd
  change 4 * a m = _ at hmid
  have hP4_last : P4 (2 * ((m - 1 : ℕ) : ℝ) + 1) =
      -4 * ((d : ℝ) - 2) ^ 3 + 6 * (d : ℝ) * ((d : ℝ) - 2) ^ 2 -
      4 * (d : ℝ) ^ 2 * ((d : ℝ) - 2) + (d : ℝ) ^ 3 := by
    rw [Nat.cast_sub hm, Nat.cast_one, show 2 * ((m : ℝ) - 1) + 1 = (d : ℝ) - 2 by linarith]
  -- Eliminate all intermediate sums directly into hM4!
  rw [hcarry, mul_add, hsbp, hP4_last] at hM4
  have hpoly' : 2 * ∑ n ∈ range m,
        ((2 * (n : ℝ) + 1) ^ 4 + P4 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1)) =
      (2 * (d : ℝ) ^ 5 - 5 * (d : ℝ) ^ 3 + 3 * (d : ℝ)) / 30 := by linarith
  have hB2' : ∑ n ∈ Ico 1 m, bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n =
      ((d : ℝ) * quadBernoulliDedekind2 d + (d : ℝ) / 2 * (1 / 6 / (d : ℝ)) -
        2 * (((d : ℝ) ^ 2)⁻¹ - (d : ℝ)⁻¹ + 1 / 6) * a m) / 2 := by linarith
  have hA' : ∑ n ∈ Ico 1 m, a n = ((∑ n ∈ range d, a n) - 2 * a m) / 2 := by linarith
  rw [hpoly', hB2', hA', hA] at hM4
  split_ifs at hmid ⊢
  · have ham : a m = (3 * (d : ℝ) + 1) / 4 := by linarith
    rw [ham] at hM4
    linear_combination (norm := (field_simp [hd0]; ring)) hM4 / (d : ℝ) ^ 5
  · have ham : a m = ((d : ℝ) + 1) / 4 := by linarith
    rw [ham] at hM4
    linear_combination (norm := (field_simp [hd0]; ring)) hM4 / (d : ℝ) ^ 5

/-- **Exact Sixth-Moment Quadratic Bernoulli–Dedekind Law:**
For EVERY odd squarefree `d ≥ 3`:
`M_6(d) = 1/28 - (if d % 4 = 1 then 1 else 3) / (2 d) + 7 / (3 d²) - 15 / d³`
`+ 41 / (4 d⁴) - 15 / d⁵ + 247 / (42 d⁶)`
`+ ((4 d⁴ + 20 d² + 12) / d⁶) ∑_{e ∣ d, e ≡ 3(4)} H(e)`
`- ((60 d² + 120) / d⁴) D_{2,1}^{(2)}(d) - (60 / d²) D_{4,1}^{(2)}(d)`. -/
theorem moment_six_odd_squarefree {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d) :
    sieveMoment d 6 =
      1 / 28 - (if d % 4 = 1 then (1 : ℝ) else 3) / (2 * (d : ℝ)) +
      7 / (3 * (d : ℝ) ^ 2) - 15 / (d : ℝ) ^ 3 + 41 / (4 * (d : ℝ) ^ 4) -
      15 / (d : ℝ) ^ 5 + 247 / (42 * (d : ℝ) ^ 6) +
      ((4 * (d : ℝ) ^ 4 + 20 * (d : ℝ) ^ 2 + 12) / (d : ℝ) ^ 6) *
        (∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e) -
      ((60 * (d : ℝ) ^ 2 + 120) / (d : ℝ) ^ 4) * quadBernoulliDedekind2 d -
      (60 / (d : ℝ) ^ 2) * quadBernoulliDedekind4 d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  set m := (d - 1) / 2
  have hm : 1 ≤ m := by omega
  have hd_eq : d = 2 * m + 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have hd_eqR : (d : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hd_eq
  let a (n : ℕ) : ℝ := ((n ^ 2 % d : ℕ) : ℝ)
  have hM6 : (d : ℝ) ^ 7 * sieveMoment d 6 = 2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ 6 := by
    have hhalf := even_moment_half_sum_pos hodd (k := 3) (by decide)
    dsimp only at hhalf
    rw [← hhalf]
    unfold sieveMoment disc fracSq
    rw [mul_div_assoc', mul_comm ((d : ℝ) ^ 7), mul_div_assoc,
      show (d : ℝ) ^ 7 / (d : ℝ) = (d : ℝ) ^ 6 by field_simp [hd0], sum_mul]
    apply sum_congr rfl
    intro n _
    field_simp [hd0]
    ring
  let P6 (r : ℝ) : ℝ :=
    -6 * r ^ 5 + 15 * (d : ℝ) * r ^ 4 - 20 * (d : ℝ) ^ 2 * r ^ 3 +
    15 * (d : ℝ) ^ 3 * r ^ 2 - 6 * (d : ℝ) ^ 4 * r + (d : ℝ) ^ 5
  have hP6_eq (r : ℝ) : ((r - (d : ℝ)) ^ 6 - r ^ 6) / (d : ℝ) = P6 r := by
    dsimp only [P6]; field_simp [hd0]; ring
  have hcarry : ∑ n ∈ range m, (a (n + 1) - a n) ^ 6 =
      (∑ n ∈ range m, ((2 * (n : ℝ) + 1) ^ 6 + P6 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1))) +
      ∑ n ∈ range m, (a n - a (n + 1)) * P6 (2 * (n : ℝ) + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hnm : n < m := mem_range.mp hn
    have hstep_mod : (n + 1) ^ 2 % d = (n ^ 2 % d + (2 * n + 1)) % d := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < d)]
    have hkey := carry_pow_identity (by omega : 1 ≤ d) (Nat.mod_lt (n ^ 2) (by omega))
      (by omega : 2 * n + 1 < d) 6
    dsimp only [a]
    rw [hstep_mod, hkey]
    push_cast
    rw [hP6_eq]
    ring
  have hpoly : 84 * (2 * ∑ n ∈ range m,
        ((2 * (n : ℝ) + 1) ^ 6 + P6 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1))) =
      3 * (d : ℝ) ^ 7 - 14 * (d : ℝ) ^ 5 + 21 * (d : ℝ) ^ 3 - 10 * (d : ℝ) := by
    have hexp : ∀ n : ℕ,
        (2 * (n : ℝ) + 1) ^ 6 + P6 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1) =
          -5 * (2 * (n : ℝ) + 1) ^ 6 + 15 * (d : ℝ) * (2 * (n : ℝ) + 1) ^ 5 -
          20 * (d : ℝ) ^ 2 * (2 * (n : ℝ) + 1) ^ 4 + 15 * (d : ℝ) ^ 3 * (2 * (n : ℝ) + 1) ^ 3 -
          6 * (d : ℝ) ^ 4 * (2 * (n : ℝ) + 1) ^ 2 + (d : ℝ) ^ 5 * (2 * (n : ℝ) + 1) := by
      intro n; dsimp only [P6]; ring
    rw [sum_congr rfl (fun n _ ↦ hexp n), sum_add_distrib, sum_sub_distrib, sum_add_distrib,
      sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum,
      ← mul_sum]
    have s1 := odd_pow_sum_1 m
    have s2 := odd_pow_sum_2 m
    have s3 := odd_pow_sum_3 m
    have s4 := odd_pow_sum_4 m
    have s5 := odd_pow_sum_5 m
    have s6 := odd_pow_sum_6 m
    rw [hd_eqR]
    linear_combination -40 * s6 + 840 * (2 * (m : ℝ) + 1) * s5 -
      224 * (2 * (m : ℝ) + 1) ^ 2 * s4 + 2520 * (2 * (m : ℝ) + 1) ^ 3 * s3 -
      336 * (2 * (m : ℝ) + 1) ^ 4 * s2 + 168 * (2 * (m : ℝ) + 1) ^ 5 * s1
  have ha0 : a 0 = 0 := by simp [a]
  have hsbp := sum_by_parts_real a (fun n ↦ P6 (2 * (n : ℝ) + 1)) ha0 hm
  have hQ6 : ∀ n ∈ Ico 1 m,
      a n * (P6 (2 * (n : ℝ) + 1) - P6 (2 * ((n - 1 : ℕ) : ℝ) + 1)) =
        -60 * (d : ℝ) ^ 4 * (bernoulliEval 4 (2 * (n : ℝ) / (d : ℝ)) * a n) -
        (60 * (d : ℝ) ^ 4 + 120 * (d : ℝ) ^ 2) * (bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n) -
        (4 * (d : ℝ) ^ 4 + 20 * (d : ℝ) ^ 2 + 12) * a n := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
    rw [Nat.cast_sub hn1, Nat.cast_one, bernoulliEval_two, bernoulliEval_four]
    dsimp only [P6]
    field_simp [hd0]
    ring
  rw [sum_congr rfl hQ6, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsbp
  have hA_split : 2 * ∑ n ∈ Ico 1 m, a n = (∑ n ∈ range d, a n) - 2 * a m := by
    have hs1 : ∑ n ∈ range d, a n = (∑ n ∈ range (m + 1), a n) + ∑ n ∈ Ico (m + 1) d, a n := by
      rw [sum_range_add_sum_Ico _ (by omega : m + 1 ≤ d)]
    have hleft : ∑ n ∈ range (m + 1), a n = (∑ n ∈ Ico 1 m, a n) + a m := by
      rw [sum_range_succ, ← sum_range_add_sum_Ico _ hm, sum_range_one, ha0, zero_add]
    have hright : ∑ n ∈ Ico (m + 1) d, a n = (∑ n ∈ Ico 1 m, a n) + a m := by
      rw [← hleft]
      have h1 : ∑ n ∈ range (m + 1), a n = ∑ n ∈ Ico 1 (m + 1), a n := by
        rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ m + 1), sum_range_one, ha0, zero_add]
      rw [h1]
      refine Finset.sum_bij (fun n _ ↦ d - n) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Ico] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ h; simp only [mem_Ico] at hn₁ hn₂; omega
      · intro j hj; simp only [mem_Ico] at hj
        exact ⟨d - j, by simp only [mem_Ico]; omega, by omega⟩
      · intro n hn; simp only [mem_Ico] at hn
        dsimp only [a]; rw [sq_mod_symm' (by omega)]
    linarith
  have hB2_sum := sum_bernoulli_even_symm hd hodd (j := 2) (Or.inl rfl)
  dsimp only at hB2_sum
  change 2 * ∑ n ∈ Ico 1 m, bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n =
    (d : ℝ) * quadBernoulliDedekind2 d + (d : ℝ) / 2 * ((_root_.bernoulli 2 : ℝ) / (d : ℝ) ^ 1) -
    2 * bernoulliEval 2 (1 / (d : ℝ)) * a m at hB2_sum
  rw [bernoulli_two, pow_one, bernoulliEval_two] at hB2_sum
  norm_num at hB2_sum
  have hB4_sum := sum_bernoulli_even_symm hd hodd (j := 4) (Or.inr rfl)
  dsimp only at hB4_sum
  change 2 * ∑ n ∈ Ico 1 m, bernoulliEval 4 (2 * (n : ℝ) / (d : ℝ)) * a n =
    (d : ℝ) * quadBernoulliDedekind4 d + (d : ℝ) / 2 * ((_root_.bernoulli 4 : ℝ) / (d : ℝ) ^ 3) -
    2 * bernoulliEval 4 (1 / (d : ℝ)) * a m at hB4_sum
  rw [bernoulli_four_eq, bernoulliEval_four] at hB4_sum
  norm_num at hB4_sum
  have hA : ∑ n ∈ range d, a n =
      (d : ℝ) * ((d : ℝ) - 1) / 2 -
      (d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e :=
    sum_sq_mod_odd_squarefree hd hodd hsf
  have hmid := midpoint_sq_mod_odd_real hd hodd
  change 4 * a m = _ at hmid
  have hP6_last : P6 (2 * ((m - 1 : ℕ) : ℝ) + 1) =
      -6 * ((d : ℝ) - 2) ^ 5 + 15 * (d : ℝ) * ((d : ℝ) - 2) ^ 4 -
      20 * (d : ℝ) ^ 2 * ((d : ℝ) - 2) ^ 3 + 15 * (d : ℝ) ^ 3 * ((d : ℝ) - 2) ^ 2 -
      6 * (d : ℝ) ^ 4 * ((d : ℝ) - 2) + (d : ℝ) ^ 5 := by
    rw [Nat.cast_sub hm, Nat.cast_one, show 2 * ((m : ℝ) - 1) + 1 = (d : ℝ) - 2 by linarith]
  rw [hcarry, mul_add, hsbp, hP6_last] at hM6
  have hpoly' : 2 * ∑ n ∈ range m,
        ((2 * (n : ℝ) + 1) ^ 6 + P6 (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 1)) =
      (3 * (d : ℝ) ^ 7 - 14 * (d : ℝ) ^ 5 + 21 * (d : ℝ) ^ 3 - 10 * (d : ℝ)) / 84 := by linarith
  have hB2' : ∑ n ∈ Ico 1 m, bernoulliEval 2 (2 * (n : ℝ) / (d : ℝ)) * a n =
      ((d : ℝ) * quadBernoulliDedekind2 d + (d : ℝ) / 2 * (1 / 6 / (d : ℝ)) -
        2 * (((d : ℝ) ^ 2)⁻¹ - (d : ℝ)⁻¹ + 1 / 6) * a m) / 2 := by linarith
  have hB4' : ∑ n ∈ Ico 1 m, bernoulliEval 4 (2 * (n : ℝ) / (d : ℝ)) * a n =
      ((d : ℝ) * quadBernoulliDedekind4 d + (d : ℝ) / 2 * (-(1 / 30) / (d : ℝ) ^ 3) -
        2 * (((d : ℝ) ^ 4)⁻¹ - 2 * ((d : ℝ) ^ 3)⁻¹ + ((d : ℝ) ^ 2)⁻¹ - 1 / 30) * a m) / 2 := by
    linarith
  have hA' : ∑ n ∈ Ico 1 m, a n = ((∑ n ∈ range d, a n) - 2 * a m) / 2 := by linarith
  rw [hpoly', hB2', hB4', hA', hA] at hM6
  split_ifs at hmid ⊢
  · have ham : a m = (3 * (d : ℝ) + 1) / 4 := by linarith
    rw [ham] at hM6
    linear_combination (norm := (field_simp [hd0]; ring)) hM6 / (d : ℝ) ^ 7
  · have ham : a m = ((d : ℝ) + 1) / 4 := by linarith
    rw [ham] at hM6
    linear_combination (norm := (field_simp [hd0]; ring)) hM6 / (d : ℝ) ^ 7

end LegendreConjecture.HurwitzLagReciprocity
