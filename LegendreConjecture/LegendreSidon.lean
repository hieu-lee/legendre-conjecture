module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Factors
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic

/-!
# Multiplicative Sidon / `C₄`-Freeness and Divisor-Hyperbola Identities on Legendre Intervals

This file formally proves unconditionally (with zero `sorry` and zero custom axioms):

1. **Wave 4A Exact Multiplicative Sidon Theorem (`legendre_interval_multiplicative_sidon`)**:
   For every `n : ℕ` and all `a, b, c, d : ℕ` in the open Legendre interval `(n², (n+1)²)`,
   if `a * b = c * d` then `(a = c ∧ b = d) ∨ (a = d ∧ b = c)`.
2. **`C₄`-Freeness of the Legendre Hyperbolic Strip (`legendre_hyperbola_c4_free`)**:
   If `x₁ * y₁, x₁ * y₂, x₂ * y₁, x₂ * y₂ ∈ (n², (n+1)²)`, then `x₁ = x₂ ∨ y₁ = y₂`.
3. **Closed-Interval Sharpness (`legendre_closed_interval_sidon_fails`)**:
   For every `n ≥ 1`, on the closed interval `[n², (n+1)²]`, the identity
   `n² * (n+1)² = (n*(n+1)) * (n*(n+1))` gives a nontrivial multiplicative collision.
4. **Wave 4C Theorem B (`legendre_divisor_hyperbola_nat`, `legendre_divisor_hyperbola_rat`)**:
   For every `n : ℕ`,
   `∑ m ∈ Ioo (n^2) ((n+1)^2), d(m) + d((n+1)^2) - 1 = 2 * (2*n + 1) * H_n + 2 * F(n)`
   where `H_n = ∑ a ∈ Icc 1 n, (1 : ℚ) / a` and
   `F(n) = ∑ a ∈ Icc 1 n, (Int.fract (n^2 / a) - Int.fract ((n+1)^2 / a))`.
-/

@[expose] public section

namespace LegendreSidon

open Finset

/-! ### Part 1: Multiplicative Sidon Theorem and Sharpness -/

private lemma sidon_grid_contra {n g h u v : ℕ}
    (hgh : g < h) (huv : u < v)
    (hlo : n ^ 2 < g * u) (hhi : h * v < (n + 1) ^ 2) : False := by
  have hsum : 2 * n + 1 ≤ g + u := by
    by_contra hle
    have h1 : g + u ≤ 2 * n := by omega
    have h2 : 4 * (g * u) ≤ (g + u) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((g : ℤ) - (u : ℤ))]
    have h3 : (g + u) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  have hge : (g + 1) * (u + 1) ≤ h * v := Nat.mul_le_mul hgh huv
  nlinarith

/-- **Wave 4A Exact Multiplicative Sidon Theorem**:
For every `n : ℕ`, the open Legendre interval `(n², (n+1)²)` is a multiplicative Sidon set
(`B₂ˣ`-set): if `a, b, c, d ∈ (n², (n+1)²)` satisfy `a * b = c * d`, then `{a, b} = {c, d}`. -/
theorem legendre_interval_multiplicative_sidon (n a b c d : ℕ)
    (ha₁ : n ^ 2 < a) (ha₂ : a < (n + 1) ^ 2)
    (hb₁ : n ^ 2 < b) (hb₂ : b < (n + 1) ^ 2)
    (hc₁ : n ^ 2 < c) (hc₂ : c < (n + 1) ^ 2)
    (hd₁ : n ^ 2 < d) (hd₂ : d < (n + 1) ^ 2)
    (heq : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha_pos : 0 < a := Nat.zero_lt_of_lt ha₁
  by_cases hac : a = c
  · left
    refine ⟨hac, ?_⟩
    rw [hac] at heq
    exact Nat.eq_of_mul_eq_mul_left (hac ▸ ha_pos) heq
  by_cases had : a = d
  · right
    refine ⟨had, ?_⟩
    rw [had, mul_comm c d] at heq
    exact Nat.eq_of_mul_eq_mul_left (had ▸ ha_pos) heq
  exfalso
  set g := Nat.gcd a c with hg_def
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c ha_pos
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left a c
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right a c
  rw [← hg_def] at hu hv
  have hcop : Nat.Coprime u v := by
    have hgcd := Nat.gcd_mul_left g u v
    rw [← hu, ← hv, ← hg_def] at hgcd
    have h1 : g * 1 = g * Nat.gcd u v := by simpa using hgcd
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  have hub : u * b = v * d := by
    have hmul : g * (u * b) = g * (v * d) := by
      calc g * (u * b) = (g * u) * b := by ring
        _ = a * b := by rw [← hu]
        _ = c * d := heq
        _ = (g * v) * d := by rw [hv]
        _ = g * (v * d) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu
    omega
  have hud : u ∣ d := hcop.dvd_of_dvd_mul_left ⟨b, hub.symm⟩
  obtain ⟨h, hh⟩ := hud
  have hbv : b = h * v := by
    have hmul : u * b = u * (h * v) := by
      calc u * b = v * d := hub
        _ = v * (u * h) := by rw [hh]
        _ = u * (h * v) := by ring
    exact Nat.eq_of_mul_eq_mul_left hu_pos hmul
  have huv_ne : u ≠ v := by
    intro huv
    apply hac
    rw [hu, hv, huv]
  have hgh_ne : g ≠ h := by
    intro hgh
    apply had
    rw [hu, hh, hgh, mul_comm]
  rcases lt_or_gt_of_ne hgh_ne with hgh | hhg <;>
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
  · exact sidon_grid_contra hgh huv (hu ▸ ha₁) (hbv ▸ hb₂)
  · exact sidon_grid_contra hgh hvu (hv ▸ hc₁) (by rw [mul_comm]; exact hh ▸ hd₂)
  · exact sidon_grid_contra hhg huv (by rw [mul_comm]; exact hh ▸ hd₁) (hv ▸ hc₂)
  · exact sidon_grid_contra hhg hvu (hbv ▸ hb₁) (hu ▸ ha₂)

/-- **`C₄`-Freeness of the Legendre Hyperbolic Strip**:
No four products `x₁*y₁, x₁*y₂, x₂*y₁, x₂*y₂` with `x₁ ≠ x₂` and `y₁ ≠ y₂`
can simultaneously lie in `(n², (n+1)²)`. -/
theorem legendre_hyperbola_c4_free (n x₁ x₂ y₁ y₂ : ℕ)
    (h11₁ : n ^ 2 < x₁ * y₁) (h11₂ : x₁ * y₁ < (n + 1) ^ 2)
    (h12₁ : n ^ 2 < x₁ * y₂) (h12₂ : x₁ * y₂ < (n + 1) ^ 2)
    (h21₁ : n ^ 2 < x₂ * y₁) (h21₂ : x₂ * y₁ < (n + 1) ^ 2)
    (h22₁ : n ^ 2 < x₂ * y₂) (h22₂ : x₂ * y₂ < (n + 1) ^ 2) :
    x₁ = x₂ ∨ y₁ = y₂ := by
  have heq : (x₁ * y₁) * (x₂ * y₂) = (x₁ * y₂) * (x₂ * y₁) := by ring
  have hsid := legendre_interval_multiplicative_sidon n
    (x₁ * y₁) (x₂ * y₂) (x₁ * y₂) (x₂ * y₁)
    h11₁ h11₂ h22₁ h22₂ h12₁ h12₂ h21₁ h21₂ heq
  have hx1_pos : 0 < x₁ := by
    by_contra h0
    have : x₁ = 0 := by omega
    rw [this, zero_mul] at h11₁
    omega
  have hy1_pos : 0 < y₁ := by
    by_contra h0
    have : y₁ = 0 := by omega
    rw [this, mul_zero] at h11₁
    omega
  rcases hsid with ⟨h, _⟩ | ⟨h, _⟩
  · right
    exact Nat.eq_of_mul_eq_mul_left hx1_pos h
  · left
    exact Nat.eq_of_mul_eq_mul_right hy1_pos h

/-- **Sharpness on the Closed Interval `[n², (n+1)²]`**:
For every `n ≥ 1`, the closed Legendre interval `[n², (n+1)²]` fails to be multiplicatively Sidon,
witnessed by `n² * (n+1)² = (n*(n+1)) * (n*(n+1))`. -/
theorem legendre_closed_interval_sidon_fails (n : ℕ) (hn : 1 ≤ n) :
    ∃ a b c d : ℕ,
      n ^ 2 ≤ a ∧ a ≤ (n + 1) ^ 2 ∧
      n ^ 2 ≤ b ∧ b ≤ (n + 1) ^ 2 ∧
      n ^ 2 ≤ c ∧ c ≤ (n + 1) ^ 2 ∧
      n ^ 2 ≤ d ∧ d ≤ (n + 1) ^ 2 ∧
      a * b = c * d ∧
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  refine ⟨n ^ 2, (n + 1) ^ 2, n * (n + 1), n * (n + 1),
    le_rfl, by nlinarith, by nlinarith, le_rfl,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by ring, ?_⟩
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> nlinarith

/-! ### Part 2: Wave 4C Theorem B — Exact Legendre Divisor-Hyperbola Identity -/

/-- Exact Dirichlet hyperbola identity at a perfect square `k²`:
`∑ m ∈ Icc 1 (k²), d(m) + k² = 2 * ∑ a ∈ Icc 1 k, (k² / a)`. -/
theorem dirichlet_hyperbola_sq (k : ℕ) :
    ∑ m ∈ Icc 1 (k ^ 2), m.divisors.card + k ^ 2 = 2 * ∑ a ∈ Icc 1 k, (k ^ 2 / a) := by
  let S : Finset (ℕ × ℕ) :=
    (Icc 1 (k ^ 2) ×ˢ Icc 1 (k ^ 2)).filter (fun p => p.1 * p.2 ≤ k ^ 2)
  let A : Finset (ℕ × ℕ) :=
    ((Icc 1 k).sigma (fun a => Icc 1 (k ^ 2 / a))).map
      ⟨fun x => (x.1, x.2), fun x y h => by
        cases x; cases y; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2; rfl⟩
  let B : Finset (ℕ × ℕ) := A.map ⟨Prod.swap, Prod.swap_injective⟩
  have hmemA : ∀ p : ℕ × ℕ, p ∈ A ↔ 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ k ^ 2 := by
    intro ⟨a, b⟩
    simp only [A, mem_map, mem_sigma, mem_Icc]
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨⟨ha1, hak⟩, ⟨hb1, hble⟩⟩, heq⟩
      dsimp only at ha1 hak hb1 hble heq
      have heq' : a' = a ∧ b' = b := Prod.mk.inj heq
      rcases heq' with ⟨rfl, rfl⟩
      refine ⟨ha1, hak, hb1, ?_⟩
      have hmul := (Nat.le_div_iff_mul_le (show 0 < a' by omega)).mp hble
      rwa [mul_comm] at hmul
    · rintro ⟨ha1, hak, hb1, hmul⟩
      refine ⟨⟨a, b⟩, ⟨⟨ha1, hak⟩, ⟨hb1, ?_⟩⟩, rfl⟩
      exact (Nat.le_div_iff_mul_le (show 0 < a by omega)).mpr (by rwa [mul_comm])
  have hmemB : ∀ p : ℕ × ℕ, p ∈ B ↔ 1 ≤ p.2 ∧ p.2 ≤ k ∧ 1 ≤ p.1 ∧ p.1 * p.2 ≤ k ^ 2 := by
    intro ⟨a, b⟩
    simp only [B, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨b', a'⟩, hA, hsw⟩
      simp only [Prod.swap, Prod.mk.injEq] at hsw
      rcases hsw with ⟨rfl, rfl⟩
      rcases (hmemA (b', a')).mp hA with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rwa [mul_comm]⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨(b, a), (hmemA (b, a)).mpr ⟨h1, h2, h3, by rwa [mul_comm]⟩, rfl⟩
  have hS_eq : S = A ∪ B := by
    ext ⟨a, b⟩
    simp only [S, mem_filter, mem_product, mem_Icc, mem_union, hmemA, hmemB]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hmul⟩
      by_cases hak : a ≤ k
      · left; exact ⟨ha1, hak, hb1, hmul⟩
      · right
        have hbk : b ≤ k := by
          by_contra hgt
          have : (k + 1) * (k + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
          nlinarith
        exact ⟨hb1, hbk, ha1, hmul⟩
    · rintro (⟨ha1, _, hb1, hmul⟩ | ⟨hb1, _, ha1, hmul⟩)
      · exact ⟨⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a (by omega)) hmul⟩,
          ⟨hb1, le_trans (Nat.le_mul_of_pos_left b (by omega)) hmul⟩⟩, hmul⟩
      · exact ⟨⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a (by omega)) hmul⟩,
          ⟨hb1, le_trans (Nat.le_mul_of_pos_left b (by omega)) hmul⟩⟩, hmul⟩
  have hAB_inter : A ∩ B = Icc 1 k ×ˢ Icc 1 k := by
    ext ⟨a, b⟩
    simp only [mem_inter, hmemA, hmemB, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨ha1, hak, _, _⟩, ⟨hb1, hbk, _, _⟩⟩
      exact ⟨⟨ha1, hak⟩, ⟨hb1, hbk⟩⟩
    · rintro ⟨⟨ha1, hak⟩, ⟨hb1, hbk⟩⟩
      have hmul : a * b ≤ k ^ 2 := by nlinarith
      exact ⟨⟨ha1, hak, hb1, hmul⟩, ⟨hb1, hbk, ha1, hmul⟩⟩
  have hcardA : A.card = ∑ a ∈ Icc 1 k, (k ^ 2 / a) := by
    simp [A, card_sigma, Nat.card_Icc]
  have hcardB : B.card = A.card := card_map _
  have hcardInter : (A ∩ B).card = k ^ 2 := by
    rw [hAB_inter, card_product, Nat.card_Icc]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, sq]
  have hcardS : S.card = ∑ m ∈ Icc 1 (k ^ 2), m.divisors.card := by
    have hpart : S.card = ∑ m ∈ Icc 1 (k ^ 2), (S.filter (fun p => p.1 * p.2 = m)).card := by
      rw [← card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [mem_biUnion, mem_filter, S, mem_product, mem_Icc]
        constructor
        · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmul⟩
          exact ⟨a * b, ⟨by nlinarith, hmul⟩, ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmul⟩, rfl⟩
        · rintro ⟨m, _, hS, _⟩
          exact hS
      · intro m₁ _ m₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_filter] at hp1 hp2
        exact hne (hp1.2.symm.trans hp2.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mem_Icc] at hm
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [mem_filter, S, mem_product, mem_Icc] at hp
      exact Nat.mem_divisors.mpr ⟨⟨b, hp.2.symm⟩, by omega⟩
    · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      simp only [mem_filter, S, mem_product, mem_Icc] at hp₁ hp₂
      dsimp only at heq
      subst heq
      have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (by omega) (hp₁.2.trans hp₂.2.symm)
      subst hb
      rfl
    · intro a ha
      rw [Nat.mem_divisors] at ha
      obtain ⟨⟨b, hb⟩, hm0⟩ := ha
      have ha_pos : 0 < a := by
        by_contra h0; have : a = 0 := by omega
        rw [this, zero_mul] at hb; omega
      have hb_pos : 0 < b := by
        by_contra h0; have : b = 0 := by omega
        rw [this, mul_zero] at hb; omega
      refine ⟨(a, b), ?_, rfl⟩
      simp only [mem_filter, S, mem_product, mem_Icc]
      refine ⟨⟨⟨⟨ha_pos, by nlinarith⟩, ⟨hb_pos, by nlinarith⟩⟩, by omega⟩, hb.symm⟩
  have hie := card_union_add_card_inter A B
  rw [← hS_eq, hcardS, hcardInter, hcardB, hcardA] at hie
  omega

/-- Pure-`ℕ` form of Wave 4C Theorem B on the Legendre interval `(n², (n+1)²)`:
`∑ m ∈ Ioo (n²) ((n+1)²), d(m) + d((n+1)²) = 2 * ∑ a ∈ Icc 1 n, ((n+1)²/a - n²/a) + 1`. -/
theorem legendre_divisor_hyperbola_nat (n : ℕ) :
    ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), m.divisors.card + ((n + 1) ^ 2).divisors.card =
      2 * ∑ a ∈ Icc 1 n, ((n + 1) ^ 2 / a - n ^ 2 / a) + 1 := by
  have h1 := dirichlet_hyperbola_sq (n + 1)
  have h0 := dirichlet_hyperbola_sq n
  have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hsplit_sum :
      ∑ m ∈ Icc 1 ((n + 1) ^ 2), m.divisors.card =
        ∑ m ∈ Icc 1 (n ^ 2), m.divisors.card +
        ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), m.divisors.card +
        ((n + 1) ^ 2).divisors.card := by
    have hIcc_eq : Icc 1 ((n + 1) ^ 2) =
        (Icc 1 (n ^ 2) ∪ Ioo (n ^ 2) ((n + 1) ^ 2)) ∪ {(n + 1) ^ 2} := by
      ext m
      simp only [mem_Icc, mem_union, mem_Ioo, mem_singleton]
      omega
    have hdisj1 : Disjoint (Icc 1 (n ^ 2)) (Ioo (n ^ 2) ((n + 1) ^ 2)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [mem_Icc, mem_Ioo] at hm1 hm2
      omega
    have hdisj2 : (n + 1) ^ 2 ∉ Icc 1 (n ^ 2) ∪ Ioo (n ^ 2) ((n + 1) ^ 2) := by
      simp only [mem_union, mem_Icc, mem_Ioo]
      omega
    rw [hIcc_eq, sum_union (Finset.disjoint_singleton_right.mpr hdisj2),
      sum_union hdisj1, sum_singleton]
  have hsplit_rhs :
      ∑ a ∈ Icc 1 (n + 1), ((n + 1) ^ 2 / a) =
        ∑ a ∈ Icc 1 n, ((n + 1) ^ 2 / a) + (n + 1) := by
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n + 1 ∉ Icc 1 n := by simp
    rw [hIcc, sum_insert hnotmem, add_comm]
    congr 1
    have : (n + 1) ^ 2 = (n + 1) * (n + 1) := sq (n + 1)
    rw [this, Nat.mul_div_cancel _ (Nat.succ_pos n)]
  have hsub_sum :
      ∑ a ∈ Icc 1 n, ((n + 1) ^ 2 / a) =
        ∑ a ∈ Icc 1 n, (n ^ 2 / a) + ∑ a ∈ Icc 1 n, ((n + 1) ^ 2 / a - n ^ 2 / a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hle : n ^ 2 / a ≤ (n + 1) ^ 2 / a := Nat.div_le_div_right (by omega)
    omega
  rw [hsplit_sum, hsplit_rhs, hsub_sum] at h1
  omega

/-- **Wave 4C Theorem B (Exact Rational Legendre Divisor-Hyperbola Identity)**:
For every `n : ℕ`,
`∑ m ∈ Ioo (n²) ((n+1)²), d(m) + d((n+1)²) - 1 = 2*(2*n + 1)*H_n + 2*F(n)`,
where `H_n = ∑_{a=1}^n 1/a` and `F(n) = ∑_{a=1}^n ({n²/a} - {(n+1)²/a})`. -/
theorem legendre_divisor_hyperbola_rat (n : ℕ) :
    (∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), (m.divisors.card : ℚ)) +
        (((n + 1) ^ 2).divisors.card : ℚ) - 1 =
      2 * (2 * (n : ℚ) + 1) * (∑ a ∈ Icc 1 n, (1 : ℚ) / (a : ℚ)) +
      2 * (∑ a ∈ Icc 1 n,
        (Int.fract (((n : ℚ) ^ 2) / (a : ℚ)) - Int.fract ((((n + 1 : ℕ) : ℚ) ^ 2) / (a : ℚ)))) := by
  have hnat := legendre_divisor_hyperbola_nat n
  have hq : (∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), (m.divisors.card : ℚ)) +
        (((n + 1) ^ 2).divisors.card : ℚ) =
      2 * (∑ a ∈ Icc 1 n, ((((n + 1) ^ 2 / a - n ^ 2 / a : ℕ) : ℚ))) + 1 := by
    exact_mod_cast hnat
  rw [hq]
  have hterm : ∀ a ∈ Icc 1 n,
      ((((n + 1) ^ 2 / a - n ^ 2 / a : ℕ) : ℚ)) =
        (2 * (n : ℚ) + 1) * ((1 : ℚ) / (a : ℚ)) +
          (Int.fract (((n : ℚ) ^ 2) / (a : ℚ)) -
            Int.fract ((((n + 1 : ℕ) : ℚ) ^ 2) / (a : ℚ))) := by
    intro a ha
    rw [mem_Icc] at ha
    have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    have ha_ne : (a : ℚ) ≠ 0 := ne_of_gt ha_pos
    have hle : n ^ 2 / a ≤ (n + 1) ^ 2 / a := Nat.div_le_div_right (by nlinarith)
    rw [Nat.cast_sub hle]
    have hfl : ∀ k : ℕ, ((k / a : ℕ) : ℚ) = (k : ℚ) / (a : ℚ) - Int.fract ((k : ℚ) / (a : ℚ)) := by
      intro k
      have hfloor : (⌊(k : ℚ) / (a : ℚ)⌋ : ℚ) = ((k / a : ℕ) : ℚ) := by
        have h1 : ⌊(k : ℚ) / (a : ℚ)⌋ = ((k / a : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff]
          constructor
          · rw [le_div_iff₀ ha_pos]
            exact_mod_cast Nat.div_mul_le_self k a
          · rw [div_lt_iff₀ ha_pos]
            have hlt : k < (k / a + 1) * a := by
              have := Nat.div_add_mod k a
              have := Nat.mod_lt k (show 0 < a by omega)
              nlinarith
            exact_mod_cast hlt
        rw [h1]
        norm_cast
      rw [Int.fract, hfloor]
      ring
    rw [hfl ((n + 1) ^ 2), hfl (n ^ 2)]
    push_cast
    field_simp [ha_ne]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end LegendreSidon

/-- info: 'LegendreSidon.legendre_interval_multiplicative_sidon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreSidon.legendre_interval_multiplicative_sidon

/-- info: 'LegendreSidon.legendre_hyperbola_c4_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreSidon.legendre_hyperbola_c4_free

/-- info: 'LegendreSidon.legendre_closed_interval_sidon_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreSidon.legendre_closed_interval_sidon_fails

/-- info: 'LegendreSidon.legendre_divisor_hyperbola_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LegendreSidon.legendre_divisor_hyperbola_rat
