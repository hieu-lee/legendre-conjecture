module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The rules behind the loss ledger of the gap-mass certificate

`scripts/certify_21_harman_0549.cpp` walks a recursive Harman-sieve box decomposition
and adds an outward-rounded upper bound for every discarded term. The search itself
is far too large for kernel evaluation. This file proves the mathematical rules that
the program applies at each box, so that the program is trusted only for enumeration
and binary64 arithmetic:

* prime recognition of a cofactor from exponent bands;
* the three-group, five-piece and four-piece packing facts behind the Heath-Brown
  splits;
* the greedy-insertion inequalities of the packing lemma;
* the deficit bounds and margins `1/80` and `ρ/2 - 1/80` that start the recursion;
* the logarithm series with its explicit remainder, used for outward rounding;
* the Buchstab bounds `ω ≤ 71/125` on `[2, ∞)`, its closed form on `[2, 3]` and its
  monotonicity on `[2, 11/4]`;
* the product bound `sup ω · (bₙ - aₙ)/(aₙ bₙ) · ∏ log(bᵢ/aᵢ)` for the Buchstab integral
  over a discarded box;
* the finite grid cover of the limiting simplex.

The large-value estimates, the comparison reduction and the passage from the finite
loss to the gap-mass bound remain paper arguments.
-/

@[expose] public section

namespace LegendreConjecture.HarmanLedger

open Real Set Finset intervalIntegral

/-! ## Prime recognition -/

/-- An integer at least two whose prime factors are all at least `p`, and which is below
`p ^ 2`, is prime. -/
theorem prime_of_factors_ge_of_lt_sq {n p : ℕ} (hn : 2 ≤ n)
    (hfac : ∀ q, q.Prime → q ∣ n → p ≤ q) (hlt : n < p ^ 2) : n.Prime := by
  by_contra hnp
  have hmin := Nat.minFac_sq_le_self (by omega) hnp
  have hp : p ≤ n.minFac := hfac _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have : p ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hp 2
  omega

/-- The exponent form used by the checker: if the cofactor exponent is strictly below twice
the exponent of the least explicit prime, a cofactor other than one is prime. -/
theorem cofactor_prime_of_exponents {X c a : ℝ} {n p : ℕ} (hX : 1 < X) (hn : 2 ≤ n)
    (hfac : ∀ q, q.Prime → q ∣ n → p ≤ q) (hnX : (n : ℝ) ≤ X ^ c) (hpX : X ^ a ≤ p)
    (hca : c < 2 * a) : n.Prime := by
  apply prime_of_factors_ge_of_lt_sq hn hfac
  have h1 : X ^ c < X ^ (a * 2) := Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)
  have h2 : X ^ (a * 2) = (X ^ a) ^ 2 := by
    rw [Real.rpow_mul (by linarith), Real.rpow_two]
  have h3 : (X ^ a) ^ 2 ≤ (p : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hpX 2
  have : (n : ℝ) < (p : ℝ) ^ 2 := by linarith
  exact_mod_cast this

/-! ## Packing facts for Heath-Brown splits -/

/-- Bounds for a maximal three-group short packing of a prime with exponent in
`[alo, ahi]`: the largest group lies in `[max (alo/3) (1/8), min (1/4) (ahi - 1/4)]`,
and the middle group carries at least half of what remains. -/
theorem three_group_bounds {g₁ g₂ g₃ alo ahi : ℝ} (h12 : g₂ ≤ g₁) (h23 : g₃ ≤ g₂)
    (hshort : g₁ ≤ 1 / 4) (hpair : 1 / 4 ≤ g₂ + g₃) (hlo : alo ≤ g₁ + g₂ + g₃)
    (hhi : g₁ + g₂ + g₃ ≤ ahi) :
    max (alo / 3) (1 / 8) ≤ g₁ ∧ g₁ ≤ min (1 / 4) (ahi - 1 / 4) ∧
      (g₁ + g₂ + g₃ - g₁) / 2 ≤ g₂ :=
  ⟨max_le (by linarith) (by linarith), le_min hshort (by linarith), by linarith⟩

/-- Three groups whose pair sums are all at least `1/4` have total at least `3/8`. -/
theorem three_groups_total {g₁ g₂ g₃ : ℝ} (h12 : 1 / 4 ≤ g₁ + g₂)
    (h13 : 1 / 4 ≤ g₁ + g₃) (h23 : 1 / 4 ≤ g₂ + g₃) : 3 / 8 ≤ g₁ + g₂ + g₃ := by
  linarith

/-- A prime shorter than `X^(1/3)` admits no maximal packing into three short groups. -/
theorem no_three_groups_below_third {g₁ g₂ g₃ : ℝ} (htot : g₁ + g₂ + g₃ < 1 / 3) :
    ¬ (1 / 4 ≤ g₁ + g₂ ∧ 1 / 4 ≤ g₁ + g₃ ∧ 1 / 4 ≤ g₂ + g₃) := by
  rintro ⟨h12, h13, h23⟩
  linarith [three_groups_total h12 h13 h23]

/-- Five pieces whose pair sums all exceed `1/4` have total exceeding `5/8`. -/
theorem five_pieces_total {x : Fin 5 → ℝ} (h : ∀ i j, i ≠ j → 1 / 4 < x i + x j) :
    5 / 8 < ∑ i, x i := by
  rw [Fin.sum_univ_five]
  linarith [h 0 4 (by decide), h 1 2 (by decide), h 1 3 (by decide), h 2 3 (by decide)]

/-- After merging, at most four pieces of total at least `12/25` remain, so the largest
has exponent at least `3/25`. -/
theorem largest_of_four_pieces {a b c d : ℝ} (htot : 12 / 25 ≤ a + b + c + d) :
    3 / 25 ≤ max (max a b) (max c d) := by
  by_contra h
  rw [not_le] at h
  simp only [max_lt_iff] at h
  obtain ⟨⟨ha, hb⟩, hc, hd⟩ := h
  linarith

/-! ## The packing lemma -/

/-- One-zeta case of the packing lemma. If a short factor of exponent `r ≤ z` fits neither
below the cap `1/2 - μ` of `B` nor below the cap `1/4 + ρ - μ` of `C`, then the total
exponent exceeds one by a fixed amount whenever `μ < (ρ - z)/4`. -/
theorem zeta_insertion_overflow {h b c r z ρ μ : ℝ} (hh : 1 / 4 ≤ h)
    (hb : 1 / 2 - μ < b + r) (hc : 1 / 4 + ρ - μ < c + r) (hr : r ≤ z)
    (hμ : μ < (ρ - z) / 4) : 1 + (ρ - z) / 2 < h + b + c + r := by
  linarith

/-- Short case of the packing lemma: a grown first group below `1/2` and a reserved factor
below `ρ` leave a complement of exponent above `1/2 - ρ`. -/
theorem short_case_complement {m z ρ total : ℝ} (htot : 1 ≤ total) (hm : m < 1 / 2)
    (hz : z < ρ) : 1 / 2 - ρ < total - m - z := by
  linarith

/-! ## Starting the recursion -/

/-- Classical mean value for the prime block of exponent `1/2 - d` at local height
exponent at most `1/2`. -/
theorem start_prime_deficit {t d w τ₁ : ℝ} (hτ : τ₁ ≤ 1 / 2) (hd : 0 ≤ d)
    (hMV : t ≤ max τ₁ (1 / 2 - d) + (1 / 2 - d) - 2 * ((1 / 2 - d) - w)) :
    t / 2 - d / 2 ≤ w := by
  have hmax : max τ₁ (1 / 2 - d) ≤ 1 / 2 := max_le hτ (by linarith)
  linarith

/-- Fourth moment for the plain cofactor of exponent `1/2 + d`. -/
theorem start_cofactor_deficit {t d w τ₁ : ℝ} (hτ : τ₁ ≤ 1 / 2)
    (h4 : t ≤ τ₁ + 2 * (1 / 2 + d) - 4 * ((1 / 2 + d) - w)) :
    t / 4 + 1 / 8 + d / 2 ≤ w := by
  linarith

/-- For `t ≤ 9/20` the direct test wins with margin `1/80`. -/
theorem start_direct_margin {t d wP wH : ℝ} (hP : t / 2 - d / 2 ≤ wP)
    (hH : t / 4 + 1 / 8 + d / 2 ≤ wH) (ht : t ≤ 9 / 20) : t + 1 / 80 ≤ wP + wH := by
  linarith

/-- For `t ≥ 9/20` the empty-partner sparse test wins with margin `ρ/2 - 1/80`. -/
theorem start_sparse_margin {t d wP wH ρ : ℝ} (hP : t / 2 - d / 2 ≤ wP)
    (hH : t / 4 + 1 / 8 + d / 2 ≤ wH) (ht : 9 / 20 ≤ t) :
    (t + 1 / 2 - ρ) / 2 + (ρ / 2 - 1 / 80) ≤ wP + wH := by
  linarith

/-- The sparse margin is positive at both certified values of `ρ`. -/
theorem start_sparse_margin_pos :
    (0 : ℝ) < 49 / 1000 / 2 - 1 / 80 ∧ (0 : ℝ) < 1 / 20 / 2 - 1 / 80 := by
  norm_num

/-! ## The logarithm series with remainder -/

/-- The series `log ((1+v)/(1-v)) = 2 ∑ v^(2j+1)/(2j+1)` truncated after `n` terms leaves a
remainder in `[0, 2 v^(2n+1) / ((2n+1)(1-v^2))]`. The checker uses `n = 12`. -/
theorem log_series_remainder {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (n : ℕ) :
    0 ≤ log ((1 + v) / (1 - v)) - ∑ j ∈ range n, 2 * (1 / (2 * (j : ℝ) + 1)) * v ^ (2 * j + 1) ∧
      log ((1 + v) / (1 - v)) - ∑ j ∈ range n, 2 * (1 / (2 * (j : ℝ) + 1)) * v ^ (2 * j + 1) ≤
        2 * v ^ (2 * n + 1) / ((2 * n + 1) * (1 - v ^ 2)) := by
  set f : ℕ → ℝ := fun k => 2 * (1 / (2 * (k : ℝ) + 1)) * v ^ (2 * k + 1) with hf
  have habs : |v| < 1 := by rw [abs_of_nonneg hv0]; exact hv1
  have hs := hasSum_log_sub_log_of_abs_lt_one habs
  have hlog : log ((1 + v) / (1 - v)) = log (1 + v) - log (1 - v) :=
    Real.log_div (by linarith) (by linarith)
  rw [hlog]
  have htail : HasSum (fun k => f (k + n)) (log (1 + v) - log (1 - v) - ∑ j ∈ range n, f j) :=
    (hasSum_nat_add_iff' n).mpr hs
  refine ⟨htail.nonneg fun k => by positivity, ?_⟩
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hgeom := (hasSum_geometric_of_lt_one (by positivity) hv2).mul_left
    (2 * (1 / (2 * (n : ℝ) + 1)) * v ^ (2 * n + 1))
  have hle : ∀ k, f (k + n) ≤ 2 * (1 / (2 * (n : ℝ) + 1)) * v ^ (2 * n + 1) * (v ^ 2) ^ k := by
    intro k
    simp only [hf]
    have hpow : v ^ (2 * (k + n) + 1) = v ^ (2 * n + 1) * (v ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]
    have hfrac : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * (n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hnn : 0 ≤ v ^ (2 * n + 1) * (v ^ 2) ^ k := by positivity
    nlinarith
  have := hasSum_le hle htail hgeom
  calc _ ≤ _ := this
    _ = 2 * v ^ (2 * n + 1) / ((2 * n + 1) * (1 - v ^ 2)) := by
      have h1 : (1 - v ^ 2) ≠ 0 := by linarith
      field_simp

/-- The substitution `v = (q-1)/(q+1)` used in the checker for `q ≥ 1`. -/
theorem log_eq_series_variable {q : ℝ} (hq : 1 ≤ q) :
    let v := (q - 1) / (q + 1)
    0 ≤ v ∧ v < 1 ∧ (1 + v) / (1 - v) = q := by
  intro v
  have hq1 : 0 < q + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hq1.le, (div_lt_one hq1).mpr (by linarith), ?_⟩
  have h1 : 1 - v = 2 / (q + 1) := by simp only [v]; field_simp; ring
  have h2 : 1 + v = 2 * q / (q + 1) := by simp only [v]; field_simp; ring
  rw [h1, h2]
  field_simp

/-- Two-term upper bound for `log ((1+v)/(1-v))`. -/
theorem log_le_two_terms {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    log ((1 + v) / (1 - v)) ≤ 2 * v + 2 * v ^ 3 / 3 + 2 * v ^ 5 / (5 * (1 - v ^ 2)) := by
  have h := (log_series_remainder hv0 hv1 2).2
  simp [Finset.sum_range_succ] at h
  norm_num at h ⊢
  linarith

theorem log_125_div_71_lt : log (125 / 71) < 71 / 125 := by
  have h := log_le_two_terms (v := 27 / 98) (by norm_num) (by norm_num)
  have he : (1 + (27 / 98 : ℝ)) / (1 - 27 / 98) = 125 / 71 := by norm_num
  rw [he] at h
  linarith [show 2 * (27 / 98 : ℝ) + 2 * (27 / 98) ^ 3 / 3 +
      2 * (27 / 98) ^ 5 / (5 * (1 - (27 / 98) ^ 2)) < 71 / 125 by norm_num]

theorem log_7_div_4_lt : log (7 / 4) < 4 / 7 := by
  have h := log_le_two_terms (v := 3 / 11) (by norm_num) (by norm_num)
  have he : (1 + (3 / 11 : ℝ)) / (1 - 3 / 11) = 7 / 4 := by norm_num
  rw [he] at h
  linarith [show 2 * (3 / 11 : ℝ) + 2 * (3 / 11) ^ 3 / 3 +
      2 * (3 / 11) ^ 5 / (5 * (1 - (3 / 11) ^ 2)) < 4 / 7 by norm_num]

/-! ## Buchstab's function -/

/-- The closed form on `[2, 3]` stays below `71/125`, by the tangent line to the concave
function `1 + log (u - 1)` at `u = 1 + 125/71`. -/
theorem buchstab_formula_le {u : ℝ} (hu : u ∈ Icc (2 : ℝ) 3) :
    (1 + log (u - 1)) / u ≤ 71 / 125 := by
  obtain ⟨hu2, hu3⟩ := hu
  have hpos : 0 < (u - 1) / (125 / 71) := by apply div_pos <;> linarith
  have htan := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_div (by linarith) (by norm_num)] at htan
  have hl := log_125_div_71_lt
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Buchstab's function on `[1, ∞)`: equal to `1/u` on `[1, 2]`, continuous, and satisfying
`u ω(u) = 1 + ∫₁^{u-1} ω` for `u ≥ 2`. This is the integrated form of `(u ω(u))' = ω(u-1)`. -/
structure IsBuchstab (ω : ℝ → ℝ) : Prop where
  cont : ContinuousOn ω (Ici 1)
  base : ∀ u ∈ Icc (1 : ℝ) 2, ω u = 1 / u
  integral_eq : ∀ u, 2 ≤ u → u * ω u = 1 + ∫ t in (1 : ℝ)..(u - 1), ω t

namespace IsBuchstab

variable {ω : ℝ → ℝ}

theorem intervalIntegrable (hω : IsBuchstab ω) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable ω MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hω.cont.mono
  intro x hx
  rw [Set.mem_uIcc] at hx
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith

/-- On `[2, 3]`, `ω u = (1 + log (u - 1)) / u`. -/
theorem eq_on_two_three (hω : IsBuchstab ω) {u : ℝ} (hu : u ∈ Icc (2 : ℝ) 3) :
    ω u = (1 + log (u - 1)) / u := by
  obtain ⟨hu2, hu3⟩ := hu
  have hrec := hω.integral_eq u hu2
  have hint : ∫ t in (1 : ℝ)..(u - 1), ω t = ∫ t in (1 : ℝ)..(u - 1), t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [hω.base t ⟨ht.1, by linarith [ht.2]⟩, one_div]
  rw [hint, integral_inv_of_pos (by norm_num) (by linarith), div_one] at hrec
  rw [eq_div_iff (by linarith)]
  linarith

/-- `ω ≤ 71/125` on `[2, 3]`. -/
theorem le_on_two_three (hω : IsBuchstab ω) {u : ℝ} (hu : u ∈ Icc (2 : ℝ) 3) :
    ω u ≤ 71 / 125 := by
  rw [hω.eq_on_two_three hu]; exact buchstab_formula_le hu

/-- `∫₁² ω = log 2`. -/
theorem integral_one_two (hω : IsBuchstab ω) : ∫ t in (1 : ℝ)..2, ω t = log 2 := by
  have : ∫ t in (1 : ℝ)..2, ω t = ∫ t in (1 : ℝ)..2, t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [hω.base t ht, one_div]
  rw [this, integral_inv_of_pos (by norm_num) (by norm_num), div_one]

/-- The Buchstab recurrence propagates `ω ≤ 71/125` from `[2, 3]` to every `u ≥ 2`,
by induction on unit intervals. -/
theorem le_of_two_le (hω : IsBuchstab ω) {u : ℝ} (hu : 2 ≤ u) : ω u ≤ 71 / 125 := by
  have key : ∀ n : ℕ, ∀ x ∈ Icc (2 : ℝ) (3 + n), ω x ≤ 71 / 125 := by
    intro n
    induction n with
    | zero => intro x hx; exact hω.le_on_two_three (by simpa using hx)
    | succ n ih =>
      intro x hx
      obtain ⟨hx2, hx3⟩ := hx
      by_cases hxn : x ≤ 3 + n
      · exact ih x ⟨hx2, hxn⟩
      rw [not_le] at hxn
      have hx3' : 3 ≤ x := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
      have hrec := hω.integral_eq x (by linarith)
      have hsplit : ∫ t in (1 : ℝ)..(x - 1), ω t =
          (∫ t in (1 : ℝ)..2, ω t) + ∫ t in (2 : ℝ)..(x - 1), ω t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hω.intervalIntegrable le_rfl (by norm_num))
          (hω.intervalIntegrable (by norm_num) (by linarith))).symm
      have hbound : ∫ t in (2 : ℝ)..(x - 1), ω t ≤ ∫ t in (2 : ℝ)..(x - 1), (71 / 125 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (hω.intervalIntegrable (by norm_num) (by linarith)) intervalIntegrable_const
        intro t ht
        exact ih t ⟨ht.1, by push_cast at hx3; linarith [ht.2]⟩
      rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
      rw [hsplit, hω.integral_one_two] at hrec
      have hlog2 := Real.log_two_lt_d9
      rw [← mul_le_mul_iff_of_pos_left (by linarith : (0 : ℝ) < x)]
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_ge u
  exact key n u ⟨hu, by linarith⟩

/-- `ω ≤ 1` on `[1, ∞)`. -/
theorem le_one (hω : IsBuchstab ω) {u : ℝ} (hu : 1 ≤ u) : ω u ≤ 1 := by
  rcases le_or_gt u 2 with h | h
  · rw [hω.base u ⟨hu, h⟩]
    exact (div_le_one (by linarith)).mpr hu
  · linarith [hω.le_of_two_le h.le]

end IsBuchstab

/-- The closed form `(1 + log (u - 1)) / u` is nondecreasing on `[2, 11/4]`, because
`log (u - 1) ≤ log (7/4) < 4/7 ≤ 1/(u - 1)` there. -/
theorem buchstab_formula_monotoneOn :
    MonotoneOn (fun u : ℝ => (1 + log (u - 1)) / u) (Icc 2 (11 / 4)) := by
  have hderiv : ∀ x ∈ interior (Icc (2 : ℝ) (11 / 4)),
      HasDerivWithinAt (fun u : ℝ => (1 + log (u - 1)) / u)
        ((1 / (x - 1) - log (x - 1)) / x ^ 2) (interior (Icc (2 : ℝ) (11 / 4))) x := by
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx2, _⟩ := hx
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => 1 + log (u - 1)) (1 / (x - 1)) x := by
      have := (h1.log (by linarith)).const_add 1
      simpa using this
    have h3 : HasDerivAt (fun u : ℝ => (1 + log (u - 1)) / u)
        ((1 / (x - 1) * x - (1 + log (x - 1)) * 1) / x ^ 2) x :=
      h2.div (hasDerivAt_id' x) (ne_of_gt (show (0 : ℝ) < x by linarith))
    apply HasDerivAt.hasDerivWithinAt
    convert h3 using 1
    have hx1 : x - 1 ≠ 0 := by linarith
    have hx0 : x ≠ 0 := by linarith
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) _ hderiv
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx2, hx3⟩ := hx
    apply div_nonneg _ (by positivity)
    have hlog : log (x - 1) ≤ log (7 / 4) :=
      Real.log_le_log (by linarith) (by linarith)
    have h74 := log_7_div_4_lt
    have hinv : 4 / 7 ≤ 1 / (x - 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  · apply ContinuousOn.div _ continuousOn_id
    · intro x hx
      exact ne_of_gt (show (0 : ℝ) < x by linarith [hx.1])
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
    intro x hx
    exact ne_of_gt (show (0 : ℝ) < x - 1 by linarith [hx.1])

/-! ## The box bound for the discarded Buchstab mass -/

open MeasureTheory in
/-- If `F ≤ M ∏ gᵢ(vᵢ)` on a box, then the integral of `F` over the box is at most
`M ∏ ∫ gᵢ`. This is the dropped-ordering upper bound used for every discarded box. -/
theorem setIntegral_box_le_prod {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i) (g : ι → ℝ → ℝ) (hg : ∀ i, ContinuousOn (g i) (Icc (a i) (b i)))
    (hg0 : ∀ i, ∀ x ∈ Icc (a i) (b i), 0 ≤ g i x) (F : (ι → ℝ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v ∈ Set.univ.pi (fun i => Icc (a i) (b i)), F v ≤ M * ∏ i, g i (v i)) :
    ∫ v in Set.univ.pi (fun i => Icc (a i) (b i)), F v ≤ M * ∏ i, ∫ x in (a i)..(b i), g i x := by
  classical
  set s := Set.univ.pi (fun i => Icc (a i) (b i)) with hs_def
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun i => measurableSet_Icc
  have hcomp : IsCompact s := isCompact_univ_pi fun i => isCompact_Icc
  have hint_i : ∀ i, (∫ x in (a i)..(b i), g i x) = ∫ x in Icc (a i) (b i), g i x := fun i => by
    rw [intervalIntegral.integral_of_le (hab i), integral_Icc_eq_integral_Ioc]
  have hnonneg : 0 ≤ M * ∏ i, ∫ x in (a i)..(b i), g i x := by
    apply mul_nonneg hM
    exact Finset.prod_nonneg fun i _ =>
      intervalIntegral.integral_nonneg (hab i) fun x hx => hg0 i x hx
  by_cases hF : IntegrableOn F s
  · have hcont : ContinuousOn (fun v : ι → ℝ => M * ∏ i, g i (v i)) s := by
      apply continuousOn_const.mul
      refine continuousOn_finsetProd _ fun i _ => ?_
      exact (hg i).comp (continuous_apply i).continuousOn fun v hv => hv i (Set.mem_univ i)
    have hG : IntegrableOn (fun v : ι → ℝ => M * ∏ i, g i (v i)) s :=
      hcont.integrableOn_compact hcomp
    calc ∫ v in s, F v ≤ ∫ v in s, M * ∏ i, g i (v i) := setIntegral_mono_on hF hG hs hle
      _ = M * ∫ v in s, ∏ i, g i (v i) := integral_const_mul _ _
      _ = M * ∏ i, ∫ x in (a i)..(b i), g i x := by
        congr 1
        rw [hs_def, volume_pi, Measure.restrict_pi_pi,
          integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i => g i)]
        exact Finset.prod_congr rfl fun i _ => (hint_i i).symm
  · rw [integral_undef hF]
    exact hnonneg

open MeasureTheory in
/-- The ledger's enclosure of a non-unit Buchstab box integral: with `M` an upper bound for
`ω` on the relevant range, the integrand `ω(·)/(v₁⋯vₙ₋₁ vₙ²)` integrates to at most
`M · (bₙ - aₙ)/(aₙ bₙ) · ∏_{i<n} log(bᵢ/aᵢ)`. -/
theorem buchstab_box_bound {n : ℕ} (a b : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) (F : (Fin (n + 1) → ℝ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v ∈ Set.univ.pi (fun i => Icc (a i) (b i)),
      F v ≤ M * ∏ i, (if i = Fin.last n then (v i) ^ (-2 : ℝ) else (v i)⁻¹)) :
    ∫ v in Set.univ.pi (fun i => Icc (a i) (b i)), F v ≤
      M * ∏ i, (if i = Fin.last n then (b i - a i) / (a i * b i) else log (b i / a i)) := by
  set g : Fin (n + 1) → ℝ → ℝ := fun i x => if i = Fin.last n then x ^ (-2 : ℝ) else x⁻¹
  have hpos : ∀ i, ∀ x ∈ Icc (a i) (b i), 0 < x := fun i x hx => (ha i).trans_le hx.1
  have hg : ∀ i, ContinuousOn (g i) (Icc (a i) (b i)) := by
    intro i
    by_cases hi : i = Fin.last n
    · simp only [g, hi, ite_true]
      exact ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl (hpos _ x hx).ne'
    · simp only [g, hi, ite_false]
      exact continuousOn_inv₀.mono fun x hx => (hpos i x hx).ne'
  have hg0 : ∀ i, ∀ x ∈ Icc (a i) (b i), 0 ≤ g i x := by
    intro i x hx
    have := hpos i x hx
    by_cases hi : i = Fin.last n
    · simp only [g, hi, ite_true]; positivity
    · simp only [g, hi, ite_false]; positivity
  have h := setIntegral_box_le_prod a b hab g hg hg0 F hM (by simpa [g] using hle)
  refine h.trans_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb := (ha i).trans_le (hab i)
  by_cases hi : i = Fin.last n
  · subst hi
    simp only [g, ite_true]
    have hz : (0 : ℝ) ∉ Set.uIcc (a (Fin.last n)) (b (Fin.last n)) := by
      rw [Set.uIcc_of_le (hab _)]; intro h0; linarith [h0.1, ha (Fin.last n)]
    rw [integral_rpow (Or.inr ⟨by norm_num, hz⟩)]
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
    have ha' := (ha (Fin.last n)).ne'
    have hb' := hb.ne'
    field_simp
    ring
  · simp only [g, hi, ite_false]
    exact integral_inv_of_pos (ha i) hb

/-! ## The grid cover of the limiting simplex -/

/-- On the unit simplex, the capped coordinate floors on denominator `250` sum to
`248`, `249` or `250`. So the three-factor lookup table covers the limiting simplex. -/
theorem grid_cover_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 1) :
    min ⌊250 * x⌋ 249 + min ⌊250 * y⌋ 249 + min ⌊250 * z⌋ 249 ∈ Set.Icc (248 : ℤ) 250 := by
  have fx1 := Int.floor_le (250 * x)
  have fx2 := Int.lt_floor_add_one (250 * x)
  have fy1 := Int.floor_le (250 * y)
  have fy2 := Int.lt_floor_add_one (250 * y)
  have fz1 := Int.floor_le (250 * z)
  have fz2 := Int.lt_floor_add_one (250 * z)
  have hx0 : (0 : ℤ) ≤ ⌊250 * x⌋ := Int.floor_nonneg.mpr (by linarith)
  have hy0 : (0 : ℤ) ≤ ⌊250 * y⌋ := Int.floor_nonneg.mpr (by linarith)
  have hz0 : (0 : ℤ) ≤ ⌊250 * z⌋ := Int.floor_nonneg.mpr (by linarith)
  have hup : ⌊250 * x⌋ + ⌊250 * y⌋ + ⌊250 * z⌋ ≤ 250 := by
    have : ((⌊250 * x⌋ + ⌊250 * y⌋ + ⌊250 * z⌋ : ℤ) : ℝ) ≤ 250 := by push_cast; linarith
    exact_mod_cast this
  have hlo : 247 < ⌊250 * x⌋ + ⌊250 * y⌋ + ⌊250 * z⌋ := by
    have : (247 : ℝ) < ((⌊250 * x⌋ + ⌊250 * y⌋ + ⌊250 * z⌋ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have capx : 250 ≤ ⌊250 * x⌋ → ⌊250 * y⌋ ≤ 0 ∧ ⌊250 * z⌋ ≤ 0 := by
    intro h
    have h' : (250 : ℝ) ≤ ⌊250 * x⌋ := by exact_mod_cast h
    constructor
    · have : ((⌊250 * y⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * y⌋ < 1 := by exact_mod_cast this
      omega
    · have : ((⌊250 * z⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * z⌋ < 1 := by exact_mod_cast this
      omega
  have capy : 250 ≤ ⌊250 * y⌋ → ⌊250 * x⌋ ≤ 0 ∧ ⌊250 * z⌋ ≤ 0 := by
    intro h
    have h' : (250 : ℝ) ≤ ⌊250 * y⌋ := by exact_mod_cast h
    constructor
    · have : ((⌊250 * x⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * x⌋ < 1 := by exact_mod_cast this
      omega
    · have : ((⌊250 * z⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * z⌋ < 1 := by exact_mod_cast this
      omega
  have capz : 250 ≤ ⌊250 * z⌋ → ⌊250 * x⌋ ≤ 0 ∧ ⌊250 * y⌋ ≤ 0 := by
    intro h
    have h' : (250 : ℝ) ≤ ⌊250 * z⌋ := by exact_mod_cast h
    constructor
    · have : ((⌊250 * x⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * x⌋ < 1 := by exact_mod_cast this
      omega
    · have : ((⌊250 * y⌋ : ℤ) : ℝ) < 1 := by linarith
      have : ⌊250 * y⌋ < 1 := by exact_mod_cast this
      omega
  rw [Set.mem_Icc]
  constructor <;> omega

end LegendreConjecture.HarmanLedger

end
