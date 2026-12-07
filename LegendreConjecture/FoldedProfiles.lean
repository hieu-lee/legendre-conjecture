module

public import LegendreConjecture.Basic
public import LegendreConjecture.FoldedDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Changing the cutoff in a logarithmic divisor sum

Complementary cutoffs preserve the prime contribution. Three and four distinct
primes have controlled signs at the midpoint, but some six-prime products
retain strictly positive weight on a whole interval of cutoffs.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Alternating finite differences of the positive part at the logarithms of the factors. -/
noncomputable def foldedDifference (s : Finset ℕ) (x : ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * max 0 (x - ∑ p ∈ t, Real.log p)

private theorem squarefree_divisor_sum_eq_prime_subsets {m : ℕ} (hm0 : m ≠ 0) (G : ℝ → ℝ) :
    (∑ d ∈ m.divisors, (μ d : ℝ) * G (Real.log d)) =
      ∑ t ∈ m.primeFactors.powerset, (-1 : ℝ) ^ t.card * G (∑ p ∈ t, Real.log p) := by
  classical
  let f (d : ℕ) := (μ d : ℝ) * G (Real.log d)
  calc
    _ = ∑ d ∈ m.divisors with Squarefree d, f d := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : Squarefree d <;> simp [h, f]
    _ = _ := by
      rw [Nat.sum_divisors_filter_squarefree hm0, Nat.factors_eq,
        List.toFinset_coe, Nat.toFinset_factors]
      simp_rw [Finset.prod_val]
      change (∑ t ∈ m.primeFactors.powerset, f (∏ p ∈ t, p)) = _
      apply sum_congr rfl
      intro t ht
      have hprime : ∀ p ∈ t, Nat.Prime p :=
        fun _ hp ↦ Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
      have hprod := Nat.primeFactors_prod hprime
      have hsf : Squarefree (∏ p ∈ t, p) := by
        have H := Nat.squarefree_prod_primeFactors (∏ p ∈ t, p)
        rwa [hprod] at H
      have hmu : μ (∏ p ∈ t, p) = (-1 : ℤ) ^ t.card := by
        rw [moebius_apply_of_squarefree hsf,
          ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hsf.ne_zero).mpr hsf,
          cardDistinctFactors_eq_card_primeFactors, hprod]
      simp only [f, hmu, Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_prod]
      rw [Real.log_prod (fun p hp ↦ by exact_mod_cast (hprime p hp).ne_zero)]

/-- In the open square interval the midpoint cutoff equals the small-divisor weight. -/
theorem halfLogWeight_eq_foldedDifference {n m : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    halfLogWeight n m = foldedDifference m.primeFactors (Real.log m / 2) := by
  classical
  have hm0 : 0 < m := Nat.zero_lt_of_lt hm.1
  let f (d : ℕ) := (μ d : ℝ) * max 0 (Real.log m / 2 - Real.log d)
  have hweight : halfLogWeight n m = ∑ d ∈ m.divisors, f d := by
    rw [halfLogWeight, sum_filter]
    apply sum_congr rfl
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    change (if d ≤ n then _ else 0) = (μ d : ℝ) * max 0 _
    by_cases hdn : d ≤ n
    · rw [ite_eq_left hdn, max_eq_right]
      have hdm : d ^ 2 ≤ m := (Nat.pow_le_pow_left hdn 2).trans hm.1.le
      have har : Real.log ((d : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hdm)
      rw [Real.log_pow] at har
      norm_num at har
      linarith
    · rw [ite_eq_right hdn, max_eq_left, mul_zero]
      have hdm : m ≤ d ^ 2 := hm.2.le.trans (Nat.pow_le_pow_left (by omega : n + 1 ≤ d) 2)
      have har : Real.log (m : ℝ) ≤ Real.log ((d : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hdm)
      rw [Real.log_pow] at har
      norm_num at har
      linarith
  rw [hweight]
  exact squarefree_divisor_sum_eq_prime_subsets hm0.ne' (fun t ↦ max 0 (Real.log m / 2 - t))

/-- Inserting a new factor takes one finite difference of the previous cutoff profile. -/
theorem foldedDifference_insert {p : ℕ} {s : Finset ℕ} (hp : p ∉ s) (x : ℝ) :
    foldedDifference (insert p s) x =
      foldedDifference s x - foldedDifference s (x - Real.log p) := by
  rw [foldedDifference, sum_powerset_insert hp, sub_eq_add_neg]
  congr 1
  rw [foldedDifference, ← sum_neg_distrib]
  apply sum_congr rfl
  intro t ht
  have hpt : p ∉ t := fun h ↦ hp (mem_powerset.mp ht h)
  rw [card_insert_of_notMem hpt, sum_insert hpt, pow_succ, sub_add_eq_sub_sub]
  ring

/-- With no factors the cutoff profile is the positive part. -/
@[simp] theorem foldedDifference_empty (x : ℝ) : foldedDifference ∅ x = max 0 x := by
  simp [foldedDifference]

private def triangle (a b x : ℝ) : ℝ := max 0 (min a (min x (a + b - x)))

private theorem two_differences (a b x : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (max 0 x - max 0 (x - b)) - (max 0 (x - a) - max 0 (x - a - b)) = triangle a b x := by
  unfold triangle
  rcases le_total x 0 with h | h
  · simp [max_eq_left (by linarith : x ≤ 0), max_eq_left (by linarith : x - a ≤ 0),
      max_eq_left (by linarith : x - b ≤ 0), max_eq_left (by linarith : x - a - b ≤ 0),
      min_eq_left (by linarith : x ≤ a + b - x), min_eq_right (by linarith : x ≤ a)]
  rcases le_total x a with h₁ | h₁
  · simp [max_eq_right h, max_eq_left (by linarith : x - a ≤ 0),
      max_eq_left (by linarith : x - b ≤ 0), max_eq_left (by linarith : x - a - b ≤ 0),
      min_eq_left (by linarith : x ≤ a + b - x), min_eq_right h₁]
  rcases le_total x b with h₂ | h₂
  · rw [max_eq_right h, max_eq_left (by linarith : x - b ≤ 0),
      max_eq_right (by linarith : 0 ≤ x - a), max_eq_left (by linarith : x - a - b ≤ 0),
      min_eq_left (le_min h₁ (by linarith)), max_eq_right ha]
    ring
  rcases le_total x (a + b) with h₃ | h₃
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ x - b),
      max_eq_right (by linarith : 0 ≤ x - a), max_eq_left (by linarith : x - a - b ≤ 0),
      min_eq_right (by linarith : a + b - x ≤ x),
      min_eq_right (by linarith : a + b - x ≤ a),
      max_eq_right (by linarith : 0 ≤ a + b - x)]
    ring
  · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ x - b),
      max_eq_right (by linarith : 0 ≤ x - a), max_eq_right (by linarith : 0 ≤ x - a - b),
      min_eq_right (by linarith : a + b - x ≤ x),
      min_eq_right (by linarith : a + b - x ≤ a),
      max_eq_left (by linarith : a + b - x ≤ 0)]
    ring

private theorem foldedDifference_pair {p q : ℕ} (hp : 0 < p) (hpq : p < q) (x : ℝ) :
    foldedDifference {p, q} x = triangle (Real.log p) (Real.log q) x := by
  have h : p ∉ insert q (∅ : Finset ℕ) := by simp [hpq.ne]
  have he : q ∉ (∅ : Finset ℕ) := notMem_empty _
  rw [show ({p, q} : Finset ℕ) = insert p (insert q ∅) by simp]
  rw [foldedDifference_insert h, foldedDifference_insert he, foldedDifference_insert he]
  simp only [foldedDifference_empty]
  exact two_differences _ _ _ (Real.log_natCast_nonneg _)
    (Real.log_le_log (by positivity) (by exact_mod_cast hpq.le))

private theorem triangle_shift (a b c x : ℝ) (hc : 0 ≤ c) (hx : a + b + c ≤ 2 * x) :
    triangle a b x ≤ triangle a b (x - c) := by
  apply max_le_max_left
  apply min_le_min_left
  apply le_min
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

private theorem log_rad_le {m : ℕ} (hm : m ≠ 0) :
    (∑ p ∈ m.primeFactors, Real.log p) ≤ Real.log m := by
  have hp : ∀ p ∈ m.primeFactors, (p : ℝ) ≠ 0 := fun p h ↦ by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  rw [← Real.log_prod hp, ← Nat.cast_prod]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p h ↦ (Nat.prime_of_mem_primeFactors h).pos)
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) m.prod_primeFactors_dvd

/-- Three distinct prime factors give a nonpositive weight, including repeated factors. -/
theorem halfLogWeight_three_factors_nonpos {m n p q r : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hp : p < q) (hq : q < r) (hf : m.primeFactors = {r, p, q}) :
    halfLogWeight n m ≤ 0 := by
  have hmem : p ∈ m.primeFactors := by simp [hf]
  have hp0 := (Nat.prime_of_mem_primeFactors hmem).pos
  have hr : r ∉ ({p, q} : Finset ℕ) := by simp [ne_of_gt hq, ne_of_gt (hp.trans hq)]
  have hrad := log_rad_le (m := m) (Nat.ne_of_gt (Nat.zero_lt_of_lt hm.1))
  rw [hf, sum_insert hr, sum_insert (by simp [hp.ne]), sum_singleton] at hrad
  rw [halfLogWeight_eq_foldedDifference hm, hf, foldedDifference_insert hr,
    foldedDifference_pair hp0 hp,
    foldedDifference_pair hp0 hp, sub_nonpos]
  apply triangle_shift _ _ _ _ (Real.log_natCast_nonneg _)
  linarith

private theorem triangle_left {a b x : ℝ} (hx : x ≤ 0) : triangle a b x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans hx))

private theorem triangle_right {a b x : ℝ} (hx : a + b ≤ x) : triangle a b x = 0 := by
  exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

private theorem four_triangle (a b c d x : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hx : 2 * x = a + b + c + d) :
    (triangle a b x - triangle a b (x - c)) -
    (triangle a b (x - d) - triangle a b (x - d - c)) =
    -min (2 * a) (max 0 (a + b + c - d)) := by
  rw [triangle_right (show a + b ≤ x by linarith),
    triangle_left (show x - d - c ≤ 0 by linarith)]
  unfold triangle
  rw [min_eq_right (show a + b - (x - c) ≤ x - c by linarith),
    min_eq_left (show x - d ≤ a + b - (x - d) by linarith)]
  have heq : a + b - (x - c) = x - d := by linarith
  rw [heq]
  rcases le_total (x - d) 0 with h | h
  · rw [min_eq_right (show x - d ≤ a by linarith), max_eq_left h,
      max_eq_left (show a + b + c - d ≤ 0 by linarith), min_eq_right (by linarith : 0 ≤ 2 * a)]
    ring
  · rw [max_eq_right (le_min ha h), max_eq_right (show 0 ≤ a + b + c - d by linarith)]
    rcases le_total (x - d) a with h' | h'
    · rw [min_eq_right h', min_eq_right (show a + b + c - d ≤ 2 * a by linarith)]
      linarith
    · rw [min_eq_left h', min_eq_left (show 2 * a ≤ a + b + c - d by linarith)]
      ring

/-- The four-prime contribution is nonpositive everywhere and vanishes when the
largest prime is at least the product of the other three. -/
theorem halfLogWeight_four_distinct_primes {n p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hm : p * q * r * s ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    halfLogWeight n (p * q * r * s) =
      -min (2 * Real.log p) (max 0 (Real.log p + Real.log q + Real.log r - Real.log s)) := by
  have h₁ : s ∉ ({r, p, q} : Finset ℕ) := by
    simp [ne_of_gt hrs, ne_of_gt (hpq.trans (hqr.trans hrs)), ne_of_gt (hqr.trans hrs)]
  have h₂ : r ∉ ({p, q} : Finset ℕ) := by simp [ne_of_gt hqr, ne_of_gt (hpq.trans hqr)]
  have hprod : (p * q * r * s).primeFactors = {s, r, p, q} := by
    simp only [Nat.primeFactors_mul
      (Nat.mul_ne_zero (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero,
      Nat.primeFactors_mul (Nat.mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero,
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      hr.primeFactors, hs.primeFactors]
    ext x
    simp only [mem_union, mem_singleton, mem_insert]
    tauto
  rw [halfLogWeight_eq_foldedDifference hm, hprod, foldedDifference_insert h₁,
    foldedDifference_insert h₂, foldedDifference_insert h₂,
    foldedDifference_pair hp.pos hpq, foldedDifference_pair hp.pos hpq,
    foldedDifference_pair hp.pos hpq, foldedDifference_pair hp.pos hpq]
  apply four_triangle _ _ _ _ _ (Real.log_natCast_nonneg _)
    (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpq.le))
    (Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast hqr.le))
    (Real.log_le_log (by exact_mod_cast hr.pos) (by exact_mod_cast hrs.le))
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne_zero
  simp only [Nat.cast_mul, Real.log_mul (mul_ne_zero (mul_ne_zero hp' hq') hr') hs',
    Real.log_mul (mul_ne_zero hp' hq') hr', Real.log_mul hp' hq']
  ring

private def reflectionCorrection (k : ℕ) (s x : ℝ) : ℝ :=
  match k with
  | 0 => -x
  | 1 => s
  | _ + 2 => 0

private theorem reflected_foldedDifference (s : Finset ℕ) (x : ℝ) :
    foldedDifference s ((∑ p ∈ s, Real.log p) - x) =
      (-1 : ℝ) ^ s.card * foldedDifference s x +
        reflectionCorrection s.card (∑ p ∈ s, Real.log p) x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [sum_empty, zero_sub, foldedDifference_empty, card_empty, pow_zero, one_mul,
      reflectionCorrection]
    rcases le_total x 0 with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ -x)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith : -x ≤ 0)]
      ring
  | @insert p t h ih =>
    rw [sum_insert h, card_insert_of_notMem h, foldedDifference_insert h, foldedDifference_insert h]
    let S := ∑ a ∈ t, Real.log a
    change foldedDifference t (Real.log p + S - x) -
      foldedDifference t (Real.log p + S - x - Real.log p) =
      (-1 : ℝ) ^ (t.card + 1) * (foldedDifference t x - foldedDifference t (x - Real.log p)) +
        reflectionCorrection (t.card + 1) (Real.log p + S) x
    rw [show Real.log p + S - x = S - (x - Real.log p) by ring,
        show S - (x - Real.log p) - Real.log p = S - x by ring]
    dsimp only [S]
    rw [ih (x - Real.log p), ih x, pow_succ]
    rcases hc : t.card with _ | k
    · have ht : t = ∅ := card_eq_zero.mp hc
      simp [ht, reflectionCorrection]
      ring
    · cases k <;> simp only [reflectionCorrection, add_zero] <;> ring

/-- Average of the two folded weights at complementary logarithmic cutoffs. -/
noncomputable def symmetricFoldedWeight (α : ℝ) (m : ℕ) : ℝ :=
  (foldedDifference m.primeFactors (α * Real.log m) +
   foldedDifference m.primeFactors ((1 - α) * Real.log m)) / 2

/-- Each prime has the same weight at every complementary pair of cutoffs. -/
theorem symmetricFoldedWeight_prime {p : ℕ} (hp : p.Prime) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    symmetricFoldedWeight α p = Real.log p / 2 := by
  have hlog := Real.log_natCast_nonneg p
  have hs : ({p} : Finset ℕ) = insert p ∅ := by simp
  rw [symmetricFoldedWeight, hp.primeFactors, hs, foldedDifference_insert (notMem_empty _),
      foldedDifference_insert (notMem_empty _)]
  simp only [foldedDifference_empty]
  rw [max_eq_right (show 0 ≤ α * Real.log p by positivity),
      max_eq_left (show α * Real.log p - Real.log p ≤ 0 by
        nlinarith [mul_nonneg (sub_nonneg.mpr hα₁) hlog]),
      max_eq_right (show 0 ≤ (1-α) * Real.log p by positivity),
      max_eq_left (show (1-α) * Real.log p - Real.log p ≤ 0 by nlinarith [mul_nonneg hα₀ hlog])]
  ring

/-- On squarefree composites the odd classes vanish at complementary cutoffs. -/
theorem symmetricFoldedWeight_squarefree {m : ℕ} (hsf : Squarefree m)
    (hc : 2 ≤ m.primeFactors.card) (α : ℝ) :
    symmetricFoldedWeight α m =
      ((1 + (-1 : ℝ) ^ m.primeFactors.card) / 2) *
        foldedDifference m.primeFactors (α * Real.log m) := by
  have hlog : (∑ p ∈ m.primeFactors, Real.log p) = Real.log m := by
    rw [← Real.log_prod (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  have hr := reflected_foldedDifference m.primeFactors (α * Real.log m)
  rw [hlog, show Real.log m - α * Real.log m = (1 - α) * Real.log m by ring] at hr
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactors.card = k + 2 := ⟨m.primeFactors.card - 2, by omega⟩
  rw [symmetricFoldedWeight, hr, hk]
  simp only [reflectionCorrection, add_zero]
  ring

/-- If the divisor weight of each unbalanced three-prime configuration is nonpositive,
the loss on a two-prime configuration is at least its smaller logarithmic share times
the slope at zero. The hypothesis on triples is exactly a finite-difference inequality. -/
theorem semiprime_weight_leakage {P : ℝ → ℝ} {L c t : ℝ} (ht : 0 < t) (htL : t ≤ L)
    (hslope : Filter.Tendsto (fun u ↦ (P 0 - P u) / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds c))
    (hthree : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ L →
      P 0 - P x - P y + P (x + y) ≤ 0) :
    c * t ≤ P 0 - P t := by
  have hmult (u : ℝ) (hu : 0 ≤ u) (k : ℕ) (hk : (k : ℝ) * u ≤ L) :
      (k : ℝ) * (P 0 - P u) ≤ P 0 - P (k * u) := by
    induction k with
    | zero => simp
    | succ j ih =>
      simp only [Nat.cast_succ, add_mul, one_mul] at hk ⊢
      have hj : (j : ℝ) * u ≤ L := by linarith
      linarith only [ih hj, hthree ((j : ℝ) * u) u (by positivity) hu hk]
  let v (n : ℕ) : ℝ := t / ((n : ℝ) + 1)
  have hv : Filter.Tendsto v Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Filter.Eventually.of_forall (fun n ↦ show 0 < v n by dsimp [v]; positivity)⟩
    exact (tendsto_const_nhds (x := t)).div_atTop (Filter.tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim := (hslope.comp hv).mul_const t
  apply le_of_tendsto' hlim
  intro n
  have hn : (0 : ℝ) < n + 1 := by positivity
  have htv : ((n + 1 : ℕ) : ℝ) * v n = t := by dsimp [v]; push_cast; field_simp
  have h := hmult (v n) (by dsimp [v]; positivity) (n + 1) (htv ▸ htL)
  rw [htv] at h
  change (P 0 - P (v n)) / v n * t ≤ _
  convert h using 1
  dsimp only [v]
  push_cast
  field_simp

/-- If one prime factor is small and five larger ones all have logarithms in a band,
a whole interval of cutoffs gives the same strictly positive composite weight. -/
theorem foldedDifference_five_in_band {p : ℕ} {s : Finset ℕ} (hp : p ∉ s) (hc : s.card = 5)
    {l u x : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hlog : ∀ q ∈ s, l ≤ Real.log q ∧ Real.log q ≤ u)
    (hlo : 2 * u + Real.log p ≤ x) (hhi : x ≤ 3 * l) :
    foldedDifference (insert p s) x = 6 * Real.log p := by
  rw [foldedDifference_insert hp, foldedDifference, foldedDifference, ← sum_sub_distrib]
  have hterm (t : Finset ℕ) (ht : t ∈ s.powerset) :
      (-1 : ℝ) ^ t.card * max 0 (x - ∑ q ∈ t, Real.log q) -
      (-1 : ℝ) ^ t.card * max 0 (x - Real.log p - ∑ q ∈ t, Real.log q) =
      if t.card ≤ 2 then (-1 : ℝ) ^ t.card * Real.log p else 0 := by
    have hsum_lo : (t.card : ℝ) * l ≤ ∑ q ∈ t, Real.log q := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (fun q hq ↦ (hlog q (mem_powerset.mp ht hq)).1))
    have hsum_hi : (∑ q ∈ t, Real.log q) ≤ (t.card : ℝ) * u := by
      simpa only [sum_const, nsmul_eq_mul] using
        (sum_le_sum (fun q hq ↦ (hlog q (mem_powerset.mp ht hq)).2))
    have hpl := Real.log_natCast_nonneg p
    by_cases h2 : t.card ≤ 2
    · have hh : (t.card : ℝ) ≤ 2 := by exact_mod_cast h2
      have hlow := mul_le_mul_of_nonneg_right hh hu
      rw [ite_eq_left h2, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · have hh : (3 : ℝ) ≤ t.card := by exact_mod_cast (show 3 ≤ t.card by omega)
      have hhigh := mul_le_mul_of_nonneg_right hh hl
      rw [ite_eq_right h2, max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
  rw [sum_congr rfl hterm,
    sum_powerset_apply_card (fun j ↦ if j ≤ 2 then (-1 : ℝ) ^ j * Real.log p else 0), hc]
  norm_num [sum_range_succ, Nat.choose]
  ring

/-- The six distinct prime factors of this member of the square interval at
165591 give a strictly positive weight at every cutoff from 7/16 through 9/16. -/
theorem symmetricFoldedWeight_six_prime_band :
    27420622714 ∈ Set.Ioo (165591 ^ 2 : ℕ) ((165591 + 1) ^ 2) ∧
      ∀ α ∈ Set.Icc (7 / 16 : ℝ) (9 / 16),
        symmetricFoldedWeight α 27420622714 = 6 * Real.log 2 := by
  refine ⟨by decide, ?_⟩
  let s : Finset ℕ := {101, 103, 107, 109, 113}
  have hset : (27420622714 : ℕ).primeFactors = insert 2 s := by
    have hprod : (27420622714 : ℕ) = 2 * (101 * (103 * (107 * (109 * 113)))) := by decide
    rw [hprod]
    repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
    rw [(by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 101).primeFactors,
      (by decide : Nat.Prime 103).primeFactors, (by decide : Nat.Prime 107).primeFactors,
      (by decide : Nat.Prime 109).primeFactors, (by decide : Nat.Prime 113).primeFactors]
    decide
  have hlow : (2 * (113 : ℝ) ^ 2) ^ 16 ≤ (27420622714 : ℝ) ^ 7 := by norm_num
  have hhigh : (27420622714 : ℝ) ^ 9 ≤ ((101 : ℝ) ^ 3) ^ 16 := by norm_num
  have hlo := Real.log_le_log (by positivity) hlow
  have hhi := Real.log_le_log (by positivity) hhigh
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlo
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hhi
  norm_num only [Nat.cast_ofNat] at hlo hhi
  have hlog : ∀ q ∈ s, Real.log 101 ≤ Real.log q ∧ Real.log q ≤ Real.log 113 := by
    intro q hq
    have hq' : 101 ≤ q ∧ q ≤ 113 := by
      simp [s] at hq
      omega
    exact ⟨Real.log_le_log (by norm_num) (by exact_mod_cast hq'.1),
      Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hq'.2)⟩
  have hf (a : ℝ) (ha : a ∈ Set.Icc (7 / 16 : ℝ) (9 / 16)) :
      foldedDifference (insert 2 s) (a * Real.log 27420622714) = 6 * Real.log 2 := by
    have hn := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 27420622714)
    apply foldedDifference_five_in_band (l := Real.log 101) (u := Real.log 113)
      (by decide) (by decide) (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num)) hlog
    · norm_num only [Nat.cast_ofNat]
      linarith only [hlo, mul_le_mul_of_nonneg_right ha.1 hn]
    · linarith only [hhi, mul_le_mul_of_nonneg_right ha.2 hn]
  intro α hα
  rw [symmetricFoldedWeight, hset]
  norm_num only [Nat.cast_ofNat]
  rw [hf α hα, hf (1 - α) ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  ring

private theorem primes_in_geometric_band (X k : ℕ) (hX : 0 < X) :
    ∃ s : Finset ℕ, s.card = k ∧ ∀ q ∈ s, q.Prime ∧ X < q ∧ q ≤ 2 ^ k * X := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs, hpr⟩ := ih
    obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ k * X) (by positivity)
    have hn : q ∉ s := fun h ↦ hlo.not_ge (hpr q h).2.2
    refine ⟨insert q s, by simp [hn, hs], ?_⟩
    intro p hp
    have hx : X ≤ 2 ^ k * X := Nat.le_mul_of_pos_left _ (by positivity)
    have hpow : 2 ^ (k + 1) * X = 2 * (2 ^ k * X) := by ring
    rw [hpow]
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨hq, hx.trans_lt hlo, hhi⟩
    · exact ⟨(hpr p hp).1, (hpr p hp).2.1, by have := (hpr p hp).2.2; omega⟩

/-- On every closed symmetric subinterval of (2/5, 3/5), arbitrarily large
squarefree products of six primes have positive folded weight uniformly
comparable to their own logarithm. -/
theorem arbitrarily_large_positive_six_factor_profiles {a : ℝ} (ha : 2 / 5 < a)
    (ha' : a ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, ∃ m : ℕ, B < m ∧ Squarefree m ∧ m.primeFactors.card = 6 ∧
      ∀ α ∈ Set.Icc a (1 - a), c * Real.log m ≤ symmetricFoldedWeight α m := by
  have hd : 0 < 5 * a - 2 := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (30 / (5 * a - 2))
  let k := j + 1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hfar : 30 ≤ (k : ℝ) * (5 * a - 2) := by
    have h := (div_lt_iff₀ hd).mp hj
    have hkj : (j : ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    linarith only [h, mul_le_mul_of_nonneg_right hkj hd.le]
  let c : ℝ := 6 / (5 * k + 26)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
  obtain ⟨s, hs, hq⟩ := primes_in_geometric_band (p ^ k) 5 (pow_pos hp.pos k)
  have hpk : p ≤ p ^ k := Nat.le_self_pow (by omega) _
  have hps : p ∉ s := by intro hm; exact (hq p hm).2.1.not_ge hpk
  let S := insert p s
  let m := ∏ q ∈ S, q
  have hprime (q : ℕ) (h : q ∈ S) : q.Prime := by
    rcases mem_insert.mp h with rfl | h
    · exact hp
    · exact (hq q h).1
  have hpf : m.primeFactors = S := Nat.primeFactors_prod hprime
  have hsf : Squarefree m := by
    have hz := Nat.squarefree_prod_primeFactors m
    rwa [hpf] at hz
  have hm0 : 0 < m := Nat.pos_of_ne_zero hsf.ne_zero
  have hpm : p ≤ m := Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors (hpf ▸ mem_insert_self ..))
  refine ⟨m, by omega, hsf, by rw [hpf]; simp [S, hs, hps], ?_⟩
  let l := (k : ℝ) * Real.log p
  let u := ((k : ℝ) + 5) * Real.log p
  have hpl : 0 ≤ Real.log p := Real.log_natCast_nonneg _
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hlog (q : ℕ) (hm : q ∈ s) : l ≤ Real.log q ∧ Real.log q ≤ u := by
    obtain ⟨hq0, hlq, hqu⟩ := hq q hm
    have hh : 2 ^ 5 * p ^ k ≤ p ^ (k + 5) := by
      rw [pow_add p k 5, Nat.mul_comm (p ^ k)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp.two_le 5)
    have hlow := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) k)
      (show (p : ℝ) ^ k ≤ q by exact_mod_cast hlq.le)
    have hhigh := Real.log_le_log (by exact_mod_cast hq0.pos : (0 : ℝ) < q)
      (show (q : ℝ) ≤ p ^ (k + 5) by exact_mod_cast hqu.trans hh)
    rw [Real.log_pow] at hlow hhigh
    push_cast at hhigh
    exact ⟨hlow, hhigh⟩
  have hsum : Real.log m = Real.log p + ∑ q ∈ s, Real.log q := by
    dsimp only [m]
    rw [Nat.cast_prod, Real.log_prod (fun q h ↦ by exact_mod_cast (hprime q h).ne_zero),
      sum_insert hps]
  have hmlo : Real.log p + 5 * l ≤ Real.log m := by
    rw [hsum]
    gcongr
    simpa [hs] using (sum_le_sum (fun q h ↦ (hlog q h).1))
  have hmhi : Real.log m ≤ Real.log p + 5 * u := by
    rw [hsum]
    gcongr
    simpa [hs] using (sum_le_sum (fun q h ↦ (hlog q h).2))
  have hlen : 6 * Real.log p ≥ c * Real.log m := by
    change 6 / (5 * (k : ℝ) + 26) * Real.log m ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    dsimp [u] at hmhi
    linarith only [hmhi]
  have hlo : 2 * u + Real.log p ≤ a * Real.log m := by
    have h₁ := mul_le_mul_of_nonneg_left hmlo (by linarith : 0 ≤ a)
    have h₂ := mul_le_mul_of_nonneg_right hfar hpl
    dsimp [l, u] at *
    nlinarith only [h₁, h₂, mul_nonneg (by linarith : 0 ≤ a) hpl, hpl]
  have hhi : (1 - a) * Real.log m ≤ 3 * l := by
    have h₁ := mul_le_mul_of_nonneg_left hmhi (by linarith : 0 ≤ 1 - a)
    have h₂ := mul_le_mul_of_nonneg_right hfar hpl
    dsimp [l, u] at *
    nlinarith only [h₁, h₂, mul_nonneg (by linarith : 0 ≤ a) hpl, hpl]
  have hf (β : ℝ) (hβ : β ∈ Set.Icc a (1 - a)) :
      foldedDifference m.primeFactors (β * Real.log m) = 6 * Real.log p := by
    rw [hpf]
    apply foldedDifference_five_in_band hps hs hl hu hlog
    · exact hlo.trans (mul_le_mul_of_nonneg_right hβ.1 (Real.log_natCast_nonneg m))
    · exact (mul_le_mul_of_nonneg_right hβ.2 (Real.log_natCast_nonneg m)).trans hhi
  intro α hα
  rw [symmetricFoldedWeight, hf _ hα, hf _ ⟨by linarith [hα.2], by linarith [hα.1]⟩]
  linarith

/-- Reflecting the cutoff across the logarithm of a squarefree integer yields the
Möbius-weighted original profile plus the logarithm supported exactly on primes. -/
theorem reflected_foldedDifference_squarefree {m : ℕ} (hm : 1 < m) (hs : Squarefree m) (x : ℝ) :
    foldedDifference m.primeFactors (Real.log m - x) =
      (μ m : ℝ) * foldedDifference m.primeFactors x + (if m.Prime then Real.log m else 0) := by
  have hcard : cardFactors m = m.primeFactors.card := by
    rw [← cardDistinctFactors_eq_cardFactors_iff_squarefree hs.ne_zero |>.mpr hs,
      cardDistinctFactors_eq_card_primeFactors]
  have hsum : ∑ p ∈ m.primeFactors, Real.log p = Real.log m := by
    rw [← Real.log_prod (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
  have h := reflected_foldedDifference m.primeFactors x
  rw [hsum] at h
  rw [h, moebius_apply_of_squarefree hs, hcard, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  by_cases hp : m.Prime
  · simp [hp, reflectionCorrection]
  · have hone := mt cardFactors_eq_one_iff_prime.mp hp
    have hn : cardFactors m ≠ 0 := by
      intro hz
      rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with he | he <;> omega
    have hk : m.primeFactors.card = (m.primeFactors.card - 2) + 2 := by omega
    rw [ite_eq_right hp, hk]
    rfl

private noncomputable def quadraticDifference (s : Finset ℕ) (a b c x : ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card *
    (a * (x - ∑ p ∈ t, Real.log p) ^ 2 + b * (x - ∑ p ∈ t, Real.log p) + c)

private theorem quadraticDifference_insert {s : Finset ℕ} {p : ℕ} (hp : p ∉ s)
    (a b c x : ℝ) :
    quadraticDifference (insert p s) a b c x =
      quadraticDifference s 0 (2 * a * Real.log p)
        (b * Real.log p - a * Real.log p ^ 2) x := by
  unfold quadraticDifference
  rw [sum_powerset_insert hp, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have hpt : p ∉ t := fun h ↦ hp (mem_powerset.mp ht h)
  rw [card_insert_of_notMem hpt, sum_insert hpt, pow_succ]
  ring

private theorem quadraticDifference_vanish (s : Finset ℕ) :
    (1 ≤ s.card → ∀ c x, quadraticDifference s 0 0 c x = 0) ∧
    (2 ≤ s.card → ∀ b c x, quadraticDifference s 0 b c x = 0) ∧
    (3 ≤ s.card → ∀ a b c x, quadraticDifference s a b c x = 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [card_insert_of_notMem hp]
    refine ⟨?_, ?_, ?_⟩
    · intro _ c x
      rw [quadraticDifference_insert hp]
      simp [quadraticDifference]
    · intro h b c x
      rw [quadraticDifference_insert hp]
      simpa using ih.1 (by omega) (b * Real.log p) x
    · intro h a b c x
      rw [quadraticDifference_insert hp]
      exact ih.2.1 (by omega) _ _ _

private theorem integral_positivePart {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) :
    (∫ x in 0..L, max 0 (x - t)) = (L - t) ^ 2 / 2 := by
  have hc : Continuous (fun x : ℝ ↦ max 0 (x - t)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t L)]
  have h₁ : (∫ x in 0..t, max 0 (x-t)) = ∫ _x in (0 : ℝ)..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    exact max_eq_left (sub_nonpos.mpr hx.2)
  have h₂ : (∫ x in t..L, max 0 (x-t)) = ∫ x in t..L, x-t := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le htL] at hx
    exact max_eq_right (sub_nonneg.mpr hx.1)
  rw [h₁, h₂, intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ t)
    («μ» := MeasureTheory.volume) (continuous_id.intervalIntegrable t L)
    (continuous_const.intervalIntegrable t L), integral_id]
  simp only [intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem integral_foldedDifference (s : Finset ℕ) {L : ℝ}
    (hL : ∑ p ∈ s, Real.log p ≤ L) :
    (∫ x in 0..L, foldedDifference s x) = quadraticDifference s 1 0 0 L / 2 := by
  unfold foldedDifference quadraticDifference
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    apply sum_congr rfl
    intro t ht
    have ht0 : 0 ≤ ∑ p ∈ t, Real.log p := sum_nonneg (fun _ _ ↦ Real.log_natCast_nonneg _)
    have htL := (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp ht)
      (fun p _ _ ↦ Real.log_natCast_nonneg p)).trans hL
    rw [intervalIntegral.integral_const_mul, integral_positivePart ht0 htL]
    ring
  · intro t _
    apply Continuous.intervalIntegrable
    fun_prop

/-- Integrating over the entire logarithmic cutoff range cancels each integer
having at least three distinct prime factors, including the positive six-factor profiles. -/
theorem integral_foldedDifference_eq_zero {m : ℕ} (h : 3 ≤ m.primeFactors.card) :
    (∫ x in 0..Real.log m, foldedDifference m.primeFactors x) = 0 := by
  have hm : m ≠ 0 := by rintro rfl; simp at h
  rw [integral_foldedDifference _ (log_rad_le hm), (quadraticDifference_vanish _).2.2 h]
  norm_num

/-- The same cutoff integral on a prime is half its squared logarithm. -/
theorem integral_foldedDifference_prime {p : ℕ} (hp : p.Prime) :
    (∫ x in 0..Real.log p, foldedDifference p.primeFactors x) = Real.log p ^ 2 / 2 := by
  rw [hp.primeFactors, integral_foldedDifference _ (by simp)]
  change quadraticDifference (insert p ∅) 1 0 0 _ / 2 = _
  rw [quadraticDifference_insert (notMem_empty _)]
  simp [quadraticDifference]
  ring

/-- For two distinct prime factors the integral is the product of their logarithms. -/
theorem integral_foldedDifference_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (∫ x in 0..Real.log (p * q : ℕ),
      foldedDifference (p * q).primeFactors x) = Real.log p * Real.log q := by
  have h0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  rw [integral_foldedDifference _ (log_rad_le h0), Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    hp.primeFactors, hq.primeFactors]
  change quadraticDifference (insert p (insert q ∅)) 1 0 0 _ / 2 = _
  rw [quadraticDifference_insert (by simpa using hne), quadraticDifference_insert (notMem_empty _)]
  simp [quadraticDifference]
  ring

open scoped ArithmeticFunction.zeta

private theorem log_times_convolution (f g : ArithmeticFunction ℝ) :
    pmul log (f * g) = pmul log f * g + f * pmul log g := by
  ext n
  simp only [pmul_apply, ArithmeticFunction.mul_apply, log_apply, _root_.add_apply,
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have h : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hl : Real.log n = Real.log d.1 + Real.log d.2 := by
    rw [← h, Nat.cast_mul, Real.log_mul]
    · exact_mod_cast Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd
    · exact_mod_cast Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd
  rw [hl]
  ring

/-- Selberg's identity for the second generalized von Mangoldt function,
in terms of pointwise products and Dirichlet convolution. -/
theorem selberg_second_vonMangoldt :
    (μ : ArithmeticFunction ℝ) * pmul log log =
      pmul log vonMangoldt + vonMangoldt * vonMangoldt := by
  have hz : pmul log (ζ : ArithmeticFunction ℝ) = log := by
    ext n
    simp
  calc
    _ = (μ : ArithmeticFunction ℝ) * pmul log ((ζ : ArithmeticFunction ℝ) * vonMangoldt) := by simp
    _ = _ := by
      rw [log_times_convolution, hz, mul_add, ← mul_assoc, moebius_mul_log_eq_vonMangoldt,
        ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul, add_comm]

/-- The entire cutoff integral equals one half of Selberg's second generalized
von Mangoldt function, including all contributions from repeated factors. -/
theorem two_mul_integral_foldedDifference {m : ℕ} (hm : m ≠ 0) :
    2 * (∫ x in 0..Real.log m, foldedDifference m.primeFactors x) =
      Real.log m * vonMangoldt m + (vonMangoldt * vonMangoldt) m := by
  have hcancel (y : ℝ) : 2 * (y / 2) = y := by ring
  rw [integral_foldedDifference _ (log_rad_le hm), hcancel]
  change _ = (pmul log vonMangoldt + vonMangoldt * vonMangoldt) m
  rw [← selberg_second_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [intCoe_apply]
  rw [Nat.sum_divisorsAntidiagonal (fun i j ↦ (μ i : ℝ) * pmul log log j)]
  have hs := squarefree_divisor_sum_eq_prime_subsets hm (fun t ↦ (Real.log m - t) ^ 2)
  simpa only [quadraticDifference, one_mul, zero_mul, add_zero] using hs.symm.trans (by
    apply sum_congr rfl
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [pmul_apply, log_apply, Nat.cast_div hdvd hd0, Real.log_div (by exact_mod_cast hm) hd0]
    ring)

/-- Over squarefree integers in a square interval the excess of the full integrated
weight over the semiprime convolution equals exactly the logarithmic prime mass. -/
theorem integrated_prime_balance (n : ℕ) :
    let S := (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Squarefree
    (∑ m ∈ S, 2 * (∫ t in 0..Real.log m, foldedDifference m.primeFactors t) / Real.log m) -
      (∑ m ∈ S, (vonMangoldt * vonMangoldt) m / Real.log m) =
      ∑ p ∈ primesBetweenSquares n, Real.log p := by
  classical
  dsimp only
  rw [← sum_sub_distrib, primesBetweenSquares, sum_filter, sum_filter]
  apply sum_congr rfl
  intro m hm
  have hm0 := (Nat.zero_lt_of_lt (mem_Ioo.mp hm).1).ne'
  by_cases hp : m.Prime
  · have hlog : Real.log m ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
    rw [ite_eq_left hp.squarefree, ite_eq_left hp, two_mul_integral_foldedDifference hm0,
      vonMangoldt_apply_prime hp]
    field_simp
    ring
  · rw [ite_eq_right hp]
    by_cases hs : Squarefree m
    · have hz : vonMangoldt m = 0 := vonMangoldt_eq_zero_iff.mpr
        (fun h ↦ hp (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs, h⟩))
      rw [ite_eq_left hs, two_mul_integral_foldedDifference hm0, hz]
      ring
    · simp [hs]

/-- A square interval contains a prime precisely when its full integrated weight
strictly exceeds the contribution from the von Mangoldt convolution on its squarefree part. -/
theorem integrated_mass_gt_iff_prime (n : ℕ) :
    let S := (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Squarefree
    (∑ m ∈ S, (vonMangoldt * vonMangoldt) m / Real.log m) <
      (∑ m ∈ S, 2 * (∫ t in 0..Real.log m, foldedDifference m.primeFactors t) / Real.log m) ↔
        ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  dsimp only
  rw [← sub_pos, integrated_prime_balance]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := nonempty_of_sum_ne_zero h.ne'
    obtain ⟨hcell, hprime⟩ := mem_primesBetweenSquares.mp hp
    exact ⟨p, hcell.1, hcell.2, hprime⟩
  · rintro ⟨p, hlo, hhi, hp⟩
    apply Finset.sum_pos
    · intro q hq
      exact Real.log_pos (by exact_mod_cast (mem_primesBetweenSquares.mp hq).2.one_lt)
    · exact ⟨p, mem_primesBetweenSquares.mpr ⟨⟨hlo, hhi⟩, hp⟩⟩

/-- An interior cutoff kernel has constant slope at the left endpoint and vanishes
at the right endpoint. On any grid with these properties, a triple or a quadruple
of logarithmic shares has a nonzero divisor weight. The two displayed differences
correspond to the shares (1,j,M-1-j) and (1,1,j,M-2-j), in grid units. -/
theorem interior_cutoff_grid_obstruction {M : ℕ} (hM : 4 ≤ M) (P : ℕ → ℝ)
    (hl₁ : P 0 - P 1 = 1) (hl₂ : P 0 - P 2 = 2)
    (hr₀ : P M = 0) (hr₁ : P (M - 1) = 0) (hr₂ : P (M - 2) = 0) :
    let D := fun j ↦ P j - P (M - j)
    let Q := fun j ↦ P j + P (M - j)
    (∃ j, j + 1 ≤ M ∧ D 0 - D 1 - D j + D (j + 1) ≠ 0) ∨
      (∃ j, j + 2 ≤ M ∧ Q 0 - 2 * Q 1 + Q 2 - Q j + 2 * Q (j + 1) - Q (j + 2) ≠ 0) := by
  let D := fun j ↦ P j - P (M - j)
  let Q := fun j ↦ P j + P (M - j)
  change (∃ j, j + 1 ≤ M ∧ D 0 - D 1 - D j + D (j + 1) ≠ 0) ∨
    (∃ j, j + 2 ≤ M ∧ Q 0 - 2 * Q 1 + Q 2 - Q j + 2 * Q (j + 1) - Q (j + 2) ≠ 0)
  by_contra! hall
  obtain ⟨ht, hq⟩ := hall
  have hd : D 0 - D 1 = 1 := by simpa [D, hr₀, hr₁] using hl₁
  have hq₁ : Q 0 - Q 1 = 1 := by simpa [Q, hr₀, hr₁] using hl₁
  have hq₂ : Q 0 - Q 2 = 2 := by simpa [Q, hr₀, hr₂] using hl₂
  have hstep (j : ℕ) (hj : j + 1 ≤ M) : Q j - Q (j + 1) = 1 := by
    induction j with
    | zero => exact hq₁
    | succ j ih =>
      have h := hq j hj
      have hi := ih (by omega)
      change Q (j + 1) - Q (j + 2) = 1
      linarith only [h, hi, hq₁, hq₂]
  have hm : M - 1 + 1 = M := by omega
  have hdend := ht (M - 1) hm.le
  have hqend := hstep (M - 1) hm.le
  rw [hm] at hdend hqend
  have hdend' : D (M - 1) - D M = 1 := by linarith only [hdend, hd]
  dsimp only [Q] at hqend
  dsimp only [D] at hdend'
  linarith only [hdend', hqend, hr₀, hr₁]

end LegendreConjecture

/-- info: 'LegendreConjecture.symmetricFoldedWeight_six_prime_band' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.symmetricFoldedWeight_six_prime_band

/-- info: 'LegendreConjecture.arbitrarily_large_positive_six_factor_profiles' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.arbitrarily_large_positive_six_factor_profiles

/-- info: 'LegendreConjecture.integral_foldedDifference_eq_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.integral_foldedDifference_eq_zero

/-- info: 'LegendreConjecture.interior_cutoff_grid_obstruction' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.interior_cutoff_grid_obstruction

/-- info: 'LegendreConjecture.integrated_mass_gt_iff_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.integrated_mass_gt_iff_prime
