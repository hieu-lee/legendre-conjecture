module

public import LegendreConjecture.SquarefreeFold
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# A lower sieve in every interval between consecutive squares

Alternating sums for disjoint blocks of primes bound the number of integers
surviving a sieve. For the blocks with endpoints $2^{2 ^ j}$, the product of
the permitted moduli fits inside the interval length. This supplies a
power lower bound for the least prime factor of a witness, for every index.
-/

public section

namespace LegendreConjecture.Brun

open Finset

/-- No integer through Y² has two distinct prime divisors greater than Y. -/
theorem at_most_one_prime_in_square_block {Y m : ℕ} (hm : 0 < m) (hupper : m ≤ Y ^ 2)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Y < p) :
    (s.filter (· ∣ m)).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨hps, hpm⟩ := mem_filter.mp hp
  obtain ⟨hqs, hqm⟩ := mem_filter.mp hq
  by_contra h
  have hcop := (Nat.coprime_primes (hs p hps).1 (hs q hqs).1).mpr h
  have hle := Nat.le_of_dvd hm (hcop.mul_dvd_of_dvd_of_dvd hpm hqm)
  have hmul := Nat.mul_le_mul (hs p hps).2 (hs q hqs).2
  nlinarith

/-- Direct incidence bound on the reciprocal mass of every prime block (Y,Y²]. -/
theorem reciprocal_mass_le_two (Y : ℕ) (hY : 1 ≤ Y) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Y < p ∧ p ≤ Y ^ 2) :
    (∑ p ∈ s, (1 : ℝ) / p) ≤ 2 := by
  set X := Y ^ 2 with hx
  have hX : 0 < X := by positivity
  have hsum : ∑ p ∈ s, X / p ≤ X := calc
    _ = ∑ p ∈ s, ∑ m ∈ Ioc 0 X, if p ∣ m then 1 else 0 := by
      apply sum_congr rfl
      intro p _
      simp [Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ m ∈ Ioc 0 X, ∑ p ∈ s, if p ∣ m then 1 else 0 := sum_comm
    _ ≤ ∑ _ ∈ Ioc 0 X, 1 := by
      apply sum_le_sum
      intro m hm
      have hmem := mem_Ioc.mp hm
      simpa using at_most_one_prime_in_square_block hmem.1 hmem.2 s
        (fun p hp ↦ ⟨(hs p hp).1, (hs p hp).2.1⟩)
    _ = X := by simp
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  apply (mul_le_mul_iff_right₀ hXr).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 2 * ((X / p : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp, _, hple⟩ := hs p hp
      have hquot : 1 ≤ X / p := (Nat.one_le_div_iff hpp.pos).mpr hple
      have hrem := Nat.mod_lt X hpp.pos
      have hde := Nat.mod_add_div X p
      have hmul := Nat.mul_le_mul_left p hquot
      have hn : X ≤ 2 * (X / p) * p := by nlinarith
      have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      rw [mul_one_div, div_le_iff₀ hpos]
      exact_mod_cast hn
    _ ≤ X * 2 := by
      rw [← mul_sum]
      exact_mod_cast (by omega : 2 * ∑ p ∈ s, X / p ≤ X * 2)

private theorem quotient_cast (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) = ((x : ℝ) - (x % d : ℕ)) / d := by
  apply (eq_div_iff (by positivity)).2
  have he := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div x d)
  push_cast at he
  linarith

/-- Every positive divisor has discrepancy of absolute value at most one, uniformly
in the translation of an interval. -/
theorem interval_discrepancy (A H : ℕ) {d : ℕ} (hd : 0 < d) :
    |(#{m ∈ Ioc A (A + H) | d ∣ m} : ℝ) - H / (d : ℝ)| ≤ 1 := by
  have hc : (#{m ∈ Ioc A (A + H) | d ∣ m} : ℝ) =
      (((A + H) / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) := by
    exact_mod_cast LegendreConjecture.multiples_in_interval (Nat.le_add_right A H) d
  rw [hc, quotient_cast _ _ hd, quotient_cast _ _ hd]
  push_cast
  have hpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have h1 : ((A % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt A hd
  have h2 : (((A + H) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (A + H) hd
  have h3 : (0 : ℝ) ≤ (A % d : ℕ) := by positivity
  have h4 : (0 : ℝ) ≤ ((A + H) % d : ℕ) := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- Any finite signed divisibility polynomial with coefficients bounded by one
transfers to the harmonic density model at a cost of one per monomial. -/
theorem polynomial_transfer {ι : Type*} (t : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    (A H : ℕ) (hd : ∀ i ∈ t, 0 < d i) (hc : ∀ i ∈ t, |c i| ≤ 1) :
    |(∑ m ∈ Ioc A (A + H), ∑ i ∈ t, if d i ∣ m then c i else 0) -
      H * (∑ i ∈ t, c i / d i)| ≤ t.card := by
  rw [Finset.sum_comm, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ t, |(∑ m ∈ Ioc A (A + H), if d i ∣ m then c i else 0) -
        (H : ℝ) * (c i / d i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ t, (1 : ℝ) := by
      apply sum_le_sum
      intro i hi
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have he : (#{m ∈ Ioc A (A + H) | d i ∣ m} : ℝ) * c i -
          H * (c i / d i) =
          c i * ((#{m ∈ Ioc A (A + H) | d i ∣ m} : ℝ) - H / d i) := by ring
      rw [he, abs_mul]
      simpa using mul_le_mul (hc i hi) (interval_discrepancy A H (hd i hi))
        (abs_nonneg _) zero_le_one
    _ = _ := by simp

private theorem block_density_bounds (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p)
    (hm : ∑ p ∈ s, (1 : ℝ) / p ≤ 2) :
    Real.exp (-4) ≤ ∏ p ∈ s, (1 - (1 : ℝ) / p) ∧
      ∏ p ∈ s, (1 + 2 * ((1 : ℝ) / p)) ≤ Real.exp 4 := by
  have hp {p : ℕ} (h : p ∈ s) : (2 : ℝ) ≤ p := by exact_mod_cast hs p h
  constructor
  · have hpos (p : ℕ) (h : p ∈ s) : 0 < 1 - (1 : ℝ) / p := by
      have h := hp h
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    rw [← Real.log_le_log_iff (Real.exp_pos _) (prod_pos hpos), Real.log_exp,
      Real.log_prod (fun p h ↦ (hpos p h).ne')]
    have hl : ∑ p ∈ s, -(2 * ((1 : ℝ) / p)) ≤ ∑ p ∈ s, Real.log (1 - (1 : ℝ) / p) := by
      apply sum_le_sum
      intro p h
      have hx := hp h
      have hz : (0 : ℝ) < p := by linarith
      have hx1 := hpos p h
      have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
      rw [Real.log_inv] at he
      have hi : (1 - (1 : ℝ) / p)⁻¹ ≤ 1 + 2 * (1 / p) := by
        rw [inv_le_iff_one_le_mul₀ hx1]
        field_simp
        nlinarith
      linarith
    rw [sum_neg_distrib, ← mul_sum] at hl
    linarith
  · calc
      _ ≤ ∏ p ∈ s, Real.exp (2 * ((1 : ℝ) / p)) := by
        apply prod_le_prod₀
        · intro p _; positivity
        · intro p _; simpa [add_comm] using Real.add_one_le_exp (2 * ((1 : ℝ) / p))
      _ ≤ _ := by rw [← Real.exp_sum, ← mul_sum, Real.exp_le_exp]; linarith

private def family (s : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter (·.card ≤ k)

private def divisor (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

/-- The same coefficient family is evaluated against actual divisibility or the
density of multiples of its divisor. -/
private noncomputable def row (s : Finset ℕ) (k m : ℕ) : ℝ :=
  ∑ t ∈ family s k, if divisor t ∣ m then (-1 : ℝ) ^ t.card else 0

private noncomputable def mean (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ t ∈ family s k, (-1 : ℝ) ^ t.card / divisor t

private theorem family_card_le (s : Finset ℕ) (k z : ℕ) (hz : 1 ≤ z)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ z) : (family s k).card ≤ z ^ k := by
  calc
    _ ≤ #(Icc 1 (z ^ k)) := by
      apply card_le_card_of_injOn divisor
      · intro t ht
        obtain ⟨hsub, hcard⟩ := mem_filter.mp ht
        have hst := mem_powerset.mp hsub
        apply mem_Icc.mpr
        constructor
        · exact prod_pos (fun p hp ↦ (hs p (hst hp)).1.pos)
        · calc
            divisor t ≤ ∏ _ ∈ t, z := prod_le_prod (fun p hp ↦ (hs p (hst hp)).2)
            _ ≤ z ^ k := by rw [prod_const]; exact Nat.pow_le_pow_right hz hcard
      · intro t ht u hu heq
        have hrec (a : Finset ℕ) (ha : a ∈ family s k) : (divisor a).primeFactors = a :=
          Nat.primeFactors_prod (fun p hp ↦ (hs p (mem_powerset.mp (mem_filter.mp ha).1 hp)).1)
        simpa [hrec t ht, hrec u hu] using congrArg Nat.primeFactors heq
    _ = _ := by simp

private theorem row_eq_binomial (s : Finset ℕ) (k m : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    row s k m = ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j *
      ((s.filter (· ∣ m)).card.choose j : ℝ) := by
  let t := s.filter (· ∣ m)
  have hsub (v : Finset ℕ) (hv : v ⊆ s) : divisor v ∣ m ↔ v ⊆ t := by
    constructor
    · intro hd p hp
      exact mem_filter.mpr ⟨hv hp, (dvd_prod_of_mem id hp).trans hd⟩
    · intro h
      exact prod_primes_dvd m (fun p hp ↦ (hs p (hv hp)).prime)
        (fun p hp ↦ (mem_filter.mp (h hp)).2)
  have heq : (family s k).filter (fun v ↦ divisor v ∣ m) = family t k := by
    ext v
    simp only [family, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hvs, hck⟩, hdm⟩
      exact ⟨(hsub v hvs).mp hdm, hck⟩
    · rintro ⟨hvt, hck⟩
      have hvs := hvt.trans (filter_subset _ s)
      exact ⟨⟨hvs, hck⟩, (hsub v hvs).mpr hvt⟩
  rw [row, ← sum_filter, heq]
  let f : Finset ℕ → ℝ := fun u ↦ (-1 : ℝ) ^ u.card
  change ∑ u ∈ family t k, f u = _
  have hmap (u : Finset ℕ) (hu : u ∈ family t k) : u.card ∈ range (k + 1) :=
    mem_range.mpr (by have := (mem_filter.mp hu).2; omega)
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  have hsets : (family t k).filter (fun v ↦ v.card = j) = t.powersetCard j := by
    ext v
    simp only [family, mem_filter, mem_powerset, mem_powersetCard]
    grind
  rw [hsets]
  calc
    _ = ∑ _ ∈ t.powersetCard j, (-1 : ℝ) ^ j := by
      apply sum_congr rfl
      intro v hv
      simp only [f, (mem_powersetCard.mp hv).2]
    _ = _ := by simp [t, mul_comm]

private theorem row_bounds (s : Finset ℕ) (k m : ℕ) (hk : Even k) (hs : ∀ p ∈ s, p.Prime) :
    row s (k + 1) m ≤ (if (s.filter (· ∣ m)).card = 0 then 1 else 0) ∧
      (if (s.filter (· ∣ m)).card = 0 then 1 else 0) ≤ row s k m := by
  rw [row_eq_binomial _ _ _ hs, row_eq_binomial _ _ _ hs]
  generalize (s.filter (· ∣ m)).card = t
  cases t with
  | zero => simp [sum_range_succ', Nat.choose_zero_succ]
  | succ t =>
    have halt (l : ℕ) : (∑ j ∈ range (l + 1), (-1 : ℝ) ^ j * ((t + 1).choose j : ℝ)) =
        (-1 : ℝ) ^ l * (t.choose l : ℝ) := by
      exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n := t) (m := l)
    simp [halt, hk.neg_one_pow, pow_succ]

private noncomputable def symSum (s : Finset ℕ) (j : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard j, ∏ p ∈ t, ((1 : ℝ) / p)

private theorem symSum_insert {s : Finset ℕ} {p : ℕ} (hp : p ∉ s) (j : ℕ) :
    symSum (insert p s) (j + 1) = symSum s (j + 1) + (1 / p : ℝ) * symSum s j := by
  classical
  have hf {t : Finset ℕ} (ht : t ∈ s.powersetCard j) : p ∉ t :=
    fun h ↦ hp ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (j + 1)) ((s.powersetCard j).image (insert p)) := by
    apply disjoint_left.mpr
    intro t ht h
    obtain ⟨w, _, rfl⟩ := mem_image.mp h
    exact hp ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  rw [symSum, powersetCard_succ_insert hp, sum_union hd, sum_image, symSum, symSum, mul_sum]
  · exact congrArg _ (sum_congr rfl fun t ht ↦ prod_insert (hf ht))
  · intro a ha b hb he
    simpa [hf ha, hf hb] using congrArg (fun t : Finset ℕ ↦ t.erase p) he

private theorem factorial_mul_symSum (s : Finset ℕ) (j : ℕ) :
    (j.factorial : ℝ) * symSum s j ≤ (∑ p ∈ s, (1 : ℝ) / p) ^ j := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp [symSum]
    | succ j =>
      have he : (∅ : Finset ℕ).powersetCard (j + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [symSum, he]
  | insert p s hp ih =>
    cases j with
    | zero => simp [symSum]
    | succ j =>
      rw [symSum_insert hp, sum_insert hp]
      let U := ∑ p ∈ s, (1 : ℝ) / p
      have hu : 0 ≤ U := sum_nonneg fun _ _ ↦ by positivity
      have h := pow_add_mul_le_add_pow (a := U) (b := (1 : ℝ) / p) hu (by positivity) (j + 1)
      simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at h
      rw [add_comm U (1 / (p : ℝ))] at h
      have h₁ := ih (j + 1)
      have h₂ := mul_le_mul_of_nonneg_left (ih j)
        (show 0 ≤ ((j : ℝ) + 1) * (1 / p : ℝ) by positivity)
      change _ ≤ U ^ (j + 1) at h₁
      change _ ≤ _ * U ^ j at h₂
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h₁ ⊢
      change _ ≤ (1 / (p : ℝ) + U) ^ (j + 1)
      nlinarith only [h, h₁, h₂]

private theorem mean_eq_symSum (s : Finset ℕ) (k : ℕ) :
    mean s k = ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * symSum s j := by
  let f (t : Finset ℕ) : ℝ := (-1 : ℝ) ^ t.card / divisor t
  have hmap (t : Finset ℕ) (ht : t ∈ family s k) : t.card ∈ range (k + 1) :=
    mem_range.mpr (by have := (mem_filter.mp ht).2; omega)
  change ∑ t ∈ family s k, f t = _
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by have := mem_range.mp hj; omega
  have hsets : (family s k).filter (fun t ↦ t.card = j) = s.powersetCard j := by
    ext t
    simp only [family, mem_filter, mem_powerset, mem_powersetCard]
    grind
  rw [hsets, symSum, mul_sum]
  apply sum_congr rfl
  intro t ht
  simp [f, (mem_powersetCard.mp ht).2, divisor, div_eq_mul_inv]

private theorem mean_insert (s : Finset ℕ) {p : ℕ} (hp : p ∉ s) (k : ℕ) :
    mean (insert p s) (k + 1) = mean s (k + 1) - (1 / p : ℝ) * mean s k := by
  simp only [mean_eq_symSum]
  have hterm (j : ℕ) : (-1 : ℝ) ^ (j + 1) * symSum (insert p s) (j + 1) =
      (-1 : ℝ) ^ (j + 1) * symSum s (j + 1) - (1 / p) * ((-1 : ℝ) ^ j * symSum s j) := by
    rw [symSum_insert hp, pow_succ]
    ring
  have hz (a : Finset ℕ) : symSum a 0 = 1 := by simp [symSum]
  rw [sum_range_succ' (n := k + 1) (f := fun i ↦ (-1 : ℝ) ^ i * symSum (insert p s) i),
    sum_range_succ' (n := k + 1) (f := fun i ↦ (-1 : ℝ) ^ i * symSum s i)]
  simp only [hterm, sum_sub_distrib, ← mul_sum, hz, pow_zero, one_mul]
  ring

private theorem mean_zero (s : Finset ℕ) : mean s 0 = 1 := by simp [mean_eq_symSum, symSum]

private theorem mean_bonferroni (s : Finset ℕ) (k : ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    0 ≤ (-1 : ℝ) ^ k * (mean s k - ∏ p ∈ s, (1 - (1 : ℝ) / p)) := by
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have h : mean ∅ k = 1 := by
      have he : family ∅ k = {∅} := by ext t; simp [family]; grind
      simp [mean, he, divisor]
    simp [h]
  | insert p s hp ih =>
    have hs' : ∀ q ∈ s, 2 ≤ q := fun q hq ↦ hs q (mem_insert_of_mem hq)
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hs p (mem_insert_self ..)
    rw [prod_insert hp]
    cases k with
    | zero =>
      rw [mean_zero, pow_zero, one_mul]
      have h0 (q : ℕ) (hq : q ∈ s) : 0 ≤ 1 - (1 : ℝ) / q := by
        have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hs' q hq
        rw [sub_nonneg, div_le_one (by linarith)]
        linarith
      have hprod := prod_nonneg h0
      have h1 := ih 0 hs'
      rw [mean_zero, pow_zero, one_mul] at h1
      nlinarith only [h1, mul_nonneg (by positivity : 0 ≤ (1 : ℝ) / p) hprod]
    | succ k =>
      rw [mean_insert _ hp]
      have h1 := ih (k + 1) hs'
      have h2 := mul_nonneg (show 0 ≤ (1 : ℝ) / p by positivity) (ih k hs')
      rw [pow_succ] at h1 ⊢
      nlinarith only [h1, h2]

private theorem prod_dvd_iff_of_pairwise {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (m : ℕ) (hc : Pairwise (fun i j ↦ Nat.Coprime (d i) (d j))) :
    (∏ i ∈ s, d i) ∣ m ↔ ∀ i ∈ s, d i ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj]
    constructor
    · intro hd i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact (dvd_mul_right ..).trans hd
      · exact ((dvd_prod_of_mem d hi).trans (dvd_mul_left ..)).trans hd
    · intro h
      have hc' : Nat.Coprime (d j) (∏ i ∈ s, d i) :=
        Nat.coprime_prod_right_iff.mpr (fun i hi ↦ hc (by rintro rfl; contradiction))
      exact hc'.mul_dvd_of_dvd_of_dvd (h j (mem_insert_self ..))
        (ih.mpr (fun i hi ↦ h i (mem_insert_of_mem hi)))

private theorem product_transfer {ι : Type*} [Fintype ι] (s : ι → Finset ℕ)
    (k : ι → ℕ) (A H : ℕ) (hs : ∀ i p, p ∈ s i → p.Prime)
    (hdis : Pairwise (fun i j ↦ Disjoint (s i) (s j))) :
    |(∑ m ∈ Ioc A (A + H), ∏ i, row (s i) (k i) m) -
      H * ∏ i, mean (s i) (k i)| ≤ ∏ i, ((family (s i) (k i)).card : ℝ) := by
  classical
  let F := Fintype.piFinset (fun i ↦ family (s i) (k i))
  let d (u : ι → Finset ℕ) := ∏ i, divisor (u i)
  let c (u : ι → Finset ℕ) := ∏ i, (-1 : ℝ) ^ (u i).card
  have hsub {u : ι → Finset ℕ} (hu : u ∈ F) (i : ι) : u i ⊆ s i :=
    mem_powerset.mp (mem_filter.mp (Fintype.mem_piFinset.mp hu i)).1
  have hpos {u : ι → Finset ℕ} (hu : u ∈ F) : 0 < d u :=
    prod_pos fun i _ ↦ prod_pos fun p hp ↦ (hs i p (hsub hu i hp)).pos
  have hcop {u : ι → Finset ℕ} (hu : u ∈ F) :
      Pairwise (fun i j ↦ Nat.Coprime (divisor (u i)) (divisor (u j))) := by
    intro i j hij
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hs i p (hsub hu i hp)) (hs j q (hsub hu j hq))).mpr
    rintro rfl
    exact disjoint_left.mp (hdis hij) (hsub hu i hp) (hsub hu j hq)
  have hrow (m : ℕ) : (∏ i, row (s i) (k i) m) =
      ∑ u ∈ F, if d u ∣ m then c u else 0 := by
    unfold row
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro u hu
    rw [Fintype.prod_ite_zero]
    have hd := prod_dvd_iff_of_pairwise univ (fun i ↦ divisor (u i)) m (hcop hu)
    simp only [mem_univ, forall_const, d, c, hd]
  have hmean : (∏ i, mean (s i) (k i)) = ∑ u ∈ F, c u / d u := by
    unfold mean
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro u _
    simp [c, d, prod_div_distrib]
  simp_rw [hrow]
  rw [hmean]
  have htr := polynomial_transfer F d c A H (fun _ hu ↦ hpos hu) (fun u _ ↦ by simp [c, abs_prod])
  simpa [F, Fintype.card_piFinset] using htr

private def order (i : ℕ) : ℕ := 8 + 2 * i

private theorem order_even (i : ℕ) : Even (order i) := ⟨4 + i, by unfold order; omega⟩

private theorem tail_bound (i : ℕ) :
    (2 : ℝ) ^ (9 + 2 * i) ≤ ((1 / 2 : ℝ) ^ i / 512) * (9 + 2 * i).factorial := by
  induction i with
  | zero => norm_num [Nat.factorial]
  | succ i ih =>
    let k := 9 + 2 * i
    have he : 9 + 2 * (i + 1) = k + 1 + 1 := by dsimp [k]; omega
    have hk : (9 : ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by dsimp [k]; omega)
    have hpos : 0 ≤ ((1 / 2 : ℝ) ^ i / 512) * (k.factorial : ℝ) := by positivity
    have hge : (8 : ℝ) ≤ ((k : ℝ) + 2) * (k + 1) := by nlinarith
    change (2 : ℝ) ^ k ≤ ((1 / 2 : ℝ) ^ i / 512) * k.factorial at ih
    rw [he, pow_succ, pow_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    nlinarith only [ih, mul_le_mul_of_nonneg_right hge hpos]

private theorem model_row_estimates (s : Finset ℕ) (i : ℕ) (hs : ∀ p ∈ s, 2 ≤ p)
    (hm : ∑ p ∈ s, (1 : ℝ) / p ≤ 2) :
    1 / 128 ≤ mean s (order i) ∧
      mean s (order i) - mean s (order i + 1) ≤
        ((1 / 2 : ℝ) ^ i / 4) * mean s (order i) := by
  let v := ∏ p ∈ s, (1 - (1 : ℝ) / p)
  have hex : Real.exp 4 ≤ 81 := calc
    _ = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 4
    _ = _ := by norm_num
  have hv : (1 : ℝ) / 81 ≤ v := by
    apply le_trans _ (block_density_bounds s hs hm).1
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hex
  have hb := mean_bonferroni s (order i) hs
  rw [(order_even i).neg_one_pow, one_mul] at hb
  change 0 ≤ mean s (order i) - v at hb
  have hu : 1 / 128 ≤ mean s (order i) := by linarith only [hv, hb]
  refine ⟨hu, ?_⟩
  let j := order i + 1
  have he : j = 9 + 2 * i := by dsimp [j, order]; omega
  have hdiff : mean s (order i) - mean s (order i + 1) = symSum s j := by
    simp only [mean_eq_symSum]
    rw [sum_range_succ (n := order i + 1), pow_succ, (order_even i).neg_one_pow]
    dsimp only [j]
    ring
  rw [hdiff]
  have h₁ := factorial_mul_symSum s j
  have hmass : 0 ≤ ∑ p ∈ s, (1 : ℝ) / p := sum_nonneg fun _ _ ↦ by positivity
  have h₂ := pow_le_pow_left₀ hmass hm j
  have ht : (2 : ℝ) ^ j ≤ ((1 / 2 : ℝ) ^ i / 512) * (j.factorial : ℝ) := by
    rw [he]
    exact tail_bound i
  have hf : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hsbound : symSum s j ≤ (1 / 2 : ℝ) ^ i / 512 := by
    apply le_of_mul_le_mul_left (a := (j.factorial : ℝ)) _ hf
    rw [mul_comm (j.factorial : ℝ) ((1 / 2 : ℝ) ^ i / 512)]
    exact h₁.trans (h₂.trans ht)
  linarith only [hsbound, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (1 / 2 : ℝ) ^ i / 4)]

private theorem geom_sum_fin (N : ℕ) :
    (∑ i : Fin N, (1 / 2 : ℝ) ^ i.val / 4) ≤ 1 / 2 := by
  have h : (∑ i ∈ range N, (1 / 2 : ℝ) ^ i / 4) + (1 / 2 : ℝ) ^ N / 2 = 1 / 2 := by
    induction N with
    | zero => norm_num
    | succ N ih => rw [sum_range_succ, pow_succ]; linarith
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i / 4) N]
  linarith [show 0 ≤ (1 / 2 : ℝ) ^ N by positivity]

private noncomputable def altered {N : ℕ} (u l : Fin N → ℝ) (i : Fin N) : ℝ :=
  l i * ∏ j ∈ univ.erase i, u j

private theorem altered_update {N : ℕ} (f : Fin N → ℕ → ℝ) (k : Fin N → ℕ) (i : Fin N) :
    (∏ j, f j (Function.update k i (k i + 1) j)) =
      altered (fun j ↦ f j (k j)) (fun j ↦ f j (k j + 1)) i := by
  have he : (fun j ↦ f j (Function.update k i (k i + 1) j)) =
      Function.update (fun j ↦ f j (k j)) i (f i (k i + 1)) := by
    funext j
    by_cases hij : j = i <;> simp [hij]
  change (∏ j, (fun j ↦ f j (Function.update k i (k i + 1) j)) j) = _
  rw [he, prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rfl

private theorem base_sub_altered {N : ℕ} (u l : Fin N → ℝ) (i : Fin N) :
    (∏ j, u j) - altered u l i = (u i - l i) * ∏ j ∈ univ.erase i, u j := by
  rw [← mul_prod_erase univ u (mem_univ i), altered]
  ring

private theorem model_lower {N : ℕ} (u l : Fin N → ℝ)
    (hu : ∀ i, 1 / 128 ≤ u i)
    (he : ∀ i, u i - l i ≤ ((1 / 2 : ℝ) ^ i.val / 4) * u i) :
    (∏ j, u j) / 2 ≤ (∏ j, u j) - ∑ i, ((∏ j, u j) - altered u l i) := by
  have hn (i : Fin N) : 0 ≤ u i := (by norm_num : (0 : ℝ) ≤ 1 / 128).trans (hu i)
  have hsum : (∑ i, ((∏ j, u j) - altered u l i)) ≤ (1 / 2 : ℝ) * ∏ j, u j := calc
    _ ≤ ∑ i : Fin N, ((1 / 2 : ℝ) ^ i.val / 4) * ∏ j, u j := by
      apply sum_le_sum
      intro i _
      rw [base_sub_altered, ← mul_prod_erase univ u (mem_univ i), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he i) (prod_nonneg fun j _ ↦ hn j)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_sum_fin N) (prod_nonneg fun j _ ↦ hn j)
  linarith

private theorem lower_nonpos_of_hit {N : ℕ} (u l : Fin N → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hl : ∀ i, l i ≤ u i) (hit : ∃ i, l i ≤ 0) :
    (∏ j, u j) - ∑ i, ((∏ j, u j) - altered u l i) ≤ 0 := by
  obtain ⟨i, hi⟩ := hit
  have hn (j : Fin N) : 0 ≤ (∏ j, u j) - altered u l j := by
    rw [base_sub_altered]
    exact mul_nonneg (sub_nonneg.mpr (hl j)) (prod_nonneg fun k _ ↦ hu k)
  have hz : altered u l i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hi (prod_nonneg fun k _ ↦ hu k)
  have hs := single_le_sum (s := (univ : Finset (Fin N))) (f := fun j ↦ (∏ j, u j) - altered u l j)
    (fun j _ ↦ hn j) (mem_univ i)
  linarith

/-- A lower bound for the number of survivors in a translated interval, with an explicit
rounding error for the block sieve. -/
private theorem card_avoiding_blocks_model (N A H : ℕ) (s : Fin N → Finset ℕ) (z : Fin N → ℕ)
    (hs : ∀ i p, p ∈ s i → p.Prime ∧ p ≤ z i)
    (hz : ∀ i, 1 ≤ z i) (hdis : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hm : ∀ i, ∑ p ∈ s i, (1 : ℝ) / p ≤ 2) :
    (H : ℝ) * ((∏ i, mean (s i) (order i.val)) / 2) ≤
      (#{m ∈ Ioc A (A + H) | ∀ i, ∀ p ∈ s i, ¬p ∣ m} : ℝ) +
        (2 * N + 1) * (∏ i, z i ^ (8 + 2 * i.val + 1) : ℕ) := by
  classical
  let k : Fin N → ℕ := fun i ↦ order i.val
  let R : ℕ := ∏ i, z i ^ (k i + 1)
  let changeK (i : Fin N) := Function.update k i (k i + 1)
  let U (m : ℕ) : ℝ := ∏ j, row (s j) (k j) m
  let V (i : Fin N) (m : ℕ) : ℝ := ∏ j, row (s j) (changeK i j) m
  let M : ℝ := ∏ j, mean (s j) (k j)
  let Q (i : Fin N) : ℝ := ∏ j, mean (s j) (changeK i j)
  let S := Ioc A (A + H)
  have hpr (i : Fin N) (p : ℕ) (hp : p ∈ s i) := (hs i p hp).1
  have hb (g : Fin N → ℕ) (hg : ∀ i, g i ≤ k i + 1) :
      |(∑ m ∈ S, ∏ i, row (s i) (g i) m) - H * ∏ i, mean (s i) (g i)| ≤ R := by
    refine (product_transfer s g A H hpr hdis).trans ?_
    change (∏ i, ((family (s i) (g i)).card : ℝ)) ≤ ((∏ i, z i ^ (k i + 1) : ℕ) : ℝ)
    push_cast
    apply prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro i _
    exact_mod_cast (family_card_le (s i) (g i) (z i) (hz i) (hs i)).trans
      (Nat.pow_le_pow_right (hz i) (hg i))
  have hu : |(∑ m ∈ S, U m) - H * M| ≤ R := hb k (fun i ↦ Nat.le_succ _)
  have hv (i : Fin N) : |(∑ m ∈ S, V i m) - H * Q i| ≤ R := by
    apply hb (changeK i)
    intro j
    by_cases hj : j = i <;> simp [changeK, hj]
  have hq (i : Fin N) : Q i = altered (fun j ↦ mean (s j) (k j))
      (fun j ↦ mean (s j) (k j + 1)) i := altered_update (fun j l ↦ mean (s j) l) k i
  have hmod : M / 2 ≤ M - ∑ i, (M - Q i) := by
    simp_rw [hq]
    apply model_lower
    · intro i
      exact (model_row_estimates (s i) i.val (fun p hp ↦ (hpr i p hp).two_le) (hm i)).1
    · intro i
      exact (model_row_estimates (s i) i.val (fun p hp ↦ (hpr i p hp).two_le) (hm i)).2
  have hgap : (∑ i, ((∑ m ∈ S, U m) - ∑ m ∈ S, V i m)) ≤
      H * (∑ i, (M - Q i)) + 2 * N * R := calc
    _ ≤ ∑ i, ((H : ℝ) * (M - Q i) + 2 * R) := by
      apply sum_le_sum
      intro i _
      linarith [(abs_le.mp hu).2, (abs_le.mp (hv i)).1]
    _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp; ring
  let avoids (m : ℕ) := ∀ i, ∀ p ∈ s i, ¬p ∣ m
  have hreal (m : ℕ) (_hmS : m ∈ S) :
      U m - ∑ i, (U m - V i m) ≤ if avoids m then 1 else 0 := by
    by_cases havoid : avoids m
    · rw [ite_eq_left havoid]
      have hone (i : Fin N) (j : ℕ) : row (s i) j m = 1 := by
        have he : (s i).filter (· ∣ m) = ∅ := by
          apply filter_eq_empty_iff.mpr
          exact fun p hp ↦ havoid i p hp
        rw [row_eq_binomial _ _ _ (hpr i), he]
        simp [sum_range_succ', Nat.choose_zero_succ]
      simp [U, V, hone]
    rw [ite_eq_right havoid]
    change ¬∀ i, ∀ p ∈ s i, ¬p ∣ m at havoid
    have hre (i : Fin N) : V i m = altered (fun j ↦ row (s j) (k j) m)
        (fun j ↦ row (s j) (k j + 1) m) i := altered_update (fun j l ↦ row (s j) l m) k i
    simp_rw [hre]
    have hrow (i : Fin N) := row_bounds (s i) (k i) m (order_even i.val) (hpr i)
    apply lower_nonpos_of_hit
    · intro i
      refine le_trans ?_ (hrow i).2
      split_ifs <;> norm_num
    · intro i
      exact (hrow i).1.trans (hrow i).2
    · push Not at havoid
      obtain ⟨i, p, hp, hpd⟩ := havoid
      have hmem : p ∈ (s i).filter (· ∣ m) := mem_filter.mpr ⟨hp, hpd⟩
      have hcard := card_pos.mpr ⟨p, hmem⟩
      exact ⟨i, by simpa [hcard.ne'] using (hrow i).1⟩
  have htotal := sum_le_sum hreal
  rw [sum_sub_distrib, sum_comm, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at htotal
  simp_rw [sum_sub_distrib] at htotal
  have hH : (0 : ℝ) ≤ H := by positivity
  have hmain := mul_le_mul_of_nonneg_left hmod hH
  rw [mul_sub] at hmain
  rw [sum_sub_distrib] at hgap
  change _ ≤ ((S.filter avoids).card : ℝ) + (2 * N + 1) * R
  linarith only [hgap, hmain, htotal, (abs_le.mp hu).1]

/-- A lower bound for the number of survivors in a translated interval, with an explicit
rounding error for the block sieve. -/
theorem card_avoiding_blocks_lower (N A H : ℕ) (s : Fin N → Finset ℕ) (z : Fin N → ℕ)
    (hs : ∀ i p, p ∈ s i → p.Prime ∧ p ≤ z i)
    (hz : ∀ i, 1 ≤ z i) (hdis : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hm : ∀ i, ∑ p ∈ s i, (1 : ℝ) / p ≤ 2) :
    (H : ℝ) * ((1 / 128 : ℝ) ^ N / 2) ≤
      (#{m ∈ Ioc A (A + H) | ∀ i, ∀ p ∈ s i, ¬p ∣ m} : ℝ) +
        (2 * N + 1) * (∏ i, z i ^ (8 + 2 * i.val + 1) : ℕ) := by
  have hl := card_avoiding_blocks_model N A H s z hs hz hdis hm
  have hb : (1 / 128 : ℝ) ^ N ≤ ∏ i, mean (s i) (order i.val) := by
    simpa using (prod_le_prod₀ (s := (univ : Finset (Fin N)))
      (fun _ _ ↦ by norm_num : ∀ i ∈ univ, (0 : ℝ) ≤ (fun _ : Fin N ↦ (1 : ℝ) / 128) i)
      (fun i _ ↦ (model_row_estimates (s i) i.val (fun p hp ↦ (hs i p hp).1.two_le) (hm i)).1))
  exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg H)).trans hl

/-- Sieve survivors in any translated interval of length H supply a lower bound
for the number in any translated interval of length 2H, up to the explicit modulus error. -/
theorem card_avoiding_blocks_transfer (N A B H : ℕ) (s : Fin N → Finset ℕ) (z : Fin N → ℕ)
    (hs : ∀ i p, p ∈ s i → p.Prime ∧ p ≤ z i)
    (hz : ∀ i, 1 ≤ z i) (hdis : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hm : ∀ i, ∑ p ∈ s i, (1 : ℝ) / p ≤ 2) :
    #{m ∈ Ioc B (B + H) | ∀ i, ∀ p ∈ s i, ¬p ∣ m} ≤
      #{m ∈ Ioc A (A + 2 * H) | ∀ i, ∀ p ∈ s i, ¬p ∣ m} +
      (2 * N + 2) * ∏ i, z i ^ (8 + 2 * i.val + 1) := by
  classical
  let k : Fin N → ℕ := fun i ↦ order i.val
  let R := ∏ i, z i ^ (8 + 2 * i.val + 1)
  let U (m : ℕ) := ∏ i, row (s i) (k i) m
  let M := ∏ i, mean (s i) (k i)
  let I := Ioc B (B + H)
  let avoids (m : ℕ) := ∀ i, ∀ p ∈ s i, ¬p ∣ m
  have hu (m : ℕ) : (if avoids m then (1 : ℝ) else 0) ≤ U m := by
    have hb (i : Fin N) := (row_bounds (s i) (k i) m (order_even i.val)
      (fun p hp ↦ (hs i p hp).1)).2
    by_cases h : avoids m
    · rw [ite_eq_left h]
      apply Finset.one_le_prod₀
      intro i _
      have hem : (s i).filter (· ∣ m) = ∅ := filter_eq_empty_iff.mpr (fun p hp ↦ h i p hp)
      simpa [hem] using hb i
    · rw [ite_eq_right h]
      apply prod_nonneg
      intro i _
      refine le_trans ?_ (hb i)
      split_ifs <;> norm_num
  have hcount := sum_le_sum (s := I) (fun m _ ↦ hu m)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hcount
  have htr := product_transfer s k B H (fun i p hp ↦ (hs i p hp).1) hdis
  have herr : (∏ i, ((family (s i) (k i)).card : ℝ)) ≤ (R : ℝ) := by
    dsimp only [R]
    push_cast
    apply prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro i _
    exact_mod_cast (family_card_le (s i) (k i) (z i) (hz i) (hs i)).trans
      (Nat.pow_le_pow_right (hz i) (Nat.le_succ _))
  have hup : (∑ m ∈ I, U m) - H * M ≤ R := (abs_le.mp htr).2.trans herr
  have hlo := card_avoiding_blocks_model N A (2 * H) s z hs hz hdis hm
  change ((2 * H : ℕ) : ℝ) * (M / 2) ≤
    ((Ioc A (A + 2 * H)).filter avoids).card + (2 * N + 1) * R at hlo
  push_cast at hlo
  have hb : (((I.filter avoids).card : ℕ) : ℝ) ≤
      ((Ioc A (A + 2 * H)).filter avoids).card + (2 * (N : ℝ) + 2) * R := by
    linarith only [hcount, hup, hlo]
  exact_mod_cast hb

/-- Finite block Brun sieve for an arbitrary translated interval. -/
theorem exists_avoiding_blocks (N A H : ℕ) (s : Fin N → Finset ℕ) (z : Fin N → ℕ)
    (hs : ∀ i p, p ∈ s i → p.Prime ∧ p ≤ z i)
    (hz : ∀ i, 1 ≤ z i) (hdis : Pairwise (fun i j ↦ Disjoint (s i) (s j)))
    (hm : ∀ i, ∑ p ∈ s i, (1 : ℝ) / p ≤ 2)
    (hsize : 2 * 128 ^ N * (2 * N + 1) * (∏ i, z i ^ (8 + 2 * i.val + 1)) < H) :
    ∃ m ∈ Ioc A (A + H), ∀ i p, p ∈ s i → ¬p ∣ m := by
  classical
  have h := card_avoiding_blocks_lower N A H s z hs hz hdis hm
  let R : ℕ := ∏ i, z i ^ (8 + 2 * i.val + 1)
  have hzreal : (2 : ℝ) * 128 ^ N * (2 * N + 1) * R < H := by exact_mod_cast hsize
  have hpow : (2 * (N : ℝ) + 1) * R < H * ((1 / 128 : ℝ) ^ N / 2) := by
    rw [one_div_pow]
    field_simp
    linarith only [hzreal]
  let S := (Ioc A (A + H)).filter (fun m ↦ ∀ i, ∀ p ∈ s i, ¬p ∣ m)
  change _ ≤ (S.card : ℝ) + (2 * N + 1) * R at h
  have hcard : (0 : ℝ) < S.card := by linarith
  obtain ⟨m, hm⟩ := card_pos.mp (by exact_mod_cast hcard : 0 < S.card)
  exact ⟨m, (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩

private theorem sum_inv_sq_tail {z M : ℕ} (hz : 0 < z) :
    (∑ d ∈ Ioc z M, (1 : ℝ) / d ^ 2) ≤ 1 / z := by
  by_cases hm : z ≤ M
  · have he := Finset.sum_Ico_add' (f := fun d : ℕ ↦ (1 : ℝ) / d ^ 2) z M 1
    have hset : Ico (z + 1) (M + 1) = Ioc z M := by ext d; simp
    rw [← hset, ← he]
    have hstep (d : ℕ) (hd : d ∈ Ico z M) :
        (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (-1 / ((d+1 : ℕ) : ℝ)) - (-1 / (d : ℝ)) := by
      have hd0 : 0 < d := hz.trans_le (mem_Ico.mp hd).1
      push_cast
      field_simp
      nlinarith
    apply (sum_le_sum hstep).trans
    rw [sum_Ico_sub (fun d : ℕ ↦ -1 / (d : ℝ)) hm]
    simp only [neg_div, sub_neg_eq_add]
    exact add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty]
    positivity

/-- Among integers with no prime factor at most z, a square divisor removes at
most 4n/z members of the square interval when z³ ≤ n. -/
theorem rough_nonsquarefree_count {n z : ℕ} (hz : 0 < z) (hzn : z ^ 3 ≤ n) :
    (#{m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) | z < m.minFac ∧ ¬Squarefree m}) * z ≤ 4 * n := by
  classical
  let B := n ^ 2 + 2 * n
  let I := Ioc (n ^ 2) B
  let M := n / z
  let D := Ioc z M
  let small := D.biUnion (fun d ↦ I.filter (d ^ 2 ∣ ·))
  let pairs := ((Icc (M + 1) n) ×ˢ (Icc 1 B)).filter
    (fun x : ℕ × ℕ ↦ n ^ 2 < x.1 ^ 2 * x.2 ∧ x.1 ^ 2 * x.2 ≤ B)
  let value (x : ℕ × ℕ) := x.1 ^ 2 * x.2
  have hsub : I.filter (fun m ↦ z < m.minFac ∧ ¬Squarefree m) ⊆ small ∪ pairs.image value := by
    intro m hm
    obtain ⟨hmI, hmin, hsf⟩ := mem_filter.mp hm
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨p, hp, hd⟩ := hsf
    have hm0 : 0 < m := Nat.zero_lt_of_lt (mem_Ioc.mp hmI).1
    have hd' : p ^ 2 ∣ m := by simpa [pow_two] using hd
    have hpd : p ∣ m := (show p ∣ p ^ 2 by simp [pow_two]).trans hd'
    have hpz := hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hpd)
    by_cases hpm : p ≤ M
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpz, hpm⟩,
        mem_filter.mpr ⟨hmI, hd'⟩⟩)
    · obtain ⟨a, ha⟩ := hd'
      have ha0 : 0 < a := by by_contra! h; simp [show a = 0 by omega] at ha; omega
      have haB : a ≤ B := (Nat.le_of_dvd hm0 (ha ▸ dvd_mul_left ..)).trans (mem_Ioc.mp hmI).2
      have hp2 := Nat.le_of_dvd hm0 (show p ^ 2 ∣ m from ⟨a, ha⟩)
      have hmB := (mem_Ioc.mp hmI).2
      have hpn : p ≤ n := by
        by_contra! hn
        dsimp [B] at hmB
        nlinarith only [Nat.pow_le_pow_left hn 2, hmB, hp2]
      exact mem_union_right _ (mem_image.mpr ⟨(p,a), mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hpn⟩, mem_Icc.mpr ⟨ha0, haB⟩⟩,
          by simpa only [← ha] using mem_Ioc.mp hmI⟩, ha.symm⟩)
  have hsmall (d : ℕ) (hd : d ∈ D) :
      ((I.filter (d ^ 2 ∣ ·)).card : ℝ) ≤ (2 * n : ℝ) / d ^ 2 + 1 := by
    have hdpos : 0 < d := hz.trans (mem_Ioc.mp hd).1
    have e := (abs_le.mp (interval_discrepancy (n ^ 2) (2 * n) (pow_pos hdpos 2))).2
    change ((I.filter (d ^ 2 ∣ ·)).card : ℝ) - _ ≤ 1 at e
    push_cast at e
    linarith
  have hsmallcard : (small.card : ℝ) ≤ 2 * n / z + M := by
    have hu : (small.card : ℝ) ≤ ∑ d ∈ D, ((I.filter (d ^ 2 ∣ ·)).card : ℝ) := by
      exact_mod_cast (card_biUnion_le : small.card ≤ ∑ d ∈ D, (I.filter (d ^ 2 ∣ ·)).card)
    apply (hu.trans (sum_le_sum hsmall)).trans
    simp_rw [div_eq_mul_inv]
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
    have hsum := sum_inv_sq_tail (M := M) hz
    simp only [one_div] at hsum
    have hc : (D.card : ℝ) ≤ M := by dsimp [D]; exact_mod_cast (by simp : (Ioc z M).card ≤ M)
    linarith only [mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * n), hc]
  have hM : n < (M + 1) * z := by simpa [M, mul_comm] using Nat.lt_mul_div_succ n hz
  have hB : B ≤ ((M + 1) ^ 2) * z ^ 2 := by
    rw [← mul_pow]
    have hle : (n + 1) ^ 2 ≤ _ := Nat.pow_le_pow_left hM 2
    dsimp [B]
    nlinarith only [hle]
  have hpairs : pairs.card ≤ z ^ 2 := by
    apply (LegendreConjecture.large_square_pairs_card_le n M).trans
    exact Nat.div_le_of_le_mul (by simpa [B, mul_comm] using hB)
  have htotal := (card_le_card hsub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_image_le.trans hpairs) _))
  have hreal : ((I.filter (fun m ↦ z < m.minFac ∧ ¬Squarefree m)).card : ℝ) ≤
      small.card + (z : ℝ) ^ 2 := by exact_mod_cast htotal
  have hMle : (M : ℝ) * z ≤ n := by exact_mod_cast Nat.div_mul_le_self n z
  have hzn' : (z : ℝ) ^ 3 ≤ n := by exact_mod_cast hzn
  have hzr : 0 < (z : ℝ) := by exact_mod_cast hz
  have hfinal := mul_le_mul_of_nonneg_right (hreal.trans (add_le_add_left hsmallcard _)) hzr.le
  field_simp at hfinal
  exact_mod_cast (show ((I.filter (fun m ↦ z < m.minFac ∧ ¬Squarefree m)).card : ℝ) * z ≤
      4 * n by nlinarith only [hfinal, hMle, hzn'])

private def blockCut (j : ℕ) : ℕ := 2 ^ (2 ^ j : ℕ)

private theorem blockCut_succ (j : ℕ) : blockCut (j + 1) = blockCut j ^ 2 := by
  rw [blockCut, blockCut, pow_succ, pow_mul]

private theorem blockCut_two_le (j : ℕ) : 2 ≤ blockCut j := by
  unfold blockCut
  exact Nat.le_self_pow (by positivity) 2

private theorem blockCut_mono : Monotone blockCut :=
  monotone_nat_of_le_succ fun j ↦ by rw [blockCut_succ]; exact Nat.le_self_pow (by decide) _

private def cutPrimes : ℕ → Finset ℕ
  | 0 => {2}
  | j + 1 => (blockCut (j + 1)).primesLE.filter (blockCut j < ·)

private theorem cutPrimes_spec {j p : ℕ} (hp : p ∈ cutPrimes j) : p.Prime ∧ p ≤ blockCut j := by
  cases j with
  | zero =>
    have h : p = 2 := by simpa [cutPrimes] using hp
    subst p
    decide
  | succ j => exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).symm

private theorem cutPrimes_disjoint : Pairwise (fun i j ↦ Disjoint (cutPrimes i) (cutPrimes j)) := by
  suffices ∀ i j : ℕ, i < j → Disjoint (cutPrimes i) (cutPrimes j) by
    intro i j h
    cases lt_or_gt_of_ne h with
    | inl h => exact this i j h
    | inr h => exact (this j i h).symm
  intro i j hij
  cases j with
  | zero => omega
  | succ j =>
    apply disjoint_left.mpr
    intro p hpi hpj
    have hhi := (cutPrimes_spec hpi).2.trans (blockCut_mono (by omega : i ≤ j))
    exact hhi.not_gt (mem_filter.mp hpj).2

private theorem cutPrimes_cover {p : ℕ} (hp : p.Prime) (J : ℕ) (hJ : p ≤ blockCut J) :
    ∃ j ≤ J, p ∈ cutPrimes j := by
  induction J with
  | zero =>
    have h : p = 2 := by change p ≤ 2 at hJ; have := hp.two_le; omega
    exact ⟨0, le_rfl, by simp [cutPrimes, h]⟩
  | succ J ih =>
    by_cases h : p ≤ blockCut J
    · obtain ⟨j, hj, hm⟩ := ih h
      exact ⟨j, by omega, hm⟩
    · exact ⟨J + 1, le_rfl, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hJ, hp⟩, by omega⟩⟩

private theorem cutPrimes_reciprocal (j : ℕ) : (∑ p ∈ cutPrimes j, (1 : ℝ) / p) ≤ 2 := by
  cases j with
  | zero => norm_num [cutPrimes]
  | succ j =>
    apply reciprocal_mass_le_two (blockCut j) (by have := blockCut_two_le j; omega)
    intro p hp
    exact ⟨(cutPrimes_spec hp).1, (mem_filter.mp hp).2, blockCut_succ j ▸ (cutPrimes_spec hp).2⟩

private theorem reverse_order_sum (J : ℕ) :
    (∑ i : Fin (J + 1), 2 ^ (J - i.val) * (8 + 2 * i.val + 1)) +
      2 * J + 13 = 22 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_castSucc]
    have hterm (i : Fin (J + 1)) : 2 ^ (J + 1 - i.castSucc.val) *
        (8 + 2 * i.castSucc.val + 1) = 2 * (2 ^ (J - i.val) * (8 + 2 * i.val + 1)) := by
      simp only [Fin.val_castSucc]
      rw [show J + 1 - i.val = (J - i.val) + 1 by have := i.isLt; omega, pow_succ]
      ring
    rw [sum_congr rfl (fun i _ ↦ hterm i), ← mul_sum]
    simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    rw [pow_succ]
    omega

private theorem reverse_order_product_le (J : ℕ) :
    (∏ i : Fin (J + 1), blockCut (J - i.val) ^ (8 + 2 * i.val + 1)) ≤ blockCut J ^ 22 := by
  have hexp {α : Type} (T : Finset α) (f : α → ℕ) :
      (∏ i ∈ T, (2 : ℕ) ^ f i) = 2 ^ (∑ i ∈ T, f i) := by
    classical
    induction T using Finset.induction_on <;> simp_all [pow_add]
  simp only [blockCut, ← pow_mul, hexp]
  apply Nat.pow_le_pow_right (by decide)
  have := reverse_order_sum J
  omega

private theorem cutoff_cost {J n : ℕ} (h : blockCut J ^ 24 ≤ n) :
    2 * 128 ^ (J + 1) * (2 * (J + 1) + 1) *
      (∏ i : Fin (J + 1), blockCut (J - i.val) ^ (8 + 2 * i.val + 1)) < 2 * n := by
  have hwidth : 2 * (J + 1) + 1 < 2 ^ (J + 2) := by
    clear h
    induction J with
    | zero => decide
    | succ J ih => rw [show J + 1 + 2 = (J + 2) + 1 by omega, pow_succ]; omega
  have hlinear : 6 * J ≤ 2 * 2 ^ J + 4 := by
    clear h hwidth
    rcases lt_or_ge J 2 with h | h
    · interval_cases J <;> decide
    · induction J, h using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
        rw [pow_succ]
        omega
  let S := ∑ i : Fin (J + 1), 2 ^ (J - i.val) * (8 + 2 * i.val + 1)
  have hprod : (∏ i : Fin (J+1), blockCut (J-i.val) ^ (8 + 2*i.val+1)) = 2 ^ S := by
    simp only [S, blockCut, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  have hex : 7 * (J+1) + (J+2) + S ≤ 2 ^ J * 24 := by
    have := reverse_order_sum J
    dsimp [S]
    omega
  rw [hprod]
  have hpos : 0 < 2 ^ S := by positivity
  calc
    _ < 2 * 128 ^ (J+1) * 2 ^ (J+2) * 2 ^ S := by gcongr
    _ = 2 * 2 ^ (7 * (J+1) + (J+2) + S) := by
      rw [show 128 = 2 ^ 7 by decide, ← pow_mul, pow_add, pow_add]
      ring
    _ ≤ 2 * (blockCut J) ^ 24 := by
      rw [blockCut, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hex)
    _ ≤ 2 * n := Nat.mul_le_mul_left _ h

private theorem choose_cutoff {n : ℕ} (hn : 2 ^ 24 ≤ n) :
    ∃ J, blockCut J ^ 24 ≤ n ∧ n < blockCut J ^ 48 := by
  let f (j : ℕ) := blockCut j ^ 24 ≤ n
  let J := Nat.findGreatest f n
  have hJ : f J := Nat.findGreatest_spec (m := 0) (by omega) (by simpa [f, blockCut] using hn)
  have hnext : J + 1 ≤ n := by
    have h0 : J < 2 ^ J := Nat.lt_two_pow_self
    have h1 : 2 ^ J < blockCut J := Nat.lt_two_pow_self
    dsimp [f] at hJ
    have h2 := Nat.le_self_pow (by decide : 24 ≠ 0) (blockCut J)
    omega
  refine ⟨J, hJ, ?_⟩
  have hfail : ¬f (J + 1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hnext
  simpa only [f, blockCut_succ, ← pow_mul, not_le] using hfail

private theorem reversed_cuts_disjoint (J : ℕ) :
    Pairwise (fun i j : Fin (J + 1) ↦
      Disjoint (cutPrimes (J - i.val)) (cutPrimes (J - j.val))) := by
  intro i j hij
  apply cutPrimes_disjoint
  intro he
  apply hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

private theorem minFac_gt_cut_of_avoid {m J : ℕ} (hm : m ≠ 1)
    (h : ∀ i : Fin (J + 1), ∀ p ∈ cutPrimes (J - i.val), ¬p ∣ m) : blockCut J < m.minFac := by
  by_contra! hh
  obtain ⟨j, hj, hmem⟩ := cutPrimes_cover (Nat.minFac_prime hm) J hh
  let i : Fin (J + 1) := ⟨J - j, by omega⟩
  have hi : J - (i : ℕ) = j := by dsimp [i]; omega
  exact h i m.minFac (by simpa [hi] using hmem) (Nat.minFac_dvd m)

/-- Every square interval contains an integer whose least prime factor exceeds
the 48th root of the index. -/
theorem exists_minFac_pow_gt (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ n < m.minFac ^ 48 := by
  by_cases hbig : 2 ^ 24 ≤ n
  · obtain ⟨J, hJ, hJ'⟩ := choose_cutoff hbig
    let s (i : Fin (J + 1)) := cutPrimes (J - i.val)
    let z (i : Fin (J + 1)) := blockCut (J - i.val)
    obtain ⟨m, hmem, havoid⟩ := exists_avoiding_blocks (J + 1) (n ^ 2) (2 * n) s z
      (fun _ _ hp ↦ cutPrimes_spec hp) (fun i ↦ (by decide : 1 ≤ 2).trans (blockCut_two_le _))
      (reversed_cuts_disjoint J) (fun _ ↦ cutPrimes_reciprocal _) (cutoff_cost hJ)
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hmem
    have hm1 : m ≠ 1 := by nlinarith
    have hrough := minFac_gt_cut_of_avoid hm1 havoid
    exact ⟨m, hlo, by nlinarith, hJ'.trans_le (Nat.pow_le_pow_left hrough.le 48)⟩
  · let m := n ^ 2 + 1
    have hm1 : m ≠ 1 := by dsimp [m]; nlinarith
    have hmin := (Nat.minFac_prime hm1).two_le
    have hpow := Nat.pow_le_pow_left hmin 48
    have h2 : (2 : ℕ) ^ 24 ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by decide)
    exact ⟨m, by dsimp [m]; omega, by dsimp [m]; nlinarith,
      (lt_of_not_ge hbig).trans_le (h2.trans hpow)⟩

private theorem pow_length_le_prod (a : ℕ) (l : List ℕ) (h : ∀ p ∈ l, a ≤ p) :
    a ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self) (ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq)))

/-- Every prime factor in the factor list is at least the least prime factor,
including repeated prime factors. -/
theorem minFac_pow_cardFactors_le {m : ℕ} (hm : 0 < m) :
    m.minFac ^ ArithmeticFunction.cardFactors m ≤ m := by
  rw [ArithmeticFunction.cardFactors_apply]
  calc
    _ ≤ m.primeFactorsList.prod := pow_length_le_prod _ _ (fun p hp ↦
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp))
    _ = _ := Nat.prod_primeFactorsList hm.ne'

/-- A power lower bound for the least prime factor gives a uniform upper bound
on the total number of prime factors throughout the square interval. -/
theorem cardFactors_lt_of_minFac_pow {n m C : ℕ} (hm : 0 < m)
    (hupper : m < (n + 1) ^ 2) (hrough : n < m.minFac ^ C) :
    ArithmeticFunction.cardFactors m < 2 * C := by
  by_contra! h
  have hn := Nat.pow_le_pow_left hrough 2
  have hpow := Nat.pow_le_pow_right (Nat.minFac_pos m) h
  rw [Nat.mul_comm 2 C, pow_mul] at hpow
  have hl := minFac_pow_cardFactors_le hm
  exact (hn.trans (hpow.trans hl)).not_gt hupper

/-- Every open interval between consecutive positive squares contains an integer
with at most 95 prime factors, counted with multiplicity. -/
theorem exists_cardFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors m ≤ 95 := by
  obtain ⟨m, hlo, hhi, hrough⟩ := exists_minFac_pow_gt n hn
  have h := cardFactors_lt_of_minFac_pow (by omega : 0 < m) hhi hrough
  exact ⟨m, hlo, hhi, by omega⟩

private theorem density_cost_large (J : ℕ) (hJ : 8 ≤ J) :
    16 * 128 ^ (J + 1) ≤ blockCut J := by
  have he : 7 * (J + 1) + 4 ≤ 2 ^ J := by
    induction J, hJ using Nat.le_induction with
    | base => decide
    | succ J hJ ih => rw [pow_succ]; omega
  change 2 ^ 4 * (2 ^ 7 : ℕ) ^ (J + 1) ≤ 2 ^ (2 ^ J : ℕ)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The squarefree survivors in a single square interval contain at least the global
prime count through its index, up to an explicit power-saving error. -/
theorem eventually_squarefree_rough_primeCounting :
    ∀ᶠ n : ℕ in Filter.atTop,
      let C := #{m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) | Squarefree m ∧ n < m.minFac ^ 48}
      ∃ z : ℕ, n < z ^ 48 ∧ (n.primeCounting - C) * z ≤ 7 * n := by
  classical
  filter_upwards [Filter.eventually_ge_atTop (blockCut 8 ^ 48)] with n hlarge
  have hbase : 2 ^ 24 ≤ n := (Nat.pow_le_pow_left (blockCut_two_le 8) 24).trans
    ((Nat.pow_le_pow_right (by have := blockCut_two_le 8; omega)
      (by decide : 24 ≤ 48)).trans hlarge)
  obtain ⟨J, hJ, hJ'⟩ := choose_cutoff hbase
  have h8 : 8 ≤ J := by
    by_contra! hh
    have := Nat.pow_le_pow_left (blockCut_mono hh.le) 48
    omega
  let z := blockCut J
  let I := Ioc (n ^ 2) (n ^ 2 + 2 * n)
  let good := I.filter (fun m ↦ Squarefree m ∧ n < m.minFac ^ 48)
  let bad := I.filter (fun m ↦ z < m.minFac ∧ ¬Squarefree m)
  let rows (i : Fin (J+1)) := cutPrimes (J - i.val)
  let cut (i : Fin (J+1)) := blockCut (J - i.val)
  let R := ∏ i, cut i ^ (8 + 2 * i.val + 1)
  let avoided := I.filter (fun m ↦ ∀ i, ∀ p ∈ rows i, ¬p ∣ m)
  have hsub : avoided ⊆ good ∪ bad := by
    intro m hm
    obtain ⟨hmI, hav⟩ := mem_filter.mp hm
    have hm1 : m ≠ 1 := by have hl := (mem_Ioc.mp hmI).1; nlinarith
    have hrough : z < m.minFac := minFac_gt_cut_of_avoid hm1 hav
    by_cases hsf : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hmI, hsf,
        hJ'.trans_le (Nat.pow_le_pow_left hrough.le 48)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hmI, hrough, hsf⟩)
  have ha := (card_le_card hsub).trans (card_union_le ..)
  have hz : 2 ≤ z := blockCut_two_le _
  have hb : bad.card * z ≤ 4 * n := rough_nonsquarefree_count (by omega)
    ((Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 3 ≤ 24)).trans hJ)
  have hcost := density_cost_large J h8
  have h2 : 2 * (J + 1) + 1 ≤ z := by
    have hpos : 0 < 128 ^ (J + 1) := by positivity
    have hpow := Nat.pow_le_pow_left (by decide : 2 ≤ 128) (J + 1)
    have hj : J + 1 < 2 ^ (J + 1) := Nat.lt_two_pow_self
    omega
  have herr : ((2 * (J + 1) + 1) * R) * z ≤ n := calc
    _ ≤ (z * z ^ 22) * z := Nat.mul_le_mul_right z
      (Nat.mul_le_mul h2 (reverse_order_product_le J))
    _ = z ^ 24 := by ring
    _ ≤ n := hJ
  let ref := (Ioc 0 n).filter (fun m ↦ ∀ i, ∀ p ∈ rows i, ¬p ∣ m)
  have ht := card_avoiding_blocks_transfer (J + 1) (n ^ 2) 0 n rows cut
    (fun _ _ hp ↦ cutPrimes_spec hp) (fun i ↦ (by decide : 1 ≤ 2).trans (blockCut_two_le _))
    (reversed_cuts_disjoint J) (fun _ ↦ cutPrimes_reciprocal _)
  rw [zero_add] at ht
  change ref.card ≤ avoided.card + (2 * (J + 1) + 2) * R at ht
  have hsubp : n.primesLE ⊆ z.primesLE ∪ ref := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.mp hp
    by_cases hpz : p ≤ z
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hpz, hpp⟩)
    · apply mem_union_right
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, hpn⟩, ?_⟩
      intro i r hr hd
      obtain ⟨hrp, hru⟩ := cutPrimes_spec hr
      have hrp' : r = p := ((Nat.dvd_prime hpp).mp hd).resolve_left hrp.ne_one
      exact hpz (hrp' ▸ hru.trans (blockCut_mono (Nat.sub_le ..)))
  have hzc : z.primesLE.card ≤ z := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    simpa using (card_filter_le (Ioc 0 z) Nat.Prime)
  have hpc := (card_le_card hsubp).trans (card_union_le ..)
  rw [Nat.primesLE_card_eq_primeCounting] at hpc
  have he : (2 * (J + 1) + 2) * R ≤ 2 * ((2 * (J + 1) + 1) * R) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right R (by omega)
  have hsz : z ^ 2 ≤ n := (Nat.pow_le_pow_right (by omega : 0 < z)
    (by decide : 2 ≤ 24)).trans hJ
  have hbound : n.primeCounting - good.card ≤ z + bad.card + 2 * ((2 * (J + 1) + 1) * R) := by
    omega
  refine ⟨z, hJ', ?_⟩
  exact (Nat.mul_le_mul_right z hbound).trans (by nlinarith only [hsz, hb, herr])

open Filter

/-- For every fixed c < 1, each sufficiently large square interval contains more than
c n / log n distinct squarefree integers whose least prime factor exceeds the 48th root of n. -/
theorem eventually_many_squarefree_rough {c : ℝ} (hc : c < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, c * n <
      (#{m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) | Squarefree m ∧ n < m.minFac ^ 48} : ℝ) *
        Real.log n := by
  have hP := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  have hπ : Filter.Tendsto (fun n : ℕ ↦ (n.primeCounting : ℝ) * Real.log n / n)
      Filter.atTop (nhds 1) := by
    have h := hP.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, Pi.div_apply, div_div_eq_mul_div] using h
  let e : ℝ := 1 / 48
  have he : 0 < e := by norm_num [e]
  have hl := ((isLittleO_log_rpow_atTop he).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 7
  have ht : Filter.Tendsto (fun n : ℕ ↦ (n.primeCounting : ℝ) * Real.log n / n -
      7 * (Real.log n / (n : ℝ) ^ e)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def, Pi.div_apply] using hπ.sub hl
  filter_upwards [eventually_squarefree_rough_primeCounting, ht.eventually_const_lt hc,
    Filter.eventually_gt_atTop 1] with n hcomp hc' hn
  let C := #{m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) | Squarefree m ∧ n < m.minFac ^ 48}
  obtain ⟨z, hnz, hz⟩ := hcomp
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hz' : (0 : ℝ) < z := by
    exact_mod_cast (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hnz) : 0 < z)
  have hpow : (n : ℝ) ^ e ≤ z := calc
    _ ≤ ((z : ℝ) ^ (48 : ℕ)) ^ e :=
      Real.rpow_le_rpow hn'.le (by exact_mod_cast hnz.le) he.le
    _ = z := by rw [← Real.rpow_natCast, ← Real.rpow_mul hz'.le]; norm_num [e]
  have hsub : (n.primeCounting : ℝ) - C ≤ (n.primeCounting - C : ℕ) := by
    exact_mod_cast Int.le_of_sub_nonneg (by omega :
      0 ≤ ((n.primeCounting - C : ℕ) : ℤ) - ((n.primeCounting : ℤ) - C))
  have hzreal : ((n.primeCounting - C : ℕ) : ℝ) * z ≤ 7 * n := by exact_mod_cast hz
  have herr := (mul_le_mul hsub hpow (Real.rpow_nonneg hn'.le _) (Nat.cast_nonneg _)).trans hzreal
  have hpos := Real.rpow_pos_of_pos hn' e
  have hlog := Real.log_natCast_nonneg n
  have hmul := mul_le_mul_of_nonneg_right herr hlog
  change c < (n.primeCounting : ℝ) * Real.log n / n - 7 * (Real.log n / (n : ℝ) ^ e) at hc'
  have hclear := (lt_div_iff₀ hn').mp
    (show c + 7 * (Real.log n / (n : ℝ) ^ e) < n.primeCounting * Real.log n / n by linarith)
  field_simp [hpos.ne'] at hclear
  change c * n < (C : ℝ) * Real.log n
  exact (mul_lt_mul_iff_left₀ hpos).mp (by nlinarith only [hmul, hclear])

end LegendreConjecture.Brun

/-- info: 'LegendreConjecture.Brun.exists_cardFactors_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Brun.exists_cardFactors_le

/-- info: 'LegendreConjecture.Brun.eventually_squarefree_rough_primeCounting' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Brun.eventually_squarefree_rough_primeCounting

/-- info: 'LegendreConjecture.Brun.eventually_many_squarefree_rough' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Brun.eventually_many_squarefree_rough
