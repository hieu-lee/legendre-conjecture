module

public import LegendreConjecture.HyperbolaForest
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.SumTwoSquares

/-! # Primitive Fermat slices and Gaussian annuli -/

@[expose] public section

namespace LegendreConjecture.GaussianFermatGeometry

open Finset

/-- The positive offsets with primitive coordinates on the line `re = n`. -/
def FermatSlice (n : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.sqrt (2 * n))).filter fun t ↦ Nat.Coprime t n

private lemma slice_bounds {n t : ℕ} (ht : t ∈ FermatSlice n) :
    1 ≤ t ∧ t ≤ Nat.sqrt (2 * n) ∧ Nat.Coprime t n := by
  simpa only [FermatSlice, mem_filter, mem_Icc, and_assoc] using ht

/-- Every primitive Fermat-slice value is in the open Legendre interval. -/
theorem fermat_slice_mem_legendre {n t : ℕ} (ht : t ∈ FermatSlice n) :
    n ^ 2 < n ^ 2 + t ^ 2 ∧ n ^ 2 + t ^ 2 < (n + 1) ^ 2 := by
  obtain ⟨ht₀, ht₁, _⟩ := slice_bounds ht
  have h := Nat.mul_le_mul ht₁ ht₁
  have hs := Nat.sqrt_le (2 * n)
  constructor <;> nlinarith

private lemma not_dvd_coordinate {n t p : ℕ} (hcop : Nat.Coprime t n)
    (hp : p.Prime) (hd : p ∣ n ^ 2 + t ^ 2) : ¬p ∣ t := by
  intro ht
  have hn : p ∣ n ^ 2 := by
    simpa using Nat.dvd_sub hd (dvd_pow ht (by decide : 2 ≠ 0))
  have h := Nat.dvd_gcd ht (hp.dvd_of_dvd_pow hn)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ h)

/-- Every odd rational prime dividing a slice value splits in `ℤ[i]`. -/
theorem fermat_slice_odd_prime_one_mod_four {n t p : ℕ} (ht : t ∈ FermatSlice n)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hd : p ∣ n ^ 2 + t ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hzero := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hzero
  have ht₀ : (t : ZMod p) ≠ 0 :=
    fun h ↦ not_dvd_coordinate (slice_bounds ht).2.2 hp hd ((ZMod.natCast_eq_zero_iff _ _).1 h)
  have h₃ := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' ht₀ (eq_neg_of_add_eq_zero_left hzero)
  have h₂ := hp.eq_two_or_odd.resolve_left hp₂
  omega

/-- The prime `2` can occur only to the first power. -/
theorem fermat_slice_two_val_le_one {n t : ℕ} (ht : t ∈ FermatSlice n) :
    ¬4 ∣ n ^ 2 + t ^ 2 := by
  intro hd
  have h := Nat.dvd_iff_mod_eq_zero.1 hd
  have parity (a : ℕ) : a ^ 2 % 4 = a % 2 := by
    rw [Nat.pow_mod]
    have he : a % 4 % 2 = a % 2 := Nat.mod_mod_of_dvd a (by decide : 2 ∣ 4)
    have ha := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases h₄ : a % 4 <;> norm_num [h₄] at he ⊢ <;> omega
  rw [Nat.add_mod, parity, parity] at h
  have htn : 2 ∣ t.gcd n := Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.2 (by omega))
    (Nat.dvd_iff_mod_eq_zero.2 (by omega))
  have hcop := (slice_bounds ht).2.2.gcd_eq_one
  rw [hcop] at htn
  contradiction

private lemma odd_power_dvd_sub_or_add {p e : ℕ} {x y : ℤ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hx : ¬(p : ℤ) ∣ x) (h : (p : ℤ) ^ e ∣ (x - y) * (x + y)) :
    (p : ℤ) ^ e ∣ x - y ∨ (p : ℤ) ^ e ∣ x + y := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  by_cases hs : (p : ℤ) ∣ x - y
  · left
    apply hp'.pow_dvd_of_dvd_mul_right e _ h
    intro ha
    have htwo : (p : ℤ) ∣ 2 * x := by
      convert Int.dvd_add hs ha using 1
      ring
    rcases hp'.dvd_or_dvd htwo with hd | hd
    · exfalso
      have hp₀ := hp.two_le
      have hnat : p ∣ 2 := Int.natCast_dvd_natCast.1 (by exact_mod_cast hd)
      have := Nat.le_of_dvd (by decide : 0 < 2) hnat
      omega
    · exact hx hd
  · exact Or.inr (hp'.pow_dvd_of_dvd_mul_left e hs h)

/-- A common odd prime power divides one of the two linear factors of the square difference. -/
theorem fermat_slice_shared_prime_power {n t u p e : ℕ}
    (ht : t ∈ FermatSlice n) (hu : u ∈ FermatSlice n) (htu : t ≠ u)
    (hp : p.Prime) (hp₂ : p ≠ 2) (he : 0 < e)
    (hd₁ : p ^ e ∣ n ^ 2 + t ^ 2) (hd₂ : p ^ e ∣ n ^ 2 + u ^ 2) :
    ((p : ℤ) ^ e ∣ (t : ℤ) - u ∨ (p : ℤ) ^ e ∣ (t : ℤ) + u) ∧
      p ^ e ≤ t + u ∧ t + u ≤ 2 * Nat.sqrt (2 * n) - 1 := by
  obtain ⟨ht₀, ht₁, htc⟩ := slice_bounds ht
  obtain ⟨hu₀, hu₁, _⟩ := slice_bounds hu
  have hx : ¬(p : ℤ) ∣ (t : ℤ) := fun h ↦
    not_dvd_coordinate htc hp (dvd_trans (by simpa using Nat.pow_dvd_pow p (show 1 ≤ e by omega))
      hd₁) (Int.natCast_dvd_natCast.1 h)
  have hd₁' : (p : ℤ) ^ e ∣ (n : ℤ) ^ 2 + (t : ℤ) ^ 2 := by exact_mod_cast hd₁
  have hd₂' : (p : ℤ) ^ e ∣ (n : ℤ) ^ 2 + (u : ℤ) ^ 2 := by exact_mod_cast hd₂
  have hmul : (p : ℤ) ^ e ∣ ((t : ℤ) - u) * ((t : ℤ) + u) := by
    convert Int.dvd_sub hd₁' hd₂' using 1
    ring
  have h := odd_power_dvd_sub_or_add hp hp₂ hx hmul
  refine ⟨h, ?_, by omega⟩
  have hle : (p : ℤ) ^ e ≤ (t : ℤ) + u := by
    rcases h with hd | hd
    · rcases lt_or_gt_of_ne htu with hlt | hgt
      · have hd' : (p : ℤ) ^ e ∣ (u : ℤ) - t := by
          rw [← neg_sub]; exact dvd_neg.mpr hd
        have := Int.le_of_dvd (by omega) hd'
        omega
      · have := Int.le_of_dvd (by omega) hd
        omega
    · exact Int.le_of_dvd (by omega) hd
  exact_mod_cast hle

/-- A prime at or above the integral cutoff divides at most one slice value, to order at most 3. -/
theorem fermat_slice_private_prime_unique {n t p : ℕ} (ht : t ∈ FermatSlice n)
    (hp : p.Prime) (hcut : 2 * Nat.sqrt (2 * n) ≤ p) (hd : p ∣ n ^ 2 + t ^ 2) :
    (∀ u ∈ FermatSlice n, p ∣ n ^ 2 + u ^ 2 → u = t) ∧ ¬p ^ 4 ∣ n ^ 2 + t ^ 2 := by
  obtain ⟨ht₀, ht₁, _⟩ := slice_bounds ht
  have hn : 1 ≤ n := by
    by_contra! h
    interval_cases n
    simp at ht₁
    omega
  have hT : 1 ≤ Nat.sqrt (2 * n) := by omega
  constructor
  · intro u hu hdu
    by_contra hne
    by_cases htwo : p = 2
    · have hu₀ := (slice_bounds hu).1
      have hu₁ := (slice_bounds hu).2.1
      omega
    · have h := fermat_slice_shared_prime_power ht hu (Ne.symm hne) hp htwo
        (e := 1) (by decide) (by simpa using hd) (by simpa using hdu)
      simp only [pow_one] at h
      omega
  · intro hpow
    have hq := Nat.le_of_dvd (fermat_slice_mem_legendre ht).1.bot_lt hpow
    have hsq := Nat.lt_succ_sqrt' (2 * n)
    have hbound : 2 * n < p ^ 2 := by
      have h := Nat.pow_le_pow_left (show Nat.sqrt (2 * n) + 1 ≤ p by omega) 2
      exact hsq.trans_le h
    have h₂ : (2 * n + 1) ^ 2 ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left hbound 2
    nlinarith [(fermat_slice_mem_legendre ht).2]

/-- When any root exists modulo an odd prime power, every other root is its positive or negative. -/
theorem fermat_slice_hensel_two_roots {n p e : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hn : ¬p ∣ n) (he : 0 < e) {x y : ZMod (p ^ e)}
    (hx : x ^ 2 + (n : ZMod (p ^ e)) ^ 2 = 0)
    (hy : y ^ 2 + (n : ZMod (p ^ e)) ^ 2 = 0) : y = x ∨ y = -x := by
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let a : ℤ := x.val
  let b : ℤ := y.val
  have ha : (a : ZMod (p ^ e)) = x := by simp [a, ZMod.natCast_val]
  have hb : (b : ZMod (p ^ e)) = y := by simp [b, ZMod.natCast_val]
  have hd₁ : ((p ^ e : ℕ) : ℤ) ∣ a ^ 2 + (n : ℤ) ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    simpa only [ha] using hx
  have hd₂ : ((p ^ e : ℕ) : ℤ) ∣ b ^ 2 + (n : ℤ) ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    simpa only [hb] using hy
  push_cast at hd₁ hd₂
  have hpa : ¬(p : ℤ) ∣ a := by
    intro h
    have hpow : (p : ℤ) ∣ (p : ℤ) ^ e := by simpa using pow_dvd_pow (p : ℤ) (show 1 ≤ e by omega)
    have hd := Int.dvd_sub (dvd_trans hpow hd₁) (dvd_pow h (by decide : 2 ≠ 0))
    apply hn
    have hn' : (p : ℤ) ∣ (n : ℤ) ^ 2 := by simpa using hd
    exact Int.natCast_dvd_natCast.1 (Int.Prime.dvd_pow' hp hn')
  have hmul : (p : ℤ) ^ e ∣ (a - b) * (a + b) := by
    convert Int.dvd_sub hd₁ hd₂ using 1
    ring
  rcases odd_power_dvd_sub_or_add hp hp₂ hpa hmul with h | h
  · have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) (p ^ e)).2 (by exact_mod_cast h)
    push_cast [ha, hb] at hh
    exact Or.inl (sub_eq_zero.mp hh).symm
  · have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) (p ^ e)).2 (by exact_mod_cast h)
    push_cast [ha, hb] at hh
    exact Or.inr (eq_neg_of_add_eq_zero_right hh)

/-- The product of all primitive Fermat-slice values. -/
def FermatProduct (n : ℕ) : ℕ := ∏ t ∈ FermatSlice n, (n ^ 2 + t ^ 2)

/-- The prime divisors at or above the integral cutoff. -/
def PrivatePrimes (n : ℕ) : Finset ℕ :=
  (FermatProduct n).primeFactors.filter fun p ↦ 2 * Nat.sqrt (2 * n) ≤ p

/-- The offsets for which at least one of the cutoff primes occurs. -/
def PrivateTerms (n : ℕ) : Finset ℕ :=
  (FermatSlice n).filter fun t ↦ ¬ ∀ p ∈ PrivatePrimes n, ¬p ∣ n ^ 2 + t ^ 2

/-- The valuation-weighted logarithmic mass above the cutoff, including its endpoint. -/
noncomputable def PrivateMass (n : ℕ) : ℝ :=
  ∑ p ∈ PrivatePrimes n, ((FermatProduct n).factorization p : ℝ) * Real.log (p : ℝ)

/-- The split-prime Chebyshev function, evaluated at an integer. -/
noncomputable def SplitTheta (x : ℕ) : ℝ :=
  ∑ p ∈ (range (x + 1)).filter (fun p ↦ p.Prime ∧ p % 4 = 1), Real.log (p : ℝ)

private lemma sum_split_valuation_le_log (P : Finset ℕ) (m : ℕ) :
    ∑ p ∈ P, (m.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc
    _ = ∑ p ∈ P ∩ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      apply sum_subset inter_subset_left
      intro p hp hnot
      have hn : p ∉ m.primeFactors := fun hm ↦ hnot (mem_inter.2 ⟨hp, hm⟩)
      have hz := Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
      simp [hz]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right fun p hp _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        exact_mod_cast (Nat.mem_primeFactors.1 hp).1.one_le))

private lemma private_column {n p : ℕ} (hp : p ∈ PrivatePrimes n) :
    ∃ t ∈ FermatSlice n, p ∣ n ^ 2 + t ^ 2 ∧
      (FermatProduct n).factorization p = (n ^ 2 + t ^ 2).factorization p := by
  obtain ⟨hpF, hcut⟩ := mem_filter.1 hp
  obtain ⟨hpp, hpd, hF⟩ := Nat.mem_primeFactors.1 hpF
  have hm (t : ℕ) (ht : t ∈ FermatSlice n) := (fermat_slice_mem_legendre ht).1.bot_lt.ne'
  have heq : (FermatProduct n).factorization p = ∑ t ∈ FermatSlice n,
      (n ^ 2 + t ^ 2).factorization p := by
    simp [FermatProduct, Nat.factorization_prod hm, Finsupp.finsetSum_apply]
  have hpos : 1 ≤ (FermatProduct n).factorization p :=
    (hpp.pow_dvd_iff_le_factorization hF).1 (by simpa using hpd)
  have ht : ∃ t ∈ FermatSlice n, p ∣ n ^ 2 + t ^ 2 := by
    by_contra! h
    rw [heq, sum_eq_zero fun t ht ↦ Nat.factorization_eq_zero_of_not_dvd (h t ht)] at hpos
    omega
  obtain ⟨t, ht, htd⟩ := ht
  refine ⟨t, ht, htd, ?_⟩
  rw [heq]
  refine sum_eq_single_of_mem t ht fun u hu hne ↦ ?_
  exact Nat.factorization_eq_zero_of_not_dvd fun hud ↦
    hne ((fermat_slice_private_prime_unique ht hpp hcut htd).1 u hu hud)

/-- The two counting lower bounds and split-prime Chebyshev upper bound for the private mass. -/
theorem fermat_slice_private_prime_mass_bounds {n : ℕ} (hn : 1 ≤ n) :
    let L := Real.log ((n ^ 2 + 2 * n : ℕ) : ℝ)
    let P := (FermatProduct n).primeFactors.sup id
    PrivateMass n / L ≤ ((PrivatePrimes n).card : ℝ) ∧
      PrivateMass n / L ≤ ((PrivateTerms n).card : ℝ) ∧
      (2 ≤ n → PrivateMass n ≤ 3 * SplitTheta P) := by
  dsimp only
  let L := Real.log ((n ^ 2 + 2 * n : ℕ) : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n ^ 2 + 2 * n by nlinarith))
  have hlog (t : ℕ) (ht : t ∈ FermatSlice n) : Real.log ((n ^ 2 + t ^ 2 : ℕ) : ℝ) ≤ L := by
    have hb := (fermat_slice_mem_legendre ht)
    apply Real.log_le_log (by exact_mod_cast hb.1.bot_lt)
    exact_mod_cast (show n ^ 2 + t ^ 2 ≤ n ^ 2 + 2 * n by nlinarith)
  have hP (p : ℕ) (hp : p ∈ PrivatePrimes n) : 0 < p :=
    (Nat.mem_primeFactors.1 (mem_filter.1 hp).1).1.pos
  have hmass : PrivateMass n = ∑ t ∈ FermatSlice n, ∑ p ∈ PrivatePrimes n,
      ((n ^ 2 + t ^ 2).factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [PrivateMass, sum_comm]
    apply sum_congr rfl
    intro p _
    rw [FermatProduct, Nat.factorization_prod (fun t ht ↦
      (fermat_slice_mem_legendre ht).1.bot_lt.ne'), Finsupp.finsetSum_apply, Nat.cast_sum, sum_mul]
  constructor
  · apply (div_le_iff₀ hL).2
    rw [PrivateMass, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨t, ht, _, heq⟩ := private_column hp
    rw [heq]
    have nonneg (b : ℕ) (hb : b ∈ PrivatePrimes n) :
        0 ≤ ((n ^ 2 + t ^ 2).factorization b : ℝ) * Real.log (b : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hP b hb))
    exact (single_le_sum nonneg hp).trans
      ((sum_split_valuation_le_log (PrivatePrimes n) _).trans (hlog t ht))
  constructor
  · apply (div_le_iff₀ hL).2
    rw [hmass, ← nsmul_eq_mul, ← sum_const]
    rw [← sum_subset (s₁ := PrivateTerms n) (filter_subset _ _) (fun t ht hnot ↦ ?_)]
    · apply sum_le_sum
      intro t ht
      exact (sum_split_valuation_le_log (PrivatePrimes n) _).trans (hlog t (mem_filter.1 ht).1)
    · apply sum_eq_zero
      intro p hp
      have hnd : ¬p ∣ n ^ 2 + t ^ 2 := by
        intro h
        apply hnot
        exact mem_filter.2 ⟨ht, fun hnone ↦ hnone p hp h⟩
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  · intro hn₂
    have hcut : 2 ≤ Nat.sqrt (2 * n) := Nat.le_sqrt.2 (by omega)
    rw [PrivateMass, SplitTheta, mul_sum]
    refine le_trans (sum_le_sum (g := fun p : ℕ ↦ 3 * Real.log (p : ℝ)) ?_)
      (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro p hp
      obtain ⟨hpF, hpc⟩ := mem_filter.1 hp
      obtain ⟨hpp, _, _⟩ := Nat.mem_primeFactors.1 hpF
      obtain ⟨t, ht, htd, heq⟩ := private_column hp
      rw [heq]
      have hE := (fermat_slice_private_prime_unique ht hpp hpc htd).2
      have hE' : (n ^ 2 + t ^ 2).factorization p ≤ 3 := by
        by_contra! hh
        have hne := (fermat_slice_mem_legendre ht).1.bot_lt.ne'
        exact hE ((hpp.pow_dvd_iff_le_factorization hne).2 hh)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE')
        (Real.log_nonneg (by exact_mod_cast hpp.one_le))
    · intro p hp
      obtain ⟨hpF, hpc⟩ := mem_filter.1 hp
      obtain ⟨hpp, _, _⟩ := Nat.mem_primeFactors.1 hpF
      obtain ⟨t, ht, htd, _⟩ := private_column hp
      exact mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hpF)), hpp,
        fermat_slice_odd_prime_one_mod_four ht hpp (by omega) htd⟩
    · intro p hp _
      exact mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast (mem_filter.1 hp).2.1.one_le))

/-- The nonnegative rational norm of a Gaussian integer. -/
def gaussianNorm (z : GaussianInt) : ℕ := z.norm.natAbs

private lemma gaussianNorm_mul (z w : GaussianInt) :
    gaussianNorm (z * w) = gaussianNorm z * gaussianNorm w := by
  simp [gaussianNorm, Zsqrtd.norm_mul, Int.natAbs_mul]

private lemma gaussianNorm_pair (a b : ℤ) :
    gaussianNorm (⟨a, b⟩ : GaussianInt) = a.natAbs ^ 2 + b.natAbs ^ 2 := by
  simp [gaussianNorm, GaussianInt.natAbs_norm_eq, pow_two]

/-- The open unit-width radial annulus, expressed in terms of squared radii. -/
def InAnnulus (n : ℕ) (z : GaussianInt) : Prop :=
  n ^ 2 < gaussianNorm z ∧ gaussianNorm z < (n + 1) ^ 2

/-- A fixed Gaussian divisor has at least two distinct norms in the annulus. -/
def TwoNorms (n : ℕ) (g : GaussianInt) : Prop :=
  ∃ z w : GaussianInt, InAnnulus n z ∧ InAnnulus n w ∧ g ∣ z ∧ g ∣ w ∧
    gaussianNorm z ≠ gaussianNorm w

private lemma two_norms_sorted {n : ℕ} {g : GaussianInt} (h : TwoNorms n g) :
    ∃ x y : GaussianInt, InAnnulus n (g * x) ∧ InAnnulus n (g * y) ∧
      gaussianNorm x < gaussianNorm y := by
  obtain ⟨_, _, hz, hw, ⟨x, rfl⟩, ⟨y, rfl⟩, hne⟩ := h
  rw [gaussianNorm_mul, gaussianNorm_mul] at hne
  have h' : gaussianNorm x ≠ gaussianNorm y := fun he ↦ hne (by rw [he])
  rcases lt_or_gt_of_ne h' with hlt | hlt
  · exact ⟨x, y, hz, hw, hlt⟩
  · exact ⟨y, x, hw, hz, hlt⟩

/-- Distinct norms in a Gaussian divisor fiber force a gap below `2 * n`. -/
theorem gaussian_annulus_norm_fiber_gap {n : ℕ} {g : GaussianInt}
    (h : TwoNorms n g) :
    gaussianNorm g < 2 * n ∧
      2 * n ≤ (2 * n - gaussianNorm g) ^ 2 + 5 * (2 * n - gaussianNorm g) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := two_norms_sorted h
  let q := gaussianNorm g
  let a := gaussianNorm x
  let b := gaussianNorm y
  have ha : n ^ 2 < q * a := by simpa only [gaussianNorm_mul] using hx.1
  have hb : q * b < (n + 1) ^ 2 := by simpa only [gaussianNorm_mul] using hy.2
  have hm : q * (a + 1) ≤ q * b := Nat.mul_le_mul_left q hxy
  have hu : q * a + q ≤ n ^ 2 + 2 * n := by nlinarith
  have hq : q < 2 * n := by omega
  refine ⟨hq, ?_⟩
  let c := 2 * n - q
  let r := q * a - n ^ 2
  have hc : q + c = 2 * n := by dsimp [c]; omega
  have hr : n ^ 2 + r = q * a := by dsimp [r]; omega
  have hr₀ : 0 < r := by dsimp [r]; omega
  have hr₁ : r ≤ c := by dsimp [r, c]; omega
  have hd : (q : ℤ) ∣ (c : ℤ) ^ 2 + 4 * (r : ℤ) := by
    refine ⟨4 * (a : ℤ) - q - 2 * (c : ℤ), ?_⟩
    zify at hc hr
    linear_combination 4 * hr + ((q : ℤ) + c + 2 * (n : ℤ)) * hc
  have hle : (q : ℤ) ≤ (c : ℤ) ^ 2 + 4 * (r : ℤ) :=
    Int.le_of_dvd (by exact_mod_cast (show 0 < c ^ 2 + 4 * r by omega)) hd
  have hle' : q ≤ c ^ 2 + 4 * r := by exact_mod_cast hle
  change 2 * n ≤ c ^ 2 + 5 * c
  omega

/-- In the range `n < N(g) < 2*n`, only the first two eligible coefficients can occur. -/
theorem gaussian_annulus_norm_fiber_decision {n : ℕ} {g : GaussianInt}
    (hlo : n < gaussianNorm g) (hhi : gaussianNorm g < 2 * n) :
    let q := gaussianNorm g
    let a := n ^ 2 / q + 1
    TwoNorms n g ↔ (a + 1) * q ≤ n ^ 2 + 2 * n ∧
      (∃ x : GaussianInt, gaussianNorm x = a) ∧ (∃ y : GaussianInt, gaussianNorm y = a + 1) := by
  dsimp only
  let q := gaussianNorm g
  let a := n ^ 2 / q + 1
  change TwoNorms n g ↔ (a + 1) * q ≤ n ^ 2 + 2 * n ∧
      (∃ x : GaussianInt, gaussianNorm x = a) ∧ (∃ y : GaussianInt, gaussianNorm y = a + 1)
  have hq : 0 < q := hlo.bot_lt
  have ha : n ^ 2 < a * q := (Nat.div_lt_iff_lt_mul hq).1 (by dsimp [a]; omega)
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hxy⟩ := two_norms_sorted h
    have hx' : n ^ 2 < gaussianNorm x * q := by
      rw [mul_comm]
      simpa only [gaussianNorm_mul] using hx.1
    have hy' : gaussianNorm y * q < (n + 1) ^ 2 := by
      rw [mul_comm]
      simpa only [gaussianNorm_mul] using hy.2
    have hxa : a ≤ gaussianNorm x := (Nat.div_lt_iff_lt_mul hq).2 hx'
    have hyb : gaussianNorm y ≤ a + 1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_right q h
      change n < q at hlo
      nlinarith
    have heq₁ : gaussianNorm x = a := by omega
    have heq₂ : gaussianNorm y = a + 1 := by omega
    exact ⟨by rw [heq₂] at hy'; nlinarith, ⟨x, heq₁⟩, ⟨y, heq₂⟩⟩
  · rintro ⟨hb, ⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨g * x, g * y, ?_, ?_, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
    · unfold InAnnulus
      rw [gaussianNorm_mul, hx]
      change n ^ 2 < q * a ∧ q * a < (n + 1) ^ 2
      constructor <;> nlinarith
    · unfold InAnnulus
      rw [gaussianNorm_mul, hy]
      change n ^ 2 < q * (a + 1) ∧ q * (a + 1) < (n + 1) ^ 2
      constructor <;> nlinarith
    · rw [gaussianNorm_mul, gaussianNorm_mul, hx, hy]
      change q * a ≠ q * (a + 1)
      nlinarith

/-- The Pell sequence generated by multiplication by `3 + 2√2`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | j + 1 => let (s, u) := pellPair j; (3 * s + 4 * u, 2 * s + 3 * u)

private lemma pell_invariant (j : ℕ) : (pellPair j).1 ^ 2 + 2 = 2 * (pellPair j).2 ^ 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    simp only [pellPair]
    linear_combination ih

private lemma pell_second_pos (j : ℕ) : 1 ≤ (pellPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih => simp only [pellPair]; omega

/-- Every positive Pell index gives two norms at the leading-order gap. -/
theorem gaussian_annulus_pell_sharpness (j : ℕ) (hj : 1 ≤ j) :
    let (s, u) := pellPair j
    let c := 2 * s - 1
    let g : GaussianInt := ⟨(c : ℤ), 2⟩
    let q := c ^ 2 + 4
    let n := (q + c) / 2
    let z := g * (⟨(s : ℤ), 1⟩ : GaussianInt)
    let w := g * (⟨(u : ℤ), (u : ℤ)⟩ : GaussianInt)
    gaussianNorm g = q ∧ 2 * n = q + c ∧ InAnnulus n z ∧ InAnnulus n w ∧
      gaussianNorm z = n ^ 2 + 1 ∧ gaussianNorm w = n ^ 2 + 1 + q := by
  let s := (pellPair j).1
  let u := (pellPair j).2
  let c := 2 * s - 1
  let q := c ^ 2 + 4
  let n := (q + c) / 2
  let g : GaussianInt := ⟨(c : ℤ), 2⟩
  let z := g * (⟨(s : ℤ), 1⟩ : GaussianInt)
  let w := g * (⟨(u : ℤ), (u : ℤ)⟩ : GaussianInt)
  change gaussianNorm g = q ∧ 2 * n = q + c ∧ InAnnulus n z ∧ InAnnulus n w ∧
    gaussianNorm z = n ^ 2 + 1 ∧ gaussianNorm w = n ^ 2 + 1 + q
  have hp : s ^ 2 + 2 = 2 * u ^ 2 := pell_invariant j
  have hs : 4 ≤ s := by
    cases j with
    | zero => omega
    | succ k =>
      have := pell_second_pos k
      dsimp [s, pellPair]
      omega
  have hc : c + 1 = 2 * s := by dsimp [c]; omega
  have hc' : 1 ≤ c := by omega
  have hsum : q + c = 2 * (c * s + 2) := by dsimp [q]; nlinarith [congrArg (c * ·) hc]
  have hn : n = c * s + 2 := by simp [n, hsum]
  have hgn : gaussianNorm g = q := by simp [g, q, gaussianNorm_pair]
  have hzn : gaussianNorm z = q * (s ^ 2 + 1) := by
    simp [z, gaussianNorm_mul, hgn, gaussianNorm_pair]
  have hwn : gaussianNorm w = q * (2 * u ^ 2) := by
    simp [w, gaussianNorm_mul, hgn, gaussianNorm_pair, two_mul]
  have heq : q * (s ^ 2 + 1) = n ^ 2 + 1 := by
    rw [hn]
    dsimp [q]
    zify at hc ⊢
    linear_combination ((c : ℤ) - 2 * s - 1) * hc
  have h2n : 2 * n = q + c := by rw [hn, hsum]
  have heq' : q * (2 * u ^ 2) = n ^ 2 + 1 + q := by rw [← hp, ← heq]; ring
  refine ⟨hgn, h2n, ?_, ?_, hzn.trans heq, hwn.trans heq'⟩
  · unfold InAnnulus
    rw [hzn, heq]
    constructor <;> nlinarith
  · unfold InAnnulus
    rw [hwn, heq']
    constructor <;> nlinarith

private lemma unit_coordinates {u : GaussianInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, -1⟩ := by
  obtain ⟨a, b⟩ := u
  have h := Zsqrtd.norm_eq_one_iff.2 hu
  change gaussianNorm (⟨a, b⟩ : GaussianInt) = 1 at h
  rw [gaussianNorm_pair] at h
  have ha : a.natAbs ≤ 1 := by nlinarith
  have hb : b.natAbs ≤ 1 := by nlinarith
  have al : -1 ≤ a := by omega
  have au : a ≤ 1 := by omega
  have bl : -1 ≤ b := by omega
  have bu : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at h <;> simp

private lemma associated_iff_rotations (z w : GaussianInt) :
    Associated z w ↔ w = z * ⟨1, 0⟩ ∨ w = z * ⟨0, 1⟩ ∨
      w = z * ⟨-1, 0⟩ ∨ w = z * ⟨0, -1⟩ := by
  constructor
  · rintro ⟨u, hu⟩
    rcases unit_coordinates u.isUnit with h | h | h | h <;> simp [← hu, h]
  · intro h
    have rotate (r : GaussianInt) (hr : gaussianNorm r = 1) (hw : w = z * r) :
        Associated z w := by
      obtain ⟨u, hu⟩ := Zsqrtd.norm_eq_one_iff.1 hr
      exact ⟨u, by rw [hu, hw]⟩
    rcases h with h | h | h | h
    · exact rotate _ (by decide) h
    · exact rotate _ (by decide) h
    · exact rotate _ (by decide) h
    · exact rotate _ (by decide) h

private instance (z w : GaussianInt) : Decidable (Associated z w) :=
  decidable_of_iff _ (associated_iff_rotations z w).symm

private instance (n : ℕ) (z : GaussianInt) : Decidable (InAnnulus n z) := by
  unfold InAnnulus
  infer_instance

private lemma norm_associated {z w : GaussianInt} (h : Associated z w) :
    gaussianNorm z = gaussianNorm w := by
  obtain ⟨u, hu⟩ := h
  have hU : gaussianNorm (u : GaussianInt) = 1 := Zsqrtd.norm_eq_one_iff.2 u.isUnit
  simp [← hu, gaussianNorm_mul, hU]

/-- The annulus is multiplicatively Sidon modulo the four Gaussian units. -/
def GaussianSidon (n : ℕ) : Prop :=
  ∀ z₁ z₂ w₁ w₂ : GaussianInt, InAnnulus n z₁ → InAnnulus n z₂ → InAnnulus n w₁ →
    InAnnulus n w₂ → Associated (z₁ * z₂) (w₁ * w₂) →
    (Associated z₁ w₁ ∧ Associated z₂ w₂) ∨ (Associated z₁ w₂ ∧ Associated z₂ w₁)

private def positiveReps (n : ℕ) : Finset GaussianInt :=
  (((Icc 1 n) ×ˢ (Icc 1 n)).image fun (a, b) ↦ (⟨(a : ℤ), (b : ℤ)⟩ : GaussianInt)).filter
    (InAnnulus n)

private lemma positiveRep_exists {n : ℕ} {z : GaussianInt} (hz : InAnnulus n z) :
    ∃ w ∈ positiveReps n, Associated z w := by
  have memb (w : GaussianInt) (h : Associated z w) (ha : 0 < w.re) (hb : 0 < w.im) :
      ∃ w ∈ positiveReps n, Associated z w := by
    have hw : InAnnulus n w := by simpa [InAnnulus, ← norm_associated h] using hz
    obtain ⟨a, b⟩ := w
    change 0 < a at ha
    change 0 < b at hb
    have hupper := hw.2
    rw [gaussianNorm_pair] at hupper
    have ha' : a.natAbs ≤ n := by
      by_contra! h
      have := Nat.pow_le_pow_left (show n + 1 ≤ a.natAbs by omega) 2
      omega
    have hb' : b.natAbs ≤ n := by
      by_contra! h
      have := Nat.pow_le_pow_left (show n + 1 ≤ b.natAbs by omega) 2
      omega
    refine ⟨⟨a, b⟩, mem_filter.2 ⟨mem_image.2 ⟨(a.natAbs, b.natAbs), ?_, ?_⟩, hw⟩, h⟩
    · exact mem_product.2 ⟨mem_Icc.2 ⟨by omega, ha'⟩,
        mem_Icc.2 ⟨by omega, hb'⟩⟩
    · simp [Int.natAbs_of_nonneg ha.le, Int.natAbs_of_nonneg hb.le]
  obtain ⟨a, b⟩ := z
  have hz' := hz
  unfold InAnnulus at hz'
  rw [gaussianNorm_pair] at hz'
  have both_nonzero (x y : ℤ) (h : n ^ 2 < x.natAbs ^ 2 + y.natAbs ^ 2 ∧
      x.natAbs ^ 2 + y.natAbs ^ 2 < (n + 1) ^ 2) : x ≠ 0 := by
    rintro rfl
    simp only [Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
    have ht := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).1 h.1
    have hu := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).1 h.2
    omega
  have ha := both_nonzero a b hz'
  have hb := both_nonzero b a (by simpa only [add_comm] using hz')
  rcases lt_or_gt_of_ne ha with hal | hal <;> rcases lt_or_gt_of_ne hb with hbl | hbl
  · apply memb (⟨a, b⟩ * ⟨-1, 0⟩) ((associated_iff_rotations _ _).2 (Or.inr (Or.inr (Or.inl rfl))))
    · change 0 < a * -1 + -1 * b * 0
      omega
    · change 0 < a * 0 + b * -1
      omega
  · apply memb (⟨a, b⟩ * ⟨0, -1⟩) ((associated_iff_rotations _ _).2 (Or.inr (Or.inr (Or.inr rfl))))
    · change 0 < a * 0 + -1 * b * -1
      omega
    · change 0 < a * -1 + b * 0
      omega
  · apply memb (⟨a, b⟩ * ⟨0, 1⟩) ((associated_iff_rotations _ _).2 (Or.inr (Or.inl rfl)))
    · change 0 < a * 0 + -1 * b * 1
      omega
    · change 0 < a * 1 + b * 0
      omega
  · exact memb _ (Associated.refl _) hal hbl

private def FiniteSidon (n : ℕ) : Prop :=
  ∀ z₁ ∈ positiveReps n, ∀ z₂ ∈ positiveReps n, ∀ w₁ ∈ positiveReps n, ∀ w₂ ∈ positiveReps n,
    Associated (z₁ * z₂) (w₁ * w₂) →
    (Associated z₁ w₁ ∧ Associated z₂ w₂) ∨ (Associated z₁ w₂ ∧ Associated z₂ w₁)

private instance (n : ℕ) : Decidable (FiniteSidon n) := by
  unfold FiniteSidon
  infer_instance

private lemma sidon_of_finite {n : ℕ} (h : FiniteSidon n) : GaussianSidon n := by
  intro z₁ z₂ w₁ w₂ hz₁ hz₂ hw₁ hw₂ hp
  obtain ⟨a, ha, hza⟩ := positiveRep_exists hz₁
  obtain ⟨b, hb, hzb⟩ := positiveRep_exists hz₂
  obtain ⟨c, hc, hwc⟩ := positiveRep_exists hw₁
  obtain ⟨d, hd, hwd⟩ := positiveRep_exists hw₂
  have habcd := (hza.mul_mul hzb).symm.trans (hp.trans (hwc.mul_mul hwd))
  rcases h a ha b hb c hc d hd habcd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hza.trans (h₁.trans hwc.symm), hzb.trans (h₂.trans hwd.symm)⟩
  · exact Or.inr ⟨hza.trans (h₁.trans hwd.symm), hzb.trans (h₂.trans hwc.symm)⟩

private def SidonCounterexample (n : ℕ) (z₁ z₂ w₁ w₂ : GaussianInt) : Prop :=
  InAnnulus n z₁ ∧ InAnnulus n z₂ ∧ InAnnulus n w₁ ∧ InAnnulus n w₂ ∧
  Associated (z₁ * z₂) (w₁ * w₂) ∧
  ¬((Associated z₁ w₁ ∧ Associated z₂ w₂) ∨ (Associated z₁ w₂ ∧ Associated z₂ w₁))

private instance (n : ℕ) (z₁ z₂ w₁ w₂ : GaussianInt) :
    Decidable (SidonCounterexample n z₁ z₂ w₁ w₂) := by
  unfold SidonCounterexample
  infer_instance

private lemma not_sidon_of_counterexample {n : ℕ} {z₁ z₂ w₁ w₂ : GaussianInt}
    (h : SidonCounterexample n z₁ z₂ w₁ w₂) : ¬GaussianSidon n := by
  obtain ⟨ha, hb, hc, hd, hp, hn⟩ := h
  exact fun hs ↦ hn (hs _ _ _ _ ha hb hc hd hp)

private lemma not_sidon_of_scaled_twentyfive {n : ℕ} {h : GaussianInt}
    (hlo : n ^ 2 < 25 * gaussianNorm h) (hhi : 25 * gaussianNorm h < (n + 1) ^ 2) :
    ¬GaussianSidon n := by
  let a : GaussianInt := ⟨3, 4⟩
  let b : GaussianInt := ⟨3, -4⟩
  let d : GaussianInt := ⟨5, 0⟩
  have ha : gaussianNorm a = 25 := by decide
  have hb : gaussianNorm b = 25 := by decide
  have hd : gaussianNorm d = 25 := by decide
  have hab : a * b = d * d := by decide
  have had : ¬Associated a d := by decide
  have hh : h ≠ 0 := by
    intro hz
    rw [hz] at hlo
    change n ^ 2 < 25 * 0 at hlo
    omega
  apply not_sidon_of_counterexample (z₁ := a * h) (z₂ := b * h) (w₁ := d * h) (w₂ := d * h)
  have hann (x : GaussianInt) (hx : gaussianNorm x = 25) : InAnnulus n (x * h) := by
    simpa only [InAnnulus, gaussianNorm_mul, hx] using And.intro hlo hhi
  refine ⟨hann a ha, hann b hb, hann d hd, hann d hd, ?_, ?_⟩
  · apply Associated.of_eq
    calc (a * h) * (b * h) = (a * b) * (h * h) := by ac_rfl
      _ = (d * d) * (h * h) := by rw [hab]
      _ = (d * h) * (d * h) := by ac_rfl
  · rintro (hc | hc) <;> exact had (Associated.of_mul_right hc.1 (Associated.refl h) hh)

private lemma not_sidon_large {n : ℕ} (hn : 72 ≤ n) : ¬GaussianSidon n := by
  have ineq (t : ℕ) (ht : 1 ≤ t) (htu : t ≤ 12) :
      n ^ 2 < n ^ 2 + t ^ 2 ∧ n ^ 2 + t ^ 2 < (n + 1) ^ 2 := by
    have := Nat.pow_le_pow_left htu 2
    constructor <;> nlinarith
  by_cases hn₅ : 5 ∣ n
  · obtain ⟨k, hk⟩ := hn₅
    let h : GaussianInt := ⟨(k : ℤ), 1⟩
    have heq : 25 * gaussianNorm h = n ^ 2 + 5 ^ 2 := by
      simp [h, gaussianNorm_pair, hk]
      ring
    have hh := ineq 5 (by decide) (by decide)
    exact not_sidon_of_scaled_twentyfive (heq ▸ hh.1) (heq ▸ hh.2)
  · let r : ℤ := (7 * (n : ℤ)) % 25
    have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by decide)
    have hr₁ : r < 25 := Int.emod_lt_of_pos _ (by decide)
    let t : ℤ := if r ≤ 12 then r else r - 25
    let k : ℤ := -(7 * (n : ℤ) / 25) - (if r ≤ 12 then 0 else 1)
    have hdiv := Int.emod_add_mul_ediv (7 * (n : ℤ)) 25
    change r + 25 * (7 * (n : ℤ) / 25) = 7 * (n : ℤ) at hdiv
    have ht : t = 7 * (n : ℤ) + 25 * k := by
      unfold t k
      split <;> omega
    have htn : t ≠ 0 := by
      intro ht₀
      apply hn₅
      apply Int.natCast_dvd_natCast.1
      change (5 : ℤ) ∣ (n : ℤ)
      exact ⟨3 * n + 10 * k, by omega⟩
    have ht₀ : 1 ≤ t.natAbs := by omega
    have ht₁ : t.natAbs ≤ 12 := by unfold t; split <;> omega
    let h : GaussianInt := ⟨-(n : ℤ) - 4 * k, (n : ℤ) + 3 * k⟩
    have hc : (⟨3, -4⟩ : GaussianInt) * h = ⟨(n : ℤ), t⟩ := by
      apply Zsqrtd.ext <;> dsimp [h] <;> omega
    have heq : 25 * gaussianNorm h = n ^ 2 + t.natAbs ^ 2 := by
      have hN : gaussianNorm (⟨3, -4⟩ : GaussianInt) = 25 := by decide
      simpa only [gaussianNorm_mul, hN, gaussianNorm_pair, Int.natAbs_natCast] using
        congrArg gaussianNorm hc
    have hh := ineq t.natAbs ht₀ ht₁
    exact not_sidon_of_scaled_twentyfive (heq ▸ hh.1) (heq ▸ hh.2)

/-- The first Gaussian Sidon failure, expressed using four positive-quadrant representatives. -/
theorem gaussian_annulus_sidon_failure_six : ¬GaussianSidon 6 :=
  not_sidon_of_counterexample (z₁ := ⟨2, 6⟩) (z₂ := ⟨3, 6⟩) (w₁ := ⟨6, 2⟩) (w₂ := ⟨6, 3⟩)
    (by decide)

private lemma not_sidon_finite {n : ℕ} (h₁ : 6 ≤ n) (h₂ : n ≤ 71) : ¬GaussianSidon n := by
  interval_cases n
  · exact gaussian_annulus_sidon_failure_six
  · exact not_sidon_of_counterexample (show SidonCounterexample 7
      (⟨1, 7⟩) (⟨7, 1⟩) (⟨5, 5⟩) (⟨5, 5⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 8
      (⟨1, 8⟩) (⟨8, 1⟩) (⟨4, 7⟩) (⟨7, 4⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 9
      (⟨2, 9⟩) (⟨9, 2⟩) (⟨6, 7⟩) (⟨7, 6⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 10
      (⟨2, 10⟩) (⟨6, 9⟩) (⟨9, 6⟩) (⟨10, 2⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 11
      (⟨3, 11⟩) (⟨10, 5⟩) (⟨5, 10⟩) (⟨9, 7⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 12
      (⟨1, 12⟩) (⟨12, 1⟩) (⟨8, 9⟩) (⟨9, 8⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 13
      (⟨4, 13⟩) (⟨12, 6⟩) (⟨6, 12⟩) (⟨11, 8⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 14
      (⟨3, 14⟩) (⟨14, 3⟩) (⟨6, 13⟩) (⟨13, 6⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 15
      (⟨5, 15⟩) (⟨14, 7⟩) (⟨7, 14⟩) (⟨13, 9⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 16
      (⟨2, 16⟩) (⟨16, 2⟩) (⟨8, 14⟩) (⟨14, 8⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 17
      (⟨4, 17⟩) (⟨17, 4⟩) (⟨7, 16⟩) (⟨16, 7⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 18
      (⟨4, 18⟩) (⟨15, 10⟩) (⟨6, 17⟩) (⟨14, 12⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 19
      (⟨3, 19⟩) (⟨19, 3⟩) (⟨9, 17⟩) (⟨17, 9⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 20
      (⟨5, 20⟩) (⟨17, 11⟩) (⟨7, 19⟩) (⟨16, 13⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 21
      (⟨1, 21⟩) (⟨16, 15⟩) (⟨9, 19⟩) (⟨9, 20⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 22
      (⟨1, 22⟩) (⟨18, 14⟩) (⟨6, 22⟩) (⟨14, 17⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 23
      (⟨1, 23⟩) (⟨22, 9⟩) (⟨6, 23⟩) (⟨19, 13⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 24
      (⟨2, 24⟩) (⟨21, 13⟩) (⟨9, 23⟩) (⟨16, 18⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 25
      (⟨5, 25⟩) (⟨24, 8⟩) (⟨8, 24⟩) (⟨23, 11⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 26
      (⟨2, 26⟩) (⟨25, 10⟩) (⟨7, 26⟩) (⟨22, 14⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 27
      (⟨1, 27⟩) (⟨21, 18⟩) (⟨6, 27⟩) (⟨17, 21⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 28
      (⟨1, 28⟩) (⟨26, 12⟩) (⟨6, 28⟩) (⟨23, 16⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 29
      (⟨2, 29⟩) (⟨23, 19⟩) (⟨7, 29⟩) (⟨19, 22⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 30
      (⟨5, 30⟩) (⟨28, 11⟩) (⟨8, 29⟩) (⟨27, 14⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 31
      (⟨2, 31⟩) (⟨29, 13⟩) (⟨7, 31⟩) (⟨26, 17⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 32
      (⟨1, 32⟩) (⟨24, 22⟩) (⟨6, 32⟩) (⟨20, 25⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 33
      (⟨1, 33⟩) (⟨30, 15⟩) (⟨6, 33⟩) (⟨27, 19⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 34
      (⟨2, 34⟩) (⟨26, 23⟩) (⟨7, 34⟩) (⟨22, 26⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 35
      (⟨4, 35⟩) (⟨27, 23⟩) (⟨13, 33⟩) (⟨20, 29⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 36
      (⟨2, 36⟩) (⟨33, 16⟩) (⟨7, 36⟩) (⟨30, 20⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 37
      (⟨1, 37⟩) (⟨27, 26⟩) (⟨6, 37⟩) (⟨23, 29⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 38
      (⟨1, 38⟩) (⟨34, 18⟩) (⟨6, 38⟩) (⟨31, 22⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 39
      (⟨2, 39⟩) (⟨29, 27⟩) (⟨7, 39⟩) (⟨25, 30⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 40
      (⟨5, 40⟩) (⟨33, 24⟩) (⟨12, 39⟩) (⟨28, 29⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 41
      (⟨2, 41⟩) (⟨37, 19⟩) (⟨7, 41⟩) (⟨34, 23⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 42
      (⟨1, 42⟩) (⟨30, 30⟩) (⟨6, 42⟩) (⟨26, 33⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 43
      (⟨1, 43⟩) (⟨38, 21⟩) (⟨6, 43⟩) (⟨35, 25⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 44
      (⟨2, 44⟩) (⟨32, 31⟩) (⟨7, 44⟩) (⟨28, 34⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 45
      (⟨7, 45⟩) (⟨44, 11⟩) (⟨11, 44⟩) (⟨43, 15⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 46
      (⟨2, 46⟩) (⟨41, 22⟩) (⟨7, 46⟩) (⟨38, 26⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 47
      (⟨1, 47⟩) (⟨33, 34⟩) (⟨6, 47⟩) (⟨29, 37⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 48
      (⟨1, 48⟩) (⟨42, 24⟩) (⟨6, 48⟩) (⟨39, 28⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 49
      (⟨2, 49⟩) (⟨35, 35⟩) (⟨7, 49⟩) (⟨31, 38⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 50
      (⟨1, 50⟩) (⟨50, 1⟩) (⟨10, 49⟩) (⟨49, 10⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 51
      (⟨2, 51⟩) (⟨45, 25⟩) (⟨7, 51⟩) (⟨42, 29⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 52
      (⟨1, 52⟩) (⟨36, 38⟩) (⟨6, 52⟩) (⟨32, 41⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 53
      (⟨1, 53⟩) (⟨46, 27⟩) (⟨6, 53⟩) (⟨43, 31⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 54
      (⟨2, 54⟩) (⟨38, 39⟩) (⟨7, 54⟩) (⟨34, 42⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 55
      (⟨5, 55⟩) (⟨41, 38⟩) (⟨10, 55⟩) (⟨37, 41⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 56
      (⟨2, 56⟩) (⟨49, 28⟩) (⟨7, 56⟩) (⟨46, 32⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 57
      (⟨1, 57⟩) (⟨39, 42⟩) (⟨6, 57⟩) (⟨35, 45⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 58
      (⟨1, 58⟩) (⟨50, 30⟩) (⟨6, 58⟩) (⟨47, 34⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 59
      (⟨2, 59⟩) (⟨41, 43⟩) (⟨7, 59⟩) (⟨37, 46⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 60
      (⟨5, 60⟩) (⟨44, 42⟩) (⟨10, 60⟩) (⟨40, 45⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 61
      (⟨2, 61⟩) (⟨53, 31⟩) (⟨7, 61⟩) (⟨50, 35⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 62
      (⟨1, 62⟩) (⟨42, 46⟩) (⟨6, 62⟩) (⟨38, 49⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 63
      (⟨1, 63⟩) (⟨54, 33⟩) (⟨6, 63⟩) (⟨51, 37⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 64
      (⟨2, 64⟩) (⟨44, 47⟩) (⟨7, 64⟩) (⟨40, 50⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 65
      (⟨5, 65⟩) (⟨47, 46⟩) (⟨10, 65⟩) (⟨43, 49⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 66
      (⟨2, 66⟩) (⟨57, 34⟩) (⟨7, 66⟩) (⟨54, 38⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 67
      (⟨1, 67⟩) (⟨45, 50⟩) (⟨6, 67⟩) (⟨41, 53⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 68
      (⟨1, 68⟩) (⟨58, 36⟩) (⟨6, 68⟩) (⟨55, 40⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 69
      (⟨2, 69⟩) (⟨47, 51⟩) (⟨7, 69⟩) (⟨43, 54⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 70
      (⟨5, 70⟩) (⟨50, 50⟩) (⟨10, 70⟩) (⟨46, 53⟩) by decide)
  · exact not_sidon_of_counterexample (show SidonCounterexample 71
      (⟨2, 71⟩) (⟨61, 37⟩) (⟨7, 71⟩) (⟨58, 41⟩) by decide)

/-- On positive indices, the Gaussian annulus is multiplicatively Sidon exactly through `5`. -/
theorem gaussian_annulus_sidon_iff {n : ℕ} (hn : 1 ≤ n) : GaussianSidon n ↔ 1 ≤ n ∧ n ≤ 5 := by
  constructor
  · intro h
    refine ⟨hn, ?_⟩
    by_contra! h₆
    by_cases h₇₂ : 72 ≤ n
    · exact not_sidon_large h₇₂ h
    · exact not_sidon_finite h₆ (by omega) h
  · rintro ⟨_, h⟩
    apply sidon_of_finite
    interval_cases n <;> decide

/-- A norm vertex with multiplicity `weight a` has `weight a` Gaussian factor classes above it. -/
abbrev FactorVertex (weight : ℕ → ℕ) := Σ a : ℕ, Fin (weight a)

/-- The factor graph after replacing every norm edge by a complete bipartite graph. -/
def GaussianFactorGraph (n : ℕ) (weight : ℕ → ℕ) : SimpleGraph (FactorVertex weight) :=
  (HyperbolaForest.hyperbolaGraph n).comap Sigma.fst

/-- A four-cycle described by its two pairs of opposite vertices. -/
def ContainsC4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ x x' y y' : V, x ≠ x' ∧ y ≠ y' ∧ G.Adj x y ∧ G.Adj x y' ∧ G.Adj x' y ∧ G.Adj x' y'

/-- The neighboring fibers together contain at least two vertices. -/
def MultipleNeighbors (n : ℕ) (weight : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ x y : FactorVertex weight, x ≠ y ∧ (HyperbolaForest.hyperbolaGraph n).Adj a x.1 ∧
    (HyperbolaForest.hyperbolaGraph n).Adj a y.1

private lemma no_c4_in_acyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) :
    ¬ContainsC4 G := by
  rintro ⟨x, x', y, y', hxx, hyy, hxy, hxy', hx'y, hx'y'⟩
  let p : G.Walk x x := .cons hxy (.cons hx'y.symm (.cons hx'y' (.cons hxy'.symm .nil)))
  apply h p
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simp [p]⟩
  have hynx := hxy.ne.symm
  have hynx' := hx'y.ne.symm
  have hy'nx := hxy'.ne.symm
  have hx'ny' := hx'y'.ne
  have hx'nx := hxx.symm
  simp [p, SimpleGraph.Walk.isPath_def, hynx, hynx', hy'nx, hx'ny', hx'nx, hyy]

private lemma factor_cycle_requires_multiplicity {n : ℕ} {weight : ℕ → ℕ} (hn : 1 ≤ n)
    (hm : ¬∃ a, 2 ≤ weight a ∧ MultipleNeighbors n weight a) :
    (GaussianFactorGraph n weight).IsAcyclic := by
  intro v p hp
  have singleton (u : FactorVertex weight) (hu : u ∈ p.support) : weight u.1 ≤ 1 := by
    by_contra! h
    let r := p.rotate u hu
    have hr : r.IsCycle := hp.rotate hu
    exact hm ⟨u.1, h, r.snd, r.penultimate, hr.snd_ne_penultimate,
      r.adj_snd hr.not_nil, (r.adj_penultimate hr.not_nil).symm⟩
  let f : GaussianFactorGraph n weight →g HyperbolaForest.hyperbolaGraph n := ⟨Sigma.fst, id⟩
  have hinj : Set.InjOn (fun a : FactorVertex weight ↦ a.1) {u | u ∈ p.support} := by
    rintro ⟨a, i⟩ hi ⟨b, j⟩ hj (hab : a = b)
    subst b
    have h : weight a ≤ 1 := singleton ⟨a, i⟩ hi
    have hiN := i.isLt
    have hjN := j.isLt
    have he : i = j := Fin.ext (by omega : i.val = j.val)
    subst j
    rfl
  apply HyperbolaForest.hyperbola_is_acyclic n hn (p.map f)
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by simpa using hp.three_le_length⟩
  have hpmap : ¬(p.map f).Nil := by simpa using hp.not_nil
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hpmap,
    SimpleGraph.Walk.support_map, ← List.map_tail, List.Nodup, List.pairwise_map]
  refine hp.support_nodup.imp_of_mem fun ha hb hab heq ↦ hab ?_
  exact hinj (List.mem_of_mem_tail ha) (List.mem_of_mem_tail hb) heq

/-- The lift has a four-cycle exactly when one duplicated norm sees two neighbor classes. -/
theorem gaussian_factor_graph_c4_criterion {n : ℕ} (hn : 1 ≤ n) (weight : ℕ → ℕ) :
    ContainsC4 (GaussianFactorGraph n weight) ↔
      ∃ a, 2 ≤ weight a ∧ MultipleNeighbors n weight a := by
  constructor
  · intro h
    by_contra hm
    exact no_c4_in_acyclic (factor_cycle_requires_multiplicity hn hm) h
  · rintro ⟨a, ha, x, y, hxy, hx, hy⟩
    let i : Fin (weight a) := ⟨0, by omega⟩
    let j : Fin (weight a) := ⟨1, by omega⟩
    refine ⟨⟨a, i⟩, ⟨a, j⟩, x, y, ?_, hxy, hx, hy, hx, hy⟩
    intro h
    have he := congrArg (fun z : FactorVertex weight ↦ z.2.val) h
    exact (by decide : (0 : ℕ) ≠ 1) he

/-- If the multiplicity criterion fails, the whole lifted graph is acyclic. -/
theorem gaussian_factor_graph_acyclic_iff {n : ℕ} (hn : 1 ≤ n) (weight : ℕ → ℕ) :
    (GaussianFactorGraph n weight).IsAcyclic ↔
      ¬∃ a, 2 ≤ weight a ∧ MultipleNeighbors n weight a := by
  constructor
  · intro ha h
    exact no_c4_in_acyclic ha ((gaussian_factor_graph_c4_criterion hn weight).2 h)
  · exact factor_cycle_requires_multiplicity hn

/-- For a positive norm `m ≥ 1`, counts Gaussian classes of norm `m`: each unit class has one
representative with positive real and nonnegative imaginary parts; for conjugation classes
also require the real part to be at least the imaginary part. (Returns `0` at `m = 0`.) -/
def GaussianWeight (conjugation : Bool) (m : ℕ) : ℕ :=
  ((Icc 1 (Nat.sqrt m)).filter fun a ↦
    let b := Nat.sqrt (m - a ^ 2)
    a ^ 2 + b ^ 2 = m ∧ (conjugation = true → b ≤ a)).card

/-- At `n = 6` the two unit classes of norm `5` have common neighbors at norms `8` and `9`. -/
theorem gaussian_factor_graph_c4_six :
    ContainsC4 (GaussianFactorGraph 6 (GaussianWeight false)) := by
  apply (gaussian_factor_graph_c4_criterion (by decide) _).2
  refine ⟨5, by decide +kernel, ⟨8, ⟨0, by decide +kernel⟩⟩,
    ⟨9, ⟨0, by decide +kernel⟩⟩, ?_, ?_, ?_⟩
  · intro h
    exact (by decide : (8 : ℕ) ≠ 9) (congrArg Sigma.fst h)
  · exact Or.inl (by decide : HyperbolaForest.InHyperbola 6 5 8)
  · exact Or.inl (by decide : HyperbolaForest.InHyperbola 6 5 9)

/-- At `n = 35` even after identifying conjugates both norms `25` and `50` have two classes. -/
theorem gaussian_factor_graph_c4_thirty_five :
    ContainsC4 (GaussianFactorGraph 35 (GaussianWeight true)) := by
  apply (gaussian_factor_graph_c4_criterion (by decide) _).2
  refine ⟨25, by decide +kernel, ⟨50, ⟨0, by decide +kernel⟩⟩,
    ⟨50, ⟨1, by decide +kernel⟩⟩, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun z : FactorVertex (GaussianWeight true) ↦ z.2.val) h
    exact (by decide : (0 : ℕ) ≠ 1) he
  · exact Or.inl (by decide : HyperbolaForest.InHyperbola 35 25 50)
  · exact Or.inl (by decide : HyperbolaForest.InHyperbola 35 25 50)

/-- The norms adjacent to `a` in the rational factor graph. -/
def FactorNeighbors (n a : ℕ) : Finset ℕ :=
  (Icc (n ^ 2 / a + 1) ((n ^ 2 + 2 * n) / a)).filter
    fun b ↦ HyperbolaForest.InHyperbola n a b ∨ HyperbolaForest.InHyperbola n b a

private lemma factor_adj_bounds {n a b : ℕ} (h : (HyperbolaForest.hyperbolaGraph n).Adj a b) :
    2 ≤ a ∧ 2 ≤ b ∧ n ^ 2 < a * b ∧ a * b ≤ n ^ 2 + 2 * n := by
  rcases h with h | h
  · obtain ⟨ha, hab, hlo, hhi⟩ := h
    exact ⟨ha, ha.trans hab, hlo, by nlinarith⟩
  · obtain ⟨hb, hba, hlo, hhi⟩ := h
    rw [mul_comm] at hlo hhi
    exact ⟨hb.trans hba, hb, hlo, by nlinarith⟩

private lemma mem_factor_neighbors {n a b : ℕ} :
    b ∈ FactorNeighbors n a ↔ (HyperbolaForest.hyperbolaGraph n).Adj a b := by
  constructor
  · exact fun h ↦ (mem_filter.1 h).2
  · intro h
    obtain ⟨ha, _, hlo, hhi⟩ := factor_adj_bounds h
    rw [mul_comm] at hlo hhi
    have hap : 0 < a := by omega
    exact mem_filter.2 ⟨mem_Icc.2 ⟨(Nat.div_lt_iff_lt_mul hap).2 hlo,
      (Nat.le_div_iff_mul_le hap).2 hhi⟩, h⟩

private lemma multiple_neighbors_sum (n : ℕ) (weight : ℕ → ℕ) (a : ℕ) :
    MultipleNeighbors n weight a ↔ 2 ≤ ∑ b ∈ FactorNeighbors n a, weight b := by
  let S := (FactorNeighbors n a).sigma (fun b ↦ univ : (b : ℕ) → Finset (Fin (weight b)))
  have heq : S.card = ∑ b ∈ FactorNeighbors n a, weight b := by simp [S, Finset.card_sigma]
  have hm (x : FactorVertex weight) :
      x ∈ S ↔ (HyperbolaForest.hyperbolaGraph n).Adj a x.1 := by
    simp only [S, mem_sigma, mem_univ, and_true, mem_factor_neighbors]
  rw [← heq]
  change MultipleNeighbors n weight a ↔ 1 < S.card
  rw [Finset.one_lt_card_iff]
  simp only [MultipleNeighbors, hm]
  tauto

/-- The four-cycle criterion in terms of actual neighboring weight sums. -/
theorem gaussian_factor_graph_c4_iff_weight_sum {n : ℕ} (hn : 1 ≤ n) (weight : ℕ → ℕ) :
    ContainsC4 (GaussianFactorGraph n weight) ↔
      ∃ a, 2 ≤ weight a ∧ 2 ≤ ∑ b ∈ FactorNeighbors n a, weight b := by
  simp only [gaussian_factor_graph_c4_criterion hn, multiple_neighbors_sum]

private def FirstCycleCheck (n : ℕ) (conjugation : Bool) : Prop :=
  ∀ a ∈ Icc 2 ((n ^ 2 + 2 * n) / 2),
    (∑ b ∈ FactorNeighbors n a, GaussianWeight conjugation b) ≤ 1 ∨
      GaussianWeight conjugation a ≤ 1

private instance (n : ℕ) (conjugation : Bool) : Decidable (FirstCycleCheck n conjugation) := by
  unfold FirstCycleCheck
  infer_instance

private lemma acyclic_of_first_cycle_check {n : ℕ} {conjugation : Bool} (hn : 1 ≤ n)
    (h : FirstCycleCheck n conjugation) :
    (GaussianFactorGraph n (GaussianWeight conjugation)).IsAcyclic := by
  apply (gaussian_factor_graph_acyclic_iff hn _).2
  rintro ⟨a, ha, hm⟩
  have hsum := (multiple_neighbors_sum n _ a).1 hm
  obtain ⟨x, _, _, hx, _⟩ := hm
  have ⟨ha₂, hx₂, _, hu⟩ := factor_adj_bounds hx
  have haU : a ≤ (n ^ 2 + 2 * n) / 2 := (Nat.le_div_iff_mul_le (by decide)).2
    ((Nat.mul_le_mul_left a hx₂).trans hu)
  rcases h a (mem_Icc.2 ⟨ha₂, haU⟩) with hh | hh <;> omega

/-- Unit-class lifts below the first four-cycle index are acyclic. -/
theorem gaussian_factor_graph_acyclic_before_six {n : ℕ} (hn : 1 ≤ n) (h : n < 6) :
    (GaussianFactorGraph n (GaussianWeight false)).IsAcyclic := by
  apply acyclic_of_first_cycle_check hn
  interval_cases n <;> decide +kernel

/-- Lifts identifying units and conjugation below the first four-cycle index are acyclic. -/
theorem gaussian_factor_graph_acyclic_before_thirty_five {n : ℕ} (hn : 1 ≤ n) (h : n < 35) :
    (GaussianFactorGraph n (GaussianWeight true)).IsAcyclic := by
  apply acyclic_of_first_cycle_check hn
  interval_cases n <;> decide +kernel

end LegendreConjecture.GaussianFermatGeometry
