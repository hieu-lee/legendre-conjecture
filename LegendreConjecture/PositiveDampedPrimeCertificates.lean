module

public import LegendreConjecture.Basic
public import LegendreConjecture.SelfDualOrderIdealSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Positive damped prime certificates

Weights of prime-factor layers give finite prime-count bounds. At the square-root
cut, a signed and an unsigned evaluation recover the prime count exactly.
-/

@[expose] public section

open Finset

namespace LegendreConjecture.PositiveDampedPrimeCertificates

def bigOmega (m : ℕ) : ℕ := m.primeFactorsList.length

def legendreCell (n : ℕ) : Finset ℕ := Finset.Ioo (n ^ 2) ((n + 1) ^ 2)

def roughCell (n z : ℕ) : Finset ℕ := (legendreCell n).filter (fun m ↦ z < m.minFac)

theorem bigOmega_eq_one_iff_prime {m : ℕ} (hm : 1 < m) : bigOmega m = 1 ↔ m.Prime := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp h
    have hp_mem : p ∈ m.primeFactorsList := by simp [hp]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp_mem
    have hprod := Nat.prod_primeFactorsList (n := m) (by omega)
    rw [hp, List.prod_singleton] at hprod
    exact hprod ▸ hp_prime
  · intro hp
    simp [bigOmega, Nat.primeFactorsList_prime hp]

private theorem one_lt_of_mem_legendreCell {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ legendreCell n) : 1 < m := by
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
  exact hn2.trans_lt (Finset.mem_Ioo.mp hm).1

private theorem bigOmega_pos {m : ℕ} (hm : 1 < m) : 0 < bigOmega m := by
  cases h : m.primeFactorsList with
  | nil => rcases (Nat.primeFactorsList_eq_nil m).mp h with h | h <;> omega
  | cons p tail => simp [bigOmega, h]

private theorem pow_length_le_prod (a : ℕ) (ps : List ℕ) (h : ∀ p ∈ ps, a ≤ p) :
    a ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq ↦ h q (by simp [hq])))

theorem bigOmega_le_three_in_sqrtRoughCell {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ roughCell n n.sqrt) : bigOmega m ≤ 3 := by
  have hmem := Finset.mem_filter.mp hm
  have hmone := one_lt_of_mem_legendreCell hn hmem.1
  have hmin : n + 1 ≤ m.minFac ^ 2 := by
    have h := Nat.sqrt_lt.mp hmem.2
    simpa [pow_two] using (Nat.succ_le_of_lt h)
  have hupper := (Finset.mem_Ioo.mp hmem.1).2
  have hprod : m.minFac ^ bigOmega m ≤ m := by
    apply (pow_length_le_prod _ _ ?_).trans_eq (Nat.prod_primeFactorsList (n := m) (by omega))
    intro p hp
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
      (Nat.dvd_of_mem_primeFactorsList hp)
  by_contra! h
  have hpow : m.minFac ^ 4 ≤ m := (Nat.pow_le_pow_right (Nat.minFac_pos m) h).trans hprod
  have hmin_sq := Nat.pow_le_pow_left hmin 2
  rw [← Nat.pow_mul] at hmin_sq
  exact (not_lt_of_ge (hmin_sq.trans hpow)) hupper

/-- The number of primes in the open interval between consecutive squares. -/
def primeCount (n : ℕ) : ℕ := (primesBetweenSquares n).card

theorem primeCount_eq_primeCounting_sub (n : ℕ) :
    primeCount n = Nat.primeCounting ((n + 1) ^ 2) - Nat.primeCounting (n ^ 2) :=
  card_primesBetweenSquares n

/-- The size of one prime-factor layer. -/
def layerCount (s : Finset ℕ) (k : ℕ) : ℕ := (s.filter (fun m ↦ bigOmega m = k)).card

private theorem primeLayer_subset {n : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ⊆ legendreCell n) :
    (s.filter (fun m ↦ bigOmega m = 1)) ⊆ (legendreCell n).filter Nat.Prime := by
  intro m hm
  obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr
    ⟨hs hm, (bigOmega_eq_one_iff_prime (one_lt_of_mem_legendreCell hn (hs hm))).mp hk⟩

private theorem primeLayer_card_le {n : ℕ} (hn : 1 ≤ n) {s : Finset ℕ}
    (hs : s ⊆ legendreCell n) : (layerCount s 1 : ℝ) ≤ primeCount n := by
  exact_mod_cast Finset.card_le_card (primeLayer_subset hn hs)

private theorem prime_of_primeCount_pos {n : ℕ} (h : 0 < (primeCount n : ℝ)) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hc : 0 < primeCount n := by exact_mod_cast h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hc
  obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
  exact ⟨p, (Finset.mem_Ioo.mp hp).1, (Finset.mem_Ioo.mp hp).2, hprime⟩

private theorem sqrtRoughCell_primeLayer (n : ℕ) (hn : 1 ≤ n) :
    layerCount (roughCell n n.sqrt) 1 = primeCount n := by
  apply congrArg Finset.card
  apply Finset.Subset.antisymm (primeLayer_subset hn (Finset.filter_subset _ _))
  intro p hp
  obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
  have hn_le : n ≤ n ^ 2 := Nat.le_pow (by decide)
  have hcut : n.sqrt < p.minFac := by
    rw [hprime.minFac_eq]
    exact (Nat.sqrt_le_self n).trans_lt (hn_le.trans_lt (Finset.mem_Ioo.mp hp).1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp, hcut⟩,
    (bigOmega_eq_one_iff_prime (one_lt_of_mem_legendreCell hn hp)).mpr hprime⟩

private theorem sum_sqrtRoughCell_layers (n : ℕ) (hn : 1 ≤ n) (w : ℕ → ℝ) :
    (∑ m ∈ roughCell n n.sqrt, w (bigOmega m)) =
      (primeCount n : ℝ) * w 1 +
      (layerCount (roughCell n n.sqrt) 2 : ℝ) * w 2 +
      (layerCount (roughCell n n.sqrt) 3 : ℝ) * w 3 := by
  let s := roughCell n n.sqrt
  change (∑ m ∈ s, w (bigOmega m)) =
    (primeCount n : ℝ) * w 1 + (layerCount s 2 : ℝ) * w 2 + (layerCount s 3 : ℝ) * w 3
  calc
    _ = ∑ m ∈ s, ((if bigOmega m = 1 then w 1 else 0) +
            (if bigOmega m = 2 then w 2 else 0) + (if bigOmega m = 3 then w 3 else 0)) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hpos := bigOmega_pos (one_lt_of_mem_legendreCell hn (Finset.mem_filter.mp hm).1)
      have hmax := bigOmega_le_three_in_sqrtRoughCell hn hm
      interval_cases bigOmega m <;> simp
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      change (layerCount s 1 : ℝ) * w 1 + _ + _ = _
      rw [sqrtRoughCell_primeLayer n hn]
      rfl

theorem sqrtRoughCell_damped_decomposition (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    (∑ m ∈ roughCell n n.sqrt, r ^ bigOmega m) =
      r * (primeCount n : ℝ) +
      r ^ 2 * (layerCount (roughCell n n.sqrt) 2 : ℝ) +
      r ^ 3 * (layerCount (roughCell n n.sqrt) 3 : ℝ) := by
  rw [sum_sqrtRoughCell_layers n hn (fun k ↦ r ^ k)]
  ring

theorem sqrtRoughCell_positive_damped_exact (n : ℕ) (hn : 1 ≤ n) (r : ℝ) :
    (∑ m ∈ roughCell n n.sqrt, r ^ bigOmega m) - r ^ 2 * ((roughCell n n.sqrt).card : ℝ) =
      r * (1 - r) * (primeCount n : ℝ) -
        r ^ 2 * (1 - r) * (layerCount (roughCell n n.sqrt) 3 : ℝ) := by
  have hc := sum_sqrtRoughCell_layers n hn (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [sqrtRoughCell_damped_decomposition n hn, hc]
  ring

theorem sqrtRoughCell_positive_damped_eq_iff (n : ℕ) (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    (∑ m ∈ roughCell n n.sqrt, r ^ bigOmega m) - r ^ 2 * ((roughCell n n.sqrt).card : ℝ) =
      r * (1 - r) * (primeCount n : ℝ) ↔ layerCount (roughCell n n.sqrt) 3 = 0 := by
  have hcoeff : 0 < r ^ 2 * (1 - r) := mul_pos (pow_pos hr0 _) (sub_pos.mpr hr1)
  rw [sqrtRoughCell_positive_damped_exact n hn, sub_eq_self, mul_eq_zero]
  simp [hcoeff.ne']

/-! ### The single-point certificate -/

theorem positive_damped_allK_bound {α : Type*} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, 0 < k a) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ a ∈ s, r ^ k a) - r ^ 2 * (s.card : ℝ) ≤
      r * (1 - r) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
  classical
  have hsum : (∑ a ∈ s, if k a = 1 then (1 : ℝ) else 0) =
      ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hlhs : (∑ a ∈ s, r ^ k a) - r ^ 2 * (s.card : ℝ) = ∑ a ∈ s, (r ^ k a - r ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hrhs : r * (1 - r) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) =
      ∑ a ∈ s, (if k a = 1 then r * (1 - r) else 0) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [hlhs, hrhs]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h1 : k a = 1
  · simp [h1]
    ring_nf
    exact le_rfl
  · simp only [h1, ite_false]
    have hge2 : 2 ≤ k a := by have := hk a ha; omega
    have hpow : r ^ k a ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 hge2
    linarith

theorem prime_of_positive_damped_roughSum {n z : ℕ} (hn : 1 ≤ n) {r U : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hU : ((roughCell n z).card : ℝ) ≤ U)
    (hpos : r ^ 2 * U < ∑ m ∈ roughCell n z, r ^ bigOmega m) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  by_contra! hno
  have hfilter : ((roughCell n z).filter (fun m ↦ bigOmega m = 1)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro m hm hOne
    have hmem := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1
    have hmone := one_lt_of_mem_legendreCell hn (Finset.mem_filter.mp hm).1
    have hp := (bigOmega_eq_one_iff_prime hmone).mp hOne
    exact hno m hmem.1 hmem.2 hp
  have hb := positive_damped_allK_bound (roughCell n z) bigOmega
    (fun m hm ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn (Finset.mem_filter.mp hm).1)) hr0 hr1
  rw [hfilter] at hb
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  have hr2 : r ^ 2 * ((roughCell n z).card : ℝ) ≤ r ^ 2 * U :=
    mul_le_mul_of_nonneg_left hU (sq_nonneg r)
  linarith

theorem positive_damped_roughSum_bound {n z : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ m ∈ roughCell n z, r ^ bigOmega m) - r ^ 2 * ((roughCell n z).card : ℝ) ≤
      r * (1 - r) * (primeCount n : ℝ) := by
  have hb := positive_damped_allK_bound (roughCell n z) bigOmega
    (fun m hm ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn (Finset.mem_filter.mp hm).1)) hr0 hr1
  exact hb.trans (mul_le_mul_of_nonneg_left (primeLayer_card_le hn (Finset.filter_subset _ _))
    (mul_nonneg hr0 (sub_nonneg.mpr hr1)))

/-! ### Two-point and derivative certificates -/

theorem zero_cutoff_two_point_positive_bound {α : Type*} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, 0 < k a) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) :
    r₂ ^ 2 * (∑ a ∈ s, r₁ ^ k a) - r₁ ^ 2 * (∑ a ∈ s, r₂ ^ k a) ≤
      r₁ * r₂ * (r₂ - r₁) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
  classical
  have hsum : (∑ a ∈ s, if k a = 1 then (1 : ℝ) else 0) =
      ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hlhs : r₂ ^ 2 * (∑ a ∈ s, r₁ ^ k a) - r₁ ^ 2 * (∑ a ∈ s, r₂ ^ k a) =
      ∑ a ∈ s, (r₂ ^ 2 * r₁ ^ k a - r₁ ^ 2 * r₂ ^ k a) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrhs : r₁ * r₂ * (r₂ - r₁) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) =
      ∑ a ∈ s, (if k a = 1 then r₁ * r₂ * (r₂ - r₁) else 0) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [hlhs, hrhs]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h1 : k a = 1
  · simp [h1]
    ring_nf
    exact le_rfl
  · simp only [h1, ite_false]
    have hge2 : 2 ≤ k a := by have := hk a ha; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge2
    rw [hd, add_comm]
    have hpow : r₁ ^ d ≤ r₂ ^ d := pow_le_pow_left₀ hr₁.le h12.le d
    have hr12 : 0 ≤ r₁ ^ 2 * r₂ ^ 2 := mul_nonneg (sq_nonneg r₁) (sq_nonneg r₂)
    have hrew : r₂ ^ 2 * r₁ ^ (d + 2) - r₁ ^ 2 * r₂ ^ (d + 2) =
        r₁ ^ 2 * r₂ ^ 2 * (r₁ ^ d - r₂ ^ d) := by
      rw [pow_add, pow_add]
      ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hr12 (sub_nonpos.mpr hpow)

theorem prime_of_zero_cutoff_two_point {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hpos : r₁ ^ 2 * (∑ m ∈ legendreCell n, r₂ ^ bigOmega m) <
            r₂ ^ 2 * (∑ m ∈ legendreCell n, r₁ ^ bigOmega m)) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  by_contra! hno
  have hfilter : ((legendreCell n).filter (fun m ↦ bigOmega m = 1)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro m hm hOne
    have hmem := Finset.mem_Ioo.mp hm
    have hp := (bigOmega_eq_one_iff_prime (one_lt_of_mem_legendreCell hn hm)).mp hOne
    exact hno m hmem.1 hmem.2 hp
  have hb := zero_cutoff_two_point_positive_bound (legendreCell n) bigOmega
    (fun m hm ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn hm)) hr₁ h12
  rw [hfilter] at hb
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  linarith

theorem zero_cutoff_derivative_bound {α : Type*} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, 0 < k a) {r : ℝ} (hr : 0 ≤ r) :
    (∑ a ∈ s, (2 - (k a : ℝ)) * r ^ (k a - 1)) ≤
      ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
  classical
  have hrhs : ((s.filter (fun a ↦ k a = 1)).card : ℝ) =
      ∑ a ∈ s, (if k a = 1 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp
  rw [hrhs]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h1 : k a = 1
  · simp [h1]
    norm_num
  · simp only [h1, ite_false]
    have hge2 : (2 : ℝ) ≤ (k a : ℝ) := by
      exact_mod_cast (show 2 ≤ k a by have := hk a ha; omega)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hge2) (pow_nonneg hr _)

theorem prime_of_zero_cutoff_derivative {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (hpos : 0 < ∑ m ∈ legendreCell n, (2 - (bigOmega m : ℝ)) * r ^ (bigOmega m - 1)) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hb := zero_cutoff_derivative_bound (legendreCell n) bigOmega
    (fun m hm ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn hm)) hr
  exact prime_of_primeCount_pos (hpos.trans_le (hb.trans (primeLayer_card_le hn Subset.rfl)))

/-! ### The all-order q-binomial certificate -/

/-- For any m ≥ 1, q > 1, r ≥ 0, the 2m-point positive multiplicative weight
    W_{2m,q,r}(k) = r^(k-1) * (∏_{j=1}^{2m-1} (q^(k-1) - q^j)) / (∏_{j=1}^{2m-1} (1 - q^j))
    satisfies W(1) = 1, W(2) = ... = W(2m) = 0, and W(k) ≤ 0 for ALL k ≥ 2m + 1! -/
noncomputable def qBinomialWeight (m : ℕ) (q r : ℝ) (k : ℕ) : ℝ :=
  r ^ (k - 1) *
    (∏ j ∈ Finset.Icc 1 (2 * m - 1), (q ^ (k - 1) - q ^ j)) /
    (∏ j ∈ Finset.Icc 1 (2 * m - 1), (1 - q ^ j))

theorem qBinomialWeight_one (m : ℕ) {q r : ℝ} (hq : 1 < q) :
    qBinomialWeight m q r 1 = 1 := by
  unfold qBinomialWeight
  simp only [Nat.sub_self, pow_zero, one_mul]
  have hne : (∏ j ∈ Finset.Icc 1 (2 * m - 1), (1 - q ^ j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hqpow : 1 < q ^ j := one_lt_pow₀ hq (by omega)
    linarith
  exact div_self hne

theorem qBinomialWeight_eq_zero_of_mid (m : ℕ) (q r : ℝ) {k : ℕ}
    (hk : 2 ≤ k) (hmid : k ≤ 2 * m) : qBinomialWeight m q r k = 0 := by
  have hmem : k - 1 ∈ Finset.Icc 1 (2 * m - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hzero : ∏ j ∈ Finset.Icc 1 (2 * m - 1), (q ^ (k - 1) - q ^ j) = 0 :=
    Finset.prod_eq_zero hmem (sub_self _)
  simp [qBinomialWeight, hzero]

theorem qBinomialWeight_le_zero_of_ge_two (m : ℕ) (hm : 1 ≤ m) {q r : ℝ}
    (hq : 1 < q) (hr : 0 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    qBinomialWeight m q r k ≤ 0 := by
  by_cases hmid : k ≤ 2 * m
  · exact (qBinomialWeight_eq_zero_of_mid m q r hk hmid).le
  · unfold qBinomialWeight
    push Not at hmid
    have hnum_pos :
        0 ≤ r ^ (k - 1) * ∏ j ∈ Finset.Icc 1 (2 * m - 1), (q ^ (k - 1) - q ^ j) := by
      apply mul_nonneg (pow_nonneg hr _)
      apply Finset.prod_nonneg
      intro j hj
      have hjle : j ≤ k - 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      have hpow : q ^ j ≤ q ^ (k - 1) := pow_le_pow_right₀ hq.le hjle
      linarith
    have hden_neg : ∏ j ∈ Finset.Icc 1 (2 * m - 1), (1 - q ^ j) < 0 := by
      have hrew : ∏ j ∈ Finset.Icc 1 (2 * m - 1), (1 - q ^ j) =
          (-1 : ℝ) ^ (Finset.Icc 1 (2 * m - 1)).card *
            ∏ j ∈ Finset.Icc 1 (2 * m - 1), (q ^ j - 1) := by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        ring
      rw [hrew, Nat.card_Icc]
      have hcard : 2 * m - 1 + 1 - 1 = 2 * m - 1 := by omega
      rw [hcard]
      have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
      rw [hodd.neg_one_pow]
      have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 (2 * m - 1), (q ^ j - 1) := by
        apply Finset.prod_pos
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hqpow : 1 < q ^ j := one_lt_pow₀ hq (by omega)
        linarith
      linarith
    exact div_nonpos_of_nonneg_of_nonpos hnum_pos hden_neg.le

theorem q_binomial_positive_certificate_bound {α : Type*} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, 0 < k a) (m : ℕ) (hm : 1 ≤ m) {q r : ℝ} (hq : 1 < q) (hr : 0 ≤ r) :
    (∑ a ∈ s, qBinomialWeight m q r (k a)) ≤
      ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
  classical
  have hrhs : ((s.filter (fun a ↦ k a = 1)).card : ℝ) =
      ∑ a ∈ s, (if k a = 1 then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp
  rw [hrhs]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h1 : k a = 1
  · simp [h1, qBinomialWeight_one m hq]
  · simp only [h1, ite_false]
    have hge2 : 2 ≤ k a := by have := hk a ha; omega
    exact qBinomialWeight_le_zero_of_ge_two m hm hq hr hge2

theorem prime_of_q_binomial_certificate {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {q r : ℝ}
    (hq : 1 < q) (hr : 0 ≤ r)
    (hpos : 0 < ∑ a ∈ legendreCell n, qBinomialWeight m q r (bigOmega a)) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hb := q_binomial_positive_certificate_bound (legendreCell n) bigOmega
    (fun a ha ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn ha)) m hm hq hr
  exact prime_of_primeCount_pos (hpos.trans_le (hb.trans (primeLayer_card_le hn Subset.rfl)))

/-! ### The symmetric double-annihilator -/

theorem universal_double_annihilator_bound {α : Type*} (s : Finset α) (k : α → ℕ)
    (hk : ∀ a ∈ s, 0 < k a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) * (∑ a ∈ s, t ^ k a) - (1 - t) * (∑ a ∈ s, (-t) ^ k a) -
      2 * t ^ 3 * (s.card : ℝ) ≤
      2 * t * (1 - t ^ 2) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
  classical
  have hsum : (∑ a ∈ s, if k a = 1 then (1 : ℝ) else 0) =
      ((s.filter (fun a ↦ k a = 1)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  have hlhs : (1 + t) * (∑ a ∈ s, t ^ k a) - (1 - t) * (∑ a ∈ s, (-t) ^ k a) -
      2 * t ^ 3 * (s.card : ℝ) =
      ∑ a ∈ s, ((1 + t) * t ^ k a - (1 - t) * (-t) ^ k a - 2 * t ^ 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hrhs : 2 * t * (1 - t ^ 2) * ((s.filter (fun a ↦ k a = 1)).card : ℝ) =
      ∑ a ∈ s, (if k a = 1 then 2 * t * (1 - t ^ 2) else 0) := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [hlhs, hrhs]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h1 : k a = 1
  · simp [h1]
    ring_nf
    exact le_rfl
  · simp only [h1, ite_false]
    have hge2 : 2 ≤ k a := by have := hk a ha; omega
    by_cases he : Even (k a)
    · rw [he.neg_pow]
      have hsimpl : (1 + t) * t ^ k a - (1 - t) * t ^ k a - 2 * t ^ 3 =
          2 * (t ^ (k a + 1) - t ^ 3) := by
        rw [pow_succ]
        ring
      rw [hsimpl]
      have hpow : t ^ (k a + 1) ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 (by omega)
      linarith
    · rw [(Nat.not_even_iff_odd.mp he).neg_pow]
      have hge3 : 3 ≤ k a := by
        have hne2 : k a ≠ 2 := fun h2 ↦ he (h2 ▸ (by decide : Even 2))
        omega
      have hsimpl : (1 + t) * t ^ k a - (1 - t) * -(t ^ k a) - 2 * t ^ 3 =
          2 * (t ^ k a - t ^ 3) := by ring
      rw [hsimpl]
      have hpow : t ^ k a ≤ t ^ 3 := pow_le_pow_of_le_one ht0 ht1 hge3
      linarith

theorem sqrtRoughCell_double_annihilator_exact (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (1 + t) * (∑ m ∈ roughCell n n.sqrt, t ^ bigOmega m) -
      (1 - t) * (∑ m ∈ roughCell n n.sqrt, (-t) ^ bigOmega m) -
      2 * t ^ 3 * ((roughCell n n.sqrt).card : ℝ) =
      2 * t * (1 - t ^ 2) * (primeCount n : ℝ) := by
  have hc := sum_sqrtRoughCell_layers n hn (fun _ ↦ 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hc
  rw [sqrtRoughCell_damped_decomposition n hn, sqrtRoughCell_damped_decomposition n hn, hc]
  ring

theorem prime_of_double_annihilator {n z : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hpos : 0 < (1 + t) * (∑ m ∈ roughCell n z, t ^ bigOmega m) -
      (1 - t) * (∑ m ∈ roughCell n z, (-t) ^ bigOmega m) -
      2 * t ^ 3 * ((roughCell n z).card : ℝ)) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have hb := universal_double_annihilator_bound (roughCell n z) bigOmega
    (fun m hm ↦ bigOmega_pos (one_lt_of_mem_legendreCell hn (Finset.mem_filter.mp hm).1)) ht0 ht1
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hc : 0 ≤ 2 * t * (1 - t ^ 2) := mul_nonneg (by positivity) (sub_nonneg.mpr ht2)
  have h := hpos.trans_le (hb.trans (mul_le_mul_of_nonneg_left
    (primeLayer_card_le hn (Finset.filter_subset _ _)) hc))
  exact prime_of_primeCount_pos (pos_of_mul_pos_right h hc)

/-! ### Balanced rough triples and the cosine fold -/

/-- The cosine sum of three complementary log angles factors into three sines. -/
theorem trig_cosine_fold_triple_identity (x₁ x₂ x₃ : ℝ) (hsum : x₁ + x₂ + x₃ = Real.pi / 2) :
    1 - Real.cos (2 * x₁) - Real.cos (2 * x₂) - Real.cos (2 * x₃) =
      -4 * Real.sin x₁ * Real.sin x₂ * Real.sin x₃ := by
  have hx3 : x₃ = Real.pi / 2 - (x₁ + x₂) := by linarith
  rw [hx3]
  have h1 : 2 * (Real.pi / 2 - (x₁ + x₂)) = Real.pi - 2 * (x₁ + x₂) := by ring
  rw [h1, Real.cos_pi_sub, Real.sin_pi_div_two_sub]
  rw [Real.cos_two_mul, Real.cos_two_mul, Real.cos_two_mul, Real.cos_add]
  have s1 := Real.sin_sq_add_cos_sq x₁
  have s2 := Real.sin_sq_add_cos_sq x₂
  nlinarith

theorem trig_cosine_fold_triple_neg {x₁ x₂ x₃ : ℝ}
    (h1 : 0 < x₁) (h2 : 0 < x₂) (h3 : 0 < x₃) (hsum : x₁ + x₂ + x₃ = Real.pi / 2) :
    1 - Real.cos (2 * x₁) - Real.cos (2 * x₂) - Real.cos (2 * x₃) < 0 := by
  rw [trig_cosine_fold_triple_identity x₁ x₂ x₃ hsum]
  have hp1 : x₁ < Real.pi := by linarith [Real.pi_pos]
  have hp2 : x₂ < Real.pi := by linarith [Real.pi_pos]
  have hp3 : x₃ < Real.pi := by linarith [Real.pi_pos]
  have hs1 : 0 < Real.sin x₁ := Real.sin_pos_of_pos_of_lt_pi h1 hp1
  have hs2 : 0 < Real.sin x₂ := Real.sin_pos_of_pos_of_lt_pi h2 hp2
  have hs3 : 0 < Real.sin x₃ := Real.sin_pos_of_pos_of_lt_pi h3 hp3
  nlinarith [mul_pos (mul_pos hs1 hs2) hs3]

/-- A rough triple has all singleton factors below the cut and all pairs above it. -/
theorem sqrtRough_squarefree_triple_balanced {n p₁ p₂ p₃ : ℕ}
    (hp₁ : n.sqrt < p₁) (h12 : p₁ < p₂)
    (hupper : p₁ * p₂ * p₃ < (n + 1) ^ 2) :
    n < p₁ * p₂ ∧ p₃ ≤ n := by
  have hsq : n + 1 ≤ p₁ * p₁ := by
    have h := Nat.sqrt_lt.mp hp₁
    exact Nat.succ_le_of_lt h
  have h12_gt : n + 1 < p₁ * p₂ := by
    have : p₁ * p₁ < p₁ * p₂ := Nat.mul_lt_mul_of_pos_left h12 (by omega)
    omega
  constructor
  · omega
  · by_contra! hgt
    have hp3 : n + 1 ≤ p₃ := hgt
    have hprod : (n + 1) * (n + 1) < p₁ * p₂ * p₃ := by
      calc
        (n + 1) * (n + 1) < (p₁ * p₂) * (n + 1) :=
          Nat.mul_lt_mul_of_pos_right h12_gt (by omega)
        _ ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul_left _ hp3
    rw [← pow_two] at hprod
    omega

open scoped ArithmeticFunction.Moebius

/-- The cosine profile on the divisors below the square-root cut. -/
noncomputable def cosineFold (n m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors with d ≤ n, (μ d : ℝ) * Real.cos (Real.pi * Real.log d / Real.log m)

/-- The angle for one prime in the cosine factorization. -/
noncomputable def primeLogAngle (m p : ℕ) : ℝ :=
  Real.pi * Real.log p / (2 * Real.log m)

theorem sqrtRough_squarefree_triple_divisors {n p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (hcut : n.sqrt < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hupper : p₁ * p₂ * p₃ < (n + 1) ^ 2) :
    ((p₁ * p₂ * p₃).divisors.filter (· ≤ n)) = {1, p₁, p₂, p₃} := by
  obtain ⟨hpair, hlast⟩ := sqrtRough_squarefree_triple_balanced hcut h12 hupper
  have h13 : n < p₁ * p₃ := hpair.trans_le (Nat.mul_le_mul_left _ h23.le)
  have h23' : n < p₂ * p₃ := h13.trans_le (Nat.mul_le_mul_right _ h12.le)
  have hall : n < p₁ * p₂ * p₃ := hpair.trans_le
    (Nat.le_mul_of_pos_right _ h₃.pos)
  have hne := Nat.mul_ne_zero (Nat.mul_ne_zero h₁.ne_zero h₂.ne_zero) h₃.ne_zero
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro ⟨⟨hd, _⟩, hd_le⟩
    obtain ⟨a, c, ha, hc, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨b, e, hb, he, rfl⟩ := Nat.dvd_mul.mp ha
    rcases h₁.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
      rcases h₂.eq_one_or_self_of_dvd e he with rfl | rfl <;>
      rcases h₃.eq_one_or_self_of_dvd c hc with rfl | rfl <;>
      simp_all only [one_mul, mul_one, true_or, or_true, not_le_of_gt]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨one_dvd _, hne⟩, by omega⟩
    · exact ⟨⟨(Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _), hne⟩,
        h12.le.trans (h23.le.trans hlast)⟩
    · exact ⟨⟨(Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _), hne⟩, h23.le.trans hlast⟩
    · exact ⟨⟨Nat.dvd_mul_left _ _, hne⟩, hlast⟩

theorem sqrtRough_squarefree_triple_cosine_fold {n p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (hcut : n.sqrt < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hupper : p₁ * p₂ * p₃ < (n + 1) ^ 2) :
    let m := p₁ * p₂ * p₃
    let x₁ := primeLogAngle m p₁
    let x₂ := primeLogAngle m p₂
    let x₃ := primeLogAngle m p₃
    cosineFold n m = -4 * Real.sin x₁ * Real.sin x₂ * Real.sin x₃ ∧ cosineFold n m < 0 := by
  let m := p₁ * p₂ * p₃
  change cosineFold n m = _ ∧ cosineFold n m < 0
  have hp₁ : (1 : ℝ) < p₁ := by exact_mod_cast h₁.one_lt
  have hp₂ : (1 : ℝ) < p₂ := by exact_mod_cast h₂.one_lt
  have hp₃ : (1 : ℝ) < p₃ := by exact_mod_cast h₃.one_lt
  have hl : Real.log m = Real.log p₁ + Real.log p₂ + Real.log p₃ := by
    dsimp [m]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  have hlpos : 0 < Real.log m := by
    rw [hl]
    exact add_pos (add_pos (Real.log_pos hp₁) (Real.log_pos hp₂)) (Real.log_pos hp₃)
  have hx (p : ℕ) (hp : (1 : ℝ) < p) : 0 < primeLogAngle m p := by
    exact div_pos (mul_pos Real.pi_pos (Real.log_pos hp)) (mul_pos (by norm_num) hlpos)
  have hsum : primeLogAngle m p₁ + primeLogAngle m p₂ + primeLogAngle m p₃ = Real.pi / 2 := by
    unfold primeLogAngle
    field_simp [hlpos.ne']
    rw [hl]
  have hfold : cosineFold n m =
      1 - Real.cos (2 * primeLogAngle m p₁) - Real.cos (2 * primeLogAngle m p₂) -
        Real.cos (2 * primeLogAngle m p₃) := by
    have hang (p : ℕ) : 2 * primeLogAngle m p = Real.pi * Real.log p / Real.log m := by
      unfold primeLogAngle
      ring
    simp [cosineFold, m, sqrtRough_squarefree_triple_divisors h₁ h₂ h₃ hcut h12 h23 hupper,
      h₁.ne_one.symm, h₂.ne_one.symm, h₃.ne_one.symm, h12.ne, h23.ne, (h12.trans h23).ne,
      h₁, h₂, h₃, ArithmeticFunction.moebius_apply_prime, hang]
    ring
  rw [hfold]
  exact ⟨trig_cosine_fold_triple_identity _ _ _ hsum,
    trig_cosine_fold_triple_neg (hx _ hp₁) (hx _ hp₂) (hx _ hp₃) hsum⟩

theorem sqrtRough_squarefree_triple_foldedMoment_zero {n p₁ p₂ p₃ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime)
    (hcut : n.sqrt < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hupper : p₁ * p₂ * p₃ < (n + 1) ^ 2) :
    SelfDualOrderIdealSpectrum.foldedMoment n 0 (p₁ * p₂ * p₃) = -2 := by
  simp [SelfDualOrderIdealSpectrum.foldedMoment,
    sqrtRough_squarefree_triple_divisors h₁ h₂ h₃ hcut h12 h23 hupper,
    h₁.ne_one.symm, h₂.ne_one.symm, h₃.ne_one.symm, h12.ne, h23.ne, (h12.trans h23).ne,
    ArithmeticFunction.moebius_apply_prime, h₁, h₂, h₃]
  norm_num

/-! ### Parity projections -/

theorem damped_even_layer {α : Type*} (s : Finset α) (k : α → ℕ) (t : ℝ) :
    ((∑ a ∈ s, t ^ k a) + (∑ a ∈ s, (-t) ^ k a)) / 2 =
      ∑ a ∈ s with Even (k a), t ^ k a := by
  classical
  rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Even (k a)
  · simp only [h, ↓reduceIte, h.neg_pow]
    ring
  · simp only [h, ↓reduceIte, (Nat.not_even_iff_odd.mp h).neg_pow]
    ring

theorem damped_odd_layer {α : Type*} (s : Finset α) (k : α → ℕ) (t : ℝ) :
    ((∑ a ∈ s, t ^ k a) - (∑ a ∈ s, (-t) ^ k a)) / 2 =
      ∑ a ∈ s with Odd (k a), t ^ k a := by
  classical
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Even (k a)
  · simp only [Nat.not_odd_iff_even.mpr h, ↓reduceIte, h.neg_pow]
    ring
  · have ho := Nat.not_even_iff_odd.mp h
    simp only [ho, ↓reduceIte, ho.neg_pow]
    ring

/-- The doubled-even difference for an arbitrary weight is its signed parity sum. -/
theorem sum_sub_doubled_even {α : Type*} (s : Finset α) (k : α → ℕ) (w : α → ℝ) :
    (∑ a ∈ s, w a) - 2 * (∑ a ∈ s with Even (k a), w a) =
      -(∑ a ∈ s, (-1 : ℝ) ^ k a * w a) := by
  classical
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : Even (k a)
  · simp only [h, ↓reduceIte, h.neg_one_pow, one_mul]
    ring
  · simp [h, (Nat.not_even_iff_odd.mp h).neg_one_pow]

/-- Doubling only the even layers removes exactly the signed projection. -/
theorem damped_sub_doubled_even_layer {α : Type*} (s : Finset α) (k : α → ℕ) (t : ℝ) :
    (∑ a ∈ s, t ^ k a) - 2 * (∑ a ∈ s with Even (k a), t ^ k a) =
      -(∑ a ∈ s, (-t) ^ k a) := by
  rw [← damped_even_layer]
  ring

/-- The doubled-even endpoint profiles give the same value as the prime profile.
This is a linear identity on profiles, including all smooth profiles with zero boundary value. -/
theorem folded_boundary_parity_obstruction (ψ : ℝ → ℝ) (hψ : ψ 1 = 0) :
    (2 * (ψ 0 - ψ 0) + 2 * (ψ 0 - ψ 1)) / 2 = ψ 0 := by
  rw [hψ]
  ring

end LegendreConjecture.PositiveDampedPrimeCertificates

end
