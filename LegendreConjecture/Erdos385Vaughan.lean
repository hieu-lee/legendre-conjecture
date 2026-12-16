module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided Vaughan decomposition

The remainder on each side is supported on composite integers admitting
a factorization with both factors large. The short part uses only Möbius
and Mangoldt coefficients below the cutoff and a prime-power correction.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Vaughan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def trunc (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

def tail (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - trunc U f

theorem trunc_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    trunc U f n = if n ≤ U then f n else 0 := rfl

theorem tail_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    tail U f n = if U < n then f n else 0 := by
  change f n - trunc U f n = _
  rw [trunc_apply]
  by_cases h : n ≤ U
  · simp [h, not_lt.mpr h]
  · simp [h, not_le.mp h]

/-- A sum over prime powers larger than the cutoff that divide the cofactor. -/
def cofactor (U : ℕ) : ArithmeticFunction ℝ := tail U vonMangoldt * ζ

theorem cofactor_apply (U n : ℕ) :
    cofactor U n = ∑ d ∈ n.divisors with U < d, vonMangoldt d := by
  rw [cofactor, coe_mul_zeta_apply, sum_filter]
  simp only [tail_apply]

theorem cofactor_le (U n : ℕ) : cofactor U n ≤ Real.log n := by
  rw [cofactor_apply, ← vonMangoldt_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)

theorem cofactor_nonneg (U n : ℕ) : 0 ≤ cofactor U n := by
  rw [cofactor_apply]
  exact sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem cofactor_zero {n U : ℕ} (hn : n ≤ U) : cofactor U n = 0 := by
  rw [cofactor_apply]
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd, h⟩ := mem_filter.mp hd
  obtain ⟨hd, hn'⟩ := Nat.mem_divisors.mp hd
  exact False.elim (h.not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hd).trans hn))

def short (U V : ℕ) : ArithmeticFunction ℝ :=
  trunc V vonMangoldt + trunc U μ * log - trunc U μ * trunc V vonMangoldt * ζ

def remainder (U V : ℕ) : ArithmeticFunction ℝ := tail U μ * cofactor V

theorem decomposition (U V : ℕ) : vonMangoldt = short U V + remainder U V := by
  have h : (μ : ArithmeticFunction ℝ) * (trunc V vonMangoldt * ζ) =
      trunc V vonMangoldt := by
    rw [mul_comm (trunc V vonMangoldt), ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  have hc : cofactor V = log - trunc V vonMangoldt * ζ := by
    rw [cofactor, tail, sub_mul, vonMangoldt_mul_zeta]
  rw [short, remainder, hc, tail, sub_mul, mul_sub (μ : ArithmeticFunction ℝ),
    h, moebius_mul_log_eq_vonMangoldt, mul_sub, mul_assoc (trunc U μ)]
  ring

theorem remainder_apply (U V n : ℕ) :
    remainder U V n = ∑ z ∈ n.divisorsAntidiagonal with U < z.1 ∧ V < z.2,
      (μ z.1 : ℝ) * cofactor V z.2 := by
  rw [remainder, ArithmeticFunction.mul_apply, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  rw [tail_apply, intCoe_apply]
  by_cases h : U < z.1
  · by_cases h' : V < z.2
    · simp [h, h']
    · simp [h, h', cofactor_zero (not_lt.mp h')]
  · simp [h]

theorem remainder_support {U V n : ℕ} (hn : remainder U V n ≠ 0) :
    ∃ d e : ℕ, d * e = n ∧ U < d ∧ V < e ∧ Squarefree d ∧ 0 < cofactor V e := by
  rw [remainder_apply] at hn
  obtain ⟨⟨d, e⟩, hz, hne⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hd, he⟩ := mul_ne_zero_iff.mp hne
  obtain ⟨hm, hs⟩ := mem_filter.mp hz
  exact ⟨d, e, (Nat.mem_divisorsAntidiagonal.mp hm).1, hs.1, hs.2,
    moebius_ne_zero_iff_squarefree.mp (by exact_mod_cast hd),
    (cofactor_nonneg _ _).lt_of_ne he.symm⟩

theorem remainder_composite {U V n : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hn : remainder U V n ≠ 0) :
    1 < n ∧ ¬n.Prime := by
  obtain ⟨d, e, rfl, hd, he, _⟩ := remainder_support hn
  exact ⟨one_lt_mul_of_le_of_lt (by omega) (by omega),
    Nat.not_prime_mul (by omega) (by omega)⟩

theorem remainder_zero_prime {U V p : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hp : p.Prime) :
    remainder U V p = 0 :=
  Classical.byContradiction fun hn => (remainder_composite hU hV hn).2 hp

/-- The actual weight on primes, with no contribution from proper powers. -/
def primeLog (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

def correctedShort (U V n : ℕ) : ℝ := short U V n + (primeLog n - vonMangoldt n)

theorem corrected_decomposition (U V n : ℕ) :
    primeLog n = correctedShort U V n + remainder U V n := by
  have he := DFunLike.congr_fun (decomposition U V) n
  change vonMangoldt n = short U V n + remainder U V n at he
  unfold correctedShort
  linarith

theorem primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

theorem primeLog_pos_iff {n : ℕ} : 0 < primeLog n ↔ n.Prime := by
  unfold primeLog
  split
  · rename_i hp
    exact iff_of_true (Real.log_pos (by exact_mod_cast hp.one_lt)) hp
  · simp_all

/-- The distinct small primes of the integer. -/
def smallFactors (U n : ℕ) := n.primeFactors.filter (· ≤ U)

theorem smallFactors_dvd (U n : ℕ) : (∏ p ∈ smallFactors U n, p) ∣ n :=
  (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem truncated_sieve_full {U n : ℕ} (hn : n ≠ 0)
    (h : (∏ p ∈ smallFactors U n, p) ≤ U) :
    (trunc U μ * ζ) n = (1 : ArithmeticFunction ℝ) (∏ p ∈ smallFactors U n, p) := by
  let D := ∏ p ∈ smallFactors U n, p
  have hd : D ∣ n := smallFactors_dvd U n
  have hd₀ : 0 < D := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
  rw [← coe_moebius_mul_coe_zeta, coe_mul_zeta_apply, coe_mul_zeta_apply]
  have hs : D.divisors ⊆ n.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hi).trans hd, hn⟩
  rw [← sum_subset hs (f := fun i => trunc U μ i) (by
    intro i hi hnot
    by_contra hne
    rw [trunc_apply] at hne
    split at hne
    · rename_i hiU
      have hsf : Squarefree i := moebius_ne_zero_iff_squarefree.mp (by
        rw [intCoe_apply] at hne
        exact_mod_cast hne)
      have his : i.primeFactors ⊆ smallFactors U n := by
        intro p hp
        exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hi) hn hp,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
            (Nat.mem_primeFactors.mp hp).2.1).trans hiU⟩
      apply hnot
      refine Nat.mem_divisors.mpr ⟨?_, hd₀.ne'⟩
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      exact prod_dvd_prod_of_subset _ _ id his
    · exact hne rfl)]
  refine sum_congr rfl fun i hi => ?_
  rw [trunc_apply, ite_eq_left ((Nat.le_of_dvd hd₀ (Nat.dvd_of_mem_divisors hi)).trans h)]

private theorem positive_tail {U n : ℕ} (hU : 1 ≤ U)
    (hp : 0 < (tail U μ * ζ) n) :
    U < ∏ p ∈ smallFactors U n, p := by
  have hn : n ≠ 0 := by rintro rfl; simp at hp
  have hn₁ : n ≠ 1 := by
    rintro rfl
    rw [mul_apply_one, tail_apply, ite_eq_right (not_lt.mpr hU), zero_mul] at hp
    exact lt_irrefl _ hp
  by_contra! h
  rw [tail, sub_mul, coe_moebius_mul_coe_zeta] at hp
  change 0 < (1 : ArithmeticFunction ℝ) n - (trunc U μ * ζ) n at hp
  rw [one_apply_ne hn₁, truncated_sieve_full hn h] at hp
  by_cases he : (∏ p ∈ smallFactors U n, p) = 1
  · simp [he] at hp
    linarith
  · rw [one_apply_ne he] at hp
    linarith

/-- A positive remainder forces a large prime power, with enough distinct
small primes left after its removal to cross the cutoff. -/
theorem positive_remainder_structure {U V n : ℕ} (hU : 1 ≤ U) (hp : 0 < remainder U V n) :
    ∃ t k : ℕ, t * k = n ∧ V < k ∧ IsPrimePow k ∧
      U < ∏ p ∈ smallFactors U t, p := by
  rw [remainder, cofactor, mul_comm (tail V vonMangoldt), ← mul_assoc,
    ArithmeticFunction.mul_apply] at hp
  by_contra! h
  refine hp.not_ge (sum_nonpos fun z hz => ?_)
  rw [tail_apply]
  split
  · rename_i hk
    by_cases hzero : vonMangoldt z.2 = 0
    · rw [hzero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (not_lt.mp fun ht => (h z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1 hk
        (vonMangoldt_ne_zero_iff.mp hzero)).not_gt (positive_tail hU ht)) vonMangoldt_nonneg
  · rw [mul_zero]

private theorem crossing_subset {U : ℕ} (hU : 1 ≤ U) (S : Finset ℕ) (hs : ∀ p ∈ S, p ≤ U)
    (hp : U < ∏ p ∈ S, p) : ∃ T ⊆ S, U < (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ U^2 := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty] at hp; omega
  | @insert p S hn ih =>
    by_cases h : U < ∏ i ∈ S, i
    · obtain ⟨T, ht, hb⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi)) h
      exact ⟨T, ht.trans (subset_insert _ _), hb⟩
    · refine ⟨_, Subset.rfl, hp, ?_⟩
      rw [prod_insert hn, pow_two]
      exact Nat.mul_le_mul (hs p (mem_insert_self _ _)) (not_lt.mp h)

/-- The small-prime obstruction can always be localized to one subproduct
in (U,U²], made up of at least two distinct primes. -/
theorem positive_remainder_crossing {U V n : ℕ} (hU : 1 ≤ U) (hp : 0 < remainder U V n) :
    ∃ t k : ℕ, t * k = n ∧ V < k ∧ IsPrimePow k ∧
      ∃ T ⊆ smallFactors U t, 2 ≤ T.card ∧ U < (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ U^2 := by
  obtain ⟨t, k, he, hk, hpr, hh⟩ := positive_remainder_structure hU hp
  obtain ⟨T, ht, h₁, h₂⟩ := crossing_subset hU (smallFactors U t)
    (fun _ hi => (mem_filter.mp hi).2) hh
  refine ⟨t, k, he, hk, hpr, T, ht, ?_, h₁, h₂⟩
  by_contra! h
  have hpos : T.Nonempty := by
    by_contra! hem
    rw [hem, prod_empty] at h₁
    omega
  obtain ⟨p, rfl⟩ := card_eq_one.mp (show T.card = 1 by have := card_pos.mpr hpos; omega)
  rw [prod_singleton] at h₁
  exact h₁.not_ge (mem_filter.mp (ht (mem_singleton_self _))).2

end LegendreConjecture.Erdos385.Vaughan
