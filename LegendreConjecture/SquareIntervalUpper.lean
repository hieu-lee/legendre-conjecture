module

public import LegendreConjecture.IntervalSieve
public import LegendreConjecture.PrimeCounts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# A second-moment upper sieve for the prime count in a square interval

The dual weights supported up to a cutoff give a diagonal quadratic form.
Their rounding loss depends only on the cutoff, so the bound is uniform in
the starting point of the interval.
-/

public section

namespace LegendreConjecture

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem filter_Icc_dvd_eq_divisors {R k : ℕ} (hk : 0 < k) (hR : k ≤ R) :
    (Icc 1 R).filter (· ∣ k) = k.divisors := by
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  exact ⟨fun h ↦ ⟨h.2, hk.ne'⟩,
    fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 hk, (Nat.le_of_dvd hk h.1).trans hR⟩, h.1⟩⟩

private theorem sum_moebius_complement {t k : ℕ} (ht : 0 < t) (hk : 0 < k) :
    (∑ d ∈ k.divisors with t ∣ d, μ (k / d)) = if t = k then 1 else 0 := by
  rw [sum_filter]
  have hflip := Nat.sum_div_divisors k fun d ↦ if t ∣ k / d then μ d else 0
  have hchange : (∑ d ∈ k.divisors, if t ∣ d then μ (k / d) else 0) =
      ∑ d ∈ k.divisors, if t ∣ k / d then μ d else 0 := by
    rw [← hflip]
    apply sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk.ne']
  rw [hchange]
  by_cases htk : t ∣ k
  · have hpred (d : ℕ) (hd : d ∈ k.divisors) : t ∣ k / d ↔ d ∣ k / t := by
      rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_divisors hd), Nat.dvd_div_iff_mul_dvd htk,
        Nat.mul_comm]
    rw [sum_congr rfl (fun d hd ↦ if_congr (hpred d hd) rfl rfl),
      ← sum_filter, Nat.divisors_filter_dvd_of_dvd hk.ne' (Nat.div_dvd_of_dvd htk),
      ← coe_zeta_mul_apply, coe_zeta_mul_moebius, ArithmeticFunction.one_apply]
    have hiff : k / t = 1 ↔ t = k := by
      constructor
      · intro h
        simpa only [h, Nat.one_mul] using Nat.div_mul_cancel htk
      · rintro rfl
        exact Nat.div_self ht
    simp only [hiff]
  · rw [ite_eq_right (show t ≠ k from fun h ↦ htk (h ▸ dvd_refl _))]
    apply sum_eq_zero
    intro d hd
    apply ite_eq_right
    exact fun h ↦ htk (h.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)))

private noncomputable def upperSieveWeights (R : ℕ) (b : ℕ → ℝ) (d : ℕ) : ℝ :=
  d * ∑ k ∈ Icc 1 R with d ∣ k, (μ (k / d) : ℝ) * b k

private theorem upperSieveWeights_inverse {R t : ℕ} (ht : t ∈ Icc 1 R) (b : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R with t ∣ d, upperSieveWeights R b d / d) = b t := by
  let S := Icc 1 R
  have hpos (d : ℕ) (hd : d ∈ S) : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hd).1)
  have hdiv (d : ℕ) (hd : d ∈ S) : upperSieveWeights R b d / d =
      ∑ k ∈ S, if d ∣ k then (μ (k / d) : ℝ) * b k else 0 := by
    rw [upperSieveWeights, mul_div_cancel_left₀ _ (hpos d hd), sum_filter]
  change (∑ d ∈ S with t ∣ d, _) = _
  rw [sum_congr rfl (fun d hd ↦ hdiv d (mem_filter.mp hd).1), sum_comm]
  have term (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ S with t ∣ d, if d ∣ k then (μ (k / d) : ℝ) * b k else 0) =
      if t = k then b k else 0 := by
    rw [← sum_filter, filter_comm, filter_Icc_dvd_eq_divisors (mem_Icc.mp hk).1 (mem_Icc.mp hk).2,
      ← sum_mul, ← Int.cast_sum, sum_moebius_complement (mem_Icc.mp ht).1 (mem_Icc.mp hk).1]
    split <;> simp_all
  rw [sum_congr rfl term, sum_ite_eq_of_mem S t b ht]


private theorem upperSieve_diagonal (R : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, w d * w e / (Nat.lcm d e : ℝ)) =
      ∑ t ∈ Icc 1 R, (t.totient : ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w d / d) ^ 2 := by
  let S := Icc 1 R
  let v (t d : ℕ) : ℝ := if t ∣ d then w d / d else 0
  have hf (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) : w d * w e / (Nat.lcm d e : ℝ) =
      ∑ t ∈ S, (t.totient : ℝ) * (v t d * v t e) := by
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hg0 := Nat.gcd_pos_of_pos_left e hd0
    have hgR := (Nat.gcd_le_left e hd0).trans (mem_Icc.mp hd).2
    have htot : (∑ t ∈ S with t ∣ d.gcd e, (t.totient : ℝ)) = d.gcd e := by
      rw [filter_Icc_dvd_eq_divisors hg0 hgR, ← Nat.cast_sum, Nat.sum_totient]
    have hf' (t : ℕ) : (t.totient : ℝ) * (v t d * v t e) =
        (if t ∣ d.gcd e then (t.totient : ℝ) else 0) * (w d / d * (w e / e)) := by
      by_cases hdv : t ∣ d <;> by_cases hev : t ∣ e <;> simp [v, Nat.dvd_gcd_iff, hdv, hev]
    simp_rw [hf', ← sum_mul, ← sum_filter, htot]
    have hid : (d.gcd e : ℝ) * (d.lcm e : ℝ) = (d : ℝ) * e := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    field_simp [show (d : ℝ) ≠ 0 by positivity, show (e : ℝ) ≠ 0 by positivity,
      show (d.lcm e : ℝ) ≠ 0 by exact_mod_cast (Nat.lcm_pos hd0 he0).ne']
    linear_combination -(w d * w e) * hid
  change (∑ d ∈ S, ∑ e ∈ S, _) = ∑ t ∈ S, _
  rw [sum_congr rfl fun d hd ↦ sum_congr rfl (hf d hd)]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_filter, sq, sum_mul_sum, mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]

private theorem multiple_count_error (A H : ℕ) {d : ℕ} (hd : 0 < d) :
    |(#{m ∈ Ioc A (A + H) | d ∣ m} : ℝ) - H / d| ≤ 1 := by
  let c := #{m ∈ Ioc A (A + H) | d ∣ m}
  have hZ := multiples_in_interval (Nat.le_add_right A H) d
  have hc : c + A / d = (A + H) / d := by dsimp [c]; omega
  have hnum : d * c + (A + H) % d = H + A % d := by
    have h1 := Nat.mod_add_div A d
    have h2 := Nat.mod_add_div (A + H) d
    rw [← hc, Nat.mul_add] at h2
    omega
  have heq : (d : ℝ) * c + (((A + H) % d : ℕ) : ℝ) = H + ((A % d : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have ha : ((A % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt A hd
  have hb : (((A + H) % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt (A + H) hd
  change |(c : ℝ) - H / d| ≤ 1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [abs_le]
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) (A % d),
    Nat.cast_nonneg (α := ℝ) ((A + H) % d)]


private theorem upperSieve_moment (A H R : ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ Ioc A (A + H), (∑ d ∈ Icc 1 R with d ∣ m, w d) ^ 2) ≤
      H * (∑ t ∈ Icc 1 R, (t.totient : ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w d / d) ^ 2) +
        (∑ d ∈ Icc 1 R, |w d|) ^ 2 := by
  let S := Icc 1 R
  let I := Ioc A (A + H)
  have hprod (m d e : ℕ) : (if d ∣ m then w d else 0) * (if e ∣ m then w e else 0) =
      if d.lcm e ∣ m then w d * w e else 0 := by
    by_cases hd : d ∣ m <;> by_cases he : e ∣ m <;> simp [Nat.lcm_dvd_iff, hd, he]
  have hsum : (∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2) =
      ∑ d ∈ S, ∑ e ∈ S, (#{m ∈ I | d.lcm e ∣ m} : ℝ) * (w d * w e) := by
    simp_rw [sum_filter, sq, sum_mul_sum, hprod]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2) ≤ _
  rw [hsum, ← upperSieve_diagonal, sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have he0 : 0 < e := (mem_Icc.mp he).1
  have herr := multiple_count_error A H (Nat.lcm_pos hd0 he0)
  change |(#{m ∈ I | d.lcm e ∣ m} : ℝ) - H / (d.lcm e : ℝ)| ≤ 1 at herr
  have hmul : ((#{m ∈ I | d.lcm e ∣ m} : ℝ) - H / (d.lcm e : ℝ)) * (w d * w e) ≤
      |w d| * |w e| := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul (w d)]
    exact (mul_le_mul_of_nonneg_right herr (by positivity)).trans_eq (one_mul _)
  linear_combination hmul


private theorem upperSieve_prime_bound {A H R : ℕ} (hR : 1 ≤ R) (hA : R ≤ A) (b : ℕ → ℝ) :
    (#{p ∈ Ioc A (A + H) | p.Prime} : ℝ) *
        (∑ k ∈ Icc 1 R, (μ k : ℝ) * b k) ^ 2 ≤
      H * (∑ k ∈ Icc 1 R, (k.totient : ℝ) * b k ^ 2) +
        (∑ d ∈ Icc 1 R, |upperSieveWeights R b d|) ^ 2 := by
  let I := Ioc A (A + H)
  let S := Icc 1 R
  let w := upperSieveWeights R b
  have hsingle (p : ℕ) (hp : p ∈ I.filter Nat.Prime) : (S.filter (· ∣ p)) = {1} := by
    obtain ⟨hmem, hprime⟩ := mem_filter.mp hp
    have hlt := hA.trans_lt (mem_Ioc.mp hmem).1
    ext d
    simp only [mem_filter, mem_Icc, mem_singleton, S]
    constructor
    · rintro ⟨⟨_, hdR⟩, hd⟩
      exact (Nat.dvd_prime hprime).mp hd |>.resolve_right (fun h ↦ hlt.not_ge (h ▸ hdR))
    · rintro rfl
      exact ⟨⟨le_rfl, hR⟩, one_dvd _⟩
  have h1 : w 1 = ∑ k ∈ S, (μ k : ℝ) * b k := by simp [w, upperSieveWeights, S]
  have hminor : ( #(I.filter Nat.Prime) : ℝ) * (∑ k ∈ S, (μ k : ℝ) * b k) ^ 2 ≤
      ∑ m ∈ I, (∑ d ∈ S with d ∣ m, w d) ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply (sum_congr rfl ?_).le.trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _))
    intro p hp
    rw [hsingle _ hp, sum_singleton, h1]
  apply (hminor.trans (upperSieve_moment A H R w)).trans_eq
  congr 2
  apply sum_congr rfl
  intro t ht
  rw [upperSieveWeights_inverse ht]

private theorem sum_inv_sq_le_two (R : ℕ) :
    (∑ d ∈ Icc 1 R, (1 : ℝ) / d ^ 2) ≤ 2 := by
  rw [← Ico_add_one_right_eq_Icc]
  have hstep (d : ℕ) (hd : d ∈ Ico 1 (R + 1)) :
      (1 : ℝ) / d ^ 2 ≤ (-2 / (d + 1 : ℕ)) - (-2 / d) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
    push_cast
    field_simp
    nlinarith
  apply (sum_le_sum hstep).trans
  rw [sum_Ico_sub (fun d : ℕ ↦ -2 / (d : ℝ)) (by omega : 1 ≤ R + 1)]
  have hneg : -2 / ((R + 1 : ℕ) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  norm_num only [Nat.cast_one, div_one]
  linarith

/-- The sum of reciprocal squarefree integers through the cutoff. -/
noncomputable def squarefreeHarmonic (R : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 R with Squarefree k, 1 / (k : ℝ)

private theorem moebius_sq_weight (k : ℕ) :
    (μ k : ℝ) * ((μ k : ℝ) / k) = if Squarefree k then 1 / (k : ℝ) else 0 := by
  have hm := congrArg (fun v : ℤ ↦ (v : ℝ)) (moebius_sq (n := k))
  by_cases hk : Squarefree k <;> simp only [hk, ite_true, ite_false, Int.cast_pow, Int.cast_one,
    Int.cast_zero] at hm ⊢ <;> rw [← mul_div_assoc, ← sq, hm]
  simp

private theorem abs_upperSieveWeights_le (R d : ℕ) :
    |upperSieveWeights R (fun k ↦ (μ k : ℝ) / k) d| ≤
      ∑ k ∈ Icc 1 R with d ∣ k, (d : ℝ) / k := by
  rw [upperSieveWeights, abs_mul, Nat.abs_cast]
  grw [abs_sum_le_sum_abs, mul_sum]
  apply sum_le_sum
  intro k hk
  rw [abs_mul, abs_div, Nat.abs_cast]
  have h1 : |((μ (k/d) : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k/d)
  have h2 : |((μ k : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := k)
  calc
    _ ≤ (d : ℝ) * (1 * (1 / k)) := by gcongr
    _ = _ := by ring


private theorem sum_abs_upperSieveWeights_le (R : ℕ) :
    (∑ d ∈ Icc 1 R, |upperSieveWeights R (fun k ↦ (μ k : ℝ) / k) d|) ≤ 2 * R := by
  let S := Icc 1 R
  apply (sum_le_sum (fun d _ ↦ abs_upperSieveWeights_le R d)).trans
  simp_rw [sum_filter]
  rw [sum_comm]
  have hflip (k : ℕ) (hk : k ∈ S) :
      (∑ d ∈ S, if d ∣ k then (d : ℝ) / k else 0) =
        ∑ j ∈ S, if j ∣ k then (1 : ℝ) / j else 0 := by
    have hk0 := (mem_Icc.mp hk).1
    rw [← sum_filter, ← sum_filter, filter_Icc_dvd_eq_divisors hk0 (mem_Icc.mp hk).2,
      ← Nat.sum_div_divisors k (fun d ↦ (d : ℝ) / k)]
    apply sum_congr rfl
    intro j hj
    have hj0 := Nat.pos_of_mem_divisors hj
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hj) (by positivity : (j : ℝ) ≠ 0)]
    field_simp
  rw [sum_congr rfl hflip, sum_comm]
  have hrows (j : ℕ) (hj : j ∈ S) :
      (∑ k ∈ S, if j ∣ k then (1 : ℝ) / j else 0) ≤ R * (1 / (j : ℝ) ^ 2) := by
    have heq : S = Ioc 0 R := by ext k; simp [S]; omega
    rw [← sum_filter, sum_const, nsmul_eq_mul, heq, Nat.Ioc_filter_dvd_card_eq_div]
    have hj0 := (mem_Icc.mp hj).1
    have hdiv : ((R / j : ℕ) : ℝ) * j ≤ R := by exact_mod_cast Nat.div_mul_le_self R j
    field_simp
    linarith
  calc
    _ ≤ ∑ j ∈ S, (R : ℝ) * (1 / (j : ℝ)^2) := sum_le_sum hrows
    _ ≤ (R : ℝ) * 2 := by rw [← mul_sum]; gcongr; exact sum_inv_sq_le_two R
    _ = _ := mul_comm _ _

/-- The prime count past the cutoff has a uniform upper bound in an arbitrary interval
of length `H`. The error comes from pairs of divisor weights. -/
theorem card_primes_Ioc_mul_squarefreeHarmonic_sq_le {A H R : ℕ} (hR : 1 ≤ R) (hA : R ≤ A) :
    (#{p ∈ Ioc A (A + H) | p.Prime} : ℝ) * squarefreeHarmonic R ^ 2 ≤
      H * squarefreeHarmonic R + (2 * (R : ℝ)) ^ 2 := by
  have hs := upperSieve_prime_bound (H := H) hR hA (fun k ↦ (μ k : ℝ) / k)
  simp_rw [moebius_sq_weight, ← sum_filter] at hs
  apply hs.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [squarefreeHarmonic, sum_filter]
    apply sum_le_sum
    intro k hk
    have hk0 := (mem_Icc.mp hk).1
    have htot : (k.totient : ℝ) ≤ k := by exact_mod_cast Nat.totient_le k
    rw [← moebius_sq_weight]
    calc
      _ ≤ (k : ℝ) * ((μ k : ℝ) / k) ^ 2 := by gcongr
      _ = _ := by field_simp
  · apply pow_le_pow_left₀ (sum_nonneg (fun _ _ ↦ abs_nonneg _))
    exact sum_abs_upperSieveWeights_le R


private theorem log_le_two_mul_squarefreeHarmonic (R : ℕ) :
    Real.log (R + 1 : ℕ) ≤ 2 * squarefreeHarmonic R := by
  let S := Icc 1 R
  let d := S.filter Squarefree
  let f (a b : ℕ) : ℝ := 1 / (a : ℝ) * (1 / (b : ℝ) ^ 2)
  have h (m : ℕ) (hm : m ∈ S) :
      1 / (m : ℝ) ≤ ∑ a ∈ d, ∑ b ∈ S, if b ^ 2 * a = m then f a b else 0 := by
    obtain ⟨a, b, ha, hb, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos (mem_Icc.mp hm).1
    have had : a ∈ d := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨ha, ?_⟩, hsf⟩
      exact (Nat.le_of_dvd (mem_Icc.mp hm).1 (heq ▸ dvd_mul_left a (b ^ 2))).trans (mem_Icc.mp hm).2
    have hbS : b ∈ S := by
      refine mem_Icc.mpr ⟨hb, (Nat.le_of_dvd (mem_Icc.mp hm).1 ?_).trans (mem_Icc.mp hm).2⟩
      rw [← heq, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_right b b) a
    have hf : (1 : ℝ) / m = f a b := by rw [← heq]; simp [f, mul_comm]
    rw [hf]
    apply le_trans _ (single_le_sum (f := fun a ↦
      ∑ b ∈ S, if b ^ 2 * a = m then f a b else 0) (fun _ _ ↦ by dsimp [f]; positivity) had)
    convert! single_le_sum (f := fun b ↦ if b ^ 2 * a = m then f a b else 0)
      (fun _ _ ↦ by dsimp [f]; positivity) hbS using 1
    rw [ite_eq_left heq]
  have hH : Real.log (R + 1 : ℕ) ≤ ∑ k ∈ S, (1 : ℝ) / k := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div, S]
      using log_add_one_le_harmonic R
  apply (hH.trans (sum_le_sum h)).trans
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  have hinner (a b : ℕ) : (∑ m ∈ S, if b ^ 2 * a = m then f a b else 0) ≤ f a b := by
    classical
    by_cases hmem : b ^ 2 * a ∈ S
    · simp [hmem]
    · simp only [sum_ite_eq, hmem, ite_false]
      exact mul_nonneg (by positivity) (by positivity)
  calc
    _ ≤ ∑ a ∈ d, ∑ b ∈ S, f a b := sum_le_sum (fun a _ ↦ sum_le_sum fun b _ ↦ hinner a b)
    _ = squarefreeHarmonic R * ∑ b ∈ S, 1 / (b : ℝ) ^ 2 := by
      rw [squarefreeHarmonic, sum_mul_sum]
    _ ≤ squarefreeHarmonic R * 2 := by
      apply mul_le_mul_of_nonneg_left (sum_inv_sq_le_two R)
      exact sum_nonneg (fun _ _ ↦ by positivity)
    _ = _ := mul_comm _ _


private theorem four_mul_squarefreeHarmonic_sqrt (n : ℕ) :
    Real.log n ≤ 4 * squarefreeHarmonic n.sqrt := by
  have hs : (n : ℝ) ≤ ((n.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le
  by_cases hn : n = 0
  · simp [hn, squarefreeHarmonic]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < n) hs
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact hlog.trans (by linarith only [log_le_two_mul_squarefreeHarmonic n.sqrt])

/-- Uniform upper bound for the prime count in every sufficiently large square interval. -/
theorem eventually_card_primesBetweenSquares_mul_log_le {c : ℝ} (hc : 8 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (primesBetweenSquares n).card * Real.log n ≤ c * n := by
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (64 / (c - 8))
  filter_upwards [hlog, Filter.eventually_ge_atTop 1] with n hn hn1
  let G := squarefreeHarmonic n.sqrt
  have hG := four_mul_squarefreeHarmonic_sqrt n
  change Real.log n ≤ 4 * G at hG
  change 64 / (c - 8) ≤ Real.log n at hn
  have hδ : 0 < c - 8 := sub_pos.mpr hc
  have hpG : 0 < G := by linarith [show 0 < (64:ℝ) / (c - 8) by positivity]
  have hs1 : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using hn1)
  have hsN : n.sqrt ≤ n ^ 2 :=
    (Nat.sqrt_le_self n).trans (Nat.le_self_pow (by decide) n)
  have h := card_primes_Ioc_mul_squarefreeHarmonic_sq_le (H := 2 * n) hs1 hsN
  have heq : (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime = primesBetweenSquares n := by
    ext m
    simp only [mem_primesBetweenSquares, mem_filter, mem_Ioc, Set.mem_Ioo]
    constructor <;> rintro ⟨⟨hl,hu⟩, hp⟩ <;> refine ⟨⟨hl, ?_⟩, hp⟩ <;> nlinarith
  rw [heq] at h
  change _ ≤ ((2 * n : ℕ) : ℝ) * G + (2 * (n.sqrt : ℝ)) ^ 2 at h
  push_cast at h
  have hs : (n.sqrt : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hbound : ((primesBetweenSquares n).card : ℝ) * G ^ 2 ≤ 2 * n * G + 4 * n := by
    linarith [show (2 * (n.sqrt : ℝ)) ^ 2 = 4 * (n.sqrt : ℝ) ^ 2 by ring]
  have hmargin : 16 ≤ (c - 8) * G := by
    have := (div_le_iff₀ hδ).mp hn
    nlinarith [mul_le_mul_of_nonneg_right hG hδ.le]
  have hmul := mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (α := ℝ) n)
  apply (mul_le_mul_iff_left₀ hpG).mp
  have htransfer := mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ (primesBetweenSquares n).card by
    positivity)
  nlinarith [mul_le_mul_of_nonneg_right htransfer hpG.le]


/-- A positive proportion of the roots in every sufficiently large dyadic block have
at least the specified number of primes in their square interval. -/
theorem eventually_many_prime_rich_square_intervals {b r : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (hbr : b + 16 * r < 3 / 2) :
    ∀ᶠ N : ℕ in Filter.atTop, r * N <
      (#{n ∈ Ico N (2 * N) | b * N < (primesBetweenSquares n).card * Real.log N} : ℝ) := by
  let c := 8 + (3 / 2 - b - 16 * r) / (4 * r)
  have hc : 8 < c := by
    apply lt_add_of_pos_right _ (div_pos (by linarith) (by positivity))
  have hmain : b + 2 * c * r < 3 / 2 := by dsimp [c]; field_simp; linarith
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (eventually_card_primesBetweenSquares_mul_log_le hc)
  have hP := tendsto_sum_card_primesBetweenSquares (a := 1) (b := 2) (by decide) (by decide)
  norm_num at hP
  filter_upwards [hP.eventually_const_lt hmain, Filter.eventually_ge_atTop N₀,
    Filter.eventually_gt_atTop 1] with N htotal hNN hN
  let I := Ico N (2 * N)
  let rich (n : ℕ) := b * N < (primesBetweenSquares n).card * Real.log N
  have hupper (n : ℕ) (hn : n ∈ I) : (primesBetweenSquares n).card * Real.log N ≤
      b * N + (if rich n then 2 * c * N else 0) := by
    by_cases hh : rich n
    · rw [ite_eq_left hh]
      have hlo := (mem_Ico.mp hn).1
      have hhi : (n : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Ico.mp hn).2.le
      have hlog : Real.log N ≤ Real.log n :=
        Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hlo)
      have hprime := hN₀ n (hNN.trans hlo)
      have hmul := mul_le_mul_of_nonneg_left hlog
        (Nat.cast_nonneg (α := ℝ) (primesBetweenSquares n).card)
      nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) N),
        mul_le_mul_of_nonneg_left hhi (show 0 ≤ c by linarith)]
    · simpa only [ite_eq_right hh, add_zero] using le_of_not_gt hh
  have hsum := sum_le_sum hupper
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const,
    nsmul_eq_mul] at hsum
  have hcard : I.card = N := by simp only [I, Nat.card_Ico]; omega
  rw [hcard] at hsum
  change r * N < ((I.filter rich).card : ℝ)
  by_contra! hbad
  have hprod := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 2 * c * N by
    have : 0 ≤ c := by linarith
    positivity)
  have hlt := (lt_div_iff₀ (show 0 < (N : ℝ)^2 by positivity)).mp htotal
  change (b + 2 * c * r) * (N : ℝ)^2 <
    (∑ n ∈ I, ((primesBetweenSquares n).card : ℝ)) * Real.log N at hlt
  linarith only [hsum, hprod, hlt]

end LegendreConjecture

/-- info: 'LegendreConjecture.eventually_many_prime_rich_square_intervals' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.eventually_many_prime_rich_square_intervals
