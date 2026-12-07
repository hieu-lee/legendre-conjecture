module

public import LegendreConjecture.Fourier.Antiderivative
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

/-!
# Certified Fixed-Scale Integer Interval Arithmetic & Transcendental Enclosures

This module implements pure-`ℤ` directed-rounding interval arithmetic at scale `B = 10^40`
(`ZInterval`), together with kernel-verified rational enclosures for:
- `2 / √π` (from Mathlib's `Real.pi_gt_d20` and `Real.pi_lt_d20`),
- `Real.exp (-z²)` (from Mathlib's `Real.exp_bound` + binary exponentiation),
- `erf z` (via exact telescoping Kummer FTC for `z ≤ 5` and asymptotic tail FTC for `z > 5`),
- `antiderivFn Γ S z` for any rational `Γ : ℚ`, `S : QPoly`, and `z : ℚ`.

All interval operations execute purely in GMP integer arithmetic (`Int.add`, `Int.mul`, `Int.ediv`)
with zero `ℚ` denominator blowup and zero custom axioms.
-/

@[expose] public section

namespace Fourier

open Real MeasureTheory Filter Topology

/-! ### Part 1: Fixed-Scale Integer Interval Arithmetic (`B = 10^40`) -/

/-- Fixed denominator scale `B = 10^40` (133-bit integer precision). -/
def B : ℕ := 10 ^ 40

theorem B_pos : 0 < B := by norm_num [B]

theorem BR_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast B_pos

/-- Ceiling integer division `⌈a / d⌉` for `d > 0`. -/
def cdiv (a : ℤ) (d : ℕ) : ℤ := -Int.ediv (-a) d

theorem ediv_le_div_real (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (Int.ediv a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h1 : Int.ediv a d * (d : ℤ) ≤ a := by
    have hmod := Int.mul_ediv_add_emod a (d : ℤ)
    have hrem : 0 ≤ a % (d : ℤ) := Int.emod_nonneg a (by exact_mod_cast (Nat.ne_of_gt hd))
    change (a / (d : ℤ)) * (d : ℤ) ≤ a
    linarith
  exact_mod_cast h1

theorem div_real_le_cdiv (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdiv a d : ℝ) := by
  have h := ediv_le_div_real (-a) hd
  simp only [cdiv, Int.cast_neg, neg_div] at h ⊢
  linarith

/-- Closed interval `[lo / B, hi / B] ⊆ ℝ` represented by two integers. -/
structure ZInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace ZInterval

/-- Containment predicate `x ∈ [I.lo / B, I.hi / B]`. -/
def mem (I : ZInterval) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (B : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (B : ℝ)

def zero : ZInterval := ⟨0, 0⟩
def one : ZInterval := ⟨(B : ℤ), (B : ℤ)⟩

theorem mem_zero : mem zero 0 := by
  simp [mem, zero]

theorem mem_one : mem one 1 := by
  have hB : (B : ℝ) ≠ 0 := ne_of_gt BR_pos
  simp [mem, one, div_self hB]

/-- Exact directed-rounding conversion from `ℚ` to `ZInterval`. -/
def ofRat (q : ℚ) : ZInterval :=
  ⟨Int.ediv (q.num * (B : ℤ)) q.den, cdiv (q.num * (B : ℤ)) q.den⟩

theorem mem_ofRat (q : ℚ) : mem (ofRat q) (q : ℝ) := by
  have hd : 0 < q.den := q.pos
  have hdR : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast hd
  have hB : (0 : ℝ) < (B : ℝ) := BR_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  constructor
  · rw [ofRat, div_le_iff₀ hB, hq]
    have h1 := ediv_le_div_real (q.num * (B : ℤ)) hd
    push_cast at h1
    calc (Int.ediv (q.num * (B : ℤ)) q.den : ℝ)
        ≤ (q.num : ℝ) * (B : ℝ) / (q.den : ℝ) := h1
      _ = (q.num : ℝ) / (q.den : ℝ) * (B : ℝ) := by ring
  · rw [ofRat, le_div_iff₀ hB, hq]
    have h2 := div_real_le_cdiv (q.num * (B : ℤ)) hd
    push_cast at h2
    calc (q.num : ℝ) / (q.den : ℝ) * (B : ℝ)
        = (q.num : ℝ) * (B : ℝ) / (q.den : ℝ) := by ring
      _ ≤ (cdiv (q.num * (B : ℤ)) q.den : ℝ) := h2

def add (I J : ZInterval) : ZInterval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : ZInterval) : ZInterval := ⟨-I.hi, -I.lo⟩
def sub (I J : ZInterval) : ZInterval := ⟨I.lo - J.hi, I.hi - J.lo⟩
def widen (I : ZInterval) (δ : ℤ) : ZInterval := ⟨I.lo - δ, I.hi + δ⟩
def clampNonneg (I : ZInterval) : ZInterval := ⟨max 0 I.lo, max 0 I.hi⟩

theorem mem_add {I J : ZInterval} {x y : ℝ} (hx : mem I x) (hy : mem J y) :
    mem (add I J) (x + y) := by
  simp only [mem, add, Int.cast_add, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem mem_neg {I : ZInterval} {x : ℝ} (hx : mem I x) :
    mem (neg I) (-x) := by
  simp only [mem, neg, Int.cast_neg, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem mem_sub {I J : ZInterval} {x y : ℝ} (hx : mem I x) (hy : mem J y) :
    mem (sub I J) (x - y) := by
  simp only [mem, sub, Int.cast_sub, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem mem_widen {I : ZInterval} {x y : ℝ} {δ : ℤ}
    (hx : mem I x) (hxy : |y - x| ≤ (δ : ℝ) / (B : ℝ)) :
    mem (widen I δ) y := by
  rw [abs_le] at hxy
  simp only [mem, widen, Int.cast_sub, Int.cast_add, sub_div, add_div]
  exact ⟨by linarith [hx.1, hxy.1], by linarith [hx.2, hxy.2]⟩

theorem mem_clampNonneg {I : ZInterval} {x : ℝ} (hx : mem I x) (hx0 : 0 ≤ x) :
    mem (clampNonneg I) x := by
  simp only [mem, clampNonneg, Int.cast_max, Int.cast_zero]
  constructor
  · rw [div_le_iff₀ BR_pos]
    exact max_le (by positivity) ((div_le_iff₀ BR_pos).mp hx.1)
  · rw [le_div_iff₀ BR_pos]
    exact le_trans ((le_div_iff₀ BR_pos).mp hx.2) (le_max_right _ _)

/-- Directed-rounding multiplication of two `ZInterval`s. -/
def mul (I J : ZInterval) : ZInterval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let mn := min (min p1 p2) (min p3 p4)
  let mx := max (max p1 p2) (max p3 p4)
  ⟨Int.ediv mn B, cdiv mx B⟩

private lemma mul_mem_bounds {a b c d x y : ℝ}
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hstep : ∀ u, c ≤ y → y ≤ d → min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    intro u hcy hyd
    by_cases hu : 0 ≤ u
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hcy hu),
        le_trans (mul_le_mul_of_nonneg_left hyd hu) (le_max_right _ _)⟩
    · have hu' : u ≤ 0 := le_of_not_ge hu
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hyd hu'),
        le_trans (mul_le_mul_of_nonpos_left hcy hu') (le_max_left _ _)⟩
  have h1 : min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
    by_cases hy0 : 0 ≤ y
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · have hy' : y ≤ 0 := le_of_not_ge hy0
      exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy'),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy') (le_max_left _ _)⟩
  have ha := hstep a hy.1 hy.2
  have hb := hstep b hy.1 hy.2
  constructor
  · exact le_trans (min_le_min ha.1 hb.1) h1.1
  · exact le_trans h1.2 (max_le_max ha.2 hb.2)

theorem mem_mul {I J : ZInterval} {x y : ℝ} (hx : mem I x) (hy : mem J y) :
    mem (mul I J) (x * y) := by
  have hB : (0 : ℝ) < (B : ℝ) := BR_pos
  have hx' : (I.lo : ℝ) ≤ x * (B : ℝ) ∧ x * (B : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ hB).mp hx.1, (le_div_iff₀ hB).mp hx.2⟩
  have hy' : (J.lo : ℝ) ≤ y * (B : ℝ) ∧ y * (B : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ hB).mp hy.1, (le_div_iff₀ hB).mp hy.2⟩
  have hprod := mul_mem_bounds hx' hy'
  have hxy : (x * (B : ℝ)) * (y * (B : ℝ)) = (x * y) * (B : ℝ) * (B : ℝ) := by ring
  rw [hxy] at hprod
  set mn : ℤ := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))
  set mx : ℤ := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))
  have hmnR : (mn : ℝ) = min (min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
      (min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
    simp only [mn, Int.cast_min, Int.cast_mul]
  have hmxR : (mx : ℝ) = max (max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi))
      (max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi)) := by
    simp only [mx, Int.cast_max, Int.cast_mul]
  constructor
  · change (Int.ediv mn B : ℝ) / (B : ℝ) ≤ x * y
    have h1 := ediv_le_div_real mn B_pos
    rw [div_le_iff₀ hB]
    have h2 : (mn : ℝ) / (B : ℝ) ≤ x * y * (B : ℝ) := by
      rw [div_le_iff₀ hB, hmnR]; exact hprod.1
    exact le_trans h1 h2
  · change x * y ≤ (cdiv mx B : ℝ) / (B : ℝ)
    have h1 := div_real_le_cdiv mx B_pos
    rw [le_div_iff₀ hB]
    have h2 : x * y * (B : ℝ) ≤ (mx : ℝ) / (B : ℝ) := by
      rw [le_div_iff₀ hB, hmxR]; exact hprod.2
    exact le_trans h2 h1

/-- Directed-rounding division by a positive natural number `d`. -/
def divNat (I : ZInterval) (d : ℕ) : ZInterval :=
  ⟨Int.ediv I.lo d, cdiv I.hi d⟩

theorem mem_divNat {I : ZInterval} {x : ℝ} {d : ℕ} (hd : 0 < d) (hx : mem I x) :
    mem (divNat I d) (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hB : (0 : ℝ) < (B : ℝ) := BR_pos
  constructor
  · change (Int.ediv I.lo d : ℝ) / (B : ℝ) ≤ x / (d : ℝ)
    have h1 := ediv_le_div_real I.lo hd
    have h2 : (I.lo : ℝ) / (d : ℝ) / (B : ℝ) ≤ x / (d : ℝ) := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hx.1 (le_of_lt hdR)
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hB)) h2
  · change x / (d : ℝ) ≤ (cdiv I.hi d : ℝ) / (B : ℝ)
    have h1 := div_real_le_cdiv I.hi hd
    have h2 : x / (d : ℝ) ≤ (I.hi : ℝ) / (d : ℝ) / (B : ℝ) := by
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right hx.2 (le_of_lt hdR)
    exact le_trans h2 (div_le_div_of_nonneg_right h1 (le_of_lt hB))

/-- Binary exponentiation of a `ZInterval`. -/
def pow (I : ZInterval) : ℕ → ZInterval
  | 0 => one
  | n + 1 =>
    if n % 2 = 0 then
      let half := pow I (n / 2)
      mul I (mul half half)
    else
      let half := pow I ((n + 1) / 2)
      mul half half

theorem mem_pow (I : ZInterval) {x : ℝ} (hx : mem I x) :
    ∀ n : ℕ, mem (pow I n) (x ^ n)
  | 0 => by simpa [pow] using mem_one
  | n + 1 => by
    unfold pow
    split_ifs with hmod
    · have hlt : n / 2 < n + 1 := Nat.lt_succ_of_le (Nat.div_le_self n 2)
      have ih := mem_pow I hx (n / 2)
      have hsq := mem_mul ih ih
      have hmul := mem_mul hx hsq
      have hexp : x * (x ^ (n / 2) * x ^ (n / 2)) = x ^ (n + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      rwa [hexp] at hmul
    · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      have ih := mem_pow I hx ((n + 1) / 2)
      have hsq := mem_mul ih ih
      have hexp : x ^ ((n + 1) / 2) * x ^ ((n + 1) / 2) = x ^ (n + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rwa [hexp] at hsq
termination_by n => n

end ZInterval

/-! ### Part 2: Certified Enclosure for `2 / √π` and `√π` -/

/-- Certified 20-digit enclosure of `2 / √π` at scale `B = 10^40`. -/
def twoDivSqrtPiI : ZInterval :=
  ⟨11283791670955125738 * 10 ^ 21, 11283791670955125739 * 10 ^ 21⟩

theorem mem_twoDivSqrtPiI : ZInterval.mem twoDivSqrtPiI (2 / Real.sqrt Real.pi) := by
  have hpi_lo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_hi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  constructor
  · change ((11283791670955125738 * 10 ^ 21 : ℤ) : ℝ) / (B : ℝ) ≤ 2 / Real.sqrt Real.pi
    rw [le_div_iff₀ hsqrt_pos]
    have hnum : ((11283791670955125738 * 10 ^ 21 : ℤ) : ℝ) / (B : ℝ) =
        (11283791670955125738 : ℝ) / (10 ^ 19 : ℝ) := by norm_num [B]
    rw [hnum]
    nlinarith [sq_nonneg (Real.sqrt Real.pi - (17724538509055160273 : ℝ) / (10 ^ 19 : ℝ))]
  · change 2 / Real.sqrt Real.pi ≤ ((11283791670955125739 * 10 ^ 21 : ℤ) : ℝ) / (B : ℝ)
    rw [div_le_iff₀ hsqrt_pos]
    have hnum : ((11283791670955125739 * 10 ^ 21 : ℤ) : ℝ) / (B : ℝ) =
        (11283791670955125739 : ℝ) / (10 ^ 19 : ℝ) := by norm_num [B]
    rw [hnum]
    nlinarith [sq_nonneg (Real.sqrt Real.pi - (17724538509055160272 : ℝ) / (10 ^ 19 : ℝ))]

/-- Certified rational lower bound `177245385 / 10^8 < √π` (for enlarging `Ioi 1`). -/
def zLoSqrtPi : ℚ := 177245385 / 10 ^ 8

theorem zLoSqrtPi_nonneg : (0 : ℚ) ≤ zLoSqrtPi := by norm_num [zLoSqrtPi]

theorem zLoSqrtPi_le_sqrt_pi : (zLoSqrtPi : ℝ) ≤ Real.sqrt Real.pi := by
  have hpi : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hsq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt (le_of_lt Real.pi_pos)
  have hpos : 0 ≤ Real.sqrt Real.pi := Real.sqrt_nonneg Real.pi
  have hval : (zLoSqrtPi : ℝ) = (177245385 : ℝ) / (10 ^ 8 : ℝ) := by norm_num [zLoSqrtPi]
  rw [hval]
  nlinarith

/-! ### Part 3: Certified Enclosure for `Real.exp (-z²)` -/

/-- Compute `∑_{k=0}^{n-1} (-r)^k / k!` in `ZInterval`. -/
def expSeriesLoop (negR : ZInterval) : ℕ → ZInterval × ZInterval
  | 0 => (ZInterval.one, ZInterval.one)
  | k + 1 =>
    let (term, acc) := expSeriesLoop negR k
    let term' := ZInterval.divNat (ZInterval.mul term negR) (k + 1)
    (term', ZInterval.add acc term')

private theorem mem_expSeriesLoop {negR : ZInterval} {x : ℝ} (hx : ZInterval.mem negR x) :
    ∀ k : ℕ,
      ZInterval.mem (expSeriesLoop negR k).1 (x ^ k / (k.factorial : ℝ)) ∧
      ZInterval.mem (expSeriesLoop negR k).2 (∑ m ∈ Finset.range (k + 1), x ^ m / (m.factorial : ℝ))
  | 0 => by
    simp only [expSeriesLoop, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      zero_add, Finset.range_one, Finset.sum_singleton]
    exact ⟨ZInterval.mem_one, ZInterval.mem_one⟩
  | k + 1 => by
    have ih := mem_expSeriesLoop hx k
    simp only [expSeriesLoop]
    have hterm_mul := ZInterval.mem_mul ih.1 hx
    have hterm_div := ZInterval.mem_divNat (Nat.succ_pos k) hterm_mul
    have hterm_eq : x ^ k / (k.factorial : ℝ) * x / ((k + 1 : ℕ) : ℝ) =
        x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
    rw [hterm_eq] at hterm_div
    have hacc := ZInterval.mem_add ih.2 hterm_div
    rw [← Finset.sum_range_succ] at hacc
    exact ⟨hterm_div, hacc⟩

/-- Certified enclosure of `Real.exp (-r)` for `0 ≤ r ≤ 1` using 36 Taylor terms
(truncation remainder `≤ 37 / (36! * 36) < 1 / 10^40`). -/
def expNegUnitI (r : ℚ) : ZInterval :=
  let negR := ZInterval.neg (ZInterval.ofRat r)
  let acc := (expSeriesLoop negR 35).2
  ZInterval.clampNonneg (ZInterval.widen acc 1)

theorem mem_expNegUnitI {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ZInterval.mem (expNegUnitI r) (Real.exp (-(r : ℝ))) := by
  have hr0R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have habs : |-(r : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hr0R]; exact hr1R
  have hbound := Real.exp_bound (x := -(r : ℝ)) habs (n := 36) (by norm_num)
  have hpow : |-(r : ℝ)| ^ 36 ≤ 1 := pow_le_one₀ (abs_nonneg _) habs
  have hrem : |-(r : ℝ)| ^ 36 * ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ) ≤
      (1 : ℝ) / (B : ℝ) := by
    have hconst : ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ) ≤ (1 : ℝ) / (B : ℝ) := by
      norm_num [B, Nat.factorial]
    have hpos_c : (0 : ℝ) ≤ ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ) := by
      positivity
    calc |-(r : ℝ)| ^ 36 * ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ)
        ≤ 1 * ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hpos_c
      _ = ((36 : ℕ).succ / ((36 : ℕ).factorial * (36 : ℕ)) : ℝ) := one_mul _
      _ ≤ (1 : ℝ) / (B : ℝ) := hconst
  have hclose : |Real.exp (-(r : ℝ)) -
      ∑ m ∈ Finset.range 36, (-(r : ℝ)) ^ m / (m.factorial : ℝ)| ≤ ((1 : ℤ) : ℝ) / (B : ℝ) := by
    simpa only [Int.cast_one] using le_trans hbound hrem
  have hacc := (mem_expSeriesLoop (ZInterval.mem_neg (ZInterval.mem_ofRat r)) 35).2
  have hw := ZInterval.mem_widen hacc hclose
  exact ZInterval.mem_clampNonneg hw (le_of_lt (Real.exp_pos _))

/-- Certified enclosure of `Real.exp (-z²)` for any `z : ℚ` via scaling `z² = m * r` (`0 ≤ r ≤ 1`)
and binary exponentiation `exp(-r)^m`. -/
def expNegSqI (z : ℚ) : ZInterval :=
  let m : ℕ := max 1 (Nat.ceil (z ^ 2))
  let r : ℚ := z ^ 2 / (m : ℚ)
  ZInterval.pow (expNegUnitI r) m

theorem mem_expNegSqI (z : ℚ) :
    ZInterval.mem (expNegSqI z) (Real.exp (-((z : ℝ) ^ 2))) := by
  set m : ℕ := max 1 (Nat.ceil (z ^ 2))
  set r : ℚ := z ^ 2 / (m : ℚ)
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hm_posQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm_pos
  have hm_ge : (Nat.ceil (z ^ 2) : ℚ) ≤ (m : ℚ) := Nat.cast_le.mpr (le_max_right 1 _)
  have hz2_le_m : z ^ 2 ≤ (m : ℚ) := le_trans (Nat.le_ceil (z ^ 2)) hm_ge
  have hr0 : 0 ≤ r := div_nonneg (sq_nonneg z) (le_of_lt hm_posQ)
  have hr1 : r ≤ 1 := (div_le_one hm_posQ).mpr hz2_le_m
  have hunit := mem_expNegUnitI hr0 hr1
  have hpow := ZInterval.mem_pow (expNegUnitI r) hunit m
  have hexp : (Real.exp (-(r : ℝ))) ^ m = Real.exp (-((z : ℝ) ^ 2)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm_pos)
    have hrR : (r : ℝ) = (z : ℝ) ^ 2 / (m : ℝ) := by simp [r]
    rw [hrR]
    field_simp [hm_ne]
  simpa only [expNegSqI, hexp] using hpow

/-! ### Part 4: Certified Enclosure for `erf z` (Kummer FTC + Tail FTC) -/

/-- Exact Kummer term `kummerTerm z n = 2^n * z^(2n+1) / (2n+1)!!`. -/
noncomputable def kummerTerm (z : ℝ) : ℕ → ℝ
  | 0 => z
  | n + 1 => kummerTerm z n * (2 * z ^ 2) / ((2 * (n + 1) + 1 : ℕ) : ℝ)

private lemma kummerTerm_zero_at_zero (n : ℕ) : kummerTerm 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kummerTerm, ih]

private lemma kummerTerm_nonneg {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 ≤ kummerTerm z n := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    simp only [kummerTerm]
    positivity

private lemma kummerTerm_continuous (n : ℕ) : Continuous (fun z : ℝ => kummerTerm z n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    simp only [kummerTerm]
    exact (ih.mul (continuous_const.mul (continuous_pow 2))).div_const _

private lemma kummerTerm_mul_const (z : ℝ) (n : ℕ) :
    kummerTerm z (n + 1) = (2 / ((2 * (n + 1) + 1 : ℕ) : ℝ)) * (z ^ 2 * kummerTerm z n) := by
  simp only [kummerTerm]
  ring

/-- Key identity: `(kummerTerm · (n + 1))'(z) = 2 * z * kummerTerm z n`. -/
private lemma hasDerivAt_kummerTerm (n : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ => kummerTerm t (n + 1)) (2 * z * kummerTerm z n) z := by
  induction n generalizing z with
  | zero =>
    have hfun : (fun t : ℝ => kummerTerm t 1) = fun t : ℝ => (2 / 3 : ℝ) * t ^ 3 := by
      ext t; simp [kummerTerm]; ring
    rw [hfun]
    have hd := (hasDerivAt_pow 3 z).const_mul (2 / 3 : ℝ)
    convert hd using 1
    simp [kummerTerm]; ring
  | succ n ih =>
    have hfun : (fun t : ℝ => kummerTerm t (n + 2)) =
        fun t : ℝ => (2 / ((2 * (n + 2) + 1 : ℕ) : ℝ)) * (t ^ 2 * kummerTerm t (n + 1)) := by
      ext t; exact kummerTerm_mul_const t (n + 1)
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    have hd := (hd1.mul (ih z)).const_mul (2 / ((2 * (n + 2) + 1 : ℕ) : ℝ))
    convert hd using 1
    have hne : ((2 * (n + 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : 2 * z ^ 2 * kummerTerm z n =
        ((2 * (n + 1) + 1 : ℕ) : ℝ) * kummerTerm z (n + 1) := by
      simp only [kummerTerm]
      have hne1 : ((2 * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne1]
    have hnum : 2 * z * kummerTerm z (n + 1) + z ^ 2 * (2 * z * kummerTerm z n) =
        ((2 * (n + 2) + 1 : ℕ) : ℝ) * (z * kummerTerm z (n + 1)) := by
      have h1 : z ^ 2 * (2 * z * kummerTerm z n) = z * (2 * z ^ 2 * kummerTerm z n) := by ring
      rw [h1, hstep]
      push_cast
      ring
    rw [hnum]
    field_simp [hne]

/-- **Telescoping Kummer FTC Theorem**:
For any `N ≥ 1` and `z ≥ 0`,
`0 ≤ ∫ t in 0..z, exp(-t²) dt - exp(-z²) * ∑_{n=0}^{N-1} kummerTerm z n ≤ kummerTerm z N`. -/
theorem kummer_integral_bounds (N : ℕ) (hN : 1 ≤ N) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))) -
        Real.exp (-(z ^ 2)) * ∑ n ∈ Finset.range N, kummerTerm z n ∧
    (∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))) -
        Real.exp (-(z ^ 2)) * ∑ n ∈ Finset.range N, kummerTerm z n ≤
      kummerTerm z N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  -- Derivative of `t ↦ exp(-t²) * ∑_{n=0}^M kummerTerm t n`
  have hderiv_sum : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => ∑ n ∈ Finset.range (M + 1), kummerTerm u n)
        (1 + 2 * t * ∑ n ∈ Finset.range M, kummerTerm t n) t := by
    intro t
    have hd : HasDerivAt (fun u : ℝ => ∑ n ∈ Finset.range (M + 1), kummerTerm u n)
        (∑ n ∈ Finset.range (M + 1),
          (match n with | 0 => 1 | k + 1 => 2 * t * kummerTerm t k)) t := by
      have h := HasDerivAt.fun_sum (u := Finset.range (M + 1))
        (A := fun n u => kummerTerm u n)
        (A' := fun n => match n with | 0 => 1 | k + 1 => 2 * t * kummerTerm t k)
        (x := t) fun n _ => by
          cases n with
          | zero => exact hasDerivAt_id t
          | succ k => exact hasDerivAt_kummerTerm k t
      simpa using h
    convert hd using 1
    rw [Finset.sum_range_succ', Finset.mul_sum]
    ring
  have hderiv_prod : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)) * ∑ n ∈ Finset.range (M + 1), kummerTerm u n)
        (Real.exp (-(t ^ 2)) - 2 * t * kummerTerm t M * Real.exp (-(t ^ 2))) t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)))
        (Real.exp (-(t ^ 2)) * (-(2 * t))) t :=
      ((by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t).neg).exp
    have hprod := hexp.mul (hderiv_sum t)
    convert hprod using 1
    rw [Finset.sum_range_succ]
    ring
  have hcont_f' : Continuous (fun t : ℝ =>
      Real.exp (-(t ^ 2)) - 2 * t * kummerTerm t M * Real.exp (-(t ^ 2))) := by
    have := kummerTerm_continuous M
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := z) (fun t _ => hderiv_prod t) (hcont_f'.intervalIntegrable 0 z)
  have hzero : Real.exp (-((0 : ℝ) ^ 2)) * ∑ n ∈ Finset.range (M + 1), kummerTerm 0 n = 0 := by
    have hsum0 : ∑ n ∈ Finset.range (M + 1), kummerTerm 0 n = 0 :=
      Finset.sum_eq_zero fun n _ => kummerTerm_zero_at_zero n
    rw [hsum0, mul_zero]
  rw [hzero, sub_zero] at hftc
  have hcont1 : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hcont2 : Continuous (fun t : ℝ => 2 * t * kummerTerm t M * Real.exp (-(t ^ 2))) := by
    have := kummerTerm_continuous M; fun_prop
  rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 z)
    (hcont2.intervalIntegrable 0 z)] at hftc
  have hdiff : (∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))) -
      Real.exp (-(z ^ 2)) * ∑ n ∈ Finset.range (M + 1), kummerTerm z n =
      ∫ t in (0 : ℝ)..z, 2 * t * kummerTerm t M * Real.exp (-(t ^ 2)) := by
    linarith
  rw [hdiff]
  constructor
  · refine intervalIntegral.integral_nonneg hz fun t ht => ?_
    have hkt := kummerTerm_nonneg ht.1 M
    have hexp := le_of_lt (Real.exp_pos (-(t ^ 2)))
    have ht0 := ht.1
    positivity
  · have hcont3 : Continuous (fun t : ℝ => 2 * t * kummerTerm t M) := by
      have := kummerTerm_continuous M; fun_prop
    have hle : ∫ t in (0 : ℝ)..z, 2 * t * kummerTerm t M * Real.exp (-(t ^ 2)) ≤
        ∫ t in (0 : ℝ)..z, 2 * t * kummerTerm t M := by
      refine intervalIntegral.integral_mono_on hz
        (hcont2.intervalIntegrable 0 z) (hcont3.intervalIntegrable 0 z) fun t ht => ?_
      have hkt := kummerTerm_nonneg ht.1 M
      have hexp : Real.exp (-(t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2t : 0 ≤ 2 * t * kummerTerm t M := by have := ht.1; positivity
      nlinarith
    have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := z) (fun t _ => hasDerivAt_kummerTerm M t) (hcont3.intervalIntegrable 0 z)
    rw [kummerTerm_zero_at_zero (M + 1), sub_zero] at hftc2
    linarith

/-- **Elementary Asymptotic Tail Bound for `erf z`** (`z > 0`):
`1 - (2 / √π) * exp(-z²) / (2 * z) ≤ erf z ≤ 1`. -/
theorem erf_tail_bounds {z : ℝ} (hz : 0 < z) :
    1 - (2 / Real.sqrt Real.pi) * (Real.exp (-(z ^ 2)) / (2 * z)) ≤ erf z ∧ erf z ≤ 1 := by
  have hint : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
    simpa [one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) =
      (∫ t in (0 : ℝ)..z, Real.exp (-(t ^ 2))) +
      (∫ t in Set.Ioi z, Real.exp (-(t ^ 2))) := by
    rw [intervalIntegral.integral_of_le (le_of_lt hz)]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) z ∪ Set.Ioi z :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hz)).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  rw [integral_Ioi_exp_neg_sq] at hsplit
  have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt hsqrt_pos
  have herfc : 1 - erf z = (2 / Real.sqrt Real.pi) * ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) := by
    unfold erf
    have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hsqrt_ne]
    nlinarith
  have htail_nonneg : 0 ≤ ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => le_of_lt (Real.exp_pos _)
  have htail_ub : ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) ≤ Real.exp (-(z ^ 2)) / (2 * z) := by
    have hdom : IntegrableOn (fun t : ℝ => (t / z) * Real.exp (-(t ^ 2))) (Set.Ioi z) := by
      have h1 := (integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul (1 / z)
      refine h1.integrableOn.congr_fun (fun t _ => ?_) measurableSet_Ioi
      dsimp only
      have hneg : -(1 : ℝ) * t ^ 2 = -(t ^ 2) := by ring
      rw [hneg]
      ring
    have hle1 : ∫ t in Set.Ioi z, Real.exp (-(t ^ 2)) ≤
        ∫ t in Set.Ioi z, (t / z) * Real.exp (-(t ^ 2)) := by
      refine setIntegral_mono_on hint.integrableOn hdom measurableSet_Ioi fun t ht => ?_
      have htz : 1 ≤ t / z := (one_le_div hz).mpr (le_of_lt ht)
      nlinarith [Real.exp_pos (-(t ^ 2))]
    -- Exact evaluation of `∫_{Ioi z} (t / z) * exp(-t²) dt = exp(-z²) / (2 * z)`
    have heval : ∫ t in Set.Ioi z, (t / z) * Real.exp (-(t ^ 2)) =
        Real.exp (-(z ^ 2)) / (2 * z) := by
      have ht1 : Tendsto (fun Z : ℝ => ∫ t in z..Z, (t / z) * Real.exp (-(t ^ 2))) atTop
          (𝓝 (∫ t in Set.Ioi z, (t / z) * Real.exp (-(t ^ 2)))) :=
        intervalIntegral_tendsto_integral_Ioi (a := z) hdom tendsto_id
      have hftc : ∀ Z : ℝ, ∫ t in z..Z, (t / z) * Real.exp (-(t ^ 2)) =
          Real.exp (-(z ^ 2)) / (2 * z) - Real.exp (-(Z ^ 2)) / (2 * z) := by
        intro Z
        have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ => -(Real.exp (-(u ^ 2)) / (2 * z)))
            ((t / z) * Real.exp (-(t ^ 2))) t := by
          intro t
          have h1 : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2)))
              (Real.exp (-(t ^ 2)) * (-(2 * t))) t :=
            ((by simpa using hasDerivAt_pow 2 t :
              HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t).neg).exp
          have h2 := (h1.div_const (2 * z)).neg
          convert h2 using 1
          have hz_ne : z ≠ 0 := ne_of_gt hz
          field_simp [hz_ne]
        have hcont : Continuous (fun t : ℝ => (t / z) * Real.exp (-(t ^ 2))) := by fun_prop
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := z) (b := Z) (fun t _ => hderiv t) (hcont.intervalIntegrable z Z)
        linarith
      have hfun : (fun Z : ℝ => ∫ t in z..Z, (t / z) * Real.exp (-(t ^ 2))) =
          fun Z : ℝ => Real.exp (-(z ^ 2)) / (2 * z) - Real.exp (-(Z ^ 2)) / (2 * z) :=
        funext hftc
      rw [hfun] at ht1
      have hlim0 : Tendsto (fun Z : ℝ => Real.exp (-(Z ^ 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
      have ht2 : Tendsto (fun Z : ℝ => Real.exp (-(z ^ 2)) / (2 * z) -
          Real.exp (-(Z ^ 2)) / (2 * z)) atTop (𝓝 (Real.exp (-(z ^ 2)) / (2 * z))) := by
        have h := (tendsto_const_nhds (x := Real.exp (-(z ^ 2)) / (2 * z))).sub
          (hlim0.div_const (2 * z))
        simpa using h
      exact tendsto_nhds_unique ht1 ht2
    linarith
  have hc_pos : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left htail_ub hc_pos
    linarith
  · have h2 := mul_nonneg hc_pos htail_nonneg
    linarith

/-- Computable Kummer loop in `ZInterval`: returns `(kummerTerm z k, ∑_{n=0}^k kummerTerm z n)`. -/
def kummerLoop (zI twoZ2 : ZInterval) : ℕ → ZInterval × ZInterval
  | 0 => (zI, zI)
  | k + 1 =>
    let (term, acc) := kummerLoop zI twoZ2 k
    let term' := ZInterval.divNat (ZInterval.mul term twoZ2) (2 * (k + 1) + 1)
    (term', ZInterval.add acc term')

private theorem mem_kummerLoop {z : ℝ} {zI twoZ2 : ZInterval}
    (hzI : ZInterval.mem zI z) (h2z2 : ZInterval.mem twoZ2 (2 * z ^ 2)) :
    ∀ k : ℕ,
      ZInterval.mem (kummerLoop zI twoZ2 k).1 (kummerTerm z k) ∧
      ZInterval.mem (kummerLoop zI twoZ2 k).2 (∑ n ∈ Finset.range (k + 1), kummerTerm z n)
  | 0 => by
    simp only [kummerLoop, kummerTerm, zero_add, Finset.range_one, Finset.sum_singleton]
    exact ⟨hzI, hzI⟩
  | k + 1 => by
    have ih := mem_kummerLoop hzI h2z2 k
    simp only [kummerLoop]
    have hmul := ZInterval.mem_mul ih.1 h2z2
    have hdiv : ZInterval.mem
        (ZInterval.divNat (ZInterval.mul (kummerLoop zI twoZ2 k).1 twoZ2) (2 * (k + 1) + 1))
        (kummerTerm z (k + 1)) :=
      ZInterval.mem_divNat (Nat.succ_pos (2 * (k + 1))) hmul
    have hacc := ZInterval.mem_add ih.2 hdiv
    rw [← Finset.sum_range_succ] at hacc
    exact ⟨hdiv, hacc⟩

/-- Certified enclosure of `erf z` for `0 ≤ z : ℚ`:
uses 90-term Kummer FTC for `z ≤ 5` and asymptotic tail FTC for `z > 5`. -/
def erfI (z : ℚ) : ZInterval :=
  if z = 0 then ZInterval.zero
  else if z ≤ 5 then
    let zI := ZInterval.ofRat z
    let twoZ2 := ZInterval.ofRat (2 * z ^ 2)
    let (term89, acc89) := kummerLoop zI twoZ2 89
    let rem90 := ZInterval.divNat (ZInterval.mul term89 twoZ2) (2 * 90 + 1)
    let intI := ZInterval.add (ZInterval.mul (expNegSqI z) acc89) ⟨0, rem90.hi⟩
    ZInterval.mul twoDivSqrtPiI intI
  else
    let tail := ZInterval.mul (ZInterval.mul twoDivSqrtPiI (expNegSqI z))
      (ZInterval.ofRat (1 / (2 * z)))
    ZInterval.sub ZInterval.one ⟨0, tail.hi⟩

theorem mem_erfI {z : ℚ} (hz : 0 ≤ z) : ZInterval.mem (erfI z) (erf (z : ℝ)) := by
  unfold erfI
  split_ifs with h0 hle5
  · subst h0
    simpa using ZInterval.mem_zero
  · have hzR : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hkum := kummer_integral_bounds 90 (by norm_num) hzR
    have h2z2 : ZInterval.mem (ZInterval.ofRat (2 * z ^ 2)) (2 * (z : ℝ) ^ 2) := by
      have h := ZInterval.mem_ofRat (2 * z ^ 2)
      push_cast at h
      exact h
    have hloop := mem_kummerLoop (ZInterval.mem_ofRat z) h2z2 89
    have hrem90 : ZInterval.mem
        (ZInterval.divNat (ZInterval.mul (kummerLoop (ZInterval.ofRat z)
          (ZInterval.ofRat (2 * z ^ 2)) 89).1 (ZInterval.ofRat (2 * z ^ 2))) (2 * 90 + 1))
        (kummerTerm (z : ℝ) 90) := by
      have hm := ZInterval.mem_mul hloop.1 h2z2
      exact ZInterval.mem_divNat (by norm_num) hm
    have hrem_mem : ZInterval.mem
        ⟨0, (ZInterval.divNat (ZInterval.mul (kummerLoop (ZInterval.ofRat z)
          (ZInterval.ofRat (2 * z ^ 2)) 89).1 (ZInterval.ofRat (2 * z ^ 2))) (2 * 90 + 1)).hi⟩
        ((∫ t in (0 : ℝ)..(z : ℝ), Real.exp (-(t ^ 2))) -
          Real.exp (-((z : ℝ) ^ 2)) * ∑ n ∈ Finset.range 90, kummerTerm (z : ℝ) n) := by
      constructor
      · simp only [Int.cast_zero, zero_div]; exact hkum.1
      · exact le_trans hkum.2 hrem90.2
    have hprod := ZInterval.mem_mul (mem_expNegSqI z) hloop.2
    have hsum := ZInterval.mem_add hprod hrem_mem
    have heq : Real.exp (-((z : ℝ) ^ 2)) * ∑ n ∈ Finset.range 90, kummerTerm (z : ℝ) n +
        ((∫ t in (0 : ℝ)..(z : ℝ), Real.exp (-(t ^ 2))) -
          Real.exp (-((z : ℝ) ^ 2)) * ∑ n ∈ Finset.range 90, kummerTerm (z : ℝ) n) =
        ∫ t in (0 : ℝ)..(z : ℝ), Real.exp (-(t ^ 2)) := by ring
    rw [heq] at hsum
    simpa only [erf] using ZInterval.mem_mul mem_twoDivSqrtPiI hsum
  · have hz_pos : (0 : ℝ) < (z : ℝ) := by
      have : (5 : ℚ) < z := lt_of_not_ge hle5
      have : (5 : ℝ) < (z : ℝ) := by exact_mod_cast this
      linarith
    have htail := erf_tail_bounds hz_pos
    have hinv : ZInterval.mem (ZInterval.ofRat (1 / (2 * z))) (1 / (2 * (z : ℝ))) := by
      simpa using ZInterval.mem_ofRat (1 / (2 * z))
    have hprod := ZInterval.mem_mul (ZInterval.mem_mul mem_twoDivSqrtPiI (mem_expNegSqI z)) hinv
    have hdiff_mem : ZInterval.mem
        ⟨0, (ZInterval.mul (ZInterval.mul twoDivSqrtPiI (expNegSqI z))
          (ZInterval.ofRat (1 / (2 * z)))).hi⟩
        (1 - erf (z : ℝ)) := by
      constructor
      · simp only [Int.cast_zero, zero_div]; linarith [htail.2]
      · have hle : 1 - erf (z : ℝ) ≤
            2 / Real.sqrt Real.pi * Real.exp (-((z : ℝ) ^ 2)) * (1 / (2 * (z : ℝ))) := by
          have := htail.1
          have hrw : (2 / Real.sqrt Real.pi) * (Real.exp (-((z : ℝ) ^ 2)) / (2 * (z : ℝ))) =
              2 / Real.sqrt Real.pi * Real.exp (-((z : ℝ) ^ 2)) * (1 / (2 * (z : ℝ))) := by ring
          linarith
        exact le_trans hle hprod.2
    have hsub := ZInterval.mem_sub ZInterval.mem_one hdiff_mem
    have heq : 1 - (1 - erf (z : ℝ)) = erf (z : ℝ) := by ring
    rwa [heq] at hsub

/-! ### Part 5: Certified Enclosure for `antiderivFn Γ S z` -/

/-- Certified enclosure of `antiderivFn Γ S z` for `0 ≤ z : ℚ`, evaluating `S(z²)` in exact `ℚ`. -/
def antiderivI (Γ : ℚ) (S : QPoly) (z : ℚ) : ZInterval :=
  if z = 0 then ZInterval.zero
  else
    let sVal := QPoly.evalQ S (z ^ 2)
    let t1 := ZInterval.mul (ZInterval.ofRat Γ) (erfI z)
    let t2 := ZInterval.mul
      (ZInterval.mul (ZInterval.mul twoDivSqrtPiI (ZInterval.ofRat z)) (ZInterval.ofRat sVal))
      (expNegSqI z)
    ZInterval.sub t1 t2

theorem mem_antiderivI (Γ : ℚ) (S : QPoly) {z : ℚ} (hz : 0 ≤ z) :
    ZInterval.mem (antiderivI Γ S z) (antiderivFn Γ S (z : ℝ)) := by
  unfold antiderivI
  split_ifs with h0
  · subst h0
    simpa using ZInterval.mem_zero
  · have ht1 := ZInterval.mem_mul (ZInterval.mem_ofRat Γ) (mem_erfI hz)
    have hs : ZInterval.mem (ZInterval.ofRat (QPoly.evalQ S (z ^ 2)))
        (QPoly.evalR S ((z : ℝ) ^ 2)) := by
      have h := ZInterval.mem_ofRat (QPoly.evalQ S (z ^ 2))
      have hev : QPoly.evalR S ((z : ℝ) ^ 2) = ((QPoly.evalQ S (z ^ 2) : ℚ) : ℝ) := by
        have h1 := QPoly.evalR_ratCast S (z ^ 2)
        push_cast at h1
        exact h1
      rwa [hev]
    have ht2 := ZInterval.mem_mul
      (ZInterval.mem_mul (ZInterval.mem_mul mem_twoDivSqrtPiI (ZInterval.mem_ofRat z)) hs)
      (mem_expNegSqI z)
    simpa only [antiderivFn] using ZInterval.mem_sub ht1 ht2

end Fourier
