module

public import LegendreConjecture.Frontier.RealPowers
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

/-!
# Analytic and computational inputs to the frontier reductions

The named propositions record the inputs from the cited papers. The reduction theorems
state each input they consume.
-/

@[expose] public section

namespace LegendreConjecture

open Filter Set

/-- Nonvanishing of Mathlib's zeta function to the right of a fixed line. -/
def ZetaZeroFree (σ : ℝ) : Prop :=
  ∀ s : ℂ, σ < s.re → riemannZeta s ≠ 0

/-- The right-half-plane statement in the compact GRH proof by Sernau et al. -/
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem zetaZeroFree_of_riemannHypothesis (h : RiemannHypothesis) :
    ZetaZeroFree (1 / 2) := by
  intro s hs
  by_cases hp : s = 1
  · exact hp ▸ riemannZeta_one_ne_zero
  · intro hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.natCast_re] at hs
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact hs.ne' (h s hz hnt hp)

theorem zetaZeroFree_of_dirichletLNonvanishingRightOfHalf
    (h : DirichletLNonvanishingRightOfHalf) : ZetaZeroFree (1 / 2) := by
  intro s hs
  by_cases hp : s = 1
  · exact hp ▸ riemannZeta_one_ne_zero
  · rw [← DirichletCharacter.LFunction_modOne_eq (χ := 1)]
    exact h 1 1 s hs (Or.inr hp)

/-- The zeta half-plane stated in OpenAI's Quasi-Riemann Hypothesis comparator challenge. -/
def OpenAIQuasiRiemann : Prop := ZetaZeroFree (7 / 8)

theorem openAIQuasiRiemann_of_riemannHypothesis (h : RiemannHypothesis) :
    OpenAIQuasiRiemann :=
  fun s hs ↦ zetaZeroFree_of_riemannHypothesis h s (by linarith)

/-- Baker–Harman–Pintz, Theorem 1. -/
def BakerHarmanPintz : Prop := BackwardShortIntervals (21 / 40)

/-- Runbo Li, arXiv:2610.18923v2, Theorem 3. -/
def LiShortIntervals : Prop := ∃ c : ℝ, 0 < c ∧ BackwardShortIntervals (13 / 25 - c)

theorem eventually_real_powers_of_bakerHarmanPintz (h : BakerHarmanPintz) {α : ℝ}
    (hα : 40 / 19 ≤ α) : ∀ᶠ x : ℝ in atTop, PrimeIn (x ^ α) ((x + 1) ^ α) :=
  eventually_prime_between_real_powers_of_backward h (by linarith) (by linarith)

/-- The exponent `25/12` is a consequence of Li's asserted interval theorem.
The same input has positive slack at this exponent. -/
theorem eventually_real_powers_of_li (h : LiShortIntervals) {α : ℝ} (hα : 25 / 12 ≤ α) :
    ∀ᶠ x : ℝ in atTop, PrimeIn (x ^ α) ((x + 1) ^ α) := by
  obtain ⟨c, hc, h⟩ := h
  exact eventually_prime_between_real_powers_of_backward h (by linarith)
    (by nlinarith [mul_nonneg (show 0 ≤ α by linarith) hc.le])

/-- Carneiro–Milinovich–Soundararajan, Theorem 5. -/
def CarneiroMilinovichSoundararajan : Prop :=
  RiemannHypothesis → SqrtLogShortIntervals (22 / 25) 4

/-- Niedbala Giraudin, Theorem 1. -/
def NiedbalaGiraudin : Prop :=
  RiemannHypothesis → SqrtLogShortIntervals (8513 / 10000) 4

/-- Niedbala Giraudin, Theorem 2, with the refined logarithm and its own cutoff. -/
def NiedbalaGiraudinRefined : Prop :=
  RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
    PrimeIn x (x + (8513 / 10000 : ℝ) * Real.sqrt x *
      (Real.log x - 2 * Real.log (Real.log x) + 2))

/-- The refined estimate fits inside the fixed-coefficient window beyond `exp (exp 1)`. -/
theorem sqrtLogShortIntervals_of_niedbalaGiraudinRefined
    (h : NiedbalaGiraudinRefined) (hRH : RiemannHypothesis) :
    SqrtLogShortIntervals (8513 / 10000) (Real.exp (Real.exp 1)) := by
  intro x hx
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hee : (2 : ℝ) ≤ Real.exp (Real.exp 1) :=
    he.trans (Real.exp_le_exp.mpr (by linarith))
  have hl := Real.log_le_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have hll := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at hll
  apply (h hRH x (hee.trans hx)).mono le_rfl
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem eventually_real_powers_of_carneiroMilinovichSoundararajan
    (h : CarneiroMilinovichSoundararajan) (hRH : RiemannHypothesis) {α : ℝ} (hα : 2 < α) :
    ∀ᶠ x : ℝ in atTop, PrimeIn (x ^ α) ((x + 1) ^ α) :=
  eventually_prime_between_real_powers_of_sqrtLog (h hRH) hα

/-- Varadarajan's reported high-range input for exponent `2.2158`. The finite prefix
and passage to larger exponents are proved in Lean. -/
theorem real_powers_of_varadarajan (hSW : SorensonWebsterOppermann)
    (hAnalytic : RiemannHypothesis → ∀ x : ℝ, 1 ≤ x →
      70_500_000_000_000 ≤ x ^ ((11079 / 5000 : ℝ) / 2) →
      PrimeIn (x ^ (11079 / 5000 : ℝ)) ((x + 1) ^ (11079 / 5000 : ℝ)))
    (hRH : RiemannHypothesis) {α : ℝ} (hα : 11079 / 5000 ≤ α) :
    ConsecutiveRealPowers α :=
  consecutiveRealPowers_mono
    (consecutiveRealPowers_of_oppermannThrough hSW (by norm_num) (hAnalytic hRH))
    (by norm_num) hα

/-- The O'Neill–Kirkby–Astra–Fable square verification claims coverage through `10^14`. -/
def ONeillEtAlSquarePrefix : Prop := LegendreThrough 100_000_000_000_000

/-- Merge the low and high ranges of an open-interval integer power theorem. -/
theorem integer_powers_of_prefix_and_tail {α : ℝ} {N : ℕ}
    (hPrefix : ∀ n : ℕ, 1 ≤ n → n < N →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioo ((n : ℝ) ^ α) ((n + 1 : ℝ) ^ α))
    (hTail : ∀ n : ℕ, 1 ≤ n → N ≤ n →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioo ((n : ℝ) ^ α) ((n + 1 : ℝ) ^ α)) :
    ConsecutiveIntegerPowers α := by
  intro n hn
  exact (lt_or_ge n N).elim (hPrefix n hn) (hTail n hn)

/-- An endpoint `n ^ (a/b)` cannot be prime when `a > b > 0`. -/
theorem prime_ne_rational_power {p n a b : ℕ} (hp : p.Prime) (hb : 0 < b) (hab : b < a) :
    (p : ℝ) ≠ (n : ℝ) ^ ((a : ℝ) / b) := by
  intro he
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hr : (p : ℝ) ^ b = (n : ℝ) ^ a := by
    rw [← Real.rpow_natCast (p : ℝ), he, ← Real.rpow_mul (Nat.cast_nonneg n),
      div_mul_cancel₀ _ hbr, Real.rpow_natCast]
  have hnat : p ^ b = n ^ a := by exact_mod_cast hr
  have hcount := congrArg ArithmeticFunction.cardFactors hnat
  rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_pow,
    ArithmeticFunction.cardFactors_apply_prime hp, mul_one] at hcount
  have hpos : 0 < ArithmeticFunction.cardFactors n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, hb.ne'] at hcount
  exact (not_le_of_gt hab) (hcount ▸ Nat.le_mul_of_pos_right a hpos)

/-- Passing from closed intervals at real bases to open intervals at integer bases
preserves the result for every rational exponent strictly greater than one. -/
theorem integer_powers_of_real_powers {a b : ℕ} (hb : 0 < b) (hab : b < a)
    (h : ConsecutiveRealPowers ((a : ℝ) / b)) :
    ConsecutiveIntegerPowers ((a : ℝ) / b) := by
  intro n hn
  obtain ⟨p, hp, hlo, hhi⟩ := h n (by exact_mod_cast hn)
  have hlo' := hlo.lt_of_ne (prime_ne_rational_power (n := n) hp hb hab).symm
  have hhi' := hhi.lt_of_ne (by
    simpa only [Nat.cast_add, Nat.cast_one] using
      prime_ne_rational_power (n := n + 1) hp hb hab)
  exact ⟨p, hp, hlo', hhi'⟩

/-- Visser's claimed analytic step from the OpenAI half-plane to forward intervals. -/
def VisserForwardShortIntervals : Prop :=
  OpenAIQuasiRiemann → ∀ x : ℝ, 1 < x →
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioc x (x + x ^ (7 / 8 : ℝ))

theorem integer_eighth_powers_of_visser (h : VisserForwardShortIntervals)
    (hQRH : OpenAIQuasiRiemann) : ConsecutiveIntegerPowers 8 := by
  intro n hn
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  rcases eq_or_lt_of_le hn with rfl | hn
  · exact ⟨2, Nat.prime_two, by norm_num [Set.mem_Ioo]⟩
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) ≤ n := by positivity
  obtain ⟨p, hp, hlo, hhi⟩ := h hQRH ((n : ℝ) ^ 8) (one_lt_pow₀ hn' (by norm_num))
  have hpow : ((n : ℝ) ^ 8) ^ (7 / 8 : ℝ) = (n : ℝ) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    norm_num
  have hmono : (n : ℝ) ^ 7 < ((n : ℝ) + 1) ^ 7 :=
    pow_lt_pow_left₀ (lt_add_one _) hpos (by decide)
  refine ⟨p, hp, hlo, hhi.trans_lt ?_⟩
  rw [hpow, pow_succ (n : ℝ) 7, pow_succ ((n : ℝ) + 1) 7]
  nlinarith [mul_lt_mul_of_pos_right hmono (show 0 < (n : ℝ) + 1 by positivity)]

/-- A fixed power-saving error for `θ` gives primes in every sufficiently large forward interval
of any strictly greater power length. This isolates the global-to-local error comparison. -/
theorem eventually_prime_in_forward_of_theta_error {C β γ : ℝ} (hC : 0 ≤ C)
    (hβ : 0 ≤ β) (hγ : β < γ) (hγ1 : γ ≤ 1)
    (h : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ C * x ^ β) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioc x (x + x ^ γ) := by
  have hy : Tendsto (fun x : ℝ ↦ x + x ^ γ) atTop atTop :=
    tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ le_add_of_nonneg_right
        (Real.rpow_nonneg hx _)) tendsto_id
  have hratio := (tendsto_rpow_atTop (sub_pos.mpr hγ)).eventually
    (eventually_gt_atTop (C * (1 + 2 ^ β)))
  filter_upwards [h, hy.eventually h, hratio, eventually_ge_atTop (1 : ℝ)] with x hx hy hr hx1
  have hx0 : 0 < x := by linarith
  have hw : x ^ γ ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hγ1
  have hpow : (x + x ^ γ) ^ β ≤ (2 : ℝ) ^ β * x ^ β := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hβ
  have hmain : C * (1 + 2 ^ β) * x ^ β < x ^ γ := by
    rw [Real.rpow_sub hx0] at hr
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hx0 _)).1 hr
  have hsum : C * x ^ β + C * (x + x ^ γ) ^ β < x ^ γ := by
    calc
      _ ≤ C * x ^ β + C * ((2 : ℝ) ^ β * x ^ β) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hC)
      _ = C * (1 + 2 ^ β) * x ^ β := by ring
      _ < _ := hmain
  exact Chebyshev.exists_prime_of_theta_lt (by linarith [(abs_le.mp hx).2, (abs_le.mp hy).1, hsum])

end LegendreConjecture
