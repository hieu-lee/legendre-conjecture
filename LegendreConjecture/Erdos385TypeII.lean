module

public import LegendreConjecture.Erdos385Grid
public import LegendreConjecture.Erdos385Vaughan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two composite factors in an empty prime-product strip

For the whole interval [a,a+r), separate out both short-divisor terms.
What remains is a signed pairing with two nontrivial factorizations.
The exact expansion, support and transfer are finite identities. The
two quantitative estimates in the final implication are separate inputs.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Vaughan

open Filter Finset

def partner (X a m : ℕ) : ℕ := (a + gridStep X - 1) / m

def strip (X a : ℕ) : Finset ℕ :=
  (Icc 1 X.sqrt).filter fun m =>
    3 * X.sqrt < 5 * m ∧ 10 * m < 7 * X.sqrt ∧ a ≤ m * partner X a m

def pairing (X a : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ m ∈ strip X a, f m * g (partner X a m)

def principal (U V X a : ℕ) : ℝ :=
  pairing X a primeLog (correctedShort U V) + pairing X a (correctedShort U V) primeLog -
    pairing X a (correctedShort U V) (correctedShort U V)

def compositeTerm (U V X a : ℕ) : ℝ := pairing X a (remainder U V) (remainder U V)

theorem strip_bounds {X a m : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (hm : m ∈ strip X a) :
    3 * X.sqrt < 5 * m ∧ 10 * m < 7 * X.sqrt ∧ m ≤ partner X a m ∧
    a ≤ m * partner X a m ∧ m * partner X a m < a + gridStep X := by
  have h₁ := (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  obtain ⟨hm, hl, hu, ht⟩ := mem_filter.mp hm
  have hmN := (mem_Icc.mp hm).2
  have hq : m ≤ partner X a m := by
    by_contra! h
    have he := (Nat.mul_le_mul hmN hmN).trans (Nat.sqrt_le X)
    exact (Nat.mul_lt_mul_of_pos_left h (mem_Icc.mp hm).1).not_ge (he.trans (h₁.trans ht))
  have h₂ := Nat.mul_div_le (a + gridStep X - 1) m
  have hr : 0 < gridStep X := by unfold gridStep; omega
  exact ⟨hl, hu, hq, ht, lt_of_le_of_lt h₂ (by omega)⟩

theorem pairing_eq (U V X a : ℕ) :
    pairing X a primeLog primeLog = principal U V X a + compositeTerm U V X a := by
  unfold principal compositeTerm pairing
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [corrected_decomposition U V m, corrected_decomposition U V (partner X a m)]
  ring

theorem positive_iff (U V X a : ℕ) :
    0 < principal U V X a + compositeTerm U V X a ↔
      ∃ m ∈ strip X a, m.Prime ∧ (partner X a m).Prime := by
  rw [← pairing_eq, pairing]
  constructor
  · intro hp
    by_contra! h
    refine hp.not_ge (sum_nonpos fun m hm => ?_)
    by_cases h₁ : m.Prime
    · simp [primeLog, h m hm h₁]
    · simp [primeLog, h₁]
  · rintro ⟨m, hm, h₁, h₂⟩
    exact sum_pos' (fun _ _ => mul_nonneg (primeLog_nonneg _) (primeLog_nonneg _))
      ⟨m, hm, mul_pos (primeLog_pos_iff.mpr h₁) (primeLog_pos_iff.mpr h₂)⟩

/-- Every nonzero contribution is supported on a product of four factors
above the cutoff. Both Möbius labels are squarefree. -/
theorem compositeTerm_support {X a m U V : ℕ}
    (ht : remainder U V m * remainder U V (partner X a m) ≠ 0) :
    ∃ d e f g : ℕ, d * e = m ∧ f * g = partner X a m ∧ U < d ∧ V < e ∧ U < f ∧ V < g ∧
      Squarefree d ∧ Squarefree f ∧ 0 < cofactor V e ∧ 0 < cofactor V g := by
  obtain ⟨h, h'⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨d, e, hd, hd', he', hsd, he⟩ := remainder_support h
  obtain ⟨f, g, hf, hf', hg', hsf, hg⟩ := remainder_support h'
  exact ⟨d, e, f, g, hd, hf, hd', he', hf', hg', hsd, hsf, he, hg⟩

/-- At a negative summand at least one side contains a prime power greater
than V and, after removing it, a small-prime subproduct in (U,U²]. -/
theorem negative_summand {X a m U V : ℕ} (hU : 1 ≤ U)
    (ht : remainder U V m * remainder U V (partner X a m) < 0) :
    ∃ b ∈ ({m, partner X a m} : Finset ℕ), ∃ t k : ℕ, t * k = b ∧ V < k ∧ IsPrimePow k ∧
      ∃ T ⊆ smallFactors U t, 2 ≤ T.card ∧ U < (∏ p ∈ T, p) ∧ (∏ p ∈ T, p) ≤ U^2 := by
  rcases mul_neg_iff.mp ht with h | h
  · exact ⟨m, by simp, positive_remainder_crossing hU h.1⟩
  · exact ⟨partner X a m, by simp, positive_remainder_crossing hU h.2⟩

theorem gain_of_positive {U V X a n : ℕ} (ha : a ∈ innerStarts X) (hN : 100 ≤ X.sqrt)
    (ht : 0 < principal U V X a + compositeTerm U V X a)
    (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X) :
    n + 2 * X.sqrt / 5 < F n := by
  obtain ⟨p, hp, hpr, hq⟩ := (positive_iff _ _ _ _).mp ht
  obtain ⟨hl, _, hpq, hlo, hhi⟩ := strip_bounds ha hN hp
  unfold gridStep at *
  exact gain_of_semiprime hpr hq hpq (by omega) (by omega)

/-- At every failure the four-factor sum must exactly negate the principal
term, simultaneously for every choice of the cutoff. -/
theorem failure_forces_identity {X a n : ℕ} (ha : a ∈ innerStarts X)
    (hN : 100 ≤ X.sqrt) (h₁ : a + gridStep X ≤ n) (h₂ : n < a + 2 * gridStep X)
    (h : F n ≤ n + 2 * X.sqrt / 5) (U V : ℕ) :
    compositeTerm U V X a = -principal U V X a := by
  have he : 0 ≤ principal U V X a + compositeTerm U V X a := by
    rw [← pairing_eq]
    exact sum_nonneg fun _ _ => mul_nonneg (primeLog_nonneg _) (primeLog_nonneg _)
  have hle : principal U V X a + compositeTerm U V X a ≤ 0 :=
    not_lt.mp fun ht => h.not_gt (gain_of_positive ha hN ht h₁ h₂)
  linarith

def cutoff (X : ℕ) : ℕ := ⌊(X.sqrt : ℝ) ^ (1 / 40 : ℝ)⌋₊

def PrincipalLower : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X, (X.sqrt : ℝ) / 100 ≤ principal (cutoff X) (cutoff X) X a

def CompositeLower : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ a ∈ innerStarts X,
    -(X.sqrt : ℝ) / 100 < compositeTerm (cutoff X) (cutoff X) X a

theorem gain_of_typeII (hI : PrincipalLower) (hII : CompositeLower) :
    ∀ᶠ n : ℕ in atTop, n + 2 * (n.sqrt - 1) / 5 < F n := by
  apply eventually_gain_of_inner_cells (fun t => 2 * t / 5) (fun _ _ h => by dsimp; omega)
  filter_upwards [hI, hII, eventually_ge_atTop (100 ^ 2 : ℕ)] with X hi hj hX a ha n hn hn'
  exact gain_of_positive (U := cutoff X) (V := cutoff X) ha (Nat.le_sqrt'.mpr hX)
    (by linarith [hi a ha, hj a ha]) hn hn'

theorem overshootDiverges_of_typeII (hI : PrincipalLower) (hII : CompositeLower) :
    OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro h
  filter_upwards [gain_of_typeII hI hII, eventually_ge_atTop ((5 * h + 1) ^ 2)] with n hn hs
  have := Nat.le_sqrt'.mpr hs
  omega

end LegendreConjecture.Erdos385.Vaughan
