module

public import LegendreConjecture.CriticalCells
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Which sets of ordinary square intervals can be erased?

The criterion uses the unmodified prime counts and permits extra changes
away from the prescribed cells. A single untwisted, one-sided test suffices.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Filter Finset
open scoped Topology

/-- At arbitrarily small positive steps there are arbitrarily long windows of
heights throughout which the one-sided slope does not exceed C. -/
def Quiet (w : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∃ᶠ h : ℝ in 𝓝[>] 0, ¬ Recurs w h (C * h)

theorem Thin.quiet_iff {w : ℕ → ℕ} (hw : Thin w) : Quiet w ↔ Summable (variation w) := by
  rw [← hw.cell_iff]
  constructor
  · rintro ⟨C, hC⟩
    by_contra h
    exact hC (by simpa only [not_not] using hw.blowup h C)
  · intro h
    obtain ⟨C, hC⟩ := hw.lipschitz h
    exact ⟨C, (show ∀ᶠ h : ℝ in 𝓝[>] 0, ¬ Recurs w h (C * h) from
      by filter_upwards [self_mem_nhdsWithin] with h hh
         exact bounded_excludes hh (hC unit unit_bound)).frequently⟩

theorem Thin.of_variation {w : ℕ → ℕ} (hle : ∀ p, w p ≤ 2)
    (hs : ∀ p, w p ≠ 1 → p.Prime ∧ 16 ≤ p) (hv : Summable (variation w)) :
    Thin w := by
  refine ⟨hle, hs, ((cell_iff_of_support hs).mpr hv).of_norm_bounded ?_⟩
  intro p
  rw [Real.norm_of_nonneg (fee_nonneg _ _)]
  by_cases he : w p = 1
  · simp [he, fee, sign, slope]
  have h16 := (hs p he).2
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 4)
    (show (2 : ℝ) ^ 4 ≤ p by exact_mod_cast h16)
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  exact le_mul_of_one_le_right (fee_nonneg _ _) (by linarith only [hl, Real.log_two_gt_d9])

def Erases (w : ℕ → ℕ) (U : Set ℕ) : Prop :=
  ∀ n ∈ U, ∀ p ∈ primesBetweenSquares n, w p = 0

open Classical in
def erase (U : Set ℕ) (p : ℕ) : ℕ :=
  if p.Prime ∧ p.sqrt ∈ U then 0 else 1

theorem erases_erase (U : Set ℕ) : Erases (erase U) U := by
  intro n hn p hp
  exact ite_eq_left ⟨(mem_primesBetweenSquares.mp hp).2, (cell_root hp).symm ▸ hn⟩

theorem variation_erase (U : Set ℕ) : variation (erase U) = U.indicator density := by
  classical
  funext n
  by_cases h : n ∈ U
  · rw [Set.indicator_of_mem h]
    exact erased (erases_erase U n h)
  rw [Set.indicator_of_notMem h, variation]
  exact sum_eq_zero fun p hp ↦ by simp [sign, erase, cell_root hp, h]

/-- A prescribed collection can be emptied by a thin change passing the
one-sided test exactly when the sum of the relative prime counts converges. -/
theorem erasable_iff (U : Set ℕ) (hU : ∀ n ∈ U, 4 ≤ n) :
    (∃ w, Thin w ∧ Quiet w ∧ Erases w U) ↔ Summable (U.indicator density) := by
  constructor
  · rintro ⟨w, hw, hq, he⟩
    refine (hw.quiet_iff.mp hq).of_norm_bounded fun n ↦ ?_
    by_cases hn : n ∈ U
    · rw [Set.indicator_of_mem hn, Real.norm_of_nonneg (density_nonneg _), erased (he n hn)]
    rw [Set.indicator_of_notMem hn, norm_zero]
    exact variation_nonneg w n
  · intro h
    classical
    rw [← variation_erase] at h
    have ht : Thin (erase U) := by
      apply Thin.of_variation _ _ h
      · intro p
        unfold erase
        split <;> decide
      · intro p hp
        have he : p.Prime ∧ p.sqrt ∈ U := by
          by_contra hn
          exact hp (ite_eq_right hn)
        exact ⟨he.1, Nat.le_sqrt'.mp (hU p.sqrt he.2)⟩
    exact ⟨_, ht, ht.quiet_iff.mpr h, erases_erase U⟩

def Survives (w : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ p ∈ primesBetweenSquares n, 0 < w p

/-- Quantitative Legendre on any set of roots is equivalent to qualitative
eventual survival throughout the class defined by the one-sided test. -/
theorem robust_iff (S : Set ℕ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, n ∈ S → c ≤ density n) ↔
    ∀ w, Thin w → Quiet w → ∀ᶠ n in atTop, n ∈ S → Survives w n := by
  constructor
  · rintro ⟨c, hc, hb⟩ w hw hq
    filter_upwards [hb, (hw.quiet_iff.mp hq).tendsto_atTop_zero.eventually
      (gt_mem_nhds hc)] with n h h' hn
    by_contra he
    have hzero (p : ℕ) (hp : p ∈ primesBetweenSquares n) : w p = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos ↦ he ⟨p, hp, hpos⟩)
    exact (h hn).not_gt ((erased hzero) ▸ h')
  · intro h
    by_contra hbad
    have pick (k M : ℕ) : ∃ n : ℕ, M < n ∧ n ∈ S ∧ density n < (1 / 2 : ℝ) ^ k := by
      by_contra! hn
      exact hbad ⟨_, by positivity, (eventually_gt_atTop M).mono fun n he ↦ hn n he⟩
    choose f hf using pick
    let u : ℕ → ℕ := Nat.rec (f 0 3) (fun k m ↦ f (k + 1) m)
    have hu : StrictMono u := strictMono_nat_of_lt_succ fun k ↦ (hf (k + 1) (u k)).1
    have he (k : ℕ) : u k ∈ S ∧ density (u k) < (1 / 2 : ℝ) ^ k := by
      cases k with
      | zero => exact (hf 0 3).2
      | succ k => exact (hf (k + 1) (u k)).2
    let U := Set.range u
    have hU (n : ℕ) (hn : n ∈ U) : 4 ≤ n := by
      obtain ⟨k, rfl⟩ := hn
      exact le_trans (show 4 ≤ u 0 from (hf 0 3).1) (hu.monotone (Nat.zero_le _))
    have hsum : Summable (U.indicator density) := by
      apply (hu.injective.summable_iff (fun n hn ↦ Set.indicator_of_notMem hn _)).mp
      refine summable_geometric_two.of_norm_bounded fun k ↦ ?_
      rw [Function.comp_apply, Set.indicator_of_mem (show u k ∈ U from ⟨k, rfl⟩),
        Real.norm_of_nonneg (density_nonneg _)]
      exact (he k).2.le
    obtain ⟨w, hw, hq, hd⟩ := (erasable_iff _ hU).mpr hsum
    obtain ⟨k, hk⟩ := (hu.tendsto_atTop.eventually (h _ hw hq)).exists
    obtain ⟨p, hp, hpos⟩ := hk (he k).1
    exact hpos.ne' (hd _ ⟨k, rfl⟩ p hp)

end LegendreConjecture.Critical

/-- info: 'LegendreConjecture.Critical.robust_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Critical.robust_iff
