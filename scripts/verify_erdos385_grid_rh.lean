import LegendreConjecture.Erdos385Correlation
import LegendreConjecture.Erdos385Asymptotic
import LegendreConjecture.Erdos385Tables
import LegendreConjecture.Erdos385MinorCount
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-! # Specialization of the grid and count bounds to the checked RH proof

Opt in to the full source build of the pinned OAI dependency. These
specializations discharge RH. The distinct-lag implication still assumes the stated four-prime estimate.
-/


namespace LegendreConjecture.Erdos385.Checked

open Filter

theorem disjoint_tables {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ B : ℕ, 0 < B ∧ ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∃ E ⊆ Finset.Ico T (2 * T), (E.card : ℝ) ≤ C * (1 + Real.log T)^3 ∧
      ∀ t ∈ Finset.Ico T (2 * T), t ∉ E →
        ∀ m : ℕ, (m : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ η * t →
          ∃ f, CoverTable t ⌊c * t⌋₊ B m f :=
  disjoint_tables_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hc hc'

theorem asymptotic_square_gain {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) :
    ∃ E : Set ℕ,
      (∀ᶠ T : ℕ in atTop, ((indicesInBlock E T).card : ℝ) ≤ ω T * (1 + Real.log T)^3) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, n.sqrt ∉ E →
        |((F n : ℝ) - n) - Real.sqrt n| < ε * Real.sqrt n :=
  asymptotic_square_gain_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hω

theorem square_interval_gain {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop, ∃ B ⊆ Finset.Ico T (2 * T),
      (B.card : ℝ) ≤ C * (1 + Real.log T)^3 ∧
      ∀ t ∈ Finset.Ico T (2 * T), t ∉ B → ∀ n ∈ Finset.Ico (t ^ 2) ((t + 1) ^ 2),
        (n : ℝ) + c * Real.sqrt n < F n :=
  square_interval_gain_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hc hc'

theorem nearOptimalSquares {c : ℝ} (hc : c < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquareIndices (fun t => SquareSupply t ⌊c * t⌋₊ κ) T).card : ℝ) ≤
        C * (1 + Real.log T)^3 :=
  nearOptimalSquares_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hc

theorem repetitionCost_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s ≤ gridStep X,
      repetitionCost X s ≤ C * (1 + Real.log (4 * (X.sqrt : ℝ)))^8 / X.sqrt :=
  repetitionCost_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem overshootDiverges_of_distinctLag (h : SmallDistinctLag) : OvershootDiverges :=
  Erdos385.overshootDiverges_of_distinctLag
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis h

theorem lagCost_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ s : ℕ,
      lagCost X s ≤ ENNReal.ofReal (K * X.sqrt * (1 + Real.log X.sqrt)^3) * lossUnit X :=
  lagCost_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem sparseSquares_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquares T).card : ℝ) ≤ C * (1 + Real.log T)^3 :=
  sparseSquares_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem thinGrid_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((thinGrid X).card : ℝ) ≤ C * (1 + Real.log X)^3 :=
  thinGrid_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem gridDefects_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((gridDefects X).card : ℝ) ≤ C * (1 + Real.log X)^3 :=
  gridDefects_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

theorem dyadic_exception_bound (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ((dyadicExceptions X h).card : ℝ) ≤ (X : ℝ)^(2/5 + ε) :=
  dyadic_exception_bound_of_rh OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis h hε

end LegendreConjecture.Erdos385.Checked

set_option linter.hashCommand false

/-- info: 'LegendreConjecture.Erdos385.Checked.thinGrid_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.thinGrid_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.gridDefects_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.gridDefects_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.dyadic_exception_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.dyadic_exception_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.sparseSquares_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.sparseSquares_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.lagCost_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.lagCost_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.nearOptimalSquares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.nearOptimalSquares

/-- info: 'LegendreConjecture.Erdos385.Checked.square_interval_gain' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.square_interval_gain

/-- info: 'LegendreConjecture.Erdos385.Checked.asymptotic_square_gain' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.asymptotic_square_gain

/-- info: 'LegendreConjecture.Erdos385.Checked.disjoint_tables' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.disjoint_tables

/-- info: 'LegendreConjecture.Erdos385.Checked.repetitionCost_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.repetitionCost_bound

/-- info: 'LegendreConjecture.Erdos385.Checked.overshootDiverges_of_distinctLag' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Erdos385.Checked.overshootDiverges_of_distinctLag
