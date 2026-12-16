module

public import LegendreConjecture.Erdos385Cycle
import OAI.NumberTheory.ABC.HeightPrice.Close
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sampling
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-! # Simultaneous rational prices for the three-cycle test -/

public section

namespace LegendreConjecture.Erdos385

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

/-- One fixed pair of prices on the rationals works simultaneously for
every endpoint and every margin. This uses the OpenAI height construction. -/
theorem exists_cycle_prices :
    ∃ (G : ColdPrice ℚ) (u : AbsoluteValue ℚ ℝ) (P : PlanePrice u) (a b : Plane),
      dist a b = 1 ∧ u 2 = 1 / 2 ∧ ∀ n h : ℕ,
        let T := pathStack cycleStep (cycleSteps n h)
        expBot (integerPrice G.toPrice a b T) = 3 ∧
        expBot (integerPrice P a b T) = if n + h < F n then 3 else 5 / 2 := by
  obtain ⟨G, _, hG⟩ := OAI.NumberTheory.ABC.HeightPrice.exists_price ℚ
  let w : OAI.NumberTheory.Transcendence.Arith.PPlace ℚ 2 := Classical.ofNonempty
  obtain ⟨P⟩ := hG.sample_nonempty (t := 1) zero_lt_one w.val
  have hu : P.av 2 = 1 / 2 := by
    have h := P.av_map 2
    have hw := w.abv_p
    norm_num at hw
    simpa [hw, one_div] using h
  let b : Plane := EuclideanSpace.single (0 : Fin 2) 1
  have hab : dist (0 : Plane) b = 1 := by simp [b]
  refine ⟨G, P.av, P.price, 0, b, hab, hu, fun n h => ?_⟩
  dsimp only
  refine ⟨(cycle_price_gap G P.price (by rw [hu]; norm_num) hab n h).1, ?_⟩
  rw [cycle_exp P.price hab, hu]
  norm_num

end LegendreConjecture.Erdos385
