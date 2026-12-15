module

public import LegendreConjecture.CriticalCells
public import LegendreConjecture.CriticalGrowth
public import LegendreConjecture.EulerGaps
import all LegendreConjecture.EulerGaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Critical regularity of a single Euler deformation for every Dirichlet character. -/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Complex Nat Finset Euler Filter DirichletCharacter
open scoped Topology

variable {w : ℕ → ℕ}

/-- On the right there is no issue of ordering. The correction is the logarithm
of the quotient of the actual products. -/
theorem Thin.transfer (hw : Thin w) {a : Twist} (ha : unitBound a) {s z : ℂ} (hs : 1 < s.re)
    (hz : HasProd (fun p : Primes ↦ (1 - a p * (p : ℂ) ^ (-s))⁻¹) z) :
    HasProd (fun p : Primes ↦ ((1 - a p * (p : ℂ) ^ (-s))⁻¹) ^ w p)
      (z * exp (correction w a s)) := by
  have hout (p : ℕ) (hp : p ∉ Set.range (@Subtype.val ℕ Nat.Prime)) :
      part w a s p = 0 := by
    have he : w p = 1 := by
      by_contra hn
      exact hp ⟨⟨p, (hw.primes _ hn).1⟩, rfl⟩
    simp [part, sign, he]
  have ht := Primes.coe_nat_injective.hasSum_iff hout |>.mpr
    (hw.summable ha (show 1 / 2 ≤ s.re by linarith)).hasSum
  refine (hz.mul ht.cexp).congr_fun ?_
  intro p
  let x := 1 - a p * (p : ℂ) ^ (-s)
  have he : 1 + term a p s = x := by
    rw [Sequence.factor_eq, neg_mul, ← sub_eq_add_neg]
  have hx : x ≠ 0 := he ▸ slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one
    (term_lt_one ha p.property (show 0 < s.re by linarith)))
  symm
  change x⁻¹ * exp ((sign w p : ℂ) * log (1 + term a p s)) = x⁻¹ ^ w p
  rw [he, sign]
  have hv : w p = 0 ∨ w p = 1 ∨ w p = 2 := by have := hw.le p; omega
  rcases hv with h | h | h <;> rw [h] <;> norm_num [exp_log hx, pow_two, hx]
  rw [exp_neg, exp_log hx]

def Preserved (w : ℕ → ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G {s : ℂ | 0 < s.re} ∧ SmallGrowth G ∧
    (∀ s, 1 / 2 ≤ s.re → G s = correction w (fun p ↦ χ p) s) ∧
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun p : Primes ↦ ((1 - χ p * (p : ℂ) ^ (-s))⁻¹) ^ w p)
        (LFunction χ s * exp (G s))) ∧
    ∀ s : ℂ, 0 < s.re →
      MeromorphicAt (LFunction χ * (fun z ↦ exp (G z))) s ∧
      meromorphicOrderAt (LFunction χ * (fun z ↦ exp (G z))) s =
        meromorphicOrderAt (LFunction χ) s

theorem Transport.preserves {ω : ℝ → ℝ} {ε : ℝ} (P : Transport ω ε) : Preserved P.mult := by
  intro q hq χ
  let a : Twist := fun p ↦ χ p
  have ha : unitBound a := fun p _ ↦ χ.norm_le_one p
  have hp (p r : ℕ) (he : p % q = r % q) : a p = a r :=
    congrArg χ ((ZMod.natCast_eq_natCast_iff p r q).mpr he)
  have hd := P.analytic ha (NeZero.pos q) hp
  refine ⟨P.change a, hd, P.growth ha (NeZero.pos q) hp,
    fun _ hs ↦ (P.agrees ha hs).symm, ?_, ?_⟩
  · intro s hs
    rw [← P.agrees ha (show 1 / 2 ≤ s.re by linarith), χ.LFunction_eq_LSeries hs]
    exact P.thin.transfer ha hs (χ.LSeries_eulerProduct_hasProd hs)
  · intro s hs
    have he : AnalyticAt ℂ (fun z ↦ exp (P.change a z)) s :=
      (hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)).cexp
    have ht := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero he.meromorphicAt).mp
      ⟨_, exp_ne_zero (P.change a s), he.continuousAt.continuousWithinAt⟩
    exact ⟨(meromorphic_L χ s).mul he.meromorphicAt, by
      rw [meromorphicOrderAt_mul (meromorphic_L χ s) he.meromorphicAt, ht, add_zero]⟩

/-- Uniformity here includes every unit-disc-valued choice of factors, even
when that choice has no analytic continuation to the left of the critical line. -/
def Control (w : ℕ → ℕ) (ω : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ a : Twist, unitBound a → ∀ s : ℂ, 1 / 2 ≤ s.re →
    ‖correction w a s‖ ≤ ε ∧
    ∀ t : ℂ, 1 / 2 ≤ t.re → s ≠ t →
      ‖correction w a s - correction w a t‖ ≤ ε * ω ‖s - t‖

/-- For arbitrarily small budgets and any prescribed loss over Lipschitz,
one change keeps all twisted orders and erases arbitrarily long runs of
square intervals, including many with prime counts of the expected order.
The final clause witnesses the failure at the Lipschitz endpoint. -/
theorem critical_gaps {ω : ℝ → ℝ} (hw : Loss ω) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ w : ℕ → ℕ, Thin w ∧ (∀ p ≤ M, w p = 1) ∧ (∑' p, fee w p) ≤ ε ∧
      Preserved w ∧ Control w ω ε ∧ gaps w ∧
      ∀ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, Recurs w h (C * h) := by
  obtain ⟨P, hP⟩ := Transport.exists_transport hw hε (M + 1)
  refine ⟨P.mult, P.thin, ?_, P.cost.2, P.preserves, ?_, P.has_gaps, forced_rise P.thin P.has_gaps⟩
  · intro p hp
    have hnone (k : ℕ) (hk : p ∈ P.region k) : False := by
      have hx := hP.trans (P.increasing.monotone (Nat.zero_le k))
      have hl := (P.step k).within hk
      exact (not_lt_of_ge (Nat.sqrt_le_self p |>.trans hp))
        (hx.trans (Nat.le_sqrt'.mpr hl.2.1))
    classical
    unfold Transport.mult
    simp only [ite_eq_right (show ¬ ∃ k, p ∈ (P.step k).A from
      fun ⟨k, hk⟩ ↦ hnone k (mem_union_left _ hk)),
      ite_eq_right (show ¬ ∃ k, p ∈ (P.step k).B from
        fun ⟨k, hk⟩ ↦ hnone k (mem_union_right _ hk))]
  · intro a ha s hs
    rw [P.agrees ha hs]
    refine ⟨(P.on_right ha hs).2, fun t ht hne ↦ ?_⟩
    rw [P.agrees ha ht]
    exact P.modulus ha hs ht hne

/-- The exponential and its reciprocal both stay uniformly close to one. -/
theorem Control.ratios {ω : ℝ → ℝ} {ε : ℝ} (hc : Control w ω ε) (he : ε ≤ 1)
    {a : Twist} (ha : unitBound a) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖exp (correction w a s) - 1‖ ≤ 2 * ε ∧ ‖(exp (correction w a s))⁻¹ - 1‖ ≤ 2 * ε := by
  have h := (hc a ha s hs).1
  rw [← exp_neg]
  have h' : ‖-correction w a s‖ ≤ ε := by rwa [norm_neg]
  exact ⟨(norm_exp_sub_one_le (h.trans he)).trans (by linarith),
    (norm_exp_sub_one_le (h'.trans he)).trans (by linarith)⟩

end LegendreConjecture.Critical

/-- info: 'LegendreConjecture.Critical.critical_gaps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Critical.critical_gaps
