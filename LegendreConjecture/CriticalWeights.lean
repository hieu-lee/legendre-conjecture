module

public import LegendreConjecture.CriticalSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reindexing the matched corrections as absolutely convergent sums at the
critical line. The slope theorem will work for arbitrary thin changes. -/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Complex Euler

def sign (w : ℕ → ℕ) (p : ℕ) : ℝ := 1 - (w p : ℝ)

def fee (w : ℕ → ℕ) (p : ℕ) := |sign w p| * size p

theorem fee_nonneg (w : ℕ → ℕ) (p : ℕ) : 0 ≤ fee w p :=
  mul_nonneg (abs_nonneg _) (size_pos _).le

/-- Multiplicities are extended by 1 off the primes. We fix the first six
primes to keep the uniform estimates for the logarithm simple. -/
structure Thin (w : ℕ → ℕ) : Prop where
  le (p : ℕ) : w p ≤ 2
  primes (p : ℕ) : w p ≠ 1 → p.Prime ∧ 16 ≤ p
  finite : Summable (fee w)

def part (w : ℕ → ℕ) (a : Twist) (s : ℂ) (p : ℕ) :=
  (sign w p : ℂ) * factor a p s

def correction (w : ℕ → ℕ) (a : Twist) (s : ℂ) := ∑' p, part w a s p

theorem Thin.part_bound {w : ℕ → ℕ} (hw : Thin w) {a : Twist} (ha : unitBound a)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) (p : ℕ) : ‖part w a s p‖ ≤ 2 * fee w p := by
  by_cases hp : w p = 1
  · simp [part, fee, sign, hp]
  obtain ⟨h, h4⟩ := hw.primes _ hp
  rw [part, norm_mul, norm_real, Real.norm_eq_abs, fee, mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (factor_bound ha h (by omega) hs) (abs_nonneg _)

theorem Thin.summable {w : ℕ → ℕ} (hw : Thin w) {a : Twist} (ha : unitBound a)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) : Summable (part w a s) := by
  exact (hw.finite.mul_left 2).of_norm_bounded (hw.part_bound ha hs)

def gaps (w : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ N b : ℕ, L ≤ N ∧ N ≤ b * L ∧ (b + 1) * L ≤ 2 * N ∧
    crowded N L b ∧ ∀ p ∈ sites L b, w p = 0

namespace Transport

variable {ω : ℝ → ℝ} {ε : ℝ} (P : Transport ω ε)

def region (k : ℕ) := (P.step k).A ∪ (P.step k).B

open Classical in
def mult (p : ℕ) : ℕ :=
  if ∃ k, p ∈ (P.step k).A then 0 else if ∃ k, p ∈ (P.step k).B then 2 else 1

private theorem unique {p i j : ℕ} (hi : p ∈ P.region i) (hj : p ∈ P.region j) : i = j := by
  have ne {r t : ℕ} (hr : p ∈ P.region r) (ht : p ∈ P.region t) (hlt : r < t) : False := by
    have hs := (P.grows r).trans_le (P.increasing.monotone hlt)
    exact (Nat.pow_lt_pow_left hs (by decide : 2 ≠ 0)).not_ge
      (((P.step t).within ht).2.1.trans ((P.step r).within hr).2.2)
  exact le_antisymm (le_of_not_gt (ne hj hi)) (le_of_not_gt (ne hi hj))

theorem zero {p k : ℕ} (h : p ∈ (P.step k).A) : P.mult p = 0 := by
  classical
  exact ite_eq_left (show ∃ j, p ∈ (P.step j).A from ⟨k, h⟩)

theorem two {p k : ℕ} (h : p ∈ (P.step k).B) : P.mult p = 2 := by
  classical
  have hn : ¬ ∃ j, p ∈ (P.step j).A := by
    rintro ⟨j, hj⟩
    have he := P.unique (i := j) (j := k) (p := p) (mem_union_left _ hj) (mem_union_right _ h)
    subst j
    exact disjoint_left.mp (P.step k).distinct hj h
  rw [mult, ite_eq_right hn, ite_eq_left (show ∃ j, p ∈ (P.step j).B from ⟨k, h⟩)]

theorem has_gaps : gaps P.mult := by
  rintro (_|k) hk
  · omega
  let R := P.step k
  have hN : k + 1 ≤ R.N := by
    cases k with
    | zero => exact le_trans (by decide : 1 ≤ 4) R.large
    | succ j =>
      have hm : 1 ≤ (P.step j).N := (by have := (P.step j).large; omega)
      have he : j ≤ (P.step j).N := P.increasing.id_le j
      change j + 1 + 1 ≤ (P.step (j + 1)).N
      have := P.grows j
      omega
  exact ⟨R.N, R.b, hN, R.lower, R.upper, R.many, fun _ h ↦ P.zero (k := k) h⟩

private def embed : (Σ k, ↥(P.region k)) → ℕ := fun z ↦ z.2.val

private theorem inj : Function.Injective P.embed := by
  rintro ⟨i, p, hp⟩ ⟨j, r, hr⟩ (he : p = r)
  subst r
  obtain rfl := P.unique hp hr
  rfl

private theorem outside (p : ℕ) (hp : p ∉ Set.range P.embed) : P.mult p = 1 := by
  classical
  have ha : ¬ ∃ k, p ∈ (P.step k).A := by
    rintro ⟨k, hk⟩
    exact hp ⟨⟨k, ⟨p, mem_union_left _ hk⟩⟩, rfl⟩
  have hb : ¬ ∃ k, p ∈ (P.step k).B := by
    rintro ⟨k, hk⟩
    exact hp ⟨⟨k, ⟨p, mem_union_right _ hk⟩⟩, rfl⟩
  simp only [mult, ite_eq_right ha, ite_eq_right hb]

theorem cost : Summable (fee P.mult) ∧ ∑' p, fee P.mult p ≤ ε := by
  have hout (p : ℕ) (hp : p ∉ Set.range P.embed) : fee P.mult p = 0 := by
    simp [fee, sign, P.outside p hp]
  let F := fee P.mult ∘ P.embed
  have hpos (z) : 0 ≤ F z := fee_nonneg _ _
  have hb (k : ℕ) : ∑' p : ↥(P.region k), F ⟨k, p⟩ ≤ quota ε k := by
    rw [tsum_fintype]
    change (∑ p : ↥(P.region k), fee P.mult p.val) ≤ _
    rw [← sum_subtype (P.region k) (fun _ ↦ Iff.rfl)]
    have h1 : ∑ p ∈ P.region k, fee P.mult p = ∑ p ∈ P.region k, size p := by
      apply sum_congr rfl
      intro p hp
      rcases mem_union.mp hp with h | h
      · simp [fee, sign, P.zero h]
      · norm_num [fee, sign, P.two h]
    rw [h1]
    refine (P.step k).mass_le.trans (le_trans ?_ (P.fits k).mass)
    gcongr
    norm_num
  have hi := (quota_sum ε).summable.of_norm_bounded
    (f := fun k ↦ ∑' p : ↥(P.region k), F ⟨k, p⟩)
    (fun k ↦ by rw [Real.norm_of_nonneg (tsum_nonneg (fun _ ↦ hpos _))]; exact hb k)
  have hs : Summable F := (summable_sigma_of_nonneg hpos).mpr
    ⟨fun _ ↦ (hasSum_fintype _).summable, hi⟩
  refine ⟨(P.inj.summable_iff hout).mp hs, ?_⟩
  rw [← P.inj.tsum_eq (f := fee P.mult) (fun p hp ↦ by
    by_contra hn
    exact hp (hout p hn))]
  change ∑' z, F z ≤ ε
  rw [hs.tsum_sigma]
  exact (hi.tsum_le_tsum hb (quota_sum ε).summable).trans (quota_sum ε).tsum_eq.le

theorem thin : Thin P.mult := by
  classical
  refine ⟨fun p ↦ by unfold mult; split_ifs <;> decide, ?_, P.cost.1⟩
  intro p hp
  obtain ⟨⟨k, r, hr⟩, rfl⟩ := not_not.mp (mt (P.outside p) hp)
  have h := (P.step k).within hr
  have := (P.step k).large
  exact ⟨h.1, le_trans (by nlinarith) h.2.1⟩

theorem agrees {a : Twist} (ha : unitBound a) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    correction P.mult a s = P.change a s := by
  let F := part P.mult a s
  have supp : Function.support F ⊆ Set.range P.embed := by
    intro p hp
    by_contra hn
    exact hp (by simp [F, part, sign, P.outside p hn])
  have hu := (P.thin.summable ha hs).comp_injective P.inj
  have eq (k : ℕ) : ∑' p : ↥(P.region k), (F ∘ P.embed) ⟨k, p⟩ = (P.step k).row a s := by
    rw [tsum_fintype]
    change (∑ p : ↥(P.region k), F p.val) = _
    rw [← sum_subtype (P.region k) (fun _ ↦ Iff.rfl), region, sum_union (P.step k).distinct]
    have ha' : ∑ p ∈ (P.step k).A, F p = charge (P.step k).A a s := by
      exact sum_congr rfl fun p hp ↦ by simp [F, part, sign, P.zero hp, factor]
    have hb' : ∑ p ∈ (P.step k).B, F p = -charge (P.step k).B a s := by
      unfold charge
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun p hp ↦ by norm_num [F, part, sign, P.two hp, factor]
    rw [ha', hb', Move.row, sub_eq_add_neg]
  unfold correction
  rw [← P.inj.tsum_eq supp]
  change (∑' z, (part P.mult a s ∘ P.embed) z) = _
  rw [hu.tsum_sigma]
  exact tsum_congr eq

end Transport
end LegendreConjecture.Critical
