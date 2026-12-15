module

public import LegendreConjecture.EulerPackets
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One sequence of prime changes works for an arbitrary prescribed countable family of twists. -/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Euler

open Filter Finset Metric Complex
open scoped Topology

private def scale (k : ℕ) : ℝ := k + 2

private def disc (k : ℕ) : Set ℂ :=
  ball (scale k : ℂ) (scale k - (scale k)⁻¹)

private theorem radii (k : ℕ) : 0 < scale k - (scale k)⁻¹ ∧ scale k - (scale k)⁻¹ < scale k := by
  have h : 1 < scale k := by unfold scale; linarith [(Nat.cast_nonneg (α := ℝ) k)]
  constructor
  · linarith [inv_lt_one_of_one_lt₀ h]
  · exact sub_lt_self _ (by have := zero_lt_one.trans h; positivity)

private theorem nested {i j : ℕ} (h : i ≤ j) : disc i ⊆ disc j := by
  have hi : 0 < scale i := by unfold scale; positivity
  have hle : scale i ≤ scale j := by unfold scale; gcongr
  intro s hs
  have ht := dist_triangle s (scale i : ℂ) (scale j : ℂ)
  rw [dist_eq_norm_sub (scale i : ℂ), ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hle)] at ht
  exact mem_ball.mpr (by linarith [mem_ball.mp hs, inv_anti₀ hi hle])

private theorem inside {k : ℕ} {s : ℂ} (hs : s ∈ disc k) : 0 < s.re := by
  have hl := (abs_re_le_norm _).trans_lt ((mem_ball_iff_norm.mp hs).trans (radii k).2)
  rw [sub_re, ofReal_re] at hl
  linarith [(abs_lt.mp hl).1]

private theorem cover {s : ℂ} (hs : 0 < s.re) : ∃ k, s ∈ disc k := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((‖s‖ ^ 2 + 2) / (2 * s.re))
  have hc : 0 < scale k := by unfold scale; positivity
  have hlarge : ‖s‖ ^ 2 + 2 < scale k * (2 * s.re) :=
    (div_lt_iff₀ (by positivity)).mp (hk.trans (by unfold scale; linarith))
  refine ⟨k, mem_ball_iff_norm.mpr ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (radii k).1.le
  rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  rw [← normSq_eq_norm_sq, normSq_apply] at hlarge
  nlinarith [mul_inv_cancel₀ hc.ne', sq_nonneg (scale k)⁻¹]

/-- The increasing scales put each subsequent change beyond the preceding band. -/
structure Sequence where
  packet : ℕ → Packet
  start : ℕ
  index : ∀ i, (packet i).m = i + start

/-- A sum of logarithms, taken in finite packets in order of increasing primes. -/
def Sequence.correction (P : Sequence) (a : Twist) (s : ℂ) :=
  ∑' k, (P.packet k).change a s

private def controlled (a : ℕ → Twist) (k : ℕ) (P : Packet) : Prop :=
  ∀ i ≤ k, ∀ s ∈ disc k, ‖P.change (a i) s‖ ≤ (3 / 4 : ℝ) ^ P.m

private theorem build_sequence (a : ℕ → Twist) (ha : ∀ i, unitBound (a i)) :
    ∃ P : Sequence, ∀ k, ∀ᶠ j in atTop, controlled a k (P.packet j) := by
  classical
  let works := fun m k ↦ ∃ P : Packet, P.m = m ∧ controlled a k P
  have available (k : ℕ) : ∀ᶠ m in atTop, works m k := by
    obtain ⟨R, h1, h2⟩ := exists_between (radii k).2
    have hr := (radii k).1.trans h1
    let t := Real.sqrt ((scale k - (scale k)⁻¹) / R)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (radii k).1 hr)
    have ht' : t < 1 := by
      have hl := (div_lt_one hr).mpr h1
      have he : t ^ 2 = _ := Real.sq_sqrt (div_pos (radii k).1 hr).le
      nlinarith
    have hr' : R * t ^ 2 = scale k - (scale k)⁻¹ := by
      rw [show t ^ 2 = _ from Real.sq_sqrt (div_pos (radii k).1 hr).le, mul_div_cancel₀ _ hr.ne']
    filter_upwards [packet_exists a ha (k + 1) (scale k : ℂ)
      hr (by simpa using h2) ht ht'] with m h
    obtain ⟨P, hm, hp⟩ := h
    refine ⟨P, hm, fun i hi s hs ↦ ?_⟩
    rw [hm]
    exact hp i (by omega) s (hr' ▸ (mem_ball_iff_norm.mp hs).le)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (available 0)
  let level (j : ℕ) := Nat.findGreatest (works (j + M)) j
  have hit (j : ℕ) : works (j + M) (level j) :=
    Nat.findGreatest_spec (Nat.zero_le j) (hM (j + M) (by omega))
  unfold works at hit
  choose pick hidx hctrl using hit
  refine ⟨⟨pick, M, hidx⟩, fun k ↦ ?_⟩
  obtain ⟨L, hL⟩ := eventually_atTop.mp (available k)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop L] with j hj hL'
  have hl : k ≤ level j := Nat.le_findGreatest hj (hL (j + M) (by omega))
  exact fun i hi z hz ↦ hctrl j i (hi.trans hl) z (nested hl hz)

theorem Packet.change_diff (P : Packet) {a : Twist} (ha : unitBound a) :
    DifferentiableOn ℂ (P.change a) {s : ℂ | 0 < s.re} :=
  (charge_diff ha (A := P.drop) (fun _ hp ↦ (mem_band.mp (P.drop_sub hp)).1)).sub
    (charge_diff ha (A := P.double) (fun _ hp ↦ (mem_band.mp (P.double_sub hp)).1))

/-- A single sequence gives holomorphic log corrections for all the prescribed twists. -/
theorem simultaneous (a : ℕ → Twist) (ha : ∀ i, unitBound (a i)) :
    ∃ P : Sequence, ∀ i,
      DifferentiableOn ℂ (P.correction (a i)) {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 0 < s.re → Summable (fun k ↦ (P.packet k).change (a i) s) := by
  obtain ⟨P, hp⟩ := build_sequence a ha
  refine ⟨P, fun i ↦ ?_⟩
  let f := fun k ↦ (P.packet k).change (a i)
  have bound (k : ℕ) : ∃ L : ℕ, ∀ j : ℕ, ∀ z ∈ disc k,
      ‖f (j + L) z‖ ≤ (3 / 4 : ℝ) ^ j := by
    obtain ⟨L, hL⟩ := eventually_atTop.mp (hp (k + i))
    refine ⟨L, fun j z hz ↦ ?_⟩
    exact (hL (j + L) (by omega) i (by omega) z (nested (by omega) hz)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by rw [P.index]; omega))
  choose cut localBound using bound
  have major : Summable (fun j : ℕ ↦ (3 / 4 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs (z : ℂ) (hz : 0 < z.re) : Summable (fun j ↦ f j z) := by
    obtain ⟨k, hk⟩ := cover hz
    exact (summable_nat_add_iff (cut k)).mp (Summable.of_norm_bounded major
      (fun j ↦ localBound k j z hk))
  refine ⟨?_, hs⟩
  intro s hs'
  obtain ⟨k, hk⟩ := cover hs'
  have hdiff (j : ℕ) : DifferentiableOn ℂ (f j) (disc k) :=
    ((P.packet j).change_diff (ha i)).mono fun _ h ↦ inside h
  have htail := differentiableOn_tsum_of_summable_norm major
    (fun j ↦ hdiff (j + cut k)) isOpen_ball (localBound k)
  have hfull : DifferentiableOn ℂ (P.correction (a i)) (disc k) := by
    apply ((DifferentiableOn.fun_sum (fun j (_ : j ∈ range (cut k)) ↦ hdiff j)).add htail).congr
    intro z hz
    exact (hs z (inside hz)).sum_add_tsum_nat_add (cut k) |>.symm
  exact (hfull.differentiableAt (isOpen_ball.mem_nhds hk)).differentiableWithinAt

end LegendreConjecture.Euler
