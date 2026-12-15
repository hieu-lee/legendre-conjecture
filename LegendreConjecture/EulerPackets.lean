module

public import LegendreConjecture.PrimeBlocks
public import LegendreConjecture.HolomorphicCode
import LegendreConjecture.SeparatedSubsets
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneous cancellation of sums of logarithms of local Euler factors. -/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Euler

open Filter Finset Metric Complex
open scoped Topology

abbrev Twist := ℕ → ℂ

def unitBound (a : Twist) : Prop := ∀ p : ℕ, p.Prime → ‖a p‖ ≤ 1

def term (a : Twist) (p : ℕ) (s : ℂ) : ℂ :=
  -a p * exp (-s * Real.log p)

def charge (A : Finset ℕ) (a : Twist) (s : ℂ) : ℂ :=
  ∑ p ∈ A, log (1 + term a p s)

theorem term_bound {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖term a p s‖ ≤ Real.exp (-s.re * Real.log p) := by
  rw [term, norm_mul, norm_neg, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero,
    sub_zero]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (ha p hp)

theorem term_lt_one {a : Twist} (ha : unitBound a) {p : ℕ} (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : ‖term a p s‖ < 1 :=
  (term_bound ha hp s).trans_lt (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (Real.log_pos (by exact_mod_cast hp.one_lt))))

theorem charge_diff {a : Twist} (ha : unitBound a) {A : Finset ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) :
    DifferentiableOn ℂ (charge A a) {s : ℂ | 0 < s.re} := by
  intro s hs
  refine DifferentiableWithinAt.fun_sum fun p hp ↦ ?_
  apply DifferentiableAt.differentiableWithinAt
  exact ((differentiableAt_log (mem_slitPlane_of_norm_lt_one
    (term_lt_one ha (hA p hp) hs))).comp s
    (show DifferentiableAt ℂ (fun z ↦ 1 + term a p z) s by unfold term; fun_prop))

/-- One simultaneous change of Euler factors. Both sets consist of ordinary primes. -/
structure Packet where
  m : ℕ
  drop : Finset ℕ
  double : Finset ℕ
  drop_sub : drop ⊆ band m
  double_sub : double ⊆ band m
  sep : Disjoint drop double
  gap : ∃ U ⊆ occupied m, m ^ 3 < 512 * U.card ∧
    ∀ b ∈ U, ∀ p ∈ band m, label m p = b → p ∈ drop

def Packet.change (P : Packet) (a : Twist) (s : ℂ) : ℂ :=
  charge P.drop a s - charge P.double a s

private def selected (m : ℕ) (u : Finset ℕ) := (band m).filter fun p ↦ label m p ∈ u

private theorem charge_cancel (A B : Finset ℕ) (a : Twist) (s : ℂ) :
    charge (A \ B) a s - charge (B \ A) a s = charge A a s - charge B a s := by
  unfold charge
  have h (S T : Finset ℕ) := sum_sdiff_eq_sub (inter_subset_left (s₁ := S) (s₂ := T))
    (f := fun p ↦ log (1 + term a p s))
  simp only [sdiff_inter_self_left] at h
  rw [h A B, h B A, inter_comm B A]
  abel

private theorem collision (K m D : ℕ) (hm : 1024 * (36 * D * K) + 1 ≤ m)
    (ho : m ^ 3 < 64 * (occupied m).card)
    (code : Finset ℕ → Fin K → Fin (D * m) →
      Fin ((2 ^ m) ^ 17 + 1) × Fin ((2 ^ m) ^ 17 + 1)) :
    ∃ u ⊆ occupied m, ∃ v ⊆ occupied m, m ^ 3 < 512 * (u \ v).card ∧ code u = code v := by
  let W := Fin ((2 ^ m) ^ 17 + 1)
  have hb : 2 ≤ (2 : ℕ) ^ m := Nat.one_lt_two_pow (by omega)
  have hw : (2 ^ m) ^ 17 + 1 ≤ (2 ^ m) ^ 18 := by
    rw [pow_succ _ 17]
    nlinarith [Nat.one_le_pow 17 (2 ^ m) (by omega)]
  have hc : Fintype.card (Fin K → Fin (D * m) → W × W) ≤ 2 ^ (36 * D * K * m ^ 2) := by
    simp only [W, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul hw hw) _) _).trans ?_
    rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
    exact le_of_eq (congrArg (fun n : ℕ ↦ 2 ^ n) (by ring))
  have hsize : 16 * (36 * D * K * m ^ 2) < (occupied m).card := by
    linarith only [Nat.mul_le_mul_right (m ^ 2) hm, ho, Nat.zero_le (m ^ 2)]
  obtain ⟨u, hu, v, hv, h, he⟩ := separated_collision _ code hsize hc
  exact ⟨u, hu, v, hv, by omega, he⟩

private theorem small_terms {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ p ∈ band m, ∀ s : ℂ, δ ≤ s.re →
      ∀ a, unitBound a → ‖log (1 + term a p s)‖ ≤ 1 := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / δ)
  filter_upwards [h] with m hm p hp s hs a ha
  obtain ⟨hpr, hlo, _⟩ := mem_band.mp hp
  have hm' : 1 ≤ m := by
    by_contra! hn
    have := (mem_band.mp hp).2.2
    simp [show m = 0 by omega, base] at this
    omega
  have h2 : (2 : ℕ) ^ m ≤ p :=
    (base_ge hm').trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hlo.le)
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ))
    (Nat.cast_le.mpr h2)
  push_cast at hl
  rw [Real.log_pow] at hl
  have hu : ‖term a p s‖ ≤ 1 / 2 := by
    refine (term_bound ha hpr s).trans ?_
    rw [← inv_eq_one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg,
      Real.exp_le_exp, neg_mul, neg_le_neg_iff]
    calc
      Real.log 2 ≤ (δ * m) * Real.log 2 := le_mul_of_one_le_left (by positivity)
        (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hm)
      _ ≤ s.re * Real.log p := by rw [mul_assoc]; gcongr; linarith
  exact (norm_log_one_add_half_le_self hu).trans (by linarith)

/-- On any prescribed interior disc, a single deletion and duplication can have arbitrarily
small logarithmic effect for any finite list of twists, at every sufficiently large scale. -/
theorem packet_exists (a : ℕ → Twist) (ha : ∀ i, unitBound (a i)) (K : ℕ)
    (c : ℂ) {R t : ℝ} (hr : 0 < R) (hc : R < c.re) (ht : 0 < t) (ht' : t < 1) :
    ∀ᶠ m : ℕ in atTop, ∃ P : Packet, P.m = m ∧ ∀ i < K, ∀ s : ℂ, ‖s - c‖ ≤ R * t ^ 2 →
      ‖P.change (a i) s‖ ≤ (3 / 4 : ℝ) ^ m := by
  obtain ⟨D, hd⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht').eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / 2 ^ 15))).exists
  have hl := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).eventually_ge_atTop
    (2 * (1 - t)⁻¹)
  filter_upwards [many_occupied, eventually_ge_atTop (1024 * (36 * D * K) + 1),
    hl, small_terms (sub_pos.mpr hc)] with m ho hm he hp
  let f (u : Finset ℕ) (i : ℕ) := charge (selected m u) (a i)
  have hinside (s : ℂ) (hs : s ∈ closedBall c R) : c.re - R ≤ s.re := by
    have hx := (abs_re_le_norm (s - c)).trans (mem_closedBall_iff_norm.mp hs)
    rw [sub_re] at hx
    linarith [(abs_le.mp hx).1]
  have hdiff (u i) : DifferentiableOn ℂ (f u i) (closedBall c R) :=
    (charge_diff (ha i) (A := selected m u)
      (fun _ h ↦ (mem_band.mp (mem_filter.mp h).1).1)).mono
        (fun s hs ↦ (sub_pos.mpr hc).trans_le (hinside s hs))
  have hbound (u i) (z : ℂ) (hz : z ∈ closedBall c R) : ‖f u i z‖ ≤ ((2 ^ m : ℕ) : ℝ) ^ 14 := by
    have hcard : (selected m u).card ≤ (2 ^ m) ^ 14 :=
      (card_le_card (filter_subset _ _)).trans (card_band_le (by omega))
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun p h ↦
      hp p (mem_filter.mp h).1 z (hinside z hz) _ (ha i))).trans ?_)
    simpa [selected] using (Nat.cast_le.mpr hcard : ((selected m u).card : ℝ) ≤ ((2 ^ m) ^ 14 : ℕ))
  obtain ⟨u, hu, v, _, hsize, heq⟩ := collision K m D hm ho
    (fun u i ↦ encode c R (2 ^ m) (D * m) (f u i))
  let A := selected m u
  let B := selected m v
  have gap : ∀ b ∈ u \ v, ∀ p ∈ band m, label m p = b → p ∈ A \ B := by
    intro b hb p h hpb
    obtain ⟨hu, hv⟩ := mem_sdiff.mp hb
    simp [A, B, selected, h, hpb, hu, hv]
  refine ⟨⟨m, A \ B, B \ A, sdiff_subset.trans (filter_subset _ _),
    sdiff_subset.trans (filter_subset _ _), disjoint_left.mpr
      (fun _ h h' ↦ (mem_sdiff.mp h).2 (mem_sdiff.mp h').1),
    u \ v, sdiff_subset.trans hu, hsize, gap⟩, rfl, ?_⟩
  intro i hi s hs
  change ‖charge (A \ B) _ _ - charge (B \ A) _ _‖ ≤ _
  rw [charge_cancel]
  have htail : ((2 ^ m : ℕ) : ℝ) ^ 15 * t ^ (D * m) ≤ 1 := by
    push_cast
    rw [← pow_mul, mul_comm m 15, pow_mul, pow_mul, ← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hd
  refine (norm_sub_le_of_encode_eq (Nat.one_lt_two_pow (by omega)) hr ht ht' htail hs
    (hdiff u i) (hdiff v i) (hbound u i) (hbound v i) (congrFun heq ⟨i, hi⟩)).trans ?_
  push_cast
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_pow]
  norm_num
  exact he

end LegendreConjecture.Euler
