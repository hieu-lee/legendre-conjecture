module

public import LegendreConjecture.EulerTwists
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Euler products with missing square intervals

The local factor of each prime is deleted, retained or repeated twice. The same choices
apply to every twist. The logarithm of each quotient extends to the open right half-plane.
This changes the prime system, not the primality predicate on the natural numbers.
-/

@[expose] public section
noncomputable section
namespace LegendreConjecture.Euler

open Filter Finset Complex Nat
open scoped LSeries.notation

open Classical in
def Sequence.mult (P : Sequence) (p : ℕ) : ℕ :=
  if ∃ k, p ∈ (P.packet k).drop then 0 else if ∃ k, p ∈ (P.packet k).double then 2 else 1

/-- At every sufficiently large scale m, more than a 1/512 fraction of the runs of
2ᵐ consecutive square intervals are empty in the new system. Each of those runs had
more than a 1/64 fraction of prime-rich cells in the ordinary primes. -/
def LargeGaps (w : ℕ → ℕ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ U ⊆ Ico (m ^ 3) (2 * m ^ 3), m ^ 3 < 512 * U.card ∧
    ∀ b ∈ U, 2 ^ m < 64 * (rich m b).card ∧
      ∀ p : ℕ, p.Prime → (b * 2 ^ m) ^ 2 < p → p < ((b + 1) * 2 ^ m) ^ 2 → w p = 0

namespace Sequence

variable (P : Sequence)

theorem mult_le (p : ℕ) : P.mult p ≤ 2 := by
  classical
  unfold mult
  split_ifs <;> decide

private theorem separate {i j p : ℕ} (hi : p ∈ band (P.packet i).m)
    (hj : p ∈ band (P.packet j).m) : i = j := by
  have hbase : Monotone base := monotone_nat_of_le_succ fun k ↦
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (base_step k)
  have earlier {u v : ℕ} (hu : p ∈ band (P.packet u).m) (hv : p ∈ band (P.packet v).m)
      (huv : u < v) : False := by
    have ht : (P.packet u).m + 1 ≤ (P.packet v).m := by rw [P.index, P.index]; omega
    exact (mem_band.mp hv).2.1.not_ge ((mem_band.mp hu).2.2.trans
      (Nat.pow_le_pow_left ((base_step _).trans (hbase ht)) 2))
  exact le_antisymm (le_of_not_gt (earlier hj hi)) (le_of_not_gt (earlier hi hj))

theorem largeGaps : LargeGaps P.mult := by
  classical
  filter_upwards [eventually_ge_atTop P.start] with m hm
  have he : (P.packet (m - P.start)).m = m := by rw [P.index]; omega
  obtain ⟨U, hU, hc, hdrop⟩ := (P.packet (m - P.start)).gap
  rw [he] at hU hc hdrop
  refine ⟨U, hU.trans (filter_subset _ _), hc, fun b hb ↦ ⟨(mem_filter.mp (hU hb)).2, ?_⟩⟩
  intro p hp hlo hhi
  obtain ⟨h, hl⟩ := label_cell (hU hb) hp hlo hhi
  unfold mult
  simp [show ∃ k, p ∈ (P.packet k).drop from ⟨m - P.start, hdrop b hb p h hl⟩]

private theorem no_overlap {p : ℕ} (h : ∃ k, p ∈ (P.packet k).drop) :
    ¬ ∃ k, p ∈ (P.packet k).double := by
  obtain ⟨i, hi⟩ := h
  rintro ⟨j, hj⟩
  obtain rfl := P.separate ((P.packet i).drop_sub hi) ((P.packet j).double_sub hj)
  exact disjoint_left.mp (P.packet i).sep hi hj

private def hit (A : ℕ → Finset ℕ) : Set Primes := {p | ∃ k, p.val ∈ A k}

private theorem regroup (A : ℕ → Finset ℕ) (hA : ∀ k, A k ⊆ band (P.packet k).m)
    (f : Primes → ℂ) (hf : Summable f) (g : ℕ → ℂ) (hfg : ∀ p : Primes, f p = g p) :
    HasSum ((hit A).indicator f) (∑' k, ∑ p ∈ A k, g p) ∧
    Summable (fun k ↦ ∑ p ∈ A k, g p) := by
  let e : (Σ k, {p // p ∈ A k}) → Primes :=
    fun x ↦ ⟨x.2.val, (mem_band.mp (hA x.1 x.2.property)).1⟩
  have hinj : Function.Injective e := by
    rintro ⟨i, p, hi⟩ ⟨j, q, hj⟩ he
    have hpq : p = q := congrArg Subtype.val he
    subst q
    obtain rfl := P.separate (hA i hi) (hA j hj)
    rfl
  have hsupp : Function.support ((hit A).indicator f) ⊆ Set.range e := by
    intro p hp
    obtain ⟨i, hi⟩ : ∃ k, p.val ∈ A k := Set.support_indicator_subset hp
    exact ⟨⟨i, p.val, hi⟩, rfl⟩
  have hs := (hf.indicator (hit A)).comp_injective hinj
  have hrow (i : ℕ) : ∑' p : {p // p ∈ A i}, ((hit A).indicator f ∘ e) ⟨i, p⟩ =
      ∑ p ∈ A i, g p := by
    rw [tsum_fintype, sum_subtype (A i) (fun _ ↦ Iff.rfl)]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [Function.comp_apply, Set.indicator_of_mem (show e ⟨i, p⟩ ∈ hit A from ⟨i, p.property⟩), hfg]
  have ht := hs.tsum_sigma
  have hsum := hs.sigma
  simp_rw [hrow] at ht hsum
  refine ⟨?_, hsum⟩
  rw [← ht]
  exact (hinj.tsum_eq hsupp).symm ▸ (hf.indicator (hit A)).hasSum

private theorem factor_eq (a : Twist) (p : Primes) (s : ℂ) :
    term a p s = -a p * (p : ℂ) ^ (-s) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  rw [term, cpow_def_of_ne_zero hp, ofReal_log (Nat.cast_nonneg _), ofReal_natCast, mul_comm (-s)]

/-- The continuation comes from the actual Euler product, with ordinary unordered
convergence in the half-plane of absolute convergence. -/
theorem transfer {a : Twist} (ha : unitBound a) {s z : ℂ} (hs : 1 < s.re)
    (hz : HasProd (fun p : Primes ↦ (1 - a p * (p : ℂ) ^ (-s))⁻¹) z) :
    HasProd (fun p : Primes ↦ ((1 - a p * (p : ℂ) ^ (-s))⁻¹) ^ P.mult p)
      (z * exp (P.correction a s)) := by
  classical
  let D := hit (fun k ↦ (P.packet k).drop)
  let B := hit (fun k ↦ (P.packet k).double)
  let f (p : Primes) := log (1 + term a p s)
  have hsum : Summable f := by
    refine summable_log_one_add_of_summable
      (f := fun p : Primes ↦ term a p s) (Summable.of_norm_bounded
        ((summable_riemannZetaSummand hs).comp_injective Primes.coe_nat_injective) ?_)
    intro p
    rw [factor_eq, norm_mul, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (ha _ p.property)
  obtain ⟨hd, hd'⟩ := P.regroup _ (fun k ↦ (P.packet k).drop_sub) f hsum
    (fun p ↦ log (1 + term a p s)) (fun _ ↦ rfl)
  obtain ⟨hb, hb'⟩ := P.regroup _ (fun k ↦ (P.packet k).double_sub) f hsum
    (fun p ↦ log (1 + term a p s)) (fun _ ↦ rfl)
  have hchange : HasSum (fun p ↦ D.indicator f p - B.indicator f p) (P.correction a s) := by
    unfold correction Packet.change charge
    rw [hd'.tsum_sub hb']
    exact hd.sub hb
  refine (hz.mul hchange.cexp).congr_fun ?_
  intro p
  symm
  have hne : 1 - a p * (p : ℂ) ^ (-s) ≠ 0 := by
    have h := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one
      (term_lt_one ha p.property (show 0 < s.re by linarith)))
    simpa [factor_eq a p, sub_eq_add_neg] using h
  have he : exp (f p) = 1 - a p * (p : ℂ) ^ (-s) := by
    unfold f
    rw [factor_eq, neg_mul, ← sub_eq_add_neg, exp_log hne]
  change (1 - a p * (p : ℂ) ^ (-s))⁻¹ * exp (D.indicator f p - B.indicator f p) =
    ((1 - a p * (p : ℂ) ^ (-s))⁻¹) ^ (if p ∈ D then 0 else if p ∈ B then 2 else 1 : ℕ)
  by_cases hp : p ∈ D
  · have hn : p ∉ B := P.no_overlap hp
    simp [hp, hn, he, hne]
  · by_cases hq : p ∈ B
    · simp [hp, hq, exp_neg, he, pow_two]
    · simp [hp, hq]

end Sequence

/-- The same multiplicities work simultaneously for zeta and every Dirichlet L-series. -/
theorem dirichlet_gaps :
    ∃ w : ℕ → ℕ, (∀ p, w p ≤ 2) ∧ LargeGaps w ∧
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | 0 < s.re} ∧
        ∀ s : ℂ, 1 < s.re →
          HasProd (fun p : Primes ↦ ((1 - (p : ℂ) ^ (-s))⁻¹) ^ w p)
            (riemannZeta s * exp (F s))) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
        ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | 0 < s.re} ∧
          ∀ s : ℂ, 1 < s.re →
            HasProd (fun p : Primes ↦ ((1 - χ p * (p : ℂ) ^ (-s))⁻¹) ^ w p)
              (L ↗χ s * exp (G s)) := by
  let T := Σ q : ℕ, DirichletCharacter ℂ q
  have : Nonempty T := ⟨⟨1, 1⟩⟩
  obtain ⟨e, he⟩ := (countable_iff_exists_surjective (α := T)).mp inferInstance
  let a : ℕ → Twist
    | 0 => fun _ ↦ 1
    | i + 1 => fun p ↦ (e i).2 p
  have ha (i : ℕ) : unitBound (a i) := by
    intro p _
    cases i with
    | zero => simp [a]
    | succ i => exact (e i).2.norm_le_one p
  obtain ⟨P, hP⟩ := simultaneous a ha
  refine ⟨P.mult, P.mult_le, P.largeGaps, ⟨P.correction (a 0), (hP 0).1, ?_⟩, ?_⟩
  · intro s hs
    simpa [a] using P.transfer (ha 0) hs (z := riemannZeta s)
      (by simpa [a] using riemannZeta_eulerProduct_hasProd hs)
  · intro q χ
    obtain ⟨i, hi⟩ := he ⟨q, χ⟩
    have hh : a (i + 1) = fun p : ℕ ↦ χ p :=
      congrArg (fun t : T ↦ fun p : ℕ ↦ t.2 p) hi
    refine ⟨P.correction (a (i + 1)), (hP (i + 1)).1, fun s hs ↦ ?_⟩
    have hu := P.transfer (ha (i + 1)) hs (z := L ↗χ s)
      (by rw [hh]; exact χ.LSeries_eulerProduct_hasProd hs)
    rw [hh] at hu ⊢
    exact hu

/-- In particular the analogue of eventual Legendre fails, even on previously
populated square intervals. -/
theorem LargeGaps.missed_squares {w : ℕ → ℕ} (h : LargeGaps w) :
    ∃ᶠ n : ℕ in atTop, (primesBetweenSquares n).Nonempty ∧
      ∀ p ∈ primesBetweenSquares n, w p = 0 := by
  refine frequently_atTop.mpr fun M ↦ ?_
  obtain ⟨m, hm, hM, U, hU, hc, hu⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop M).and h)).exists
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨hr, he⟩ := hu b hb
  obtain ⟨n, hn⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt hr))
  obtain ⟨hi, hnb, hnrich⟩ := mem_filter.mp hn
  have hbase := (base_ge hm).trans (mem_Ico.mp hi).1
  refine ⟨n, hM.trans (Nat.lt_two_pow_self.le.trans hbase), ?_, ?_⟩
  · apply card_pos.mp
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.cast_zero, zero_mul] at hnrich
    exact hnrich.not_ge (by positivity)
  · intro p hp
    obtain ⟨⟨hl, hh⟩, hpr⟩ := mem_primesBetweenSquares.mp hp
    have hx : b * 2 ^ m ≤ n := hnb ▸ Nat.div_mul_le_self n (2 ^ m)
    have hy : n + 1 ≤ (b + 1) * 2 ^ m :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
    exact he p hpr ((Nat.pow_le_pow_left hx 2).trans_lt hl) (hh.trans_le (Nat.pow_le_pow_left hy 2))

open DirichletCharacter
open scoped Topology

private theorem meromorphic_L {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    MeromorphicAt (LFunction χ) s := by
  by_cases hχ : χ = 1
  · subst χ
    have hdiv := ((differentiable_LFunctionTrivChar₁ q).analyticAt s).meromorphicAt.div
      (show AnalyticAt ℂ (fun z ↦ z - 1) s from analyticAt_id.sub analyticAt_const).meromorphicAt
    apply hdiv.congr
    have ht : ∀ᶠ z in 𝓝[≠] s, z ≠ (1 : ℂ) := by
      by_cases hs : s = 1
      · subst s
        exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds hs).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht] with z hz
    rw [Pi.div_apply, LFunctionTrivChar₁, Function.update_of_ne hz]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)
  · exact ((differentiable_LFunction hχ).analyticAt s).meromorphicAt

/-- A common change of local multiplicities creates large gaps while preserving the
order of every zero and pole in the right half-plane, for every positive modulus. -/
theorem same_orders_with_gaps :
    ∃ w : ℕ → ℕ, (∀ p, w p ≤ 2) ∧ LargeGaps w ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ Z : ℂ → ℂ,
        (∀ s : ℂ, 1 < s.re →
          HasProd (fun p : Primes ↦ ((1 - χ p * (p : ℂ) ^ (-s))⁻¹) ^ w p) (Z s)) ∧
        ∀ s : ℂ, 0 < s.re → MeromorphicAt Z s ∧
          meromorphicOrderAt Z s = meromorphicOrderAt (LFunction χ) s := by
  obtain ⟨w, hw, hg, _, h⟩ := dirichlet_gaps
  refine ⟨w, hw, hg, fun q _ χ ↦ ?_⟩
  obtain ⟨G, hd, hp⟩ := h q χ
  refine ⟨LFunction χ * (fun z ↦ exp (G z)), fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [Pi.mul_apply, χ.LFunction_eq_LSeries hs]
    exact hp s hs
  · have he : AnalyticAt ℂ (fun z ↦ exp (G z)) s :=
      (hd.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)).cexp
    have h0 := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero he.meromorphicAt).mp
      ⟨_, exp_ne_zero (G s), he.continuousAt.continuousWithinAt⟩
    exact ⟨(meromorphic_L χ s).mul he.meromorphicAt, by
      rw [meromorphicOrderAt_mul (meromorphic_L χ s) he.meromorphicAt, h0, add_zero]⟩

end LegendreConjecture.Euler

/-- info: 'LegendreConjecture.Euler.same_orders_with_gaps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Euler.same_orders_with_gaps

/-- info: 'LegendreConjecture.Euler.LargeGaps.missed_squares' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Euler.LargeGaps.missed_squares
