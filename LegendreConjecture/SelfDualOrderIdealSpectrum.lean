module

public import LegendreConjecture.TruncatedMobiusDuality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.KatonaCircle
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

/-!
# Self-dual order ideals and folded Möbius moments

The odd-dimensional Boolean lattice gives the spectrum of the truncated sum.
An exponential generating series controls the complementary-divisor moments.
-/

@[expose] public section

open Finset ArithmeticFunction PowerSeries
open scoped ArithmeticFunction.Moebius FinsetFamily

namespace LegendreConjecture.SelfDualOrderIdealSpectrum

open TruncatedMobiusDuality

/-- A downset with exactly one member in each complementary pair. -/
def IsSelfDualOrderIdeal (k : ℕ) (F : Finset (Finset (Fin (2 * k + 1)))) : Prop :=
  (∀ S T, S ⊆ T → T ∈ F → S ∈ F) ∧ (∀ S, S ∈ F ↔ Sᶜ ∉ F)

/-- The alternating rank sum of an ideal. -/
def idealAltSum {α : Type*} (F : Finset (Finset α)) : ℤ :=
  ∑ S ∈ F, (-1 : ℤ) ^ S.card

/-- All subsets of size at most half the ground-set size, rounded down. -/
def balancedIdeal (k : ℕ) : Finset (Finset (Fin (2 * k + 1))) :=
  univ.filter (fun S ↦ S.card ≤ k)

/-- The missing subsets of one rank. -/
def missingRank {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (j : ℕ) : Finset (Finset α) :=
  (univ.powersetCard j).filter (· ∉ F)

private theorem mem_missingRank {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (Finset α)} {j : ℕ} {S : Finset α} :
    S ∈ missingRank F j ↔ S.card = j ∧ S ∉ F := by
  simp [missingRank, mem_powersetCard]

theorem missing_rank_double_count {k j : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) (hj : j < k) :
    (2 * k + 1 - j) * (missingRank F j).card ≤ (j + 1) * (missingRank F (j + 1)).card := by
  classical
  have hc : ((missingRank F j).compls : Set (Finset (Fin (2 * k + 1)))).Sized
      (2 * k + 1 - j) := by
    intro S hS
    have h := (mem_missingRank.mp (mem_compls.mp hS)).1
    have hc := Finset.card_compl S
    simp only [Fintype.card_fin] at hc
    have hcap : S.card ≤ 2 * k + 1 := by simpa using S.card_le_univ
    change S.card = 2 * k + 1 - j
    omega
  have hs : ∂ ((missingRank F j).compls) ⊆ (missingRank F (j + 1)).compls := by
    intro S hS
    obtain ⟨T, hT, a, ha, rfl⟩ := Finset.mem_shadow_iff.mp hS
    have hT' := mem_missingRank.mp (mem_compls.mp hT)
    rw [mem_compls, mem_missingRank]
    refine ⟨?_, fun hmem ↦ hT'.2 (hF.1 _ _ (compl_subset_compl.mpr (erase_subset _ _)) hmem)⟩
    rw [Finset.card_compl, Fintype.card_fin, card_erase_of_mem ha, hc hT]
    omega
  have h := Finset.local_lubell_yamamoto_meshalkin_inequality_mul hc
  rw [card_compls, Fintype.card_fin] at h
  have hn : 2 * k + 1 - (2 * k + 1 - j) + 1 = j + 1 := by omega
  rw [hn] at h
  simpa only [card_compls, mul_comm] using h.trans (Nat.mul_le_mul_right _ (card_le_card hs))

theorem missing_k_sets_intersecting {k : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) {A B : Finset (Fin (2 * k + 1))}
    (hA : A ∈ missingRank F k) (hB : B ∈ missingRank F k) : (A ∩ B).Nonempty := by
  by_contra h
  have hsub : A ⊆ Bᶜ := by
    intro x hx
    exact mem_compl.mpr fun hxb ↦ h ⟨x, mem_inter.mpr ⟨hx, hxb⟩⟩
  exact (mem_missingRank.mp hA).2
    (hF.1 _ _ hsub ((hF.2 (Bᶜ)).mpr (by simpa using (mem_missingRank.mp hB).2)))

/-- Katona's cyclic count in odd dimension. The arcs starting at positions
differing by `k` are disjoint, so a set of selected starts and its translate
have disjoint images on the same circle. -/
theorem katona_cyclic_ekr_bound {k : ℕ} (hk : 1 ≤ k)
    {F : Finset (Finset (Fin (2 * k + 1)))}
    (hcard : ∀ A ∈ F, A.card = k)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card ≤ Nat.choose (2 * k) (k - 1) := by
  classical
  let V := Fin (2 * k + 1)
  let W := Fin (Fintype.card V)
  have hw : Fintype.card V = 2 * k + 1 := Fintype.card_fin _
  let : NeZero (Fintype.card V) := ⟨by omega⟩
  let step : W := ⟨k, by omega⟩
  let rotate (s : W) : Numbering V ≃ Numbering V :=
    Equiv.equivCongr (Equiv.refl V) (Equiv.subRight s)
  let R (s : W) (f : Numbering V) : Prop :=
    ∃ A ∈ F, Numbering.IsPrefix (rotate s f) A
  let starts (f : Numbering V) : Finset W := univ.filter (fun s ↦ R s f)
  have hrow (f : Numbering V) : (starts f).card ≤ k := by
    let shift : W ≃ W := Equiv.addRight step
    have hd : Disjoint (starts f) ((starts f).map shift.toEmbedding) := by
      rw [disjoint_left]
      intro _ ha hb
      obtain ⟨s, hs, rfl⟩ := mem_map.mp hb
      obtain ⟨A, hA, hpA⟩ := (mem_filter.mp hs).2
      obtain ⟨B, hB, hpB⟩ := (mem_filter.mp ha).2
      obtain ⟨v, hv⟩ := hinter A hA B hB
      have ha' := (hpA v).mp (mem_inter.mp hv).1
      have hb' := (hpB v).mp (mem_inter.mp hv).2
      rw [hcard A hA] at ha'
      rw [hcard B hB] at hb'
      change ((f v - s : W).val) < k at ha'
      change ((f v - (s + step) : W).val) < k at hb'
      have hs' : f v - s = (f v - (s + step)) + step := by abel
      rw [hs', Fin.val_add_eq_of_add_lt (by change _ + k < _; omega)] at ha'
      change _ + k < k at ha'
      omega
    have h := (starts f ∪ (starts f).map shift.toEmbedding).card_le_univ
    rw [card_union_of_disjoint hd, card_map, Fintype.card_fin, hw] at h
    omega
  have hcol (s : W) :
      (univ.filter (R s)).card =
        F.card * (k.factorial * (2 * k + 1 - k).factorial) := by
    have he : (univ.filter (R s)).map (rotate s).toEmbedding =
        F.biUnion Numbering.prefixed := by
      ext f
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_biUnion, Numbering.mem_prefixed]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact hg
      · intro hf
        exact ⟨(rotate s).symm f, by simpa [R] using hf, (rotate s).apply_symm_apply f⟩
    rw [← card_map (rotate s).toEmbedding, he, card_biUnion]
    · calc
        _ = ∑ _A ∈ F, k.factorial * (2 * k + 1 - k).factorial :=
          sum_congr rfl fun A hA ↦ by rw [Numbering.card_prefixed, hcard A hA, hw]
        _ = _ := by simp
    · intro A hA B hB hne
      refine Numbering.disjoint_prefixed_prefixed (fun hab ↦ hne ?_) (fun hba ↦ hne ?_)
      · exact eq_of_subset_of_card_le hab (by rw [hcard A hA, hcard B hB])
      · exact (eq_of_subset_of_card_le hba (by rw [hcard A hA, hcard B hB])).symm
  have h := Finset.card_mul_le_card_mul R (s := (univ : Finset W))
    (t := (univ : Finset (Numbering V)))
    (m := F.card * (k.factorial * (2 * k + 1 - k).factorial)) (n := k)
    (fun s _ ↦ (hcol s).ge) (fun f _ ↦ hrow f)
  rw [card_univ, card_univ, Fintype.card_fin, Fintype.card_numbering, hw] at h
  have hf := Nat.choose_mul_factorial_mul_factorial
    (show k ≤ 2 * k + 1 by omega)
  rw [← hf] at h
  have hpre :
      (2 * k + 1) * F.card ≤ (2 * k + 1).choose k * k := by
    apply Nat.le_of_mul_le_mul_right (c := k.factorial * (2 * k + 1 - k).factorial)
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    · positivity
  have hrec := Nat.add_one_mul_choose_eq (2 * k) (k - 1)
  rw [show k - 1 + 1 = k by omega] at hrec
  exact Nat.le_of_mul_le_mul_left (hpre.trans_eq hrec.symm) (by omega)

private theorem missing_card_step {k j : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) (hj : j < k) :
    (missingRank F j).card ≤ (missingRank F (j + 1)).card ∧
      (0 < (missingRank F j).card →
        (missingRank F j).card < (missingRank F (j + 1)).card) := by
  have hcount := missing_rank_double_count hF hj
  have hstrict : 0 < (missingRank F j).card →
      (missingRank F j).card < (missingRank F (j + 1)).card := by
    intro hp
    apply lt_of_mul_lt_mul_left (a := j + 1)
    swap
    · omega
    exact (Nat.mul_lt_mul_of_pos_right (show j + 1 < 2 * k + 1 - j by omega) hp).trans_le hcount
  exact ⟨by by_cases hp : 0 < (missingRank F j).card
            · exact (hstrict hp).le
            · omega, hstrict⟩

private theorem signed_missing_count {k : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) (j : ℕ) (hj : j ≤ k) :
    ∃ t : ℕ, t ≤ (missingRank F j).card ∧
      (t = 0 ↔ (missingRank F j).card = 0) ∧
      (∑ i ∈ range (j + 1), (-1 : ℤ) ^ i * ((missingRank F i).card : ℤ)) = (-1 : ℤ) ^ j * t := by
  induction j with
  | zero => exact ⟨_, le_rfl, Iff.rfl, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht, _, he⟩ := ih (by omega)
    have ⟨hm, hs⟩ := missing_card_step hF (by omega : j < k)
    refine ⟨(missingRank F (j + 1)).card - t, Nat.sub_le .., ?_, ?_⟩
    · by_cases hp : 0 < (missingRank F j).card
      · have := hs hp
        omega
      · omega
    · rw [sum_range_succ, he, pow_succ, Int.natCast_sub (ht.trans hm)]
      ring

private theorem balanced_eq_of_missing_empty {k : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) :
    (missingRank F k).card = 0 ↔ F = balancedIdeal k := by
  constructor
  · intro h
    have htop : ∀ S : Finset (Fin (2 * k + 1)), S.card = k → S ∈ F := by
      intro S hS
      by_contra hn
      have hh := mem_missingRank.mpr ⟨hS, hn⟩
      rw [card_eq_zero.mp h] at hh
      exact notMem_empty _ hh
    have hlo : ∀ S : Finset (Fin (2 * k + 1)), S.card ≤ k → S ∈ F := by
      intro S hS
      obtain ⟨T, hT, _, hcard⟩ := exists_subsuperset_card_eq
        (subset_univ S) hS (by simp; omega : k ≤ (univ : Finset (Fin (2 * k + 1))).card)
      exact hF.1 _ _ hT (htop _ hcard)
    ext S
    simp only [balancedIdeal, mem_filter, mem_univ, true_and]
    refine ⟨fun hm ↦ ?_, hlo S⟩
    by_contra! hgt
    have hc := Finset.card_compl S
    rw [Fintype.card_fin] at hc
    exact (hF.2 S).mp hm (hlo Sᶜ (by omega))
  · rintro rfl
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hcard, hn⟩ := mem_missingRank.mp hS
    exact hn (by simp [balancedIdeal, hcard])

private theorem idealAltSum_rank_formula {k : ℕ} {F : Finset (Finset (Fin (2 * k + 1)))}
    (hF : IsSelfDualOrderIdeal k F) :
    idealAltSum F = (-1 : ℤ) ^ k * (Nat.choose (2 * k) k : ℤ) -
      2 * ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * ((missingRank F j).card : ℤ) := by
  classical
  let U := balancedIdeal k
  let t (S : Finset (Fin (2 * k + 1))) : ℤ := (-1 : ℤ) ^ S.card
  let w (S : Finset (Fin (2 * k + 1))) : ℤ := if S ∈ F then t S else 0
  have hflip (S : Finset (Fin (2 * k + 1))) : t Sᶜ = -t S := by
    dsimp [t]
    have hc := Finset.card_compl S
    rw [Fintype.card_fin] at hc
    have hs : Sᶜ.card + S.card = 2 * k + 1 := by
      have := S.card_le_univ
      rw [Fintype.card_fin] at this
      omega
    calc
      (-1 : ℤ) ^ Sᶜ.card = (-1 : ℤ) ^ Sᶜ.card * ((-1 : ℤ) ^ S.card * (-1 : ℤ) ^ S.card) := by
        rw [← pow_add, Even.neg_one_pow (show Even (S.card + S.card) from ⟨S.card, rfl⟩), mul_one]
      _ = -((-1 : ℤ) ^ S.card) := by
        rw [← mul_assoc, ← pow_add, hs, pow_add, pow_mul]
        norm_num
  have hsum : idealAltSum F = ∑ S ∈ U, (w S + w Sᶜ) := by
    rw [sum_add_distrib]
    have hFsum : idealAltSum F = ∑ S : Finset (Fin (2 * k + 1)), w S := by
      change (∑ S ∈ F, t S) = _
      rw [show (∑ S ∈ F, t S) = ∑ S ∈ univ.filter (· ∈ F), t S by simp]
      exact sum_filter ..
    rw [hFsum]
    have hp := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (2 * k + 1))))
      (fun S ↦ S.card ≤ k) w
    rw [← hp]
    congr 1
    refine sum_bij' (fun S _ ↦ Sᶜ) (fun S _ ↦ Sᶜ) ?_ ?_ ?_ ?_ (fun _ _ ↦ by rw [compl_compl])
    · intro S hS
      have hc := card_compl S
      simp only [Fintype.card_fin] at hc
      have hcap : S.card ≤ 2 * k + 1 := by simpa using S.card_le_univ
      simp only [U, balancedIdeal, mem_filter, mem_univ, true_and] at hS ⊢
      omega
    · intro S hS
      have hc := card_compl S
      simp only [Fintype.card_fin] at hc
      simp only [U, balancedIdeal, mem_filter, mem_univ, true_and] at hS ⊢
      omega
    · exact fun _ _ ↦ compl_compl _
    · exact fun _ _ ↦ compl_compl _
  have hp (S : Finset (Fin (2 * k + 1))) :
      w S + w Sᶜ = t S - 2 * (if S ∉ F then t S else 0) := by
    rw [show w S = (if S ∈ F then t S else 0) from rfl,
      show w Sᶜ = (if Sᶜ ∈ F then t Sᶜ else 0) from rfl, hflip]
    by_cases h : S ∈ F
    · simp [h, (hF.2 S).mp h]
    · have h' : Sᶜ ∈ F := by simpa using (hF.2 (Sᶜ)).mpr (by simpa using h)
      simp [h, h']
      ring
  have hfiber (G : Finset (Finset (Fin (2 * k + 1))))
      (hG : ∀ S ∈ G, S.card ≤ k) :
      ∑ S ∈ G, t S =
        ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * ((G.filter (·.card = j)).card : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))]
    · refine sum_congr rfl fun j _ ↦ ?_
      calc
        _ = ∑ _S ∈ G.filter (·.card = j), (-1 : ℤ) ^ j :=
          sum_congr rfl fun S hS ↦ by simp [t, (mem_filter.mp hS).2]
        _ = _ := by simp [mul_comm]
    · exact fun S hS ↦ mem_range.mpr (Nat.lt_succ_of_le (hG S hS))
  have hU (S : Finset (Fin (2 * k + 1))) (hS : S ∈ U) : S.card ≤ k :=
    (mem_filter.mp hS).2
  rw [hsum]
  simp_rw [hp]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, hfiber U hU,
    hfiber (U.filter (· ∉ F)) (fun S hS ↦ hU S (mem_filter.mp hS).1)]
  have he (j : ℕ) (hj : j ∈ range (k + 1)) : U.filter (·.card = j) = univ.powersetCard j := by
    have hj' : j ≤ k := by simpa using hj
    ext S
    simp only [U, balancedIdeal, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hj', h⟩⟩
  congr 1
  · have hb := alternating_choose_sum (N := 2 * k + 1) (by omega) k
    simp only [Nat.add_sub_cancel] at hb
    rw [← hb]
    apply sum_congr rfl
    intro j hj
    rw [he j hj, card_powersetCard, card_univ, Fintype.card_fin]
  · congr 1
    apply sum_congr rfl
    intro j hj
    congr 2
    rw [missingRank, filter_comm, he j hj]

theorem self_dual_ideal_spectrum_bounds {k : ℕ} (hk : 1 ≤ k)
    {F : Finset (Finset (Fin (2 * k + 1)))} (hF : IsSelfDualOrderIdeal k F) :
    (∃ t : ℕ, t ≤ Nat.choose (2 * k) (k - 1) ∧
      idealAltSum F = (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * t)) ∧
    |idealAltSum F| ≤ (Nat.choose (2 * k) k : ℤ) ∧
    (|idealAltSum F| = (Nat.choose (2 * k) k : ℤ) ↔ F = balancedIdeal k) := by
  obtain ⟨t, ht, hzero, hs⟩ := signed_missing_count hF k le_rfl
  have hekr := katona_cyclic_ekr_bound hk
    (fun _ hA ↦ (mem_missingRank.mp hA).1)
    (fun _ hA _ hB ↦ missing_k_sets_intersecting hF hA hB)
  have he : idealAltSum F = (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * t) := by
    rw [idealAltSum_rank_formula hF, hs]
    ring
  have hstrict : Nat.choose (2 * k) (k - 1) < Nat.choose (2 * k) k := by
    have hc := Nat.choose_succ_right_eq (2 * k) (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at hc
    have hp : 0 < (2 * k).choose (k - 1) := Nat.choose_pos (by omega)
    by_contra! h
    have hm := Nat.mul_le_mul_right k h
    rw [hc, Nat.mul_succ] at hm
    omega
  have hlt : (t : ℤ) < (Nat.choose (2 * k) k : ℤ) := by
    exact_mod_cast (ht.trans hekr).trans_lt hstrict
  have hn : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have hval :
      |idealAltSum F| = |(Nat.choose (2 * k) k : ℤ) - 2 * t| := by
    simp [he, abs_mul, abs_pow]
  refine ⟨⟨t, ht.trans hekr, he⟩, ?_, ?_⟩
  · rw [hval, abs_le]
    constructor <;> omega
  · rw [hval, abs_eq (Int.natCast_nonneg _), ← balanced_eq_of_missing_empty hF, ← hzero]
    omega

private def star {k : ℕ} (v : Fin (2 * k + 1)) : Finset (Finset (Fin (2 * k + 1))) :=
  ((univ.erase v).powersetCard (k - 1)).image (insert v)

private theorem mem_star {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1)}
    {A : Finset (Fin (2 * k + 1))} :
    A ∈ star v ↔ A.card = k ∧ v ∈ A := by
  classical
  have hr : k - 1 + 1 = k := by omega
  constructor
  · intro h
    obtain ⟨B, hB, rfl⟩ := mem_image.mp h
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hB
    have hv : v ∉ B := fun h ↦ notMem_erase v _ (hsub h)
    exact ⟨by rw [card_insert_of_notMem hv, hcard, hr], mem_insert_self _ _⟩
  · rintro ⟨hcard, hv⟩
    exact mem_image.mpr ⟨A.erase v, mem_powersetCard.mpr
      ⟨erase_subset_erase _ (subset_univ A), by rw [card_erase_of_mem hv, hcard]⟩,
      insert_erase hv⟩

private theorem card_star {k : ℕ} (v : Fin (2 * k + 1)) :
    (star v).card = Nat.choose (2 * k) (k - 1) := by
  classical
  unfold star
  rw [card_image_of_injOn, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel]
  have hv (A : Finset (Fin (2 * k + 1))) (hA : A ∈ (univ.erase v).powersetCard (k - 1)) :
      v ∉ A := fun hAv ↦ notMem_erase v _ ((mem_powersetCard.mp hA).1 hAv)
  intro A hA B hB h
  have he := congrArg (fun S : Finset (Fin (2 * k + 1)) ↦ S.erase v) h
  simpa only [erase_insert (hv A hA), erase_insert (hv B hB)] using he

private def flippedIdeal {k : ℕ} (X : Finset (Finset (Fin (2 * k + 1)))) :
    Finset (Finset (Fin (2 * k + 1))) :=
  univ.filter (fun S ↦ if S.card ≤ k then S ∉ X else Sᶜ ∈ X)

private theorem flippedIdeal_selfDual {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1)}
    {X : Finset (Finset (Fin (2 * k + 1)))} (hX : X ⊆ star v) :
    IsSelfDualOrderIdeal k (flippedIdeal X) := by
  classical
  have hc (S : Finset (Fin (2 * k + 1))) : Sᶜ.card = 2 * k + 1 - S.card := by
    rw [card_compl, Fintype.card_fin]
  have hflip (S : Finset (Fin (2 * k + 1))) : S.card ≤ k ↔ ¬Sᶜ.card ≤ k := by
    rw [hc]
    omega
  constructor
  · intro A B hab hB
    have hcard := card_le_card hab
    simp only [flippedIdeal, mem_filter, mem_univ, true_and] at hB ⊢
    split_ifs at hB ⊢
    · intro hA
      have h := (mem_star hk |>.mp (hX hA)).1
      have heq : A = B := eq_of_subset_of_card_le hab (by omega)
      exact hB (heq ▸ hA)
    · intro hA
      have hva := (mem_star hk |>.mp (hX hA)).2
      have hvb := (mem_star hk |>.mp (hX hB)).2
      exact mem_compl.mp hvb (hab hva)
    · omega
    · have h := (mem_star hk |>.mp (hX hB)).1
      have hcomp := hc B
      have heq : A = B := eq_of_subset_of_card_le hab (by omega)
      simpa only [heq] using hB
  · intro S
    simp only [flippedIdeal, mem_filter, mem_univ, true_and]
    by_cases h : S.card ≤ k
    · rw [ite_eq_left h, ite_eq_right ((hflip S).mp h), compl_compl]
    · have h' : Sᶜ.card ≤ k := by simpa using mt (hflip S).mpr h
      rw [ite_eq_right h, ite_eq_left h', not_not]

private theorem flippedIdeal_altSum {k : ℕ} (hk : 1 ≤ k) {v : Fin (2 * k + 1)}
    {X : Finset (Finset (Fin (2 * k + 1)))} (hX : X ⊆ star v) :
    idealAltSum (flippedIdeal X) =
      (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * (X.card : ℤ)) := by
  have hrank (j : ℕ) (hj : j ≤ k) :
      missingRank (flippedIdeal X) j = if j = k then X else ∅ := by
    ext A
    rw [mem_missingRank]
    by_cases h : A.card = j
    · simp only [h, true_and, flippedIdeal, mem_filter, mem_univ, ite_eq_left hj, not_not]
      split_ifs with he
      · rfl
      · exact ⟨fun hA ↦ (he (h.symm.trans (mem_star hk |>.mp (hX hA)).1)).elim,
          fun hA ↦ (notMem_empty _ hA).elim⟩
    · by_cases he : j = k
      · simp only [ite_eq_left he, h, false_and, false_iff]
        exact fun hA ↦ h ((mem_star hk |>.mp (hX hA)).1.trans he.symm)
      · simp [he, h]
  rw [idealAltSum_rank_formula (flippedIdeal_selfDual hk hX)]
  rw [sum_range_succ]
  have hzero :
      ∑ j ∈ range k, (-1 : ℤ) ^ j * ((missingRank (flippedIdeal X) j).card : ℤ) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    simp [hrank j hj'.le, hj'.ne]
  rw [hzero, zero_add, hrank k le_rfl, ite_eq_left rfl]
  ring

theorem self_dual_ideal_spectrum_realizable {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ≤ Nat.choose (2 * k) (k - 1)) :
    ∃ F, IsSelfDualOrderIdeal k F ∧
      idealAltSum F = (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * t) := by
  let v : Fin (2 * k + 1) := ⟨0, by omega⟩
  have hle : t ≤ (star v).card := by rwa [card_star]
  obtain ⟨X, hX, hcard⟩ := exists_subset_card_eq hle
  exact ⟨flippedIdeal X, flippedIdeal_selfDual hk hX, by rw [flippedIdeal_altSum hk hX, hcard]⟩

private theorem indexed_truncMobius_eq_altSum {V : Type*} [Fintype V]
    (p : V ↪ ℕ) (hp : ∀ i, (p i).Prime) (n : ℕ) :
    truncMobius n (∏ i : V, p i) =
      idealAltSum (univ.filter (fun A : Finset V ↦ ∏ i ∈ A, p i ≤ n)) := by
  classical
  let S := univ.map p
  let F : Finset (Finset V) := univ.filter (fun A ↦ ∏ i ∈ A, p i ≤ n)
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact hp i
  have he : F.map (mapEmbedding p).toEmbedding =
      S.powerset.filter (fun A ↦ ∏ q ∈ A, q ≤ n) := by
    ext A
    simp only [F, mem_map, mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · rintro ⟨B, hB, h⟩
      change B.map p = A at h
      rw [← h, prod_map]
      exact ⟨map_subset_map.mpr (subset_univ B), hB⟩
    · rintro ⟨hsub, hprod⟩
      let B := A.preimage p p.injective.injOn
      have he : B.map p = A := by
        ext q
        simp only [B, mem_map, mem_preimage]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact hi
        · intro hq
          obtain ⟨i, _, rfl⟩ := mem_map.mp (hsub hq)
          exact ⟨i, hq, rfl⟩
      have hB : ∏ i ∈ B, p i ≤ n := by rwa [← he, prod_map] at hprod
      exact ⟨B, hB, he⟩
  have hm : (∏ q ∈ S, q) = ∏ i : V, p i := prod_map _ _ _
  rw [← hm, truncMobius_prod_primes n hS, ← he, sum_map, idealAltSum]
  exact sum_congr rfl fun A _ ↦ by
    change (-1 : ℤ) ^ (A.map p).card = (-1 : ℤ) ^ A.card
    rw [card_map]

theorem truncMobius_all_odd_omega_spectrum {n m k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (hcard : m.primeFactors.card = 2 * k + 1) :
    ∃ t : ℕ, t ≤ Nat.choose (2 * k) (k - 1) ∧
      truncMobius n m = (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * t) := by
  classical
  let e : Fin (2 * k + 1) ≃ m.primeFactors :=
    Fintype.equivOfCardEq (by simpa using hcard.symm)
  let emb : Fin (2 * k + 1) ↪ ℕ :=
    e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have huniv : univ.map emb = m.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact (e i).2
    · intro hp
      exact mem_map.mpr ⟨e.symm ⟨p,hp⟩, mem_univ _, by simp [emb]⟩
  let F : Finset (Finset (Fin (2 * k + 1))) :=
    univ.filter (fun A ↦ ∏ p ∈ A.map emb, p ≤ n)
  have hdiv (A : Finset (Fin (2 * k + 1))) : (∏ p ∈ A.map emb, p) ∣ m := by
    have hp := prod_dvd_prod_of_subset (A.map emb) (univ.map emb) id
      (map_subset_map.mpr (subset_univ A))
    change (∏ p ∈ A.map emb, p) ∣ ∏ p ∈ univ.map emb, p at hp
    rwa [huniv, Nat.prod_primeFactors_of_squarefree hsf] at hp
  have hcomp (A : Finset (Fin (2 * k + 1))) :
      (∏ p ∈ A.map emb, p) * (∏ p ∈ Aᶜ.map emb, p) = m := by
    rw [← prod_union (by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, hj'⟩ := mem_map.mp hy
      exact mem_compl.mp (emb.injective hj' ▸ hj) hi)]
    rw [← map_union, union_compl, huniv, Nat.prod_primeFactors_of_squarefree hsf]
  have hF : IsSelfDualOrderIdeal k F := by
    constructor
    · intro A B hab hB
      simp only [F, mem_filter, mem_univ, true_and] at hB ⊢
      have hpos : 0 < ∏ p ∈ B.map emb, p := by
        apply prod_pos
        intro p hp
        exact (Nat.prime_of_mem_primeFactors
          (huniv ▸ (map_subset_map.mpr (subset_univ B) hp))).pos
      exact (Nat.le_of_dvd hpos (prod_dvd_prod_of_subset _ _ id
        (map_subset_map.mpr hab))).trans hB
    · intro A
      simp only [F, mem_filter, mem_univ, true_and, not_le]
      have hp : 0 < ∏ p ∈ A.map emb, p := by
        have h := hcomp A
        have hm0 := (mem_Ioc.mp hm).1
        exact Nat.pos_of_ne_zero (fun hh ↦ by rw [hh, zero_mul] at h; omega)
      have hd := (no_middle_divisor hn hm (hdiv A)).1
      rw [← hcomp A, Nat.mul_div_cancel_left _ hp] at hd
      exact hd
  have hp (i : Fin (2 * k + 1)) : (emb i).Prime :=
    Nat.prime_of_mem_primeFactors (e i).2
  have hall : (∏ i : Fin (2 * k + 1), emb i) = m := by
    rw [← prod_map univ emb (fun p ↦ p), huniv, Nat.prod_primeFactors_of_squarefree hsf]
  have hfilter : univ.filter (fun A : Finset (Fin (2 * k + 1)) ↦ ∏ i ∈ A, emb i ≤ n) = F := by
    simp only [F, prod_map]
  have he := indexed_truncMobius_eq_altSum emb hp n
  rw [hall, hfilter] at he
  simpa only [← he] using (self_dual_ideal_spectrum_bounds hk hF).1

theorem truncMobius_omega7_mem_spectrum {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (hcard : m.primeFactors.card = 7) :
    truncMobius n m ∈ Icc (-20 : ℤ) 10 ∧ truncMobius n m % 2 = 0 := by
  obtain ⟨t, ht, he⟩ := truncMobius_all_odd_omega_spectrum (k := 3) hn (by decide) hm hsf hcard
  norm_num [Nat.choose] at ht he
  simp only [mem_Icc]
  omega

theorem truncMobius_omega9_mem_spectrum {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (hcard : m.primeFactors.card = 9) :
    truncMobius n m ∈ Icc (-42 : ℤ) 70 ∧ truncMobius n m % 2 = 0 := by
  obtain ⟨t, ht, he⟩ := truncMobius_all_odd_omega_spectrum (k := 4) hn (by decide) hm hsf hcard
  norm_num [Nat.choose] at ht he
  simp only [mem_Icc]
  omega

private theorem exists_card_filter_score_ge {α : Type*} (G : Finset α) (score : α → ℕ)
    (hinj : Set.InjOn score G) {U t : ℕ} (hU : ∀ A ∈ G, score A ≤ U) (ht : t ≤ G.card) :
    ∃ a ≤ U + 1, (G.filter (fun A ↦ a ≤ score A)).card = t := by
  let atCut (a : ℕ) := G.filter (fun A ↦ a ≤ score A)
  have hstep (a : ℕ) : (atCut a).card ≤ (atCut (a + 1)).card + 1 := by
    classical
    let tie := G.filter (fun A ↦ score A = a)
    have hcard : tie.card ≤ 1 := card_le_one.mpr fun A hA B hB ↦
      hinj (mem_filter.mp hA).1 (mem_filter.mp hB).1
        ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have he : atCut a = atCut (a + 1) ∪ tie := by
      ext A
      by_cases h : A ∈ G
      · simp [atCut, tie, h]
        omega
      · simp [atCut, tie, h]
    exact (by rw [he]; exact (card_union_le _ _).trans (Nat.add_le_add_left hcard _))
  have hsweep (b : ℕ) (hb : (atCut b).card ≤ t) :
      ∃ a ≤ b, (atCut a).card = t := by
    induction b with
    | zero =>
      have he : atCut 0 = G := by simp [atCut]
      exact ⟨0, le_rfl, (by rw [he] at hb ⊢; omega)⟩
    | succ b ih =>
      by_cases h : (atCut b).card ≤ t
      · obtain ⟨a, ha, he⟩ := ih h
        exact ⟨a, ha.trans (Nat.le_succ _), he⟩
      · have := hstep b
        exact ⟨b + 1, le_rfl, by omega⟩
  apply hsweep
  have he : atCut (U + 1) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨ha, ha'⟩ := mem_filter.mp hA
    have := hU A ha
    omega
  simp [he]

private theorem weighted_flipped_ideal {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ≤ Nat.choose (2 * k) (k - 1)) :
    ∃ c : Fin (2 * k + 1) → ℕ, ∃ X : Finset (Finset (Fin (2 * k + 1))),
      X ⊆ star (0 : Fin (2 * k + 1)) ∧ X.card = t ∧
      (∀ i, 0 < c i) ∧ Odd (∑ i, c i) ∧
      ∀ A, A ∈ flippedIdeal X ↔ 2 * (∑ i ∈ A, c i) < ∑ i, c i := by
  classical
  let V := Fin (2 * k + 1)
  let v : V := 0
  let lights : Finset V := univ.erase v
  let g (i : V) : ℕ := 2 ^ i.val
  let U := ∑ i ∈ lights, g i
  let score (A : Finset V) := ∑ i ∈ A.erase v, g i
  have hscore (A : Finset V) : score A ≤ U :=
    sum_le_sum_of_subset_of_nonneg (erase_subset_erase v (subset_univ A)) (by simp)
  have hinj : Set.InjOn score (star v) := by
    intro A hA B hB h
    let emb : V ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have he : (A.erase v).map emb = (B.erase v).map emb := by
      apply Finset.geomSum_injective (n := 2) (by decide)
      simpa only [sum_map, emb, Function.Embedding.coeFn_mk, score, g] using h
    have hh := Finset.map_injective emb he
    rw [← insert_erase ((mem_star hk |>.mp hA).2), ← insert_erase ((mem_star hk |>.mp hB).2), hh]
  have htle : t ≤ (star v).card := by rwa [card_star]
  obtain ⟨a, ha, he⟩ := exists_card_filter_score_ge (star v) score hinj
    (fun A _ ↦ hscore A) htle
  let X := (star v).filter (fun A ↦ a ≤ score A)
  let C := 10 * (U + 1)
  let cv := 2 * C + 2 * U + 1 - 4 * a
  let c (i : V) : ℕ := if i = v then cv else C + 2 * g i
  have hC : C = 10 * (U + 1) := rfl
  have hcv : cv + 4 * a = 2 * C + 2 * U + 1 :=
    Nat.sub_add_cancel (by omega)
  have hsum (A : Finset V) :
      (∑ i ∈ A, c i) = (if v ∈ A then cv else 0) + (A.erase v).card * C + 2 * score A := by
    have herase : ∑ i ∈ A.erase v, c i = (A.erase v).card * C + 2 * score A := by
      calc
        _ = ∑ i ∈ A.erase v, (C + 2 * g i) :=
          sum_congr rfl fun i hi ↦ by
            simp [c, (mem_erase.mp hi).1]
        _ = _ := by simp [score, sum_add_distrib, mul_sum]
    by_cases hv : v ∈ A
    · have h := sum_erase_add A c hv
      rw [herase, show c v = cv by simp [c]] at h
      rw [ite_eq_left hv, ← h]
      omega
    · rw [erase_eq_of_notMem hv] at herase
      rw [ite_eq_right hv, zero_add]
      simpa only [erase_eq_of_notMem hv] using herase
  have htotal : (∑ i : V, c i) = cv + 2 * (k * C) + 2 * U := by
    rw [hsum, ite_eq_left (mem_univ _), card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, Nat.add_sub_cancel, mul_assoc]
  have hgap : cv + 2 * U < 4 * C := by omega
  have hcvlo : 2 * U < cv := by omega
  have hodd : Odd (∑ i : V, c i) := by
    rw [htotal, Nat.odd_iff]
    omega
  have hXsub : X ⊆ star v := filter_subset _ _
  have hlo (A : Finset V) (hA : A.card ≤ k) :
      (2 * (∑ i ∈ A, c i) < ∑ i : V, c i) ↔ A ∉ X := by
    rw [hsum, htotal]
    have hbound := hscore A
    by_cases hv : v ∈ A
    · rw [ite_eq_left hv, card_erase_of_mem hv]
      by_cases hh : A.card = k
      · have hr : (A.card - 1) * C + C = k * C := by
          rw [← Nat.add_one_mul, hh, show k - 1 + 1 = k by omega]
        have hmem : A ∈ star v := (mem_star hk).mpr ⟨hh, hv⟩
        simp only [X, mem_filter, hmem, true_and]
        omega
      · have hr : (A.card - 1) * C + 2 * C ≤ k * C := by
          rw [← add_mul]
          exact Nat.mul_le_mul_right _ (by have := card_pos.mpr ⟨v, hv⟩; omega)
        have hn : A ∉ X := fun h ↦ hh (mem_star hk |>.mp (hXsub h)).1
        exact ⟨fun _ ↦ hn, fun _ ↦ by omega⟩
    · rw [ite_eq_right hv, zero_add, erase_eq_of_notMem hv]
      have hr := Nat.mul_le_mul_right C hA
      have hn : A ∉ X := fun h ↦ hv (mem_star hk |>.mp (hXsub h)).2
      exact ⟨fun _ ↦ hn, fun _ ↦ by omega⟩
  refine ⟨c, X, hXsub, he, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = v
    · simp only [c, ite_eq_left hi]
      omega
    · simp only [c, ite_eq_right hi]
      omega
  · exact hodd
  · intro A
    simp only [flippedIdeal, mem_filter, mem_univ, true_and]
    by_cases hA : A.card ≤ k
    · rw [ite_eq_left hA, hlo A hA]
    · have hAc : Aᶜ.card ≤ k := by
        rw [card_compl, Fintype.card_fin]
        omega
      have he := sum_add_sum_compl A c
      have ht' := hlo Aᶜ hAc
      rw [ite_eq_right hA, ← not_iff_not, ← ht']
      obtain ⟨b, hb⟩ := hodd
      have hcompare {x y z b : ℕ} (h : x + y = z) (hz : z = 2 * b + 1) :
          2 * y < z ↔ ¬ 2 * x < z := by omega
      exact hcompare he hb

private theorem interval_one_le {n m : ℕ} (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    1 ≤ n ∧ 1 < m := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hn : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    simp at hlo hhi
    omega
  exact ⟨hn, by nlinarith⟩

private theorem squarefree_mem_sqrt_interval {m : ℕ} (hsf : Squarefree m) (hm1 : m ≠ 1) :
    m ∈ Ioc (m.sqrt ^ 2) (m.sqrt ^ 2 + 2 * m.sqrt) := by
  have hn := Nat.sqrt_le' m
  have hhi := Nat.lt_succ_sqrt' m
  have hne : m.sqrt ^ 2 ≠ m := by
    intro he
    have hn' : 1 < m.sqrt := by
      by_contra! hh
      have hm0 := hsf.ne_zero
      interval_cases m.sqrt <;> simp at he <;> omega
    have hsq : Squarefree (m.sqrt ^ 2) := by rwa [he]
    exact (by decide : (2 : ℕ) ≠ 1)
      ((Nat.squarefree_pow_iff (by omega) (by decide)).mp hsq).2
  exact mem_Ioc.mpr ⟨lt_of_le_of_ne hn hne, by nlinarith⟩

/-- Every odd-dimensional spectrum value occurs for a squarefree prime product. -/
theorem truncMobius_all_odd_omega_prime_realizable {k t : ℕ} (hk : 1 ≤ k)
    (ht : t ≤ Nat.choose (2 * k) (k - 1)) :
    ∃ m : ℕ, m ∈ Ioc (m.sqrt ^ 2) (m.sqrt ^ 2 + 2 * m.sqrt) ∧ Squarefree m ∧
      m.primeFactors.card = 2 * k + 1 ∧
      truncMobius m.sqrt m = (-1 : ℤ) ^ k * ((Nat.choose (2 * k) k : ℤ) - 2 * t) := by
  classical
  obtain ⟨c, X, hX, hcard, _, hodd, hweight⟩ := weighted_flipped_ideal hk ht
  let w := 2 * k + 1
  let V := Fin w
  let L := w * w + 1
  let e (i : V) := i.val + L * c i
  have hpos (i : V) : 0 < (2 : ℕ) ^ e i := by positivity
  choose p hp hlow hupp using fun i : V ↦
    Nat.exists_prime_lt_and_le_two_mul (2 ^ e i) (hpos i).ne'
  have hu (i : V) : p i ≤ 2 ^ (e i + 1) := by
    rw [pow_succ']
    exact hupp i
  have hinjE : Function.Injective e := by
    intro i j h
    have hi : i.val < L := by
      have := i.isLt
      dsimp [L]
      nlinarith
    have hj : j.val < L := by
      have := j.isLt
      dsimp [L]
      nlinarith
    have he := congrArg (· % L) h
    exact Fin.ext (by simpa [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.mod_eq_of_lt hj] using he)
  have hinj : Function.Injective p := by
    intro i j heq
    apply hinjE
    by_contra hn
    have hlt (a b : V) (hab : e a < e b) : p a < p b :=
      (hu a).trans_lt ((Nat.pow_le_pow_right (by decide) (by omega)).trans_lt (hlow b))
    rcases lt_or_gt_of_ne hn with h | h
    · exact (hlt i j h).ne heq
    · exact (hlt j i h).ne heq.symm
  let emb : V ↪ ℕ := ⟨p, hinj⟩
  let P (A : Finset V) := ∏ i ∈ A, p i
  let W (A : Finset V) := ∑ i ∈ A, c i
  have hcmp (A B : Finset V) (h : W A < W B) : P A < P B := by
    have hlowP : 2 ^ (∑ i ∈ B, e i) ≤ P B := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod fun i _ ↦ (hlow i).le
    have huppP : P A ≤ 2 ^ (∑ i ∈ A, (e i + 1)) := by
      rw [← prod_pow_eq_pow_sum]
      exact prod_le_prod fun i _ ↦ hu i
    have hindex : (∑ i ∈ A, (i.val + 1)) ≤ w * w := by
      have hcardA : A.card ≤ w := by simpa [V] using A.card_le_univ
      calc
        _ ≤ ∑ _i ∈ A, w := sum_le_sum fun i _ ↦ i.isLt
        _ = A.card * w := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hcardA
    have hA : (∑ i ∈ A, (e i + 1)) = L * W A + ∑ i ∈ A, (i.val + 1) := by
      change (∑ i ∈ A, (e i + 1)) = L * (∑ i ∈ A, c i) + _
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      dsimp [e]
      intro i _
      omega
    have hB : L * W B ≤ ∑ i ∈ B, e i := by
      change L * (∑ i ∈ B, c i) ≤ _
      rw [mul_sum]
      exact sum_le_sum fun i _ ↦ Nat.le_add_left _ _
    have hexp : (∑ i ∈ A, (e i + 1)) < ∑ i ∈ B, e i := by
      have hh := Nat.mul_le_mul_left L (show W A + 1 ≤ W B by omega)
      rw [Nat.mul_add, Nat.mul_one] at hh
      have hLL : L = w * w + 1 := rfl
      omega
    exact huppP.trans_lt ((Nat.pow_lt_pow_right (by decide) hexp).trans_le hlowP)
  let m := P univ
  let S := univ.map emb
  have hS (q : ℕ) (hq : q ∈ S) : q.Prime := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hq
    exact hp i
  have hprodS : (∏ q ∈ S, q) = m := prod_map _ _ _
  have hsf : Squarefree m := hprodS ▸ squarefree_prod_primes hS
  have hmcard : m.primeFactors.card = w := by
    rw [← hprodS, primeFactors_prod_primes hS]
    simp [S, V]
  have hm1 : m ≠ 1 := fun h ↦ by
    rw [h, Nat.primeFactors_one, card_empty] at hmcard
    dsimp [w] at hmcard
    omega
  have hinterval := squarefree_mem_sqrt_interval hsf hm1
  have hn := (interval_one_le hinterval).1
  have hF : univ.filter (fun A : Finset V ↦ P A ≤ m.sqrt) = flippedIdeal X := by
    ext A
    rw [hweight A, mem_filter]
    simp only [mem_univ, true_and]
    have hprod : P A * P Aᶜ = m := prod_mul_prod_compl A p
    have hdvd : P A ∣ m := by rw [← hprod]; exact dvd_mul_right _ _
    have hpa : 0 < P A := prod_pos fun i _ ↦ (hp i).pos
    have hcut := (no_middle_divisor hn hinterval hdvd).1
    have hdiv : m / P A = P Aᶜ := by rw [← hprod, Nat.mul_div_cancel_left _ hpa]
    rw [hdiv] at hcut
    have he := sum_add_sum_compl A c
    change W A + W Aᶜ = ∑ i, c i at he
    change P A ≤ m.sqrt ↔ 2 * W A < ∑ i, c i
    rcases hodd with ⟨a, ha⟩
    constructor
    · intro h
      by_contra! h'
      have hlt : W Aᶜ < W A := by omega
      exact (h.trans_lt (hcut.mp h)).not_gt (hcmp Aᶜ A hlt)
    · intro h
      have hlt : W A < W Aᶜ := by omega
      by_contra! hh
      have hsm : P Aᶜ ≤ m.sqrt := by omega
      exact (hcmp A Aᶜ hlt).not_ge (hsm.trans hh.le)
  refine ⟨m, hinterval, hsf, hmcard, ?_⟩
  change truncMobius m.sqrt (∏ i : V, emb i) = _
  rw [indexed_truncMobius_eq_altSum emb hp, show
    univ.filter (fun A : Finset V ↦ ∏ i ∈ A, emb i ≤ m.sqrt) = flippedIdeal X from hF,
    flippedIdeal_altSum hk hX, hcard]

/-- The formal exponential series with coefficient `a ^ j / j !` in degree `j`. -/
noncomputable def E (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale a (PowerSeries.exp ℝ)

private theorem E_add (a b : ℝ) : E (a + b) = E a * E b :=
  (PowerSeries.exp_mul_exp_eq_exp_add a b).symm

private theorem E_zero : E 0 = 1 := by
  ext j
  cases j <;> simp [E]

private theorem E_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    E (∑ i ∈ s, a i) = ∏ i ∈ s, E (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E_zero]
  | @insert i s hi ih => simp [hi, E_add, ih]

noncomputable def cubeExp {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) : PowerSeries ℝ :=
  ∑ A ∈ s.powerset, (-1) ^ A.card * E (c - ∑ i ∈ A, a i)

theorem cubeExp_factor {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (c : ℝ) :
    cubeExp s a c = E c * ∏ i ∈ s, (1 - E (-a i)) := by
  rw [cubeExp, Finset.prod_sub (fun _ ↦ 1) (fun i ↦ E (-a i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, ← E_sum, Finset.sum_neg_distrib]
  rw [sub_eq_add_neg, E_add]
  ring

private theorem E_const (a : ℝ) : PowerSeries.constantCoeff (E a) = 1 := by
  simp [E, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]

private theorem E_linear (a : ℝ) : PowerSeries.coeff 1 (E a) = a := by
  simp [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

private theorem factor_x (a : ℝ) : ∃ f : PowerSeries ℝ,
    1 - E (-a) = PowerSeries.X * f ∧ PowerSeries.constantCoeff f = a := by
  have h : PowerSeries.X ∣ (1 - E (-a)) := by
    rw [PowerSeries.X_dvd_iff]
    simp [E_const]
  obtain ⟨f, hf⟩ := h
  refine ⟨f, hf, ?_⟩
  have he := congrArg (PowerSeries.coeff 1) hf
  simpa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    E_linear] using he.symm

theorem cubeExp_leading {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (c : ℝ) :
    (∀ j < s.card, PowerSeries.coeff j (cubeExp s a c) = 0) ∧
      PowerSeries.coeff s.card (cubeExp s a c) = ∏ i ∈ s, a i := by
  classical
  choose f hf hconst using fun i : ι ↦ factor_x (a i)
  have he : cubeExp s a c = PowerSeries.X ^ s.card * (E c * ∏ i ∈ s, f i) := by
    rw [cubeExp_factor]
    simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_const]
    ac_rfl
  constructor
  · intro j hj
    exact PowerSeries.X_pow_dvd_iff.mp ⟨_, he⟩ j hj
  · rw [he]
    have hp := PowerSeries.coeff_X_pow_mul (E c * ∏ i ∈ s, f i) s.card 0
    rw [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hp
    rw [hp]
    simp [E_const, hconst]

noncomputable def cubeMoment {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) (j : ℕ) : ℝ :=
  ∑ A ∈ s.powerset, (-1) ^ A.card * (c - ∑ i ∈ A, a i) ^ j

theorem coeff_cubeExp {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (c : ℝ) (j : ℕ) :
    PowerSeries.coeff j (cubeExp s a c) = cubeMoment s a c j / (j.factorial : ℝ) := by
  rw [cubeExp, cubeMoment, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have hC : (-1 : PowerSeries ℝ) ^ A.card = PowerSeries.C ((-1 : ℝ) ^ A.card) := by simp
  rw [hC, PowerSeries.coeff_C_mul]
  simp [E, PowerSeries.coeff_exp, div_eq_mul_inv, mul_assoc]

theorem cubeMoment_leading {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ) (c : ℝ) :
    (∀ j < s.card, cubeMoment s a c j = 0) ∧
      cubeMoment s a c s.card = (s.card.factorial : ℝ) * ∏ i ∈ s, a i := by
  obtain ⟨hl, he⟩ := cubeExp_leading s a c
  have hne (j : ℕ) : (j.factorial : ℝ) ≠ 0 := by positivity
  constructor
  · intro j hj
    have h := hl j hj
    rw [coeff_cubeExp, div_eq_iff (hne j), zero_mul] at h
    exact h
  · rw [coeff_cubeExp, div_eq_iff (hne _), mul_comm] at he
    exact he

/-- The order-`j` logarithmic moment on the divisor half below the square-root cut. -/
noncomputable def foldedMoment (n j m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors with d ≤ n, (μ d : ℝ) * (Real.log m / 2 - Real.log d) ^ j

/-- The order-`j` logarithmic moment on all divisors. -/
noncomputable def fullMoment (j m : ℕ) : ℝ :=
  ∑ d ∈ m.divisors, (μ d : ℝ) * (Real.log m / 2 - Real.log d) ^ j

private theorem divisorMoment_eq_cube {m : ℕ} (hm : m ≠ 0) (c : ℝ) (k : ℕ) :
    (∑ d ∈ m.divisors, (μ d : ℝ) * (c - Real.log d) ^ k) =
      cubeMoment m.primeFactors (fun p ↦ Real.log p) c k := by
  let w (d : ℕ) : ℝ := (μ d : ℝ) * (c - Real.log d) ^ k
  have hp (A : Finset ℕ) (hA : A ∈ m.primeFactors.powerset) : ∀ p ∈ A, p.Prime := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (mem_powerset.mp hA hp)
  have hs : ∑ d ∈ m.divisors with Squarefree d, w d = ∑ d ∈ m.divisors, w d := by
    refine Finset.sum_filter_of_ne fun d _ h ↦ ?_
    by_contra hsf
    exact h (by simp [w, not_ne_iff.mp (mt moebius_ne_zero_iff_squarefree.mp hsf)])
  change ∑ d ∈ m.divisors, w d = _
  rw [← hs, cubeMoment]
  symm
  refine Finset.sum_bij' (fun A _ ↦ ∏ p ∈ A, p) (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ id
      (mem_powerset.mp hA)).trans (rad_dvd m), hm⟩,
      squarefree_prod_primes (hp A hA)⟩
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hm)
  · intro A hA
    exact primeFactors_prod_primes (hp A hA)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro A hA
    have hs := moebius_prod_primes (hp A hA)
    have hl : Real.log (∏ p ∈ A, (p : ℝ)) = ∑ p ∈ A, Real.log p := by
      rw [Real.log_prod]
      intro p hpa
      exact_mod_cast (hp A hA p hpa).ne_zero
    simp [w, hs, hl]

private theorem fullMoment_eq_cube {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    fullMoment k m = cubeMoment m.primeFactors (fun p ↦ Real.log p) (Real.log m / 2) k :=
  divisorMoment_eq_cube hm _ k

theorem fullMoment_leading {m : ℕ} (hm : m ≠ 0) :
    (∀ j < m.primeFactors.card, fullMoment j m = 0) ∧
      fullMoment m.primeFactors.card m = (m.primeFactors.card.factorial : ℝ) *
        ∏ p ∈ m.primeFactors, Real.log p := by
  simpa only [fullMoment_eq_cube hm] using
    cubeMoment_leading m.primeFactors (fun p ↦ Real.log p) (Real.log m / 2)

theorem foldedMoment_pair {n m k : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m) :
    fullMoment k m = (1 + (-1 : ℝ) ^ k * (μ m : ℝ)) * foldedMoment n k m := by
  let w (d : ℕ) : ℝ := (μ d : ℝ) * (Real.log m / 2 - Real.log d) ^ k
  have hm0 : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1
  have hdvd (d : ℕ) (hd : d ∈ m.divisors) : m / d ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0.ne'⟩
  have hflip (d : ℕ) (hd : d ∈ m.divisors) :
      w (m / d) = ((-1 : ℝ) ^ k * (μ m : ℝ)) * w d := by
    have hprod := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hμ := isMultiplicative_moebius.map_mul_of_coprime
      (Nat.coprime_of_squarefree_mul (by rwa [hprod] : Squarefree (d * (m / d))))
    rw [hprod] at hμ
    have hμd : μ d ≠ 0 := moebius_ne_zero_iff_squarefree.mpr
      (hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
    have hsign : μ (m / d) = μ m * μ d := by
      rcases moebius_eq_or d with h | h | h
      · contradiction
      · rw [h] at hμ ⊢
        linarith
      · rw [h] at hμ ⊢
        linarith
    have hlog : Real.log d + Real.log ↑(m / d) = Real.log m := by
      rw [← Real.log_mul (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')
        (by exact_mod_cast (Nat.pos_of_mem_divisors (hdvd d hd)).ne'), ← Nat.cast_mul, hprod]
    have hneg : Real.log m / 2 - Real.log ↑(m / d) = -(Real.log m / 2 - Real.log d) := by
      linarith
    have hp : (-(Real.log m / 2 - Real.log d)) ^ k =
        (-1 : ℝ) ^ k * (Real.log m / 2 - Real.log d) ^ k := by
      rw [← neg_one_mul (Real.log m / 2 - Real.log d), mul_pow]
    simp only [w, hsign, Int.cast_mul, hneg, hp]
    ring
  have hduality : (∑ d ∈ m.divisors with ¬d ≤ n, w d) =
      ((-1 : ℝ) ^ k * (μ m : ℝ)) * (∑ d ∈ m.divisors with d ≤ n, w d) := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij' (fun d _ ↦ m / d) (fun d _ ↦ m / d) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdd, hdn⟩ := mem_filter.mp hd
      have hg := (no_middle_divisor hn hm (Nat.dvd_of_mem_divisors hdd)).1.mp hdn
      exact mem_filter.mpr ⟨hdvd d hdd, by omega⟩
    · intro d hd
      obtain ⟨hdd, hdn⟩ := mem_filter.mp hd
      have h := (no_middle_divisor hn hm (Nat.dvd_of_mem_divisors hdd)).1
      have hsmall : m / d ≤ n := by
        by_contra! hgt
        exact hdn (h.mpr hgt)
      exact mem_filter.mpr ⟨hdvd d hdd, hsmall⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hm0.ne'
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hm0.ne'
    · intro d hd
      exact (hflip d (mem_filter.mp hd).1).symm
  have hs := Finset.sum_filter_add_sum_filter_not m.divisors (· ≤ n) w
  rw [hduality] at hs
  change foldedMoment n k m + _ * foldedMoment n k m = fullMoment k m at hs
  rw [← hs, add_mul, one_mul]

/-- The formal exponential generating series, including the shift from the radical. -/
theorem fullMoment_egf_factorization {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, PowerSeries.C (μ d : ℝ) * E (Real.log m / 2 - Real.log d)) =
      E (Real.log (m / rad m : ℕ) / 2) * ∏ p ∈ m.primeFactors,
        (E (Real.log p / 2) - E (- (Real.log p / 2))) := by
  have hseries :
      (∑ d ∈ m.divisors, PowerSeries.C (μ d : ℝ) * E (Real.log m / 2 - Real.log d)) =
        cubeExp m.primeFactors (fun p ↦ Real.log p) (Real.log m / 2) := by
    ext j
    rw [coeff_cubeExp, ← fullMoment_eq_cube hm, fullMoment, map_sum, sum_div]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [PowerSeries.coeff_C_mul]
    simp [E, PowerSeries.coeff_exp, div_eq_mul_inv, mul_assoc]
  have hlog : Real.log m / 2 =
      Real.log (m / rad m : ℕ) / 2 + ∑ p ∈ m.primeFactors, Real.log p / 2 := by
    have hr : 0 < rad m := by
      exact Nat.pos_of_dvd_of_pos (rad_dvd m) (Nat.pos_of_ne_zero hm)
    have hq : 0 < m / rad m := by
      exact Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (rad_dvd m)) (Nat.pos_of_ne_zero hm)
    have hs : Real.log (rad m : ℝ) = ∑ p ∈ m.primeFactors, Real.log p := by
      rw [rad, Nat.cast_prod, Real.log_prod]
      exact fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hprod : Real.log (m / rad m : ℕ) + Real.log (rad m : ℝ) = Real.log m := by
      rw [← Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hr.ne'),
        ← Nat.cast_mul, Nat.div_mul_cancel (rad_dvd m)]
    rw [hs] at hprod
    rw [← sum_div]
    linarith
  rw [hseries, cubeExp_factor]
  conv_lhs => rw [hlog]
  rw [E_add, E_sum, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun p _ ↦ ?_
  rw [mul_sub, mul_one, ← E_add]
  congr 2
  ring

theorem fullMoment_eq_zero_of_lt_omega {m j : ℕ} (hm : m ≠ 0)
    (hj : j < m.primeFactors.card) : fullMoment j m = 0 :=
  (fullMoment_leading hm).1 j hj

theorem fullMoment_eq_factorial_prod {m : ℕ} (hm : m ≠ 0) :
    fullMoment m.primeFactors.card m =
      (m.primeFactors.card.factorial : ℝ) * ∏ p ∈ m.primeFactors, Real.log p :=
  (fullMoment_leading hm).2

private theorem moebius_eq_neg_one_pow_card {m : ℕ} (hsf : Squarefree m) :
    μ m = (-1 : ℤ) ^ m.primeFactors.card := by
  have h := moebius_prod_primes
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp : ∀ p ∈ m.primeFactors, p.Prime)
  rwa [Nat.prod_primeFactors_of_squarefree hsf] at h

theorem foldedMoment_squarefree_pairing {n m j : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m) :
    (1 + (-1 : ℝ) ^ (m.primeFactors.card + j)) * foldedMoment n j m = fullMoment j m := by
  have hn : 1 ≤ n := by
    by_contra! h
    have hz : n = 0 := by omega
    subst n
    simp at hm
  rw [foldedMoment_pair hn hm hsf, moebius_eq_neg_one_pow_card hsf]
  push_cast
  rw [pow_add, mul_comm ((-1 : ℝ) ^ m.primeFactors.card)]

theorem foldedMoment_matching_parity_vanishing {n m j : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (hparity : j % 2 = m.primeFactors.card % 2) (hj : j < m.primeFactors.card) :
    foldedMoment n j m = 0 := by
  have he := foldedMoment_squarefree_pairing (j := j) hm hsf
  have hp : Even (m.primeFactors.card + j) := by
    rw [Nat.even_iff, Nat.add_mod, hparity]
    omega
  rw [hp.neg_one_pow, fullMoment_eq_zero_of_lt_omega hsf.ne_zero hj] at he
  linarith

theorem foldedMoment_matching_parity_leading {n m : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m) :
    foldedMoment n m.primeFactors.card m =
      ((m.primeFactors.card.factorial : ℝ) / 2) * ∏ p ∈ m.primeFactors, Real.log p := by
  have he := foldedMoment_squarefree_pairing (j := m.primeFactors.card) hm hsf
  rw [Even.neg_one_pow (show Even (m.primeFactors.card + m.primeFactors.card) from ⟨_, rfl⟩),
    fullMoment_eq_factorial_prod hsf.ne_zero] at he
  linarith

private theorem prime_mem_sqrt_interval {p : ℕ} (hp : p.Prime) :
    p ∈ Ioc (p.sqrt ^ 2) (p.sqrt ^ 2 + 2 * p.sqrt) :=
  squarefree_mem_sqrt_interval hp.squarefree hp.ne_one

private theorem foldedMoment_prime_all {n p : ℕ} (j : ℕ)
    (hp : p.Prime) (hm : p ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    foldedMoment n j p = (Real.log p / 2) ^ j := by
  have hn := (interval_one_le hm).1
  have hnp : n < p := by
    have h := (mem_Ioc.mp hm).1
    nlinarith
  have hdiv : p.divisors.filter (· ≤ n) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [mem_filter, mem_insert, mem_singleton]
    omega
  simp [foldedMoment, hdiv]

theorem foldedMoment_one_prime {n p : ℕ} (hp : p.Prime)
    (hm : p ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    foldedMoment n 1 p = Real.log p / 2 := by
  rw [foldedMoment_prime_all 1 hp hm, pow_one]

theorem foldedMoment_two_semiprime {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hm : p * q ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    foldedMoment n 2 (p * q) = Real.log p * Real.log q := by
  have hprimes : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    simp
  have hsf : Squarefree (p * q) := Nat.squarefree_mul_iff.mpr
    ⟨(Nat.coprime_primes hp hq).mpr hne, hp.squarefree, hq.squarefree⟩
  have h := foldedMoment_matching_parity_leading hm hsf
  rw [hprimes, card_insert_of_notMem (by simpa using hne), card_singleton,
    prod_insert (by simpa using hne), prod_singleton] at h
  norm_num at h
  exact h

theorem foldedMoment_one_prime_projection {n m : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    ((μ m : ℝ) ^ 2 - (μ m : ℝ)) * foldedMoment n 1 m =
      if m.Prime then Real.log m else 0 := by
  by_cases hp : m.Prime
  · rw [ite_eq_left hp, foldedMoment_one_prime hp hm, moebius_apply_prime hp]
    push_cast
    ring
  rw [ite_eq_right hp]
  by_cases hsf : Squarefree m
  · have hc : m.primeFactors.card ≠ 1 := fun hh ↦ hp
      (Nat.squarefree_and_prime_pow_iff_prime.mp
        ⟨hsf, isPrimePow_iff_card_primeFactors_eq_one.mpr hh⟩)
    have hp0 : m.primeFactors.card ≠ 0 := fun h ↦ by
      have h' := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp h)
      have := (interval_one_le hm).2
      omega
    rw [moebius_eq_neg_one_pow_card hsf]
    push_cast
    rcases Nat.even_or_odd m.primeFactors.card with h | h
    · rw [h.neg_one_pow]
      ring
    · have hparity : 1 % 2 = m.primeFactors.card % 2 := by
        simpa using (Nat.odd_iff.mp h).symm
      rw [foldedMoment_matching_parity_vanishing hm hsf hparity (by omega), mul_zero]
  · simp [moebius_eq_zero_of_not_squarefree hsf]

theorem foldedMoment_two_semiprime_projection {n m : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    (((μ m : ℝ)^2 + (μ m : ℝ)) / 2) * foldedMoment n 2 m =
      if Squarefree m ∧ m.primeFactors.card = 2 then ∏ p ∈ m.primeFactors, Real.log p else 0 := by
  classical
  by_cases hsf : Squarefree m
  · rw [moebius_eq_neg_one_pow_card hsf]
    push_cast
    by_cases hc : m.primeFactors.card = 2
    · have h := foldedMoment_matching_parity_leading hm hsf
      rw [hc] at h ⊢
      simp only [hsf, and_self, ite_true]
      norm_num at h ⊢
      exact h
    · rw [ite_eq_right (fun h ↦ hc h.2)]
      rcases Nat.even_or_odd m.primeFactors.card with h | h
      · have hp0 : m.primeFactors.card ≠ 0 := fun h ↦ by
          have h' := Nat.primeFactors_eq_empty.mp (card_eq_zero.mp h)
          have := (interval_one_le hm).2
          omega
        have hparity : 2 % 2 = m.primeFactors.card % 2 := by
          simpa using (Nat.even_iff.mp h).symm
        rw [foldedMoment_matching_parity_vanishing hm hsf hparity (by omega), mul_zero]
      · rw [h.neg_one_pow]
        ring
  · simp [hsf, moebius_eq_zero_of_not_squarefree hsf]

theorem foldedMoment_rough_annihilation {n m q : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (hq : q.Prime) (hdvd : q ∣ m) (hnq : n < q) :
    (∀ j < m.primeFactors.card - 1, foldedMoment n j m = 0) ∧
      foldedMoment n (m.primeFactors.card - 1) m =
        ((m.primeFactors.card - 1).factorial : ℝ) *
          ∏ p ∈ m.primeFactors.erase q, Real.log p := by
  let b := m / q
  have hm0 : 0 < m := by have := (interval_one_le hm).2; omega
  have hbq : b * q = m := Nat.div_mul_cancel hdvd
  have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hq.pos
  have hbn : b ≤ n := by
    by_contra! h
    have hh := Nat.mul_le_mul (show n + 1 ≤ b by omega) (show n + 1 ≤ q by omega)
    rw [hbq] at hh
    have := (mem_Ioc.mp hm).2
    nlinarith
  have hdiv : m.divisors.filter (· ≤ n) = b.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdm, _⟩, hdn⟩
      have hd0 := Nat.pos_of_dvd_of_pos hdm hm0
      have hcop := hq.coprime_iff_not_dvd.mpr
        (fun hqd ↦ (Nat.le_of_dvd hd0 hqd).not_gt (hdn.trans_lt hnq))
      rw [← hbq] at hdm
      exact ⟨hcop.symm.dvd_of_dvd_mul_right hdm, hb0.ne'⟩
    · rintro ⟨hdb, _⟩
      exact ⟨⟨hdb.trans (hbq ▸ dvd_mul_right b q), hm0.ne'⟩,
        (Nat.le_of_dvd hb0 hdb).trans hbn⟩
  have hqnot : q ∉ b.primeFactors := fun h ↦
    (Nat.le_of_dvd hb0 (Nat.dvd_of_mem_primeFactors h)).not_gt (hbn.trans_lt hnq)
  have he : m.primeFactors = insert q b.primeFactors := by
    rw [← hbq, Nat.primeFactors_mul hb0.ne' hq.ne_zero, hq.primeFactors]
    ext p
    simp
  have hcard : m.primeFactors.card - 1 = b.primeFactors.card := by
    rw [he, card_insert_of_notMem hqnot, Nat.add_sub_cancel]
  have hfold (j : ℕ) : foldedMoment n j m =
      cubeMoment b.primeFactors (fun p ↦ Real.log p) (Real.log m / 2) j := by
    rw [foldedMoment, hdiv, divisorMoment_eq_cube hb0.ne']
  simp_rw [hcard, he, erase_insert hqnot, hfold]
  exact cubeMoment_leading b.primeFactors (fun p ↦ Real.log p) (Real.log m / 2)

theorem foldedMoment_nonsquarefree_overlap_neg : foldedMoment 20 2 420 < 0 := by
  let d : Finset ℕ := {1, 2, 3, 5, 6, 7, 10, 14, 15}
  let f (i : ℕ) : ℝ := (μ i : ℝ) * (Real.log 420 / 2 - Real.log i) ^ 2
  have hd : (420 : ℕ).divisors.filter (fun i ↦ i ≤ 20 ∧ Squarefree i) = d := by
    decide +kernel
  have hsum : foldedMoment 20 2 420 = ∑ i ∈ d, f i := by
    unfold foldedMoment
    change ∑ i ∈ (420 : ℕ).divisors.filter (· ≤ 20), f i = _
    rw [← hd, ← filter_filter]
    symm
    apply sum_filter_of_ne
    intro i _ hi
    by_contra hsf
    exact hi (by simp [f, moebius_eq_zero_of_not_squarefree hsf])
  have hμ2 := moebius_apply_prime Nat.prime_two
  have hμ3 := moebius_apply_prime Nat.prime_three
  have hμ5 := moebius_apply_prime Nat.prime_five
  have hμ7 := moebius_apply_prime Nat.prime_seven
  have hp (p q : ℕ) (hcp : p.Coprime q) (hp : μ p = -1) (hq : μ q = -1) :
      μ (p * q) = 1 := by
    rw [isMultiplicative_moebius.map_mul_of_coprime hcp, hp, hq]
    norm_num
  have hμ6 : μ 6 = 1 := hp 2 3 (by decide) hμ2 hμ3
  have hμ10 : μ 10 = 1 := hp 2 5 (by decide) hμ2 hμ5
  have hμ14 : μ 14 = 1 := hp 2 7 (by decide) hμ2 hμ7
  have hμ15 : μ 15 = 1 := hp 3 5 (by decide) hμ3 hμ5
  have hlog (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      Real.log (x * y) = Real.log x + Real.log y := Real.log_mul hx hy
  have hl6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    have h := hlog 2 3 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hl10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    have h := hlog 2 5 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hl14 : Real.log 14 = Real.log 2 + Real.log 7 := by
    have h := hlog 2 7 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hl15 : Real.log 15 = Real.log 3 + Real.log 5 := by
    have h := hlog 3 5 (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hl420 : Real.log 420 = 2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    calc
      Real.log 420 = Real.log 14 + Real.log (2 * 15) :=
        by
          have h := hlog 14 (2 * 15) (by norm_num) (by norm_num)
          norm_num at h ⊢
          exact h
      _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num), hl14, hl15]; ring
  let x := Real.log 2
  let a := Real.log 3 + Real.log 5 - Real.log 7
  have he : foldedMoment 20 2 420 = a ^ 2 / 4 - x * a - x ^ 2 := by
    rw [hsum]
    norm_num [d, f, sum_insert, hμ2, hμ3, hμ5, hμ7, hμ6, hμ10, hμ14, hμ15,
      hl6, hl10, hl14, hl15, hl420, a, x]
    ring
  have ha : a = Real.log (15 / 7) := by
    dsimp [a]
    rw [Real.log_div (by norm_num) (by norm_num), hl15]
  have hx : 0 < x := Real.log_pos (by norm_num)
  have ha0 : 0 < a := ha ▸ Real.log_pos (by norm_num)
  have ha2 : a < 2 * x := by
    have h4 : Real.log 4 = 2 * x := by
      dsimp [x]
      have h := Real.log_pow 2 2
      norm_num at h
      exact h
    rw [ha, ← h4]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [he]
  nlinarith [mul_pos ha0 (sub_pos.mpr ha2), mul_pos hx ha0, sq_pos_of_pos hx]

theorem foldedMoment_higher_no_constant_isolation {j : ℕ} (hj : 3 ≤ j) :
    ¬ ∃ c : ℕ → ℝ, ∀ n m, m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) →
      (∑ i ∈ range (j + 1), c i * foldedMoment n i m) =
        if Squarefree m ∧ m.primeFactors.card = j then 1 else 0 := by
  classical
  rintro ⟨c, hc⟩
  let P : Polynomial ℝ := ∑ i ∈ range (j + 1), Polynomial.monomial i (c i)
  have heval (x : ℝ) : P.eval x = ∑ i ∈ range (j + 1), c i * x ^ i := by
    change (Polynomial.evalRingHom x) (∑ i ∈ range (j + 1), Polynomial.monomial i (c i)) = _
    simp [map_sum, Polynomial.eval_monomial]
  have hinj : Set.InjOn (fun p : ℕ ↦ Real.log p / 2) {p | p.Prime} := by
    intro p hp q hq h
    change p.Prime at hp
    change q.Prime at hq
    have hl : Real.log (p : ℝ) = Real.log (q : ℝ) := by linarith
    have he := Real.strictMonoOn_log.injOn (by change (0 : ℝ) < p; exact_mod_cast hp.pos)
      (by change (0 : ℝ) < q; exact_mod_cast hq.pos) hl
    exact_mod_cast he
  have hroots : {x | P.IsRoot x}.Infinite := (Nat.infinite_setOfPred_prime.image hinj).mono (by
    rintro _ ⟨p, hp, rfl⟩
    change p.Prime at hp
    change P.eval (Real.log p / 2) = 0
    rw [heval]
    have h := hc p.sqrt p (prime_mem_sqrt_interval hp)
    simp_rw [foldedMoment_prime_all _ hp (prime_mem_sqrt_interval hp), hp.primeFactors,
      card_singleton] at h
    rw [ite_eq_right (fun hh ↦ by have := hh.2; omega)] at h
    exact h)
  have hP := P.eq_zero_of_infinite_isRoot hroots
  have hzero (i : ℕ) (hi : i ∈ range (j + 1)) : c i = 0 := by
    have h := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff i) hP
    change (∑ l ∈ range (j + 1), Polynomial.monomial l (c l)).coeff i = 0 at h
    rw [Polynomial.finsetSum_coeff] at h
    simp_rw [Polynomial.coeff_monomial_apply] at h
    simpa [hi] using h
  obtain ⟨S, hS, hcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq j
  let m := ∏ p ∈ S, p
  have hp : ∀ p ∈ S, p.Prime := hS
  have hsf : Squarefree m := squarefree_prod_primes hp
  have hmcard : m.primeFactors.card = j := by rw [primeFactors_prod_primes hp, hcard]
  have hm1 : m ≠ 1 := fun h ↦ by rw [h, Nat.primeFactors_one, card_empty] at hmcard; omega
  have hm := squarefree_mem_sqrt_interval hsf hm1
  have h := hc m.sqrt m hm
  rw [ite_eq_left ⟨hsf, hmcard⟩, sum_eq_zero (fun i hi ↦ by rw [hzero i hi, zero_mul])] at h
  exact zero_ne_one h


private theorem witness {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hcard : S.card = 9) (hinterval : (∏ p ∈ S, p) ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    {t : ℤ} (hsum : (∑ A ∈ S.powerset with ∏ p ∈ A, p ≤ n, (-1 : ℤ) ^ A.card) = t) :
    (∏ p ∈ S, p) ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧ Squarefree (∏ p ∈ S, p) ∧
      (∏ p ∈ S, p).primeFactors.card = 9 ∧ truncMobius n (∏ p ∈ S, p) = t := by
  exact ⟨hinterval, squarefree_prod_primes hS, by rwa [primeFactors_prod_primes hS],
    by rwa [truncMobius_prod_primes n hS]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
-- Kernel reduction of the 512 subset products needs a larger budget.
theorem witness_omega9_upper :
    43093272101305 ∈ Ioc (6564546 ^ 2) (6564546 ^ 2 + 2 * 6564546) ∧
      Squarefree 43093272101305 ∧ (43093272101305 : ℕ).primeFactors.card = 9 ∧
      truncMobius 6564546 43093272101305 = 70 := by
  let S : Finset ℕ := {5, 29, 31, 37, 41, 43, 47, 53, 59}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm : (∏ p ∈ S, p) = 43093272101305 := by decide
  have hi : (∏ p ∈ S, p) ∈ Ioc (6564546 ^ 2) (6564546 ^ 2 + 2 * 6564546) := by
    rw [hm]
    norm_num [Finset.mem_Ioc]
  rw [← hm]
  exact witness (n := 6564546) S hS (by decide) hi (t := 70) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
-- Kernel reduction of the 512 subset products needs a larger budget.
theorem witness_omega9_lower :
    67165173897093973 ∈ Ioc (259162446 ^ 2) (259162446 ^ 2 + 2 * 259162446) ∧
      Squarefree 67165173897093973 ∧ (67165173897093973 : ℕ).primeFactors.card = 9 ∧
      truncMobius 259162446 67165173897093973 = -42 := by
  let S : Finset ℕ := {29, 31, 37, 41, 43, 47, 53, 59, 7793}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm : (∏ p ∈ S, p) = 67165173897093973 := by decide
  have hi : (∏ p ∈ S, p) ∈ Ioc (259162446 ^ 2) (259162446 ^ 2 + 2 * 259162446) := by
    rw [hm]
    norm_num [Finset.mem_Ioc]
  rw [← hm]
  exact witness (n := 259162446) S hS (by decide) hi (t := -42) (by decide +kernel)

end LegendreConjecture.SelfDualOrderIdealSpectrum
