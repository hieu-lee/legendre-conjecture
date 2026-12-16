module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing signs with bounded prefix sums and simultaneous cancellation

Consecutive labels receive opposite signs. The orientation of each pair
is chosen by a bound on exponential sums. The test family can be infinite.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385

open Finset

/-- Only the values on the finite set matter. -/
def BalancedSigns (P : Finset ℕ) (σ : ℕ → ℝ) : Prop :=
  (∀ p ∈ P, σ p = 1 ∨ σ p = -1) ∧
    ∀ k : ℕ, |∑ p ∈ P, σ p * (if p ≤ k then 1 else 0)| ≤ 1

variable {ι : Type*}

private def expBudget (c : ℝ) (x : ι → ℝ) : Prop :=
  ∀ T : Finset ι, (∑ i ∈ T, Real.exp (x i)) ≤ c

private theorem expBudget.choose {c : ℝ} {x d y : ι → ℝ} (hb : expBudget c y)
    (hd : ∀ i, x i + (d i) ^ 2 / 2 ≤ y i) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ expBudget c (fun i => x i + ε * d i) := by
  classical
  by_contra! hn
  obtain ⟨T, hT⟩ := not_forall.mp (hn 1 (Or.inl rfl) : ¬expBudget c _)
  obtain ⟨U, hU⟩ := not_forall.mp (hn (-1) (Or.inr rfl) : ¬expBudget c _)
  have ht := sum_le_sum_of_subset_of_nonneg (s := T) (t := T ∪ U)
    (f := fun i => Real.exp (x i + 1 * d i)) subset_union_left
    (fun _ _ _ => (Real.exp_pos _).le)
  have hu := sum_le_sum_of_subset_of_nonneg (s := U) (t := T ∪ U)
    (f := fun i => Real.exp (x i + -1 * d i)) subset_union_right
    (fun _ _ _ => (Real.exp_pos _).le)
  have hh := add_lt_add ((not_le.mp hT).trans_le ht) ((not_le.mp hU).trans_le hu)
  rw [← sum_add_distrib] at hh
  refine hh.not_ge (le_trans ?_ (add_le_add (hb (T ∪ U)) (hb (T ∪ U))))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hm := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (d i)) (Real.exp_pos (x i)).le
  rw [Real.cosh_eq, ← Real.exp_add] at hm
  rw [one_mul, neg_one_mul, Real.exp_add, Real.exp_add (x i) (-(d i))]
  linarith only [hm, Real.exp_le_exp.mpr (hd i)]

private def prepend (p : ℕ) (ε : ℝ) (σ : ℕ → ℝ) (i : ℕ) :=
  if i = p then ε else σ i

private theorem prepend_sum {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (ε : ℝ) (σ v : ℕ → ℝ) :
    (∑ j ∈ insert p P, prepend p ε σ j * v j) = ε * v p + ∑ j ∈ P, σ j * v j := by
  rw [sum_insert hp, show prepend p ε σ p = ε by simp [prepend]]
  congr 1
  exact sum_congr rfl fun i hi => by
    simp only [prepend, ite_eq_right (show i ≠ p from fun h => hp (h ▸ hi))]

private theorem prepend_balanced {p q : ℕ} {P : Finset ℕ} (hp : p < q)
    (hq : ∀ j ∈ P, q < j) {ε : ℝ} (he : ε = 1 ∨ ε = -1)
    {σ : ℕ → ℝ} (hσ : BalancedSigns P σ) :
    BalancedSigns (insert p (insert q P)) (prepend p ε (prepend q (-ε) σ)) := by
  have hn : q ∉ P := fun h => (hq _ h).false
  have hn' : p ∉ insert q P := by
    simp only [mem_insert, not_or]
    exact ⟨hp.ne, fun h => (hp.trans (hq _ h)).false⟩
  constructor
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl | rfl | hi
    · simpa only [prepend, ite_true] using he
    · simp only [prepend, ite_eq_right hp.ne', ite_true]
      rcases he with rfl | rfl <;> norm_num
    · simp only [prepend, ite_eq_right (hp.trans (hq _ hi)).ne', ite_eq_right (hq _ hi).ne']
      exact hσ.1 _ hi
  · intro k
    rw [prepend_sum hn', prepend_sum hn]
    by_cases hk : q ≤ k
    · rw [ite_eq_left (hp.le.trans hk), ite_eq_left hk, mul_one, mul_one, ← add_assoc,
        add_neg_cancel,
        zero_add]
      exact hσ.2 k
    · rw [ite_eq_right hk, mul_zero, zero_add,
        sum_eq_zero (fun j hj => by rw [ite_eq_right (by have := hq _ hj; omega), mul_zero])]
      rcases he with rfl | rfl <;> split <;> norm_num

private theorem balanced_exp {c : ℝ} (hc : c < 1)
    (P : Finset ℕ) (v : ι → ℕ → ℝ) (x : ι → ℝ)
    (hb : expBudget c (fun i => x i + ∑ p ∈ P, v i p ^ 2)) :
    ∃ σ, BalancedSigns P σ ∧ ∀ i, x i + ∑ p ∈ P, σ p * v i p < 0 := by
  induction P using Finset.strongInductionOn generalizing x with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · let p := P.min' hP
      let Q := P.erase p
      have hp : p ∈ P := min'_mem _ _
      have hpn : p ∉ Q := notMem_erase _ _
      have he : insert p Q = P := insert_erase hp
      have hlt (j) (hj : j ∈ Q) : p < j :=
        lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
      by_cases hQ : Q.Nonempty
      · let q := Q.min' hQ
        let R := Q.erase q
        have hq : q ∈ Q := min'_mem _ _
        have hqn : q ∉ R := notMem_erase _ _
        have hq' : insert q R = Q := insert_erase hq
        have hlt' (j) (hj : j ∈ R) : q < j :=
          lt_of_le_of_ne (min'_le _ _ (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
        have hr : R ⊂ P := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hp)
        obtain ⟨ε, hε, hnew⟩ := expBudget.choose
          (x := fun i => x i + ∑ j ∈ R, v i j ^ 2) (d := fun i => v i p - v i q) hb (by
            intro i
            rw [← he, sum_insert hpn, ← hq', sum_insert hqn]
            nlinarith [sq_nonneg (v i p + v i q)])
        obtain ⟨σ, hσ, hs⟩ := ih R hr (fun i => x i + ε * (v i p - v i q)) (by
          convert hnew using 1
          exact funext fun i => by ring)
        rw [← he, ← hq']
        refine ⟨_, prepend_balanced (hlt q hq) hlt' hε hσ, fun i => ?_⟩
        rw [prepend_sum (by rw [hq']; exact hpn), prepend_sum hqn]
        linarith only [hs i]
      · have hem : P = {p} := by rw [← he, not_nonempty_iff_eq_empty.mp hQ, insert_empty]
        rw [hem] at hb ⊢
        obtain ⟨ε, hε, hnew⟩ := expBudget.choose (x := x) (d := fun i => v i p) hb (by
          intro i; rw [sum_singleton]; linarith [sq_nonneg (v i p)])
        refine ⟨fun _ => ε, ⟨fun _ _ => hε, fun k => ?_⟩, fun i => ?_⟩
        · rw [sum_singleton]
          rcases hε with rfl | rfl <;> split <;> norm_num
        · have ht := (hnew {i}).trans_lt hc
          rw [sum_singleton, Real.exp_lt_one_iff] at ht
          rw [sum_singleton]
          exact ht
    · rw [not_nonempty_iff_eq_empty.mp hP] at hb ⊢
      refine ⟨fun _ => 1, ⟨by simp, by simp⟩, fun i => ?_⟩
      simpa using (hb {i}).trans_lt hc

/-- Simultaneous control of any family of linear tests with summable
exponential costs. Every initial segment has discrepancy at most one. -/
theorem exists_balanced_signs (P : Finset ℕ) (v : ι → ℕ → ℝ) (V L : ι → ℝ)
    (hV : ∀ i, 0 < V i) (hL : ∀ i, 0 < L i)
    (hv : ∀ i, ∑ p ∈ P, v i p ^ 2 ≤ V i)
    (hc : ∀ T : Finset ι, ∑ i ∈ T, Real.exp (-L i) ≤ 1 / 4) :
    ∃ σ, BalancedSigns P σ ∧ ∀ i, |∑ p ∈ P, σ p * v i p| < 2 * √(L i) * √(V i) := by
  classical
  let t (i : ι) := √(L i) / √(V i)
  let w (i : ι × Bool) (p : ℕ) := if i.2 then t i.1 * v i.1 p else -(t i.1 * v i.1 p)
  let x (i : ι × Bool) := -2 * L i.1
  have ht (i : ι) : t i ^ 2 * V i = L i := by
    unfold t
    rw [div_pow, Real.sq_sqrt (hV i).le, Real.sq_sqrt (hL i).le, div_mul_cancel₀ _ (hV i).ne']
  have hb : expBudget (1 / 2) (fun i => x i + ∑ p ∈ P, w i p ^ 2) := by
    intro T
    have hsub : T ⊆ (T.image Prod.fst) ×ˢ (univ : Finset Bool) := by
      intro i hi
      exact mem_product.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
    calc
      _ ≤ ∑ i ∈ T, Real.exp (-L i.1) := by
        apply sum_le_sum
        intro i _
        apply Real.exp_le_exp.mpr
        have he (p : ℕ) : w i p ^ 2 = t i.1 ^ 2 * v i.1 p ^ 2 := by
          unfold w; split <;> ring
        simp_rw [he, ← mul_sum]
        unfold x
        linarith only [mul_le_mul_of_nonneg_left (hv i.1) (sq_nonneg (t i.1)), ht i.1]
      _ ≤ ∑ i ∈ (T.image Prod.fst) ×ˢ (univ : Finset Bool), Real.exp (-L i.1) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ 1 / 2 := by
        rw [sum_product]
        simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
          ← mul_sum]
        linarith only [hc (T.image Prod.fst)]
  obtain ⟨σ, hσ, hs⟩ := balanced_exp (by norm_num) P w x hb
  refine ⟨σ, hσ, fun i => ?_⟩
  have hp : 0 < t i := div_pos (Real.sqrt_pos.mpr (hL i)) (Real.sqrt_pos.mpr (hV i))
  have hh : t i * (2 * √(L i) * √(V i)) = 2 * L i := by
    unfold t
    have hn := Real.sqrt_pos.mpr (hV i)
    field_simp
    nlinarith [Real.sq_sqrt (hL i).le]
  have h₁ := hs (i, true)
  have h₂ := hs (i, false)
  simp only [w, x, Bool.false_eq_true, ite_false, ite_true, mul_neg, sum_neg_distrib,
    mul_left_comm (σ _) (t i), ← mul_sum] at h₁ h₂
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [hh, ← abs_of_pos hp, ← abs_mul]
  exact abs_lt.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

end LegendreConjecture.Erdos385
