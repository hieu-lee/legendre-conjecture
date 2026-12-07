module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# Multiplicative-to-additive rigidity between consecutive squares

Equal products cancel the logarithmic part of a midpoint remainder. The integer
endpoints give a strict bound of one half per factor. For equal-sum triple
collisions, evaluating the difference of the root cubics at the two outer
endpoints gives a bound on the second elementary symmetric function. A separate
divisor argument bounds the prime factors that survive cancellation.
-/

@[expose] public section

namespace LegendreConjecture.MultiplicativeSumRigidity

open Finset

/-- All entries are integers strictly between the two consecutive squares. -/
def InLegendre {k : ℕ} (n : ℕ) (a : Fin k → ℕ) : Prop :=
  ∀ i, a i ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)

private lemma midpoint_remainder {L m U x : ℝ} (hL : 0 < L)
    (hLm : L < m) (hmU : m < U) (hx : x ∈ Set.Icc L U) :
    0 ≤ x - m - m * (Real.log x - Real.log m) ∧
      x - m - m * (Real.log x - Real.log m) < (x - m) ^ 2 / (2 * L) ∨ x = m := by
  have hm : 0 < m := hL.trans hLm
  have hxpos : 0 < x := hL.trans_le hx.1
  rcases eq_or_ne x m with rfl | hne
  · exact Or.inr rfl
  left
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hxpos hm)
    rw [Real.log_div hxpos.ne' hm.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hm.le
    simp only [mul_sub, mul_div_cancel₀ _ hm.ne', mul_one] at h'
    linarith
  let g (t : ℝ) := (t - m) ^ 2 / (2 * L) - (t - m - m * (Real.log t - Real.log m))
  have hg (t : ℝ) (ht : 0 < t) :
      HasDerivAt g ((t - m) * (t - L) / (L * t)) t := by
    have hlog := (Real.hasDerivAt_log ht.ne').sub_const (Real.log m)
    have hlin := (hasDerivAt_id t).sub_const m
    convert ((hlin.pow 2).div_const (2 * L)).sub (hlin.sub (hlog.const_mul m)) using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      field_simp [hL.ne', ht.ne']
  have hcont {a b : ℝ} (ha : 0 < a) : ContinuousOn g (Set.Icc a b) :=
    fun t ht ↦ (hg t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hgm : g m = 0 := by simp [g]
  rcases lt_or_gt_of_ne hne with hxm | hmx
  · have hanti : StrictAntiOn g (Set.Icc L m) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc L m) (hcont hL)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t (hL.trans ht.1)).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ht.2)
        (sub_pos.mpr ht.1)) (mul_pos hL (hL.trans ht.1))
    have hgx := hanti ⟨hx.1, hxm.le⟩ ⟨hLm.le, le_rfl⟩ hxm
    rw [hgm] at hgx
    exact sub_pos.mp hgx
  · have hmono : StrictMonoOn g (Set.Icc m U) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc m U) (hcont hm)
      intro t ht
      rw [interior_Icc] at ht
      rw [(hg t (hm.trans ht.1)).deriv]
      exact div_pos (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr (hLm.trans ht.1)))
        (mul_pos hL (hm.trans ht.1))
    have hgx := hmono ⟨le_rfl, hmU.le⟩ ⟨hmx.le, hx.2⟩ hmx
    rw [hgm] at hgx
    exact sub_pos.mp hgx

/-- The midpoint log remainder gives a strict real bound on the sum difference. -/
theorem legendre_kfold_sum_rigidity_real {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {a b : Fin k → ℕ} (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    |(∑ i, (a i : ℝ)) - (∑ i, (b i : ℝ))| <
        (k : ℝ) * ((2 * n - 1 : ℝ) ^ 2 / (8 * ((n : ℝ) ^ 2 + 1))) ∧
      |(∑ i, (a i : ℝ)) - (∑ i, (b i : ℝ))| < (k : ℝ) / 2 := by
  let L : ℝ := (n : ℝ) ^ 2 + 1
  let m : ℝ := (n : ℝ) ^ 2 + n + 1 / 2
  let U : ℝ := (n : ℝ) ^ 2 + 2 * n
  let r : ℝ := (n : ℝ) - 1 / 2
  let C : ℝ := r ^ 2 / (2 * L)
  let φ (x : ℝ) := x - m - m * (Real.log x - Real.log m)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : 0 < r := by dsimp [r]; linarith
  have hl : m - L = r := by dsimp [m, L, r]; ring
  have hu : U - m = r := by dsimp [U, m, r]; ring
  have mem (c : Fin k → ℕ) (hc : InLegendre n c) (i : Fin k) : (c i : ℝ) ∈ Set.Icc L U := by
    have hi := mem_Ioc.mp (hc i)
    exact ⟨by dsimp [L]; exact_mod_cast Nat.succ_le_of_lt hi.1,
      by dsimp [U]; exact_mod_cast hi.2⟩
  have hφ (x : ℝ) (hx : x ∈ Set.Icc L U) : 0 ≤ φ x ∧ φ x < C := by
    rcases midpoint_remainder (m := m) hL (by linarith) (by linarith) hx with h | rfl
    · have hsq : (x - m) ^ 2 ≤ r ^ 2 :=
        sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
      exact ⟨h.1, h.2.trans_le (div_le_div_of_nonneg_right hsq (by positivity))⟩
    · simpa [φ] using (show 0 < C by positivity)
  have logprod (c : Fin k → ℕ) (hc : InLegendre n c) :
      ∑ i, Real.log (c i : ℝ) = Real.log (∏ i, (c i : ℝ)) :=
    (Real.log_prod fun i _ ↦ (hL.trans_le (mem c hc i).1).ne').symm
  have hprodR : ∏ i, (a i : ℝ) = ∏ i, (b i : ℝ) := by exact_mod_cast hprod
  have hlogs : ∑ i, Real.log (a i : ℝ) = ∑ i, Real.log (b i : ℝ) := by
    rw [logprod a ha, logprod b hb, hprodR]
  have hcancel : (∑ i, φ (a i)) - (∑ i, φ (b i)) =
      (∑ i, (a i : ℝ)) - (∑ i, (b i : ℝ)) := by
    simp only [φ, sum_sub_distrib, ← mul_sum, hlogs]
    ring
  have hsum (c : Fin k → ℕ) (hc : InLegendre n c) :
      0 ≤ ∑ i, φ (c i) ∧ ∑ i, φ (c i) < (k : ℝ) * C := by
    refine ⟨sum_nonneg fun i _ ↦ (hφ _ (mem c hc i)).1, ?_⟩
    have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    simpa using sum_lt_sum_of_nonempty hne (fun i _ ↦ (hφ _ (mem c hc i)).2)
  have hgap : |(∑ i, (a i : ℝ)) - (∑ i, (b i : ℝ))| < (k : ℝ) * C := by
    rw [← hcancel, abs_lt]
    obtain ⟨ha0, haC⟩ := hsum a ha
    obtain ⟨hb0, hbC⟩ := hsum b hb
    constructor <;> linarith
  have hC : C < 1 / 2 := by
    dsimp [C]
    rw [div_lt_iff₀ (by positivity)]
    dsimp [r, L]
    nlinarith
  refine ⟨?_, hgap.trans ?_⟩
  · convert hgap using 2
    dsimp [C, r, L]
    field_simp
    ring
  · simpa only [← mul_div_assoc, mul_one] using mul_lt_mul_of_pos_left hC
      (show (0 : ℝ) < k by exact_mod_cast (show 0 < k by omega))

/-- The integer sum difference is at most `(k - 1) / 2` with natural division. -/
theorem legendre_kfold_sum_rigidity_nat {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {a b : Fin k → ℕ} (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| ≤ (((k - 1) / 2 : ℕ) : ℤ) := by
  have h := (legendre_kfold_sum_rigidity_real hn hk ha hb hprod).2
  have hR : (2 : ℝ) * |(∑ i, (a i : ℝ)) - (∑ i, (b i : ℝ))| < k := by linarith
  have hZ : (2 : ℤ) * |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| < k := by
    exact_mod_cast hR
  omega

/-- Two factors of a fixed product in a Legendre interval have fixed sum. -/
theorem legendre_two_fold_sum_eq {n a₁ a₂ b₁ b₂ : ℕ} (hn : 1 ≤ n)
    (ha : InLegendre n ![a₁, a₂]) (hb : InLegendre n ![b₁, b₂])
    (hprod : a₁ * a₂ = b₁ * b₂) : a₁ + a₂ = b₁ + b₂ := by
  have h := legendre_kfold_sum_rigidity_nat hn (by decide : 2 ≤ 2) ha hb
    (by simpa [Fin.prod_univ_two] using hprod)
  simp [Fin.sum_univ_two] at h
  omega

/-- The two-factor sum and product determine the two entries up to interchange. -/
theorem legendre_two_fold_sidon {n a₁ a₂ b₁ b₂ : ℕ} (hn : 1 ≤ n)
    (ha : InLegendre n ![a₁, a₂]) (hb : InLegendre n ![b₁, b₂])
    (hprod : a₁ * a₂ = b₁ * b₂) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  have hs := legendre_two_fold_sum_eq hn ha hb hprod
  have h : ((a₁ : ℤ) - b₁) * ((a₁ : ℤ) - b₂) = 0 := by zify at hs hprod; nlinarith
  rcases mul_eq_zero.mp h with h | h <;> omega

/-- Two equal-product triples have integer sum difference at most one. -/
theorem legendre_three_fold_sum_rigidity {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin 3 → ℕ} (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| ≤ 1 :=
  legendre_kfold_sum_rigidity_nat hn (by decide) ha hb hprod

/-- Two equal-product quadruples have integer sum difference at most one. -/
theorem legendre_four_fold_sum_rigidity {n : ℕ} (hn : 1 ≤ n)
    {a b : Fin 4 → ℕ} (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i) :
    |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| ≤ 1 :=
  legendre_kfold_sum_rigidity_nat hn (by decide) ha hb hprod

/-- For short intervals relative to the fold count, equal products force equal sums. -/
theorem legendre_small_n_sum_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {a b : Fin k → ℕ} (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i)
    (hsmall : k * (2 * n - 1) ^ 2 ≤ 8 * (n ^ 2 + 1)) :
    ∑ i, a i = ∑ i, b i := by
  have h := (legendre_kfold_sum_rigidity_real hn hk ha hb hprod).1
  have hh : (k : ℝ) * (2 * n - 1 : ℝ) ^ 2 ≤ 8 * ((n : ℝ) ^ 2 + 1) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hsmall
    push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)] at hcast
    exact hcast
  have hbound : (k : ℝ) * ((2 * n - 1 : ℝ) ^ 2 / (8 * ((n : ℝ) ^ 2 + 1))) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 8 * ((n : ℝ) ^ 2 + 1)), one_mul]
    exact hh
  have hZ : |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| < 1 := by
    exact_mod_cast h.trans_le hbound
  rw [abs_lt] at hZ
  have heq : ∑ i, (a i : ℤ) = ∑ i, (b i : ℤ) := by omega
  exact_mod_cast heq

/-- The closed interval at `n = 1` attains `k / 2 = 5` and exceeds the integer bound. -/
theorem closed_interval_beats_half :
    ∃ a b : Fin 10 → ℕ,
      (∀ i, a i ∈ Icc (1 ^ 2) ((1 + 1) ^ 2)) ∧
      (∀ i, b i ∈ Icc (1 ^ 2) ((1 + 1) ^ 2)) ∧
      (∏ i, a i = ∏ i, b i) ∧
      |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| = 5 ∧
      ((10 - 1) / 2 : ℤ) < |(∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ))| := by
  refine ⟨![1, 1, 1, 1, 1, 4, 4, 4, 4, 4], fun _ ↦ 2, ?_⟩
  refine ⟨?_, fun _ ↦ by change 2 ∈ Icc (1 ^ 2) ((1 + 1) ^ 2); decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.prod_univ_succ]
  · norm_num [Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

/-- The second elementary symmetric function of an integer triple. -/
def tripleE2 (a : Fin 3 → ℤ) : ℤ :=
  a 0 * a 1 + a 1 * a 2 + a 2 * a 0

/-- Subtract the left square from each entry of a triple. -/
def tripleOffsets (n : ℕ) (a : Fin 3 → ℕ) (i : Fin 3) : ℤ :=
  (a i : ℤ) - (n : ℤ) ^ 2

private lemma tripleE2_perm (a : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) :
    tripleE2 (a ∘ σ) = tripleE2 a := by
  have expand (c : Fin 3 → ℤ) :
      (∑ i, c i) ^ 2 = (∑ i, c i ^ 2) + 2 * tripleE2 c := by
    simp only [Fin.sum_univ_three, tripleE2]
    ring
  have h := expand (a ∘ σ)
  change (∑ i, a (σ i)) ^ 2 = (∑ i, (fun j ↦ a j ^ 2) (σ i)) + _ at h
  rw [Equiv.sum_comp σ a, Equiv.sum_comp σ (fun j ↦ a j ^ 2)] at h
  linarith [expand a]

private lemma equal_e2_sub_offsets {n : ℕ} {a b : Fin 3 → ℕ}
    (hs : ∑ i, (a i : ℤ) = ∑ i, (b i : ℤ)) :
    tripleE2 (tripleOffsets n a) - tripleE2 (tripleOffsets n b) =
      tripleE2 (fun i ↦ (a i : ℤ)) - tripleE2 (fun i ↦ (b i : ℤ)) := by
  simp only [Fin.sum_univ_three] at hs
  simp only [tripleE2, tripleOffsets]
  linear_combination -2 * (n : ℤ) ^ 2 * hs

private lemma int_triple_same_multiset {a b : Fin 3 → ℤ}
    (hs : ∑ i, a i = ∑ i, b i) (hp : ∏ i, a i = ∏ i, b i)
    (he : tripleE2 a = tripleE2 b) :
    (↑(List.ofFn a) : Multiset ℤ) = ↑(List.ofFn b) := by
  open Polynomial in
  have poly (c : Fin 3 → ℤ) :
      ∏ i, (X - C (c i)) =
        X ^ 3 - C (∑ i, c i) * X ^ 2 + C (tripleE2 c) * X - C (∏ i, c i) := by
    simp only [Fin.prod_univ_three, Fin.sum_univ_three, tripleE2, map_add, map_mul]
    ring
  have hpoly : ∏ i, (Polynomial.X - Polynomial.C (a i)) =
      ∏ i, (Polynomial.X - Polynomial.C (b i)) := by
    rw [poly, poly, hs, hp, he]
  have roots (c : Fin 3 → ℤ) :
      (∏ i, (Polynomial.X - Polynomial.C (c i))).roots = (↑(List.ofFn c) : Multiset ℤ) := by
    simpa [Fin.prod_univ_three, mul_assoc] using
      Polynomial.roots_multiset_prod_X_sub_C (↑(List.ofFn c) : Multiset ℤ)
  rw [← roots a, ← roots b, hpoly]

/-- Equal sums and products give the offset divisibility identity. Distinct multisets
force a nonzero second symmetric difference. -/
theorem three_fold_zero_delta1_divisibility {n : ℕ} {a b : Fin 3 → ℕ}
    (hs : ∑ i, a i = ∑ i, b i) (hp : ∏ i, a i = ∏ i, b i)
    (hne : (↑(List.ofFn a) : Multiset ℕ) ≠ ↑(List.ofFn b)) :
    let x := tripleOffsets n a
    let y := tripleOffsets n b
    let D := tripleE2 x - tripleE2 y
    D * (n : ℤ) ^ 2 = (∏ i, y i) - (∏ i, x i) ∧ D ≠ 0 ∧
      (n : ℤ) ^ 2 ∣ (∏ i, y i) - (∏ i, x i) := by
  have hsZ : ∑ i, (a i : ℤ) = ∑ i, (b i : ℤ) := by exact_mod_cast hs
  have hpZ : ∏ i, (a i : ℤ) = ∏ i, (b i : ℤ) := by exact_mod_cast hp
  dsimp only
  have h : (tripleE2 (tripleOffsets n a) - tripleE2 (tripleOffsets n b)) * (n : ℤ) ^ 2 =
      (∏ i, tripleOffsets n b i) - (∏ i, tripleOffsets n a i) := by
    simp only [Fin.sum_univ_three] at hsZ
    simp only [Fin.prod_univ_three] at hpZ
    simp only [Fin.prod_univ_three, tripleE2, tripleOffsets]
    linear_combination -(n : ℤ) ^ 4 * hsZ + hpZ
  refine ⟨h, ?_, ⟨_, h.symm.trans (mul_comm _ _)⟩⟩
  intro hzero
  rw [equal_e2_sub_offsets hsZ, sub_eq_zero] at hzero
  apply hne
  apply Multiset.map_injective (f := fun z : ℕ ↦ (z : ℤ)) Nat.cast_injective
  simpa [List.map_ofFn] using int_triple_same_multiset hsZ hpZ hzero

private lemma ordered_triple_e2_lt {n : ℤ} (hn : 1 ≤ n) {a b : Fin 3 → ℤ}
    (ha : ∀ i, n ^ 2 < a i ∧ a i ≤ n ^ 2 + 2 * n)
    (hb : ∀ i, n ^ 2 < b i ∧ b i ≤ n ^ 2 + 2 * n)
    (hoa : Monotone a) (hob : Monotone b)
    (hs : ∑ i, a i = ∑ i, b i) (hp : ∏ i, a i = ∏ i, b i) :
    2 * (tripleE2 a - tripleE2 b) < n := by
  let D := tripleE2 a - tripleE2 b
  change 2 * D < n
  by_contra! hD
  have hDpos : 0 < D := by omega
  simp only [Fin.sum_univ_three] at hs
  simp only [Fin.prod_univ_three] at hp
  have poly (z : ℤ) :
      (z - a 0) * (z - a 1) * (z - a 2) - (z - b 0) * (z - b 1) * (z - b 2) = D * z := by
    dsimp [D, tripleE2]
    linear_combination -z ^ 2 * hs - hp
  have ha01 := hoa (by decide : (0 : Fin 3) ≤ 1)
  have ha12 := hoa (by decide : (1 : Fin 3) ≤ 2)
  have hb01 := hob (by decide : (0 : Fin 3) ≤ 1)
  have hb12 := hob (by decide : (1 : Fin 3) ≤ 2)
  have ha0 : 0 < a 0 := (sq_nonneg n).trans_lt (ha 0).1
  have hb0 : 0 < b 0 := (sq_nonneg n).trans_lt (hb 0).1
  have hlo : a 0 < b 0 := by
    by_contra! h
    have hsign := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans ha01)))
      (sub_nonpos.mpr (h.trans (ha01.trans ha12)))
    have he := poly (b 0)
    simp only [sub_self, zero_mul, sub_zero] at he
    exact (not_lt_of_ge hsign) (he ▸ mul_pos hDpos hb0)
  have hhi : a 2 < b 2 := by
    by_contra! h
    have hsign := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hb01.trans (hb12.trans h))) (sub_nonneg.mpr (hb12.trans h)))
      (sub_nonneg.mpr h)
    have he := poly (a 2)
    simp only [sub_self, mul_zero, zero_sub] at he
    have hpos := mul_pos hDpos (ha0.trans_le (ha01.trans ha12))
    linarith
  let W := b 2 - a 0
  have hW : 0 ≤ W := by dsimp [W]; linarith
  have hWn : W ≤ 2 * n := by dsimp [W]; linarith [(ha 0).1, (hb 2).2]
  have outer {z u v : ℤ} (hz : n ^ 2 < z) (hu : 0 ≤ u) (hv : 0 ≤ v)
      (he : D * z = u * v * W) : n < u + v := by
    by_contra! hsuv
    have huv : 4 * (u * v) ≤ n ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hsuv) (show 0 ≤ n + (u + v) by omega)
      nlinarith only [hh, sq_nonneg (u - v)]
    have h1 := mul_le_mul_of_nonneg_right huv hW
    have h2 := mul_le_mul_of_nonneg_left hWn (sq_nonneg n)
    have h3 := mul_le_mul_of_nonneg_right hD (sq_nonneg n)
    have h4 := mul_lt_mul_of_pos_left hz hDpos
    nlinarith only [he, h1, h2, h3, h4]
  have hleft := outer (ha 0).1 (sub_nonneg.mpr hlo.le) (sub_nonneg.mpr (hlo.le.trans hb01))
    (show D * a 0 = (b 0 - a 0) * (b 1 - a 0) * W by
      have h := poly (a 0)
      simp only [sub_self, zero_mul, zero_sub] at h
      dsimp [W]
      linear_combination -h)
  have hright := outer (hb 2).1 (sub_nonneg.mpr (ha12.trans hhi.le)) (sub_nonneg.mpr hhi.le)
    (show D * b 2 = (b 2 - a 1) * (b 2 - a 2) * W by
      have h := poly (b 2)
      simp only [sub_self, mul_zero, sub_zero] at h
      dsimp [W]
      linear_combination -h)
  dsimp [W] at hWn
  omega

/-- The strict half bound on the offset second symmetric sum for equal-sum collisions. -/
theorem three_fold_zero_delta1_e2_bound {n : ℕ} (hn : 1 ≤ n) {a b : Fin 3 → ℕ}
    (ha : InLegendre n a) (hb : InLegendre n b)
    (hs : ∑ i, a i = ∑ i, b i) (hp : ∏ i, a i = ∏ i, b i) :
    2 * |tripleE2 (tripleOffsets n a) - tripleE2 (tripleOffsets n b)| < (n : ℤ) := by
  let A (i : Fin 3) : ℤ := a i
  let B (i : Fin 3) : ℤ := b i
  have hsZ : ∑ i, A i = ∑ i, B i := by dsimp [A, B]; exact_mod_cast hs
  have hpZ : ∏ i, A i = ∏ i, B i := by dsimp [A, B]; exact_mod_cast hp
  have mem (c : Fin 3 → ℕ) (hc : InLegendre n c) (i : Fin 3) :
      (n : ℤ) ^ 2 < (c i : ℤ) ∧ (c i : ℤ) ≤ (n : ℤ) ^ 2 + 2 * n := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (hc i)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  let σ := Tuple.sort A
  let τ := Tuple.sort B
  have hs' : ∑ i, (A ∘ σ) i = ∑ i, (B ∘ τ) i := by
    simpa only [Function.comp_apply, Equiv.sum_comp] using hsZ
  have hp' : ∏ i, (A ∘ σ) i = ∏ i, (B ∘ τ) i := by
    simpa only [Function.comp_apply, Equiv.prod_comp] using hpZ
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hAB := ordered_triple_e2_lt (a := A ∘ σ) (b := B ∘ τ) hnZ
    (fun i ↦ mem a ha (σ i)) (fun i ↦ mem b hb (τ i))
    (Tuple.monotone_sort A) (Tuple.monotone_sort B) hs' hp'
  have hBA := ordered_triple_e2_lt (a := B ∘ τ) (b := A ∘ σ) hnZ
    (fun i ↦ mem b hb (τ i)) (fun i ↦ mem a ha (σ i))
    (Tuple.monotone_sort B) (Tuple.monotone_sort A) hs'.symm hp'.symm
  rw [tripleE2_perm, tripleE2_perm] at hAB hBA
  rw [equal_e2_sub_offsets hsZ]
  change 2 * |tripleE2 A - tripleE2 B| < _
  rcases abs_choice (tripleE2 A - tripleE2 B) with h | h <;> rw [h] <;> omega

/-- A common divisor of two distinct entries leaves a gap d = 2n - p
satisfying (2n ≤ d²+5d). -/
theorem shared_divisor_gap_bound {n p a b : ℕ} (_hn : 1 ≤ n) (_hp : 1 ≤ p)
    (ha : a ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hb : b ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (hne : a ≠ b) (hpa : p ∣ a) (hpb : p ∣ b) :
    p < 2 * n ∧ 2 * n ≤ (2 * n - p) ^ 2 + 5 * (2 * n - p) := by
  wlog hab : a < b generalizing a b
  · exact this hb ha hne.symm hpb hpa (lt_of_le_of_ne (by omega) hne.symm)
  obtain ⟨q, rfl⟩ := hpa
  obtain ⟨r, rfl⟩ := hpb
  obtain ⟨hlo, _⟩ := mem_Ioc.mp ha
  obtain ⟨_, hhi⟩ := mem_Ioc.mp hb
  have hqr : q < r := by
    by_contra! hqr
    exact (not_le_of_gt hab) (Nat.mul_le_mul_left p hqr)
  have hnext := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hqr)
  rw [Nat.mul_succ] at hnext
  have hlt : p < 2 * n := by omega
  refine ⟨hlt, ?_⟩
  let d := 2 * n - p
  let s := p * q - n ^ 2
  have hd : p + d = 2 * n := by dsimp [d]; omega
  have hs : n ^ 2 + s = p * q := by dsimp [s]; omega
  have hslo : 0 < s := by dsimp [s]; omega
  have hshi : s ≤ d := by dsimp [s, d]; omega
  have h4 : 4 * n ^ 2 = p * (p + 2 * d) + d ^ 2 := by
    calc
      4 * n ^ 2 = (2 * n) ^ 2 := by ring
      _ = (p + d) ^ 2 := by rw [hd]
      _ = _ := by ring
  have hdiv : p ∣ d ^ 2 + 4 * s := by
    apply (Nat.dvd_add_iff_right (dvd_mul_right p (p + 2 * d))).mpr
    have heq : p * (p + 2 * d) + (d ^ 2 + 4 * s) = p * (4 * q) := by
      calc
        _ = 4 * (n ^ 2 + s) := by rw [Nat.mul_add 4 (n ^ 2) s, h4]; ac_rfl
        _ = _ := by rw [hs]; ring
    rw [heq]
    exact dvd_mul_right _ _
  have hle := Nat.le_of_dvd (show 0 < d ^ 2 + 4 * s by omega) hdiv
  change 2 * n ≤ d ^ 2 + 5 * d
  omega

/-- Every prime factor of an entry that survives cancellation satisfies the
shared-divisor gap bound. Multiplicities count repeated entries. -/
theorem disjoint_collision_smoothness {n k p v : ℕ} {a b : Fin k → ℕ}
    (hn : 1 ≤ n) (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i)
    (hcount : (univ.filter fun i ↦ b i = v).card < (univ.filter fun i ↦ a i = v).card)
    (hp : Nat.Prime p) (hpv : p ∣ v) :
    p < 2 * n ∧ 2 * n ≤ (2 * n - p) ^ 2 + 5 * (2 * n - p) := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcount)
  have hv : v ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := (mem_filter.mp hi).2 ▸ ha i
  have hval : 0 < v.factorization p :=
    hp.factorization_pos_of_dvd (Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hv).1)) hpv
  by_contra hgap
  have huniq (w : ℕ) (hw : w ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hpw : p ∣ w) : w = v := by
    by_contra hne
    exact hgap (shared_divisor_gap_bound hn hp.one_lt.le hw hv hne hpw hpv)
  have factor (c : Fin k → ℕ) (hc : InLegendre n c) :
      (∏ i, c i).factorization p =
        (univ.filter fun i ↦ c i = v).card * v.factorization p := by
    rw [Nat.factorization_prod_apply fun j _ ↦
      Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp (hc j)).1)]
    calc
      _ = ∑ j, if c j = v then v.factorization p else 0 := by
        apply sum_congr rfl
        intro j _
        split_ifs with hj
        · rw [hj]
        · exact Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hj (huniq _ (hc j) hd))
      _ = _ := by rw [← sum_filter]; simp
  have h := mul_lt_mul_of_pos_right hcount hval
  rw [← factor b hb, ← factor a ha, hprod] at h
  exact (lt_irrefl _) h

/-- A prime entry can occur only with equal multiplicity on both sides. -/
theorem prime_multiplicity_eq {n k v : ℕ} {a b : Fin k → ℕ}
    (hn : 1 ≤ n) (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i) (hv : Nat.Prime v) :
    (univ.filter fun i ↦ a i = v).card = (univ.filter fun i ↦ b i = v).card := by
  have impossible (c d : Fin k → ℕ) (hc : InLegendre n c) (hd : InLegendre n d)
      (hp : ∏ i, c i = ∏ i, d i)
      (h : (univ.filter fun i ↦ d i = v).card < (univ.filter fun i ↦ c i = v).card) :
      False := by
    obtain ⟨i, hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    have hmem : v ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := (mem_filter.mp hi).2 ▸ hc i
    have hlo := (mem_Ioc.mp hmem).1
    have hlt := (disjoint_collision_smoothness hn hc hd hp h hv (dvd_refl _)).1
    zify at hlo hlt
    nlinarith only [hlo, hlt, sq_nonneg ((n : ℤ) - 1)]
  exact le_antisymm (le_of_not_gt (impossible a b ha hb hprod))
    (le_of_not_gt (impossible b a hb ha hprod.symm))

/-- Radical form of the prime-factor cap for an entry surviving cancellation. -/
theorem disjoint_collision_smoothness_real {n k p v : ℕ} {a b : Fin k → ℕ}
    (hn : 1 ≤ n) (ha : InLegendre n a) (hb : InLegendre n b)
    (hprod : ∏ i, a i = ∏ i, b i)
    (hcount : (univ.filter fun i ↦ b i = v).card < (univ.filter fun i ↦ a i = v).card)
    (hp : Nat.Prime p) (hpv : p ∣ v) :
    (p : ℝ) ≤ 2 * n + 5 / 2 - Real.sqrt (2 * n + 25 / 4) := by
  obtain ⟨hlt, hgap⟩ := disjoint_collision_smoothness hn ha hb hprod hcount hp hpv
  let d : ℝ := ((2 * n - p : ℕ) : ℝ)
  have hd : 0 ≤ d := by positivity
  have he : d = 2 * (n : ℝ) - p := by
    simp [d, Nat.cast_sub hlt.le]
  have hgapR : 2 * (n : ℝ) ≤ d ^ 2 + 5 * d := by
    dsimp [d]
    exact_mod_cast hgap
  have hsq : 2 * (n : ℝ) + 25 / 4 ≤ (d + 5 / 2) ^ 2 := by nlinarith only [hgapR]
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity)] at h
  linarith

/-- Every odd gap d = 2t + 1 gives two multiples that saturate the shared-divisor
inequality. The first instance has (n=3) and (p=5). -/
theorem shared_divisor_gap_sharp (t : ℕ) :
    let d := 2 * t + 1
    let p := d ^ 2 + 4 * d
    let n := 2 * t ^ 2 + 7 * t + 3
    let q := t ^ 2 + 4 * t + 2
    p * q ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧
      p * (q + 1) ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧
      p * q ≠ p * (q + 1) ∧ 2 * n - p = d ∧ 2 * n = d ^ 2 + 5 * d := by
  dsimp only
  simp only [mem_Ioc]
  have h₁ : 0 < 2 * t + 1 := by omega
  have h₂ : 0 < (2 * t + 1) ^ 2 + 4 * (2 * t + 1) := by positivity
  have h₃ : 2 * (2 * t ^ 2 + 7 * t + 3) =
      (2 * t + 1) ^ 2 + 4 * (2 * t + 1) + (2 * t + 1) := by ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, by omega, by rw [h₃]; ring⟩
  · nlinarith only [h₁]
  · nlinarith only [h₂]
  · nlinarith only [h₁, h₂]
  · ring_nf
    exact le_rfl
  · intro h
    nlinarith only [h, h₂]

/-- A disjoint equal-product pair with specified signed sum difference. -/
def DisjointCollision {k : ℕ} (n : ℕ) (a b : Fin k → ℕ) (δ : ℤ) : Prop :=
  InLegendre n a ∧ InLegendre n b ∧ (∀ i j, a i ≠ b j) ∧
    (∏ i, a i = ∏ i, b i) ∧ (∑ i, (a i : ℤ)) - (∑ i, (b i : ℤ)) = δ

/-- Left side of the linear three-factor family. -/
def linearA (t : ℕ) : Fin 3 → ℕ :=
  ![(4 * t + 1) * (9 * t - 2), 6 * t * (6 * t + 2), (6 * t + 3) * (6 * t - 1)]

/-- Right side of the linear three-factor family. -/
def linearB (t : ℕ) : Fin 3 → ℕ :=
  ![(6 * t + 2) * (6 * t - 1), 9 * t * (4 * t + 1), (4 * t + 2) * (9 * t - 2)]

/-- The linear family attains signed sum difference one for every t ≥ 3. -/
theorem linear_family_k3_delta1_one {t : ℕ} (ht : 3 ≤ t) :
    DisjointCollision (6 * t) (linearA t) (linearB t) 1 := by
  have htZ : (3 : ℤ) ≤ t := by exact_mod_cast ht
  have h9 : 2 ≤ 9 * t := by omega
  have h6 : 1 ≤ 6 * t := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [linearA, mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      zify [h9, h6] <;>
      constructor <;> nlinarith only [htZ, sq_nonneg (t : ℤ)]
  · intro i
    fin_cases i <;>
      simp only [linearB, mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      zify [h9, h6] <;>
      constructor <;> nlinarith only [htZ, sq_nonneg (t : ℤ)]
  · intro i j
    fin_cases i <;> fin_cases j <;> intro h <;>
      simp only [linearA, linearB, Matrix.cons_val_zero', Matrix.cons_val_succ'] at h <;>
      zify [h9, h6] at h <;> nlinarith only [h, htZ]
  · simp [linearA, linearB, Fin.prod_univ_three]
    ring
  · simp [linearA, linearB, Fin.sum_univ_three, Nat.cast_sub h9, Nat.cast_sub h6]
    ring

/-- Concatenating two copies of the linear triple attains the six-factor bound. -/
theorem linear_family_k6_delta1_two {t : ℕ} (ht : 3 ≤ t) :
    DisjointCollision (6 * t) (Fin.append (linearA t) (linearA t))
      (Fin.append (linearB t) (linearB t)) 2 := by
  obtain ⟨ha, hb, hd, hp, hs⟩ := linear_family_k3_delta1_one ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [InLegendre, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      using And.intro ha ha
  · simpa only [InLegendre, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      using And.intro hb hb
  · simpa only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, and_self] using hd
  · simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, hp]
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    linarith

/-- The Pell recurrence starting at (3, 2). -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (3, 2)
  | j + 1 =>
    let (x, y) := pellPair j
    (3 * x + 4 * y, 2 * x + 3 * y)

/-- Every pair in the recurrence has Pell norm one. -/
theorem pell_pair_norm (j : ℕ) : ((pellPair j).1 : ℤ) ^ 2 - 2 * ((pellPair j).2 : ℤ) ^ 2 = 1 := by
  induction j with
  | zero => norm_num [pellPair]
  | succ j ih =>
    simp only [pellPair, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ih

/-- Entrywise definition of the left Pell triple. -/
def pellA (y : ℕ) : Fin 3 → ℕ := ![y * (2 * y + 3), (y + 1) * (2 * y + 2), (y + 2) * (2 * y + 1)]

/-- Entrywise definition of the right Pell triple. -/
def pellB (y : ℕ) : Fin 3 → ℕ := ![(y + 1) * (2 * y + 1), 2 * y * (y + 2), (y + 1) * (2 * y + 3)]

/-- The third pair is (99, 70), and every subsequent pair gives a disjoint
triple collision with equal sums. -/
theorem pell_family_k3_delta1_zero {j : ℕ} (hj : 2 ≤ j) :
    DisjointCollision ((pellPair j).1 + 1) (pellA (pellPair j).2) (pellB (pellPair j).2) 0 := by
  have hmono : Monotone fun i ↦ (pellPair i).2 := by
    apply monotone_nat_of_le_succ
    intro i
    simp only [pellPair]
    omega
  have hy : 70 ≤ (pellPair j).2 := hmono hj
  let x := (pellPair j).1
  let y := (pellPair j).2
  have hyZ : (70 : ℤ) ≤ y := by exact_mod_cast hy
  have hxZ : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hnorm : (x : ℤ) ^ 2 - 2 * (y : ℤ) ^ 2 = 1 := pell_pair_norm j
  have hlo : 2 * (x : ℤ) + 2 < 3 * (y : ℤ) := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2 * (x : ℤ) + (3 * (y : ℤ) - 2) by omega)
    have hy' := mul_pos (show 0 < (y : ℤ) by omega) (show 0 < (y : ℤ) - 12 by omega)
    nlinarith only [hprod, hy', hnorm]
  have hhi : 5 * (y : ℤ) ≤ 4 * (x : ℤ) := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h) (show 0 < 5 * (y : ℤ) + 4 * (x : ℤ) by omega)
    nlinarith only [hprod, hnorm, sq_nonneg (y : ℤ)]
  change DisjointCollision (x + 1) (pellA y) (pellB y) 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [pellA, mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> zify <;>
      constructor <;> nlinarith only [hnorm, hlo, hhi, hyZ]
  · intro i
    fin_cases i <;>
      simp only [pellB, mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> zify <;>
      constructor <;> nlinarith only [hnorm, hlo, hhi, hyZ]
  · intro i j
    fin_cases i <;> fin_cases j <;> intro h <;>
      simp only [pellA, pellB, Matrix.cons_val_zero', Matrix.cons_val_succ'] at h <;>
      zify at h <;> nlinarith only [h, hyZ]
  · simp [pellA, pellB, Fin.prod_univ_three]
    ring
  · simp [pellA, pellB, Fin.sum_univ_three]
    ring

/-- A two-factor pair attaining the zero bound by permutation. -/
theorem attainment_k2 :
    InLegendre 1 ![2, 3] ∧ InLegendre 1 ![3, 2] ∧ (2 : ℕ) * 3 = 3 * 2 ∧
      (2 : ℕ) + 3 = 3 + 2 := by
  unfold InLegendre
  decide

/-- A four-factor collision attaining one at n = 13. -/
theorem attainment_k4 :
    DisjointCollision 13 ![171, 175, 192, 195] ![180, 180, 182, 190] 1 := by
  unfold DisjointCollision InLegendre
  decide

/-- A five-factor collision attaining two at n = 45. -/
theorem attainment_k5 :
    DisjointCollision 45 ![2028, 2030, 2112, 2112, 2115] ![2068, 2079, 2080, 2080, 2088] 2 := by
  unfold DisjointCollision InLegendre
  decide

/-- A seven-factor collision attaining three at n = 210. -/
theorem attainment_k7 :
    DisjointCollision 210 ![44104, 44109, 44118, 44121, 44492, 44517, 44520]
      ![44247, 44253, 44265, 44289, 44304, 44308, 44312] 3 := by
  unfold DisjointCollision InLegendre
  decide

/-- An eight-factor collision attaining three at n = 45. -/
theorem attainment_k8 :
    DisjointCollision 45 ![2028, 2028, 2030, 2112, 2112, 2112, 2115, 2115]
      ![2068, 2068, 2079, 2080, 2080, 2080, 2088, 2106] 3 := by
  unfold DisjointCollision InLegendre
  decide

/-- A nine-factor collision attaining four at n = 210. -/
theorem attainment_k9 :
    DisjointCollision 210 ![44104, 44104, 44109, 44118, 44121, 44496, 44517, 44517, 44520]
      ![44253, 44253, 44289, 44289, 44290, 44304, 44304, 44308, 44312] 4 := by
  unfold DisjointCollision InLegendre
  decide

/-- A ten-factor collision attaining four at n = 45. -/
theorem attainment_k10 :
    DisjointCollision 45 ![2028, 2028, 2030, 2030, 2112, 2112, 2112, 2112, 2115, 2115]
      ![2068, 2068, 2079, 2079, 2080, 2080, 2080, 2080, 2088, 2088] 4 := by
  unfold DisjointCollision InLegendre
  decide

/-- The equal-sum witness at n = 146 has second symmetric gap 68. -/
theorem e2_witness_146 :
    let a : Fin 3 → ℕ := ![21318, 21525, 21545]
    let b : Fin 3 → ℕ := ![21375, 21406, 21607]
    DisjointCollision 146 a b 0 ∧
      tripleE2 (tripleOffsets 146 a) - tripleE2 (tripleOffsets 146 b) = 68 := by
  dsimp only [DisjointCollision, InLegendre]
  decide

/-- The collision at n = 148 shares the prime 281 across two distinct entries. -/
theorem smoothness_witness_148 :
    DisjointCollision 148 ![21918, 22041, 22184] ![21948, 21996, 22199] 0 ∧
      Nat.Prime 281 ∧ 21918 = 78 * 281 ∧ 22199 = 79 * 281 ∧
      (2 * 148 - 281 : ℕ) = 15 ∧ 15 ^ 2 + 5 * 15 = 2 * 148 + 4 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · unfold DisjointCollision InLegendre
    decide
  · norm_num

/-- A disjoint family of equal-sum triples with second symmetric difference
asymptotic to one half of the interval index. -/
theorem integer_e2_sharp_family (j : ℕ) :
    let t := 481 * (j + 1)
    let D := 481 * t ^ 2
    let n := 2 * D + 138 * t + 2
    let x := n ^ 2 + 8832 * j + 8828
    let u := D + 21 * t
    let v := D + 71 * t
    let r := D + 34 * t
    let s := D + 58 * t
    let a : Fin 3 → ℕ := ![x, x + u + v + r, x + u + v + s]
    let b : Fin 3 → ℕ := ![x + u, x + v, x + u + v + r + s]
    DisjointCollision n a b 0 ∧
      tripleE2 (tripleOffsets n a) - tripleE2 (tripleOffsets n b) = (D : ℤ) := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      constructor <;> nlinarith only
  · intro i
    fin_cases i <;>
      simp only [mem_Ioc, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;>
      constructor <;> nlinarith only
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero', Matrix.cons_val_succ'] at h <;> nlinarith only [h]
  · simp [Fin.prod_univ_three]
    ring
  · simp [Fin.sum_univ_three]
    ring
  · simp [tripleE2, tripleOffsets]
    ring

/-- No real coefficient smaller than one half bounds the second symmetric
difference of all disjoint equal-sum integer triple collisions. -/
theorem three_fold_zero_delta1_e2_constant_sharp (c : ℝ) (hc : c < 1 / 2) :
    ∃ (n : ℕ) (a b : Fin 3 → ℕ), DisjointCollision n a b 0 ∧
      c * n < |((tripleE2 (tripleOffsets n a) - tripleE2 (tripleOffsets n b) : ℤ) : ℝ)| := by
  have hpos : 0 < 1 - 2 * c := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (70 / (1 - 2 * c))
  let t : ℕ := 481 * (j + 1)
  let D : ℕ := 481 * t ^ 2
  obtain ⟨hcollision, hD⟩ := integer_e2_sharp_family j
  refine ⟨_, _, _, hcollision, ?_⟩
  rw [hD, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  change c * ((2 * D + 138 * t + 2 : ℕ) : ℝ) < (D : ℝ)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by dsimp [t]; omega)
  have hjt : (j : ℝ) ≤ t := by exact_mod_cast (show j ≤ t by dsimp [t]; omega)
  have ht2 : 70 < (1 - 2 * c) * (t : ℝ) := by
    have h := (div_lt_iff₀ hpos).mp (hj.trans_le hjt)
    linarith
  have htpos : 0 < (t : ℝ) := by linarith
  have hquad := mul_lt_mul_of_pos_right ht2 htpos
  have hlin := mul_le_mul_of_nonneg_right hc.le (show 0 ≤ 138 * (t : ℝ) + 2 by positivity)
  have hbig := mul_nonneg hpos.le (sq_nonneg (t : ℝ))
  push_cast
  dsimp [D]
  push_cast
  nlinarith only [ht1, hquad, hlin, hbig]

end LegendreConjecture.MultiplicativeSumRigidity
