module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Totient
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# GCD matrices and prime matchings between consecutive squares

Totient features describe the off-diagonal entries of the GCD matrix. Subtracting the
constant feature isolates prime rows, while dropping the private diagonal terms gives
a low-rank Gram matrix. A separate contraction reduces the prime matching problem
to smooth rows and doublet buckets.
-/

@[expose] public section

namespace LegendreConjecture.GcdSpectralHall

open Finset Matrix
open scoped BigOperators

/-- The integer points strictly between consecutive squares. -/
abbrev V (n : ℕ) := {m // m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)}

/-- Prime points of the square interval. -/
abbrev PrimeRow (n : ℕ) := {a : V n // a.val.Prime}

/-- Composite points of the square interval when `n ≥ 1`. -/
abbrev CompositeRow (n : ℕ) := {a : V n // ¬ a.val.Prime}

private theorem bounds {n : ℕ} (a : V n) : n ^ 2 < a.val ∧ a.val ≤ n ^ 2 + 2 * n :=
  mem_Ioc.mp a.property

private theorem row_pos {n : ℕ} (a : V n) : 0 < a.val :=
  (Nat.zero_le _).trans_lt (bounds a).1

private theorem row_gt_width {n : ℕ} (hn : 2 ≤ n) (a : V n) : 2 * n < a.val := by
  have := Nat.mul_le_mul_right n hn
  nlinarith [(bounds a).1]

private theorem gcd_le_width {n : ℕ} {a b : V n} (hab : a ≠ b) :
    a.val.gcd b.val ≤ 2 * n := by
  have hdvd : a.val.gcd b.val ∣ max a.val b.val - min a.val b.val := by
    rcases le_total a.val b.val with h | h
    · rw [max_eq_right h, min_eq_left h]
      exact Nat.dvd_sub (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
    · rw [max_eq_left h, min_eq_right h]
      exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
  have ha := bounds a
  have hb := bounds b
  exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)

/-- The GCD matrix. -/
noncomputable def gcdMatrix (n : ℕ) : Matrix (V n) (V n) ℝ :=
  fun a b ↦ (a.val.gcd b.val : ℝ)

/-- The GCD matrix after subtracting the constant feature. -/
noncomputable def excessGcdMatrix (n : ℕ) : Matrix (V n) (V n) ℝ :=
  fun a b ↦ (a.val.gcd b.val : ℝ) - 1

/-- The divisor-incidence vector for a divisor `d`. -/
noncomputable def divisorVector (n d : ℕ) : V n → ℝ :=
  fun a ↦ if d ∣ a.val then 1 else 0

/-- The part of the totient Gram matrix indexed by divisors from `2` to `2*n`. -/
noncomputable def truncatedGram (n : ℕ) : Matrix (V n) (V n) ℝ :=
  ∑ d ∈ Icc 2 (2 * n), (Nat.totient d : ℝ) • vecMulVec (divisorVector n d) (divisorVector n d)

private noncomputable def residual (n : ℕ) (a : V n) : ℝ :=
  a.val - ∑ d ∈ Icc 1 (2 * n) with d ∣ a.val, (Nat.totient d : ℝ)

private theorem totient_sum_truncate {k t : ℕ} (hk : k ≠ 0) (ht : k ≤ t) :
    ∑ d ∈ Icc 1 t with d ∣ k, (Nat.totient d : ℝ) = k := by
  have heq : (Icc 1 t).filter (· ∣ k) = k.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, hk⟩,
      fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hk),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h.1).trans ht⟩, h.1⟩⟩
  rw [heq, ← Nat.cast_sum, Nat.sum_totient]

/-- Every off-diagonal GCD is accounted for by the short totient sum. -/
theorem gcd_matrix_totient_decomp (n : ℕ) :
    gcdMatrix n =
      diagonal (fun a : V n ↦ (a.val : ℝ) -
        ∑ d ∈ Icc 1 (2 * n) with d ∣ a.val, (Nat.totient d : ℝ)) +
      ∑ d ∈ Icc 1 (2 * n), (Nat.totient d : ℝ) •
        vecMulVec (divisorVector n d) (divisorVector n d) := by
  ext a b
  have hs : (∑ d ∈ Icc 1 (2 * n), (Nat.totient d : ℝ) •
      vecMulVec (divisorVector n d) (divisorVector n d)) a b =
      ∑ d ∈ Icc 1 (2 * n) with d ∣ a.val.gcd b.val, (Nat.totient d : ℝ) := by
    rw [Matrix.sum_apply, sum_filter]
    apply sum_congr rfl
    intro d _
    change (Nat.totient d : ℝ) * ((if d ∣ a.val then 1 else 0) *
      (if d ∣ b.val then 1 else 0)) = _
    by_cases ha : d ∣ a.val <;> by_cases hb : d ∣ b.val <;> simp [ha, hb, Nat.dvd_gcd_iff]
  rw [Matrix.add_apply, hs]
  by_cases hab : a = b
  · subst b
    simp [gcdMatrix]
  · have hgcd : a.val.gcd b.val ≠ 0 := (Nat.gcd_pos_of_pos_left _ (row_pos a)).ne'
    rw [diagonal_apply_ne _ hab, zero_add, totient_sum_truncate hgcd (gcd_le_width hab)]
    rfl

/-- Subtracting the all-ones matrix removes exactly the divisor-one feature. -/
theorem excess_gcd_matrix_totient_decomp (n : ℕ) (hn : 1 ≤ n) :
    excessGcdMatrix n =
      diagonal (fun a : V n ↦ (a.val : ℝ) -
        ∑ d ∈ Icc 1 (2 * n) with d ∣ a.val, (Nat.totient d : ℝ)) + truncatedGram n := by
  have hs : Icc 1 (2 * n) = insert 1 (Icc 2 (2 * n)) := by
    ext d
    simp only [mem_Icc, mem_insert]
    omega
  have h := gcd_matrix_totient_decomp n
  rw [hs, sum_insert (by simp)] at h
  ext a b
  have he := congrFun (congrFun h a) b
  simp only [Matrix.add_apply, gcdMatrix, divisorVector, one_dvd, ite_true,
    vecMulVec_apply, mul_one, Nat.totient_one, Nat.cast_one, one_smul] at he
  change (a.val.gcd b.val : ℝ) - 1 = _
  rw [he, Matrix.add_apply]
  change diagonal _ a b + (1 + truncatedGram n a b) - 1 = _
  rw [← hs]
  ring

private theorem truncatedGram_posSemidef (n : ℕ) : (truncatedGram n).PosSemidef := by
  unfold truncatedGram
  refine Matrix.posSemidef_sum _ fun d _ ↦ ?_
  have h : (vecMulVec (divisorVector n d) (divisorVector n d)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (divisorVector n d)
  exact h.smul (by positivity)

private theorem residual_pos {n : ℕ} (hn : 2 ≤ n) (a : V n) : 0 < residual n a := by
  have hs : (Icc 1 (2 * n)).filter (· ∣ a.val) ⊆ a.val.divisors.erase a.val := by
    intro d hd
    simp only [mem_filter, mem_Icc, mem_erase, Nat.mem_divisors] at hd ⊢
    exact ⟨by have := row_gt_width hn a; omega, hd.2, (row_pos a).ne'⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun d ↦ (Nat.totient d : ℝ)) hs (fun _ _ _ ↦ by positivity)
  have ha : a.val ∈ a.val.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, (row_pos a).ne'⟩
  have he := Finset.sum_erase_add (f := fun d ↦ (Nat.totient d : ℝ)) _ ha
  rw [show (∑ d ∈ a.val.divisors, (Nat.totient d : ℝ)) = a.val by
    rw [← Nat.cast_sum, Nat.sum_totient]] at he
  have hp : (0 : ℝ) < Nat.totient a.val := by exact_mod_cast Nat.totient_pos.mpr (row_pos a)
  unfold residual
  linarith

/-- The excess GCD matrix is positive definite, including the two-point interval. -/
theorem excess_gcd_matrix_posDef (n : ℕ) (hn : 1 ≤ n) : (excessGcdMatrix n).PosDef := by
  by_cases h : 2 ≤ n
  · rw [excess_gcd_matrix_totient_decomp n hn]
    exact (Matrix.PosDef.diagonal (residual_pos h)).add_posSemidef (truncatedGram_posSemidef n)
  · have he : n = 1 := by omega
    subst n
    have hdiag : excessGcdMatrix 1 = diagonal (fun a : V 1 ↦ (a.val : ℝ) - 1) := by
      ext a b
      by_cases hab : a = b
      · subst b
        simp [excessGcdMatrix]
      · rw [diagonal_apply_ne _ hab]
        have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
        have ha₁ : 2 ≤ a.val := by have := (bounds a).1; omega
        have ha₂ : a.val ≤ 3 := by simpa using (bounds a).2
        have hb₁ : 2 ≤ b.val := by have := (bounds b).1; omega
        have hb₂ : b.val ≤ 3 := by simpa using (bounds b).2
        have ha : a.val = 2 ∨ a.val = 3 := by omega
        have hb : b.val = 2 ∨ b.val = 3 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;>
          norm_num [excessGcdMatrix, ha, hb] <;> omega
    rw [hdiag]
    refine Matrix.PosDef.diagonal fun a ↦ sub_pos.mpr ?_
    have ha := (bounds a).1
    norm_num at ha
    exact_mod_cast ha

/-- The constant feature adds a positive semidefinite matrix to the excess matrix. -/
theorem gcd_matrix_posDef (n : ℕ) (hn : 1 ≤ n) : (gcdMatrix n).PosDef := by
  have he : gcdMatrix n = excessGcdMatrix n + vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) := by
    ext a b
    simp [excessGcdMatrix, gcdMatrix, vecMulVec]
  rw [he]
  apply (excess_gcd_matrix_posDef n hn).add_posSemidef
  simpa using Matrix.posSemidef_vecMulVec_self_star (fun _ : V n ↦ (1 : ℝ))

/-- The prime row of the excess matrix has exactly its diagonal entry. -/
theorem excess_gcd_prime_decoupling {n : ℕ} (p : PrimeRow n) :
    excessGcdMatrix n p.val p.val = (p.val.val : ℝ) - 1 ∧
      ∀ b : V n, b ≠ p.val → excessGcdMatrix n p.val b = 0 := by
  refine ⟨by simp [excessGcdMatrix], fun b h ↦ ?_⟩
  rcases (Nat.dvd_prime p.property).mp (Nat.gcd_dvd_left p.val.val b.val) with he | he
  · simp [excessGcdMatrix, he]
  exfalso
  have hd : p.val.val ∣ b.val := he ▸ Nat.gcd_dvd_right p.val.val b.val
  rcases n with _ | n
  · have hp := bounds p.val
    simp at hp
    omega
  · have hlt : b.val < 2 * p.val.val := by
      have hp := (bounds p.val).1
      have hb := (bounds b).2
      have hs : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by ring
      nlinarith
    obtain ⟨k, hk⟩ := hd
    have hk' : 0 < k := by
      by_contra! hz
      have := row_pos b
      simp [show k = 0 by omega, hk] at this
    have hkle : k < 2 := by
      by_contra! hh
      have := Nat.mul_le_mul_left p.val.val hh
      omega
    exact h (Subtype.ext (by simpa [show k = 1 by omega] using hk))

/-- The principal block on the composite rows. -/
noncomputable def compositeExcess (n : ℕ) : Matrix (CompositeRow n) (CompositeRow n) ℝ :=
  (excessGcdMatrix n).submatrix Subtype.val Subtype.val

private theorem det_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsUnit M.det) (u v : ι → ℝ) :
    (M + vecMulVec u v).det = M.det * (1 + v ⬝ᵥ (M⁻¹ *ᵥ u)) := by
  rw [vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow (ι := Unit) hM]
  congr 1
  rw [det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc]
  simp [Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, mulVec, dotProduct]

/-- The prime blocks factor out of the determinant, with a scalar Schur correction. -/
theorem gcd_det_schur_prime_ratio (n : ℕ) (hn : 1 ≤ n) :
    (gcdMatrix n).det =
      (∏ p : PrimeRow n, ((p.val.val : ℝ) - 1)) * (compositeExcess n).det *
        (1 + (∑ p : PrimeRow n, ((p.val.val : ℝ) - 1)⁻¹) +
          ((fun _ ↦ 1) ⬝ᵥ ((compositeExcess n)⁻¹ *ᵥ fun _ ↦ 1))) := by
  let e := Equiv.sumCompl (fun a : V n ↦ a.val.Prime)
  let M := (excessGcdMatrix n).submatrix e e
  let D : Matrix (PrimeRow n) (PrimeRow n) ℝ :=
    diagonal (fun p ↦ (p.val.val : ℝ) - 1)
  let C := compositeExcess n
  let w : PrimeRow n ⊕ CompositeRow n → ℝ := fun _ ↦ 1
  have hM : M.PosDef := (excess_gcd_matrix_posDef n hn).submatrix e.injective
  have hC : C.PosDef := (excess_gcd_matrix_posDef n hn).submatrix Subtype.val_injective
  have hblock : M = fromBlocks D 0 0 C := by
    ext a b
    change excessGcdMatrix n (e a) (e b) = _
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        change excessGcdMatrix n a.val b.val = D a b
        by_cases hab : a = b
        · subst b
          rw [excess_gcd_prime_decoupling a |>.1]
          simp [D]
        · rw [show D a b = 0 from diagonal_apply_ne _ hab]
          exact (excess_gcd_prime_decoupling a).2 _ (fun h ↦ hab (Subtype.ext h.symm))
      | inr b =>
        change excessGcdMatrix n a.val b.val = 0
        exact (excess_gcd_prime_decoupling a).2 _ (fun h ↦ b.property (h.symm ▸ a.property))
    | inr a =>
      cases b with
      | inl b =>
        change excessGcdMatrix n a.val b.val = 0
        have h := (excess_gcd_prime_decoupling b).2 a.val
          (fun h ↦ a.property (h.symm ▸ b.property))
        simpa [excessGcdMatrix, Nat.gcd_comm] using h
      | inr b => rfl
  have hG : (gcdMatrix n).submatrix e e = M + vecMulVec w w := by
    ext i j
    simp [M, w, gcdMatrix, excessGcdMatrix, vecMulVec]
  have hdet : M.det = (∏ p : PrimeRow n, ((p.val.val : ℝ) - 1)) * C.det := by
    rw [hblock, det_fromBlocks_zero₂₁, det_diagonal]
  let x : PrimeRow n ⊕ CompositeRow n → ℝ :=
    Sum.elim (fun p ↦ ((p.val.val : ℝ) - 1)⁻¹) (C⁻¹ *ᵥ fun _ ↦ 1)
  have huC : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hsolve : M *ᵥ x = w := by
    rw [hblock, fromBlocks_mulVec]
    funext a
    cases a with
    | inl p =>
      have hp : (p.val.val : ℝ) ≠ 1 := by exact_mod_cast p.property.ne_one
      simp [D, x, w, mulVec_diagonal, sub_ne_zero.mpr hp]
    | inr c =>
      have hc : C *ᵥ (C⁻¹ *ᵥ fun _ ↦ 1) = fun _ ↦ 1 := by
        rw [mulVec_mulVec, mul_nonsing_inv _ huC, one_mulVec]
      simpa [x, w] using congrFun hc c
  have hx : M⁻¹ *ᵥ w = x := by
    rw [← hsolve, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hM.isUnit), one_mulVec]
  have hdot : w ⬝ᵥ x = (∑ p : PrimeRow n, ((p.val.val : ℝ) - 1)⁻¹) +
      ((fun _ ↦ 1) ⬝ᵥ (C⁻¹ *ᵥ fun _ ↦ 1)) := by
    simp [dotProduct, w, x, Fintype.sum_sum_type]
  rw [← det_submatrix_equiv_self e (gcdMatrix n), hG,
    det_rank_one _ ((isUnit_iff_isUnit_det M).mp hM.isUnit), hdet, hx, hdot, ← add_assoc]


private theorem gram_mulVec_eq_zero {n : ℕ} {x : V n → ℝ}
    (h : ∀ d ∈ Icc 2 (2 * n), divisorVector n d ⬝ᵥ x = 0) :
    truncatedGram n *ᵥ x = 0 := by
  rw [truncatedGram, sum_mulVec]
  refine sum_eq_zero fun d hd ↦ ?_
  rw [smul_mulVec, vecMulVec_mulVec, h d hd]
  simp

/-- Coordinate vectors at prime rows span a subspace of the truncated Gram kernel. -/
theorem truncated_gram_ker_contains_primes (n : ℕ) (hn : 2 ≤ n) :
    Submodule.span ℝ (Set.range fun p : PrimeRow n ↦ Pi.single p.val (1 : ℝ)) ≤
      LinearMap.ker (truncatedGram n).mulVecLin := by
  rw [Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  apply gram_mulVec_eq_zero
  intro d hd
  rw [dotProduct_single, mul_one]
  have hndvd : ¬ d ∣ p.val.val := by
    intro h
    have he := (Nat.dvd_prime_two_le p.property (mem_Icc.mp hd).1).mp h
    have hp := row_gt_width hn p.val
    have hd' := (mem_Icc.mp hd).2
    omega
  simp [divisorVector, hndvd]

/-- Each prime contributes an independent kernel vector. -/
theorem truncated_gram_prime_count_le_nullity (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (PrimeRow n) ≤ Module.finrank ℝ (LinearMap.ker (truncatedGram n).mulVecLin) := by
  have h := (Pi.linearIndependent_single_one (V n) ℝ).comp
    (fun p : PrimeRow n ↦ p.val) Subtype.val_injective
  rw [← finrank_span_eq_card h]
  exact Submodule.finrank_mono (truncated_gram_ker_contains_primes n hn)

private def oddPoint {n : ℕ} (i : Fin n) : V n :=
  ⟨2 * ((n ^ 2 + 1) / 2 + i.val) + 1, mem_Ioc.mpr (by have := i.isLt; omega)⟩

private theorem oddPoint_injective (n : ℕ) : Function.Injective (@oddPoint n) := by
  intro i j h
  have he := congrArg Subtype.val h
  change 2 * ((n ^ 2 + 1) / 2 + i.val) + 1 =
    2 * ((n ^ 2 + 1) / 2 + j.val) + 1 at he
  exact Fin.ext (by omega)

private theorem oddPoint_odd {n : ℕ} (i : Fin n) : Odd (oddPoint i).val :=
  ⟨_, rfl⟩

/-- Indices `i` of odd divisors `2*i+1` in the truncation that hit an odd row. -/
noncomputable def oddActive (n : ℕ) : Finset ℕ := by
  classical
  exact (Ico 1 n).filter (fun i ↦ ∃ a : V n, Odd a.val ∧ 2 * i + 1 ∣ a.val)

private theorem mem_oddActive {n i : ℕ} :
    i ∈ oddActive n ↔ (1 ≤ i ∧ i < n) ∧ ∃ a : V n, Odd a.val ∧ 2 * i + 1 ∣ a.val := by
  classical
  simp [oddActive]

private noncomputable def oddEmbeddingMatrix (n : ℕ) : Matrix (V n) (Fin n) ℝ :=
  fun a i ↦ if a = oddPoint i then 1 else 0

private theorem oddEmbeddingMatrix_injective (n : ℕ) :
    Function.Injective (oddEmbeddingMatrix n).mulVecLin := by
  have he (f : Fin n → ℝ) (i : Fin n) :
      ((oddEmbeddingMatrix n) *ᵥ f) (oddPoint i) = f i := by
    have h (j : Fin n) : oddPoint i = oddPoint j ↔ i = j :=
      (oddPoint_injective n).eq_iff
    simp [mulVec, dotProduct, oddEmbeddingMatrix, h]
  intro f g h
  funext i
  exact (he f i).symm.trans ((congrFun h (oddPoint i)).trans (he g i))

/-- Odd-supported kernel vectors contribute at least the number of odd rows minus the
number of active odd divisor features. -/
theorem truncated_gram_odd_rank_bound (n : ℕ) :
    n - (oddActive n).card ≤ Module.finrank ℝ (LinearMap.ker (truncatedGram n).mulVecLin) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (oddActive n → ℝ) :=
    (Matrix.of fun (i : oddActive n) (j : Fin n) ↦
      divisorVector n (2 * i.val + 1) (oddPoint j)).mulVecLin
  have hker (f : LinearMap.ker L) :
      (oddEmbeddingMatrix n).mulVecLin f.val ∈ LinearMap.ker (truncatedGram n).mulVecLin := by
    apply gram_mulVec_eq_zero
    intro d hd
    rw [mulVecLin_apply, dotProduct_mulVec]
    have h (i : Fin n) :
        (divisorVector n d ᵥ* oddEmbeddingMatrix n) i = divisorVector n d (oddPoint i) := by
      simp [vecMul, dotProduct, oddEmbeddingMatrix]
    simp_rw [dotProduct, h]
    by_cases hactive : ∃ j : Fin n, d ∣ (oddPoint j).val
    · obtain ⟨j, hj⟩ := hactive
      have hod := oddPoint_odd j
      obtain ⟨k, hk⟩ := hj
      have hodd : Odd d := (Nat.odd_mul.mp (hk ▸ hod)).1
      obtain ⟨i, rfl⟩ := hodd
      have hi : i ∈ oddActive n := by
        have hd' := mem_Icc.mp hd
        exact mem_oddActive.mpr ⟨by omega, oddPoint j, hod, ⟨k, hk⟩⟩
      exact congrFun (LinearMap.mem_ker.mp f.property) ⟨i, hi⟩
    · push Not at hactive
      simp [divisorVector, hactive]
  let K := ((oddEmbeddingMatrix n).mulVecLin.domRestrict (LinearMap.ker L)).codRestrict
    (LinearMap.ker (truncatedGram n).mulVecLin) hker
  have hK : Function.Injective K := by
    intro f g h
    exact Subtype.ext (oddEmbeddingMatrix_injective n (congrArg Subtype.val h))
  have hr := L.finrank_range_add_finrank_ker
  have hrange := Submodule.finrank_le (LinearMap.range L)
  have hdim := LinearMap.finrank_le_finrank_of_injective hK
  simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hr hrange
  omega


/-- Indices of odd divisors in `(7*n/5, 2*n]` with no odd multiple in the interval. -/
noncomputable def oddHoles (n : ℕ) : Finset ℕ :=
  Ico ((7 * n + 5) / 10) n \ oddActive n

private theorem odd_quotient_slot {n i k : ℕ}
    (hi : i ∈ Ico ((7 * n + 5) / 10) n)
    (hm : n ^ 2 < (2 * i + 1) * k ∧ (2 * i + 1) * k ≤ n ^ 2 + 2 * n) :
    n < 2 * k ∧ 7 * k < 5 * n + 10 := by
  have hib := mem_Ico.mp hi
  constructor
  · by_contra! h
    have hh := Nat.mul_le_mul (show 2 * i + 1 ≤ 2 * n by omega) h
    nlinarith [hm.1]
  · by_contra! h
    have hi' : 7 * n < 5 * (2 * i + 1) := by omega
    have hh := Nat.mul_lt_mul_of_pos_right hi' (show 0 < k by omega)
    have h' := Nat.mul_le_mul_left n h
    nlinarith [hm.2]

private theorem odd_divisor_slots {n : ℕ} :
    ((Ico ((7 * n + 5) / 10) n) ∩ oddActive n).card ≤
      (((5 * n + 16) / 14) - ((n + 2) / 4)) * 2 := by
  classical
  let D := (Ico ((7 * n + 5) / 10) n) ∩ oddActive n
  have h (i : D) : ∃ k : ℕ, Odd k ∧ n ^ 2 < (2 * i.val + 1) * k ∧
      (2 * i.val + 1) * k ≤ n ^ 2 + 2 * n := by
    obtain ⟨a, ha, k, hk⟩ := (mem_oddActive.mp (mem_inter.mp i.property).2).2
    exact ⟨k, (Nat.odd_mul.mp (hk ▸ ha)).2, hk ▸ bounds a⟩
  let k := fun i : D ↦ (h i).choose
  have hk (i : D) : Odd (k i) ∧ n ^ 2 < (2 * i.val + 1) * k i ∧
      (2 * i.val + 1) * k i ≤ n ^ 2 + 2 * n := (h i).choose_spec
  let dest := (Ico ((n + 2) / 4) ((5 * n + 16) / 14)) ×ˢ range 2
  let f (i : D) : dest := ⟨(k i / 2, i.val % 2), by
    have hs := odd_quotient_slot (mem_inter.mp i.property).1 (hk i).2
    have ho := (hk i).1
    rw [Nat.odd_iff] at ho
    simp only [dest, mem_product, mem_Ico, mem_range]
    omega⟩
  have hsep (i j : D) (he : k i = k j) (hp : i.val % 2 = j.val % 2)
      (hlt : i.val < j.val) : False := by
    have hs := (odd_quotient_slot (mem_inter.mp i.property).1 (hk i).2).1
    have hm := Nat.mul_le_mul_right (k i)
      (show 2 * i.val + 1 + 4 ≤ 2 * j.val + 1 by omega)
    have hi := (hk i).2.1
    have hj := (hk j).2.2
    rw [← he] at hj
    nlinarith
  have hf : Function.Injective f := by
    intro i j he
    have h₁ := congrArg (fun x : dest ↦ x.val.1) he
    have h₂ := congrArg (fun x : dest ↦ x.val.2) he
    change k i / 2 = k j / 2 at h₁
    change i.val % 2 = j.val % 2 at h₂
    have hi := (hk i).1
    have hj := (hk j).1
    rw [Nat.odd_iff] at hi hj
    have he' : k i = k j := by omega
    rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
    · exact (hsep i j he' h₂ hlt).elim
    · exact Subtype.ext hEq
    · exact (hsep j i he'.symm h₂.symm hgt).elim
  have hc := Fintype.card_le_of_injective f hf
  simpa [D, dest, card_product, Nat.card_Ico] using hc

private def slotBound (n : ℕ) : ℤ :=
  (n : ℤ) - (7 * (n : ℤ) + 5) / 10 -
    2 * ((5 * (n : ℤ) + 16) / 14 - ((n : ℤ) + 2) / 4)

private theorem slotBound_ge (n : ℕ) :
    (3 * (n : ℤ)) / 35 - 3 ≤ slotBound n := by
  have hsmall : ∀ i : Fin 140, (3 * (i.val : ℤ)) / 35 - 3 ≤ slotBound i.val := by decide
  let i : Fin 140 := ⟨n % 140, Nat.mod_lt _ (by decide)⟩
  have hi := hsmall i
  have he : (n : ℤ) = 140 * ((n / 140 : ℕ) : ℤ) + (i.val : ℤ) := by
    change (n : ℤ) = 140 * ((n / 140 : ℕ) : ℤ) + ((n % 140 : ℕ) : ℤ)
    omega
  unfold slotBound at hi ⊢
  omega

/-- At least `floor(3*n/35)-3` odd divisors in the upper window miss every odd row. -/
theorem odd_holes_linear_bound (n : ℕ) :
    (3 * (n : ℤ)) / 35 - 3 ≤ ((oddHoles n).card : ℤ) := by
  have hc := odd_divisor_slots (n := n)
  have hs := card_sdiff_add_card_inter (Ico ((7 * n + 5) / 10) n) (oddActive n)
  rw [Nat.card_Ico] at hs
  have hden : (n + 2) / 4 ≤ (5 * n + 16) / 14 := by omega
  have hcut : (7 * n + 5) / 10 ≤ n := by omega
  have hslot := slotBound_ge n
  unfold slotBound at hslot
  change (oddHoles n).card + #((Ico ((7 * n + 5) / 10) n) ∩ oddActive n) = _ at hs
  omega

/-- The arithmetic of missing odd divisors forces a linear lower bound on nullity. -/
theorem truncated_gram_linear_excess_nullity (n : ℕ) (hn : 2 ≤ n) :
    let k := (Module.finrank ℝ (LinearMap.ker (truncatedGram n).mulVecLin) : ℤ)
    let p := (Fintype.card (PrimeRow n) : ℤ)
    (3 * (n : ℤ)) / 35 - 3 ≤ k ∧ 3 * (n : ℤ) - 140 ≤ 35 * k ∧
      (3 * (n : ℤ)) / 35 - 3 - p ≤ k - p := by
  dsimp
  have hsub : oddHoles n ⊆ Ico 1 n \ oddActive n := by
    intro i hi
    have h := mem_sdiff.mp hi
    have h' := mem_Ico.mp h.1
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega, h'.2⟩, h.2⟩
  have hs : oddActive n ⊆ Ico 1 n := fun i hi ↦ mem_Ico.mpr (mem_oddActive.mp hi).1
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset hs, Nat.card_Ico] at hc
  have hk := truncated_gram_odd_rank_bound n
  have hh := odd_holes_linear_bound n
  omega

/-- The full log-GCD matrix, with one feature for each prime power. -/
noncomputable def logGcdMatrix (n : ℕ) : Matrix (V n) (V n) ℝ :=
  fun a b ↦ Real.log (a.val.gcd b.val)

/-- The positive part of the log-GCD kernel witness. -/
def logWitnessA : Finset (V 34) :=
  {⟨1161, by decide⟩, ⟨1166, by decide⟩, ⟨1196, by decide⟩,
    ⟨1197, by decide⟩, ⟨1220, by decide⟩}

/-- The negative part of the log-GCD kernel witness. -/
def logWitnessB : Finset (V 34) :=
  {⟨1159, by decide⟩, ⟨1170, by decide⟩, ⟨1188, by decide⟩,
    ⟨1204, by decide⟩, ⟨1219, by decide⟩}

private def witnessPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 19, 23, 43, 53, 61}

private theorem witnessPrimes_prime {p : ℕ} (hp : p ∈ witnessPrimes) : p.Prime := by
  simp only [witnessPrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
-- The kernel checks all 1225 possible divisors with an explicit prime list.
private theorem logWitness_balance_bounded :
    ∀ d : Fin 1225,
      (logWitnessA.filter (fun a ↦ d.val ∣ a.val)).card =
        (logWitnessB.filter (fun b ↦ d.val ∣ b.val)).card ∨
      1 < (witnessPrimes.filter (fun p ↦ p ∣ d.val)).card := by
  decide +kernel

/-- The two halves of the witness have the same multiplicity at every prime power. -/
theorem full_log_gcd_prime_power_balance_34 {d : ℕ} (hd : IsPrimePow d) :
    (logWitnessA.filter (fun a ↦ d ∣ a.val)).card =
      (logWitnessB.filter (fun b ↦ d ∣ b.val)).card := by
  by_cases h : d < 1225
  · rcases logWitness_balance_bounded ⟨d, h⟩ with hb | hb
    · exact hb
    · obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hb
      obtain ⟨r, j, hr, _, hpow⟩ := (isPrimePow_nat_iff d).mp hd
      have he (v : ℕ) (hv : v ∈ witnessPrimes.filter (fun p ↦ p ∣ d)) : v = r := by
        have hprime := witnessPrimes_prime (mem_filter.mp hv).1
        exact (Nat.prime_dvd_prime_iff_eq hprime hr).mp
          (hprime.dvd_of_dvd_pow (hpow.symm ▸ (mem_filter.mp hv).2))
      exact (hpq ((he p hp).trans (he q hq).symm)).elim
  · have hnot (a : V 34) : ¬d ∣ a.val := by
      intro ha
      have hh := Nat.le_of_dvd (row_pos a) ha
      have hu := (bounds a).2
      norm_num at hu
      omega
    simp [hnot]

private theorem logWitness_gcd_product (a : V 34) :
    ∏ b ∈ logWitnessA, a.val.gcd b.val = ∏ b ∈ logWitnessB, a.val.gcd b.val := by
  have h : ∀ i : Fin 68,
      (∏ b ∈ logWitnessA, (i.val + 1157).gcd b.val) =
        ∏ b ∈ logWitnessB, (i.val + 1157).gcd b.val := by decide
  have ha := bounds a
  norm_num at ha
  have he := h ⟨a.val - 1157, by omega⟩
  change ∏ b ∈ logWitnessA, (a.val - 1157 + 1157).gcd b.val =
    ∏ b ∈ logWitnessB, (a.val - 1157 + 1157).gcd b.val at he
  rwa [Nat.sub_add_cancel (by omega)] at he

/-- The signed witness annihilates the full log-GCD matrix at `n = 34`. -/
theorem full_log_gcd_singular_witness_34 :
    ∃ v : V 34 → ℝ, v ≠ 0 ∧ logGcdMatrix 34 *ᵥ v = 0 := by
  let v : V 34 → ℝ := fun b ↦ (if b ∈ logWitnessA then 1 else 0) -
    (if b ∈ logWitnessB then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · intro h
    let a : V 34 := ⟨1161, by decide⟩
    have ha : a ∈ logWitnessA := by decide
    have hb : a ∉ logWitnessB := by decide
    have he := congrFun h a
    simp [v, ha, hb] at he
  · funext a
    have he := congrArg (fun x : ℕ ↦ Real.log (x : ℝ)) (logWitness_gcd_product a)
    have hn (b : V 34) : (a.val.gcd b.val : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left b.val (row_pos a)).ne'
    simp only [Nat.cast_prod, Real.log_prod (fun b _ ↦ hn b)] at he
    simp only [v, mulVec, dotProduct, mul_sub, sum_sub_distrib, logGcdMatrix, Pi.zero_apply,
      mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
    exact sub_eq_zero.mpr he


/-- The rows in the bucket for a proposed large prime. -/
def bucketRows (n q : ℕ) : Finset (V n) := univ.filter (fun a ↦ q ∣ a.val)

private theorem mem_bucketRows {n q : ℕ} {a : V n} :
    a ∈ bucketRows n q ↔ q ∣ a.val := by simp [bucketRows]

private theorem large_mul_not_dvd {n p q : ℕ} (a : V n) (hp : n < p) (hq : n < q) :
    ¬p * q ∣ a.val := by
  intro hd
  have hh := Nat.le_of_dvd (row_pos a) hd
  have hprod := Nat.mul_le_mul (show n + 1 ≤ p by omega) (show n + 1 ≤ q by omega)
  nlinarith [(bounds a).2]

private theorem large_factor_unique {n p q : ℕ} (a : V n)
    (hp : p.Prime) (hq : q.Prime) (hp' : n < p) (hq' : n < q)
    (ha : p ∣ a.val) (hb : q ∣ a.val) : p = q := by
  by_contra hne
  exact large_mul_not_dvd a hp' hq'
    (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd ha hb)

private theorem bucket_card_le_two {n q : ℕ} (hq : n < q) :
    (bucketRows n q).card ≤ 2 := by
  classical
  have hq₀ : 0 < q := by omega
  let k := n ^ 2 / q
  let f (a : bucketRows n q) := a.val.val / q
  have hf (a : bucketRows n q) : q * f a = a.val.val :=
    Nat.mul_div_cancel' (mem_bucketRows.mp a.property)
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (Subtype.ext ((hf a).symm.trans ((congrArg (q * ·) h).trans (hf b))))
  let dest : Finset ℕ := {k + 1, k + 2}
  have hm (a : bucketRows n q) : f a ∈ dest := by
    have ha := bounds a.val
    have hb := hf a
    have h₁ : k < f a := by
      apply (Nat.div_lt_iff_lt_mul hq₀).2
      simpa [mul_comm, hb] using ha.1
    have h₂ : f a ≤ k + 2 := by
      by_contra! h
      have u := Nat.mul_le_mul_left q (show k + 3 ≤ f a by omega)
      have v : n ^ 2 < q * (k + 1) := by
        have hh : n ^ 2 / q < k + 1 := by omega
        simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hq₀).1 hh
      nlinarith [ha.2]
    simp only [dest, mem_insert, mem_singleton]
    omega
  have hc := Fintype.card_le_of_injective (fun a ↦ (⟨f a, hm a⟩ : dest))
    (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  exact (by simpa using hc : (bucketRows n q).card ≤ dest.card).trans card_le_two

/-- A row has at most one large prime and its square cannot divide the row.
A large prime occurs in at most two rows. -/
theorem large_prime_unique_and_mult_le_two (n : ℕ) :
    (∀ (a : V n) (p q : ℕ), p.Prime → q.Prime → n < p → n < q →
      p ∣ a.val → q ∣ a.val → p = q) ∧
    (∀ (a : V n) (q : ℕ), n < q → ¬ q ^ 2 ∣ a.val) ∧
    (∀ q : ℕ, n < q → (bucketRows n q).card ≤ 2) := by
  exact ⟨fun a _ _ ↦ large_factor_unique a,
    fun a q hq ↦ by simpa [pow_two] using large_mul_not_dvd a hq hq,
    fun _ ↦ bucket_card_le_two⟩

/-- A matching injects a finite set of left vertices into the natural-number labels on the right. -/
def Matchable {α : Type*} (edge : α → ℕ → Prop) (s : Finset α) : Prop :=
  ∃ f : s → ℕ, Function.Injective f ∧ ∀ x : s, edge x.val (f x)

/-- Distinct prime representatives for the elements of a finite set of integers. -/
abbrev PrimeMatching (J : Finset ℕ) := Matchable (fun m p ↦ p.Prime ∧ p ∣ m) J

/-- Cardinalities of matchable subsets of `s`. -/
noncomputable def attainable {α : Type*} (edge : α → ℕ → Prop)
    (s : Finset α) : Finset ℕ := by
  classical
  exact (range (s.card + 1)).filter (fun k ↦ ∃ t ⊆ s, t.card = k ∧ Matchable edge t)

/-- The empty subset witnesses that `attainable` is nonempty. -/
theorem attainable_nonempty {α : Type*} (edge : α → ℕ → Prop) (s : Finset α) :
    (attainable edge s).Nonempty := by
  classical
  refine ⟨0, ?_⟩
  simp only [attainable, mem_filter, mem_range, Nat.zero_lt_succ, true_and]
  exact ⟨∅, empty_subset _, rfl, fun x ↦ (notMem_empty x.val x.property).elim,
    fun x ↦ (notMem_empty x.val x.property).elim,
    fun x ↦ (notMem_empty x.val x.property).elim⟩

/-- Maximum matching size among subsets of the designated finite set of rows. -/
noncomputable def matchingSize {α : Type*} (edge : α → ℕ → Prop) (s : Finset α) : ℕ :=
  (attainable edge s).max' (attainable_nonempty edge s)

/-- Number of rows left unmatched by a maximum matching. -/
noncomputable def hallDeficiency {α : Type*} (edge : α → ℕ → Prop) (s : Finset α) : ℕ :=
  s.card - matchingSize edge s

private theorem matchingSize_attained {α : Type*} (edge : α → ℕ → Prop) (s : Finset α) :
    ∃ t ⊆ s, t.card = matchingSize edge s ∧ Matchable edge t := by
  classical
  have h := (attainable edge s).max'_mem (attainable_nonempty edge s)
  simpa only [attainable, mem_filter, matchingSize] using (mem_filter.mp
    (show matchingSize edge s ∈ attainable edge s from h)).2

private theorem card_le_matchingSize {α : Type*} {edge : α → ℕ → Prop} {s t : Finset α}
    (ht : t ⊆ s) (hm : Matchable edge t) : t.card ≤ matchingSize edge s := by
  classical
  have hmem : t.card ∈ attainable edge s := by
    unfold attainable
    exact mem_filter.mpr ⟨mem_range.mpr (by have := card_le_card ht; omega), t, ht, rfl, hm⟩
  exact le_max' _ _ hmem

private theorem card_le_matchingSize_of_injections {α β : Type*} [Fintype β]
    {edge : α → ℕ → Prop} {s : Finset α} (f : β → α) (g : β → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hs : ∀ x, f x ∈ s) (he : ∀ x, edge (f x) (g x)) :
    Fintype.card β ≤ matchingSize edge s := by
  classical
  let t := univ.image f
  have ht : t ⊆ s := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := mem_image.mp ha
    exact hs b
  have hpre (a : t) : ∃ b, f b = a.val := by
    obtain ⟨b, _, hb⟩ := mem_image.mp a.property
    exact ⟨b, hb⟩
  let pre := fun a : t ↦ (hpre a).choose
  have hpre' (a : t) : f (pre a) = a.val := (hpre a).choose_spec
  have hm : Matchable edge t := by
    refine ⟨g ∘ pre, fun x y h ↦ ?_, fun a ↦ ?_⟩
    · apply Subtype.ext
      rw [← hpre' x, ← hpre' y, hg h]
    · rw [← hpre' a]
      exact he (pre a)
  have h := card_le_matchingSize ht hm
  simpa [t, card_image_of_injective _ hf] using h

/-- The large primes with a nonempty bucket. -/
def largeBuckets (n : ℕ) : Finset ℕ :=
  (Ioc n (n ^ 2 + 2 * n)).filter (fun q ↦ q.Prime ∧ (bucketRows n q).Nonempty)

private theorem largeBucket_spec {n : ℕ} (q : largeBuckets n) :
    n < q.val ∧ q.val.Prime ∧ (bucketRows n q.val).Nonempty := by
  have h := mem_filter.mp q.property
  exact ⟨(mem_Ioc.mp h.1).1, h.2⟩

private theorem mem_largeBuckets {n p : ℕ} {a : V n}
    (hp : p.Prime) (hnp : n < p) (ha : p ∣ a.val) : p ∈ largeBuckets n :=
  mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnp, (Nat.le_of_dvd (row_pos a) ha).trans (bounds a).2⟩,
    hp, ⟨a, mem_bucketRows.mpr ha⟩⟩

/-- A row whose prime factors are all at most `n`. -/
abbrev SmoothRow (n : ℕ) := {a : V n // ∀ q : largeBuckets n, ¬ q.val ∣ a.val}

/-- A large-prime bucket with two members. -/
abbrev DoubletRow (n : ℕ) := {q : largeBuckets n // 2 ≤ (bucketRows n q.val).card}

/-- Left vertices of the contracted prime graph. -/
abbrev CoreRow (n : ℕ) := SmoothRow n ⊕ DoubletRow n

noncomputable instance (n : ℕ) : Fintype (SmoothRow n) := Fintype.ofFinite _

/-- A small prime in the support of a core row. -/
def coreEdge (n : ℕ) (c : CoreRow n) (p : ℕ) : Prop :=
  p.Prime ∧ p ≤ n ∧ match c with
    | .inl a => p ∣ a.val.val
    | .inr q => ∃ a : V n, q.val.val ∣ a.val ∧ p ∣ a.val

/-- A prime divisor of an interval row. -/
def fullEdge (n : ℕ) (a : V n) (p : ℕ) : Prop := p.Prime ∧ p ∣ a.val

/-- Maximum matching size in the contracted graph. -/
noncomputable def coreMatchingSize (n : ℕ) : ℕ := matchingSize (coreEdge n) univ


private theorem bucket_unique {n : ℕ} (a : V n) (p q : largeBuckets n)
    (hp : p.val ∣ a.val) (hq : q.val ∣ a.val) : p = q :=
  Subtype.ext (large_factor_unique a (largeBucket_spec p).2.1 (largeBucket_spec q).2.1
    (largeBucket_spec p).1 (largeBucket_spec q).1 hp hq)

private theorem third_bucket_row_eq {n : ℕ} (q : largeBuckets n) {a b c : V n}
    (ha : q.val ∣ a.val) (hb : q.val ∣ b.val) (hc : q.val ∣ c.val)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  classical
  by_contra hbc
  have hsub : ({a, b, c} : Finset (V n)) ⊆ bucketRows n q.val := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_bucketRows.mpr (by assumption)
  have h := card_le_card hsub
  have hq := bucket_card_le_two (largeBucket_spec q).1
  simp [hab, hac, hbc] at h
  omega

private theorem matching_upper (n : ℕ) :
    matchingSize (fullEdge n) univ ≤ (largeBuckets n).card + coreMatchingSize n := by
  classical
  obtain ⟨s, _, hs, f, hf, he⟩ := matchingSize_attained (fullEdge n) univ
  let HasRow (q : largeBuckets n) := ∃ x : s, q.val ∣ x.val.val
  let pick (q : largeBuckets n) (h : HasRow q) : s :=
    if hq : ∃ x : s, f x = q.val then hq.choose else h.choose
  have hp (q : largeBuckets n) (h : HasRow q) : q.val ∣ (pick q h).val.val := by
    unfold pick
    split
    · rename_i hq
      have hh := (he hq.choose).2
      rw [hq.choose_spec] at hh
      exact hh
    · exact h.choose_spec
  let Reserved (x : s) : Prop := ∃ (q : largeBuckets n) (h : HasRow q), pick q h = x
  let R := {x : s // Reserved x}
  let U := {x : s // ¬ Reserved x}
  let r (x : R) : largeBuckets n := x.property.choose
  have hr : Function.Injective r := by
    intro x y h
    obtain ⟨hx, hx'⟩ := x.property.choose_spec
    obtain ⟨hy, hy'⟩ := y.property.choose_spec
    apply Subtype.ext
    calc
      x.val = pick (r x) hx := hx'.symm
      _ = pick (r y) hy := by congr
      _ = y.val := hy'
  have hsmall (x : U) : f x.val ≤ n := by
    by_contra! h
    have hx := he x.val
    let q : largeBuckets n := ⟨f x.val, mem_largeBuckets hx.1 h hx.2⟩
    have hq : ∃ y : s, f y = q.val := ⟨x.val, rfl⟩
    have hrow : HasRow q := ⟨x.val, hx.2⟩
    apply x.property
    refine ⟨q, hrow, ?_⟩
    rw [show pick q hrow = hq.choose from dite_eq_left hq]
    exact hf hq.choose_spec
  let H (x : U) := ∃ q : largeBuckets n, q.val ∣ x.val.val.val
  have hdouble (x : U) (hx : H x) :
      2 ≤ (bucketRows n hx.choose.val).card := by
    let q := hx.choose
    have hrow : HasRow q := ⟨x.val, hx.choose_spec⟩
    have hne : (pick q hrow).val ≠ x.val.val := by
      intro h
      exact x.property ⟨q, hrow, Subtype.ext h⟩
    exact (one_lt_card.mpr ⟨_, mem_bucketRows.mpr (hp q hrow),
      _, mem_bucketRows.mpr hx.choose_spec, hne⟩)
  let c (x : U) : CoreRow n :=
    if hx : H x then Sum.inr ⟨hx.choose, hdouble x hx⟩
    else Sum.inl ⟨x.val.val, fun q hq ↦ hx ⟨q, hq⟩⟩
  have hc : Function.Injective c := by
    intro x y h
    have hrows : x.val.val = y.val.val := by
      by_cases hx : H x <;> by_cases hy : H y
      · have hxy : hx.choose = hy.choose := by
          simpa only [c, dite_eq_left hx, dite_eq_left hy, Sum.inr.injEq, Subtype.ext_iff] using h
        let q := hx.choose
        have hrow : HasRow q := ⟨x.val, hx.choose_spec⟩
        have hne (z : U) : (pick q hrow).val ≠ z.val.val := by
          intro hz
          exact z.property ⟨q, hrow, Subtype.ext hz⟩
        have hy' := hy.choose_spec
        rw [← hxy] at hy'
        exact third_bucket_row_eq q (hp q hrow) hx.choose_spec hy' (hne x) (hne y)
      · simp [c, hx, hy] at h
      · simp [c, hx, hy] at h
      · simpa only [c, dite_eq_right hx, dite_eq_right hy, Sum.inl.injEq, Subtype.ext_iff] using h
    exact Subtype.ext (Subtype.ext hrows)
  have hce (x : U) : coreEdge n (c x) (f x.val) := by
    refine ⟨(he x.val).1, hsmall x, ?_⟩
    by_cases hx : H x
    · simpa only [c, dite_eq_left hx] using
        (show ∃ a : V n, hx.choose.val ∣ a.val ∧ f x.val ∣ a.val from
          ⟨x.val.val, hx.choose_spec, (he x.val).2⟩)
    · simpa only [c, dite_eq_right hx] using (he x.val).2
  have hb := Fintype.card_le_of_injective r hr
  have hu := card_le_matchingSize_of_injections c (f ∘ Subtype.val) hc
    (hf.comp Subtype.val_injective) (fun _ ↦ mem_univ _) hce
  change Fintype.card U ≤ coreMatchingSize n at hu
  have hsplit : Fintype.card R + Fintype.card U = s.card := by
    simpa only [Fintype.card_sum, Fintype.card_coe] using
      Fintype.card_congr (Equiv.sumCompl Reserved)
  simp only [Fintype.card_coe] at hb
  omega

private def CoreRepresentative {n : ℕ} (c : CoreRow n) (a : V n) : Prop :=
  match c with
  | .inl row => a = row.val
  | .inr q => q.val.val ∣ a.val

private theorem representative_eq_of_bucket {n : ℕ} (q : largeBuckets n)
    {c d : CoreRow n} {a b : V n}
    (hc : CoreRepresentative c a) (hd : CoreRepresentative d b)
    (ha : q.val ∣ a.val) (hb : q.val ∣ b.val) : c = d := by
  cases c with
  | inl c =>
    change a = c.val at hc
    exact (c.property q (hc ▸ ha)).elim
  | inr c =>
    cases d with
    | inl d =>
      change b = d.val at hd
      exact (d.property q (hd ▸ hb)).elim
    | inr d =>
      exact congrArg Sum.inr (Subtype.ext
        ((bucket_unique a c.val q hc ha).trans (bucket_unique b d.val q hd hb).symm))

private theorem representative_injective {n : ℕ} {c d : CoreRow n} {a : V n}
    (hc : CoreRepresentative c a) (hd : CoreRepresentative d a) : c = d := by
  cases c with
  | inl c =>
    cases d with
    | inl d => exact congrArg Sum.inl (Subtype.ext (hc.symm.trans hd))
    | inr d =>
      change a = c.val at hc
      exact (c.property d.val (hc ▸ hd)).elim
  | inr c =>
    exact representative_eq_of_bucket c.val hc hd hc hc

private theorem matching_lower (n : ℕ) :
    (largeBuckets n).card + coreMatchingSize n ≤ matchingSize (fullEdge n) univ := by
  classical
  obtain ⟨s, _, hs, f, hf, he⟩ := matchingSize_attained (coreEdge n) univ
  have hrep (x : s) : ∃ a : V n, CoreRepresentative x.val a ∧ f x ∣ a.val := by
    have hx := (he x).2.2
    cases hc : x.val with
    | inl a => exact ⟨a.val, rfl, by simpa [hc] using hx⟩
    | inr q =>
      rw [hc] at hx
      obtain ⟨a, ha, hp⟩ := hx
      exact ⟨a, by simpa [hc, CoreRepresentative] using ha, hp⟩
  let a (x : s) := (hrep x).choose
  have ha (x : s) : CoreRepresentative x.val (a x) ∧ f x ∣ (a x).val :=
    (hrep x).choose_spec
  have hreserve (q : largeBuckets n) :
      ∃ b : V n, q.val ∣ b.val ∧ ∀ x : s, b ≠ a x := by
    by_cases h : ∃ x : s, q.val ∣ (a x).val
    · obtain ⟨x, hx⟩ := h
      have hcert : 2 ≤ (bucketRows n q.val).card := by
        have hr := (ha x).1
        cases hc : x.val with
        | inl c =>
          rw [hc] at hr
          change a x = c.val at hr
          exact (c.property q (hr ▸ hx)).elim
        | inr d =>
          rw [hc] at hr
          exact (bucket_unique (a x) d.val q hr hx) ▸ d.property
      obtain ⟨b, hb, hne⟩ := exists_mem_ne hcert (a x)
      refine ⟨b, mem_bucketRows.mp hb, fun y hy ↦ ?_⟩
      have hxy := representative_eq_of_bucket q (ha x).1 (ha y).1 hx
        (hy ▸ mem_bucketRows.mp hb)
      exact hne (hy.trans (congrArg a (Subtype.ext hxy)).symm)
    · obtain ⟨b, hb⟩ := (largeBucket_spec q).2.2
      exact ⟨b, mem_bucketRows.mp hb, fun x heq ↦ h ⟨x, heq ▸ mem_bucketRows.mp hb⟩⟩
  let b (q : largeBuckets n) := (hreserve q).choose
  have hb (q : largeBuckets n) : q.val ∣ (b q).val ∧ ∀ x : s, b q ≠ a x :=
    (hreserve q).choose_spec
  let left : largeBuckets n ⊕ s → V n := Sum.elim b a
  let right : largeBuckets n ⊕ s → ℕ := Sum.elim Subtype.val f
  have hleft : Function.Injective left := by
    intro x y heq
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have hby := (hb y).1
        rw [← (show b x = b y from heq)] at hby
        exact congrArg Sum.inl (bucket_unique (b x) x y (hb x).1 hby)
      | inr y => exact ((hb x).2 y heq).elim
    | inr x =>
      cases y with
      | inl y => exact ((hb y).2 x heq.symm).elim
      | inr y =>
        have he' : a x = a y := heq
        exact congrArg Sum.inr (Subtype.ext
          (representative_injective (ha x).1 (he'.symm ▸ (ha y).1)))
  have hright : Function.Injective right := by
    intro x y heq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext heq)
      | inr y =>
        have hx := (largeBucket_spec x).1
        have hy := (he y).2.1
        change x.val = f y at heq
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hx := (he x).2.1
        have hy := (largeBucket_spec y).1
        change f x = y.val at heq
        omega
      | inr y => exact congrArg Sum.inr (hf heq)
  have hmatch (x : largeBuckets n ⊕ s) : fullEdge n (left x) (right x) := by
    cases x with
    | inl q => exact ⟨(largeBucket_spec q).2.1, (hb q).1⟩
    | inr x => exact ⟨(he x).1, (ha x).2⟩
  have hm := card_le_matchingSize_of_injections left right hleft hright
    (fun _ ↦ mem_univ _) hmatch
  simpa [hs, coreMatchingSize] using hm


private theorem bucket_partition_card (n : ℕ) :
    Fintype.card (V n) = (largeBuckets n).card +
      (Fintype.card (SmoothRow n) + Fintype.card (DoubletRow n)) := by
  classical
  let X := SmoothRow n ⊕ (Σ q : largeBuckets n, bucketRows n q.val)
  let f : X → V n := Sum.elim Subtype.val (fun x ↦ x.2.val)
  have hinj : Function.Injective f := by
    intro x y heq
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext heq)
      | inr y =>
        have hd := mem_bucketRows.mp y.2.property
        change x.val = y.2.val at heq
        rw [← heq] at hd
        exact (x.property y.1 hd).elim
    | inr x =>
      cases y with
      | inl y =>
        have hd := mem_bucketRows.mp x.2.property
        change x.2.val = y.val at heq
        rw [heq] at hd
        exact (y.property x.1 hd).elim
      | inr y =>
        rcases x with ⟨p, a⟩
        rcases y with ⟨q, b⟩
        have h₁ := mem_bucketRows.mp a.property
        have h₂ := mem_bucketRows.mp b.property
        change a.val = b.val at heq
        rw [← heq] at h₂
        have hpq := bucket_unique a.val p q h₁ h₂
        subst q
        have hab : a = b := Subtype.ext heq
        subst b
        rfl
  have hsurj : Function.Surjective f := by
    intro a
    by_cases h : ∃ q : largeBuckets n, q.val ∣ a.val
    · obtain ⟨q, hq⟩ := h
      exact ⟨.inr ⟨q, a, mem_bucketRows.mpr hq⟩, rfl⟩
    · exact ⟨.inl ⟨a, fun q hq ↦ h ⟨q, hq⟩⟩, rfl⟩
  have he := (Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
  have he' (q : largeBuckets n) : (bucketRows n q.val).card =
      1 + if 2 ≤ (bucketRows n q.val).card then 1 else 0 := by
    have hl := (largeBucket_spec q).2.2.card_pos
    have hu := bucket_card_le_two (largeBucket_spec q).1
    split <;> omega
  change Fintype.card (V n) = Fintype.card (SmoothRow n ⊕
    (Σ q : largeBuckets n, bucketRows n q.val)) at he
  rw [Fintype.card_sum, Fintype.card_sigma] at he
  simp only [Fintype.card_coe] at he
  rw [Finset.sum_congr rfl (fun q _ ↦ he' q)] at he
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_univ, sum_boole] at he
  have hc : Fintype.card (DoubletRow n) = #{q : largeBuckets n |
      2 ≤ (bucketRows n q.val).card} := Fintype.card_subtype _
  rw [hc]
  simpa only [Fintype.card_coe, Nat.cast_id, add_left_comm, add_assoc] using he

/-- Each nonempty large-prime bucket contributes one match before contraction.
The remaining deficiency is the number of core rows minus their maximum matching size. -/
theorem grimm_hall_core_contraction (n : ℕ) :
    matchingSize (fullEdge n) univ = (largeBuckets n).card + coreMatchingSize n ∧
      hallDeficiency (fullEdge n) univ =
        Fintype.card (SmoothRow n) + Fintype.card (DoubletRow n) - coreMatchingSize n := by
  have hm := le_antisymm (matching_upper n) (matching_lower n)
  refine ⟨hm, ?_⟩
  rw [hallDeficiency, hm, card_univ, bucket_partition_card]
  omega

/-- Each deficient subinterval in a disjoint packing must contain a distinct prime,
assuming Grimm's conjecture for composite subintervals of this interval. -/
theorem grimm_deficient_packing_lower_bound (n : ℕ) (packing : Finset (Finset ℕ))
    (hGrimm : ∀ J : Finset ℕ, J ⊆ Ioc (n ^ 2) (n ^ 2 + 2 * n) →
      (∃ lo hi, J = Icc lo hi) → (∀ m ∈ J, ¬m.Prime) → PrimeMatching J)
    (hpack : ∀ J ∈ packing, J ⊆ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧
      (∃ lo hi, J = Icc lo hi) ∧ 0 < hallDeficiency (fun m p ↦ p.Prime ∧ p ∣ m) J)
    (hdisj : ∀ J ∈ packing, ∀ K ∈ packing, J ≠ K → Disjoint J K) :
    packing.card ≤ #((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime) := by
  classical
  have hprime (J : packing) : ∃ p ∈ J.val, p.Prime := by
    by_contra! h
    obtain ⟨hs, hi, hd⟩ := hpack _ J.property
    have hm := card_le_matchingSize (subset_refl J.val) (hGrimm _ hs hi h)
    unfold hallDeficiency at hd
    omega
  let P := (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime
  let f (J : packing) : P := ⟨(hprime J).choose,
    mem_filter.mpr ⟨(hpack _ J.property).1 (hprime J).choose_spec.1,
      (hprime J).choose_spec.2⟩⟩
  have hf : Function.Injective f := by
    intro J K h
    by_contra hne
    have hd := hdisj _ J.property _ K.property (fun e ↦ hne (Subtype.ext e))
    have hh := congrArg Subtype.val h
    change (hprime J).choose = (hprime K).choose at hh
    exact disjoint_left.mp hd (hprime J).choose_spec.1 (hh.symm ▸
      (hprime K).choose_spec.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

private theorem multiples_2011 (a : V 2856) (ha : 2011 ∣ a.val) :
    a.val = 8158627 ∨ a.val = 8160638 := by
  obtain ⟨k, hk⟩ := ha
  have hb := bounds a
  norm_num at hb
  omega

private theorem multiples_2029 (a : V 2856) (ha : 2029 ∣ a.val) :
    a.val = 8158609 ∨ a.val = 8160638 := by
  obtain ⟨k, hk⟩ := ha
  have hb := bounds a
  norm_num at hb
  omega

private theorem multiples_4057 (a : V 2856) (ha : 4057 ∣ a.val) :
    a.val = 8158627 := by
  obtain ⟨k, hk⟩ := ha
  have hb := bounds a
  norm_num at hb
  omega

private theorem multiples_4021 (a : V 2856) (ha : 4021 ∣ a.val) :
    a.val = 8158609 := by
  obtain ⟨k, hk⟩ := ha
  have hb := bounds a
  norm_num at hb
  omega

/-- The smooth row shared by 2011 and 2029. -/
def saturationCenter : V 2856 := ⟨8160638, mem_Ioc.mpr (by norm_num)⟩
/-- The singleton-bucket multiple of 2011. -/
def saturationOther₁ : V 2856 := ⟨8158627, mem_Ioc.mpr (by norm_num)⟩
/-- The singleton-bucket multiple of 2029. -/
def saturationOther₂ : V 2856 := ⟨8158609, mem_Ioc.mpr (by norm_num)⟩

private theorem saturation_bucket₁ : bucketRows 2856 4057 = {saturationOther₁} := by
  ext a
  rw [mem_bucketRows, mem_singleton]
  exact ⟨fun h ↦ Subtype.ext (multiples_4057 a h), fun h ↦ h.symm ▸ (by decide :
    4057 ∣ saturationOther₁.val)⟩

private theorem saturation_bucket₂ : bucketRows 2856 4021 = {saturationOther₂} := by
  ext a
  rw [mem_bucketRows, mem_singleton]
  exact ⟨fun h ↦ Subtype.ext (multiples_4021 a h), fun h ↦ h.symm ▸ (by decide :
    4021 ∣ saturationOther₂.val)⟩

/-- The smooth witness row at `n = 2856` has no prime divisor above `2856`. -/
theorem saturation_center_smooth (q : largeBuckets 2856) :
    ¬ q.val ∣ saturationCenter.val := by
  intro hd
  change q.val ∣ 2 * (2011 * 2029) at hd
  have hp := (largeBucket_spec q).2.1
  have hq := (largeBucket_spec q).1
  rcases hp.dvd_mul.mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    omega
  · rcases hp.dvd_mul.mp h with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2011)).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2029)).mp h
      omega

/-- The core vertex belonging to the smooth witness row. -/
def saturationCore : CoreRow 2856 := Sum.inl
  ⟨saturationCenter, saturation_center_smooth⟩

private theorem saturation_unique_core_neighbor (p : ℕ) (hp : p = 2011 ∨ p = 2029)
    (c : CoreRow 2856) : coreEdge 2856 c p ↔ c = saturationCore := by
  have h4057 : 4057 ∈ largeBuckets 2856 := mem_largeBuckets (a := saturationOther₁)
    (by norm_num) (by decide) (by decide)
  have h4021 : 4021 ∈ largeBuckets 2856 := mem_largeBuckets (a := saturationOther₂)
    (by norm_num) (by decide) (by decide)
  constructor
  · intro he
    have hex : ∃ a : V 2856, CoreRepresentative c a ∧ p ∣ a.val := by
      cases c with
      | inl a => exact ⟨a.val, rfl, he.2.2⟩
      | inr q =>
        obtain ⟨a, hq, ha⟩ := he.2.2
        exact ⟨a, hq, ha⟩
    obtain ⟨a, hrep, ha⟩ := hex
    have hno (q : largeBuckets 2856) (hq : (bucketRows 2856 q.val).card = 1)
        (hd : q.val ∣ a.val) : False := by
      cases c with
      | inl c =>
        change a = c.val at hrep
        exact c.property q (hrep ▸ hd)
      | inr c =>
        have h : c.val = q := bucket_unique a c.val q hrep hd
        have hc := c.property
        rw [h, hq] at hc
        omega
    have hrow : a = saturationCenter := by
      rcases hp with rfl | rfl
      · rcases multiples_2011 a ha with h | h
        · have hd : 4057 ∣ a.val := by rw [h]; decide
          exact (hno ⟨4057, h4057⟩ (by simp [saturation_bucket₁]) hd).elim
        · exact Subtype.ext h
      · rcases multiples_2029 a ha with h | h
        · have hd : 4021 ∣ a.val := by rw [h]; decide
          exact (hno ⟨4021, h4021⟩ (by simp [saturation_bucket₂]) hd).elim
        · exact Subtype.ext h
    exact representative_injective hrep (show CoreRepresentative saturationCore a from hrow)
  · rintro rfl
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide, by change 2011 ∣ 8160638; decide⟩
    · exact ⟨by norm_num, by decide, by change 2029 ∣ 8160638; decide⟩

/-- At `n = 2856`, the primes 2011 and 2029 share one core neighbor.
The other multiples are in distinct singleton buckets, so one small prime is unmatched. -/
theorem small_prime_saturation_counterexample_2856 :
    bucketRows 2856 4057 = {saturationOther₁} ∧
    bucketRows 2856 4021 = {saturationOther₂} ∧
    (∀ p : ℕ, p = 2011 ∨ p = 2029 →
      ∀ c : CoreRow 2856, coreEdge 2856 c p ↔ c = saturationCore) ∧
    coreMatchingSize 2856 + 1 ≤ #((Icc 2 2856).filter Nat.Prime) := by
  classical
  refine ⟨saturation_bucket₁, saturation_bucket₂, saturation_unique_core_neighbor, ?_⟩
  obtain ⟨s, _, hs, f, hf, he⟩ := matchingSize_attained (coreEdge 2856) univ
  let P := (Icc 2 2856).filter Nat.Prime
  let used := (univ : Finset s).image f
  have hsub : used ⊆ P := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(he c).1.two_le, (he c).2.1⟩, (he c).1⟩
  have hstrict : used ⊂ P := by
    refine ssubset_of_subset_of_ne hsub (fun h ↦ ?_)
    have hp : 2011 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr (by norm_num), by norm_num⟩
    have hq : 2029 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr (by norm_num), by norm_num⟩
    obtain ⟨a, _, ha⟩ := mem_image.mp (h.symm ▸ hp)
    obtain ⟨b, _, hb⟩ := mem_image.mp (h.symm ▸ hq)
    have h₁ := (saturation_unique_core_neighbor (f a) (Or.inl ha) a.val).mp (he a)
    have h₂ := (saturation_unique_core_neighbor (f b) (Or.inr hb) b.val).mp (he b)
    have hab : a = b := Subtype.ext (h₁.trans h₂.symm)
    rw [hab, hb] at ha
    omega
  have h := card_lt_card hstrict
  rw [show used.card = s.card by simp [used, card_image_of_injective _ hf], hs] at h
  exact h

end LegendreConjecture.GcdSpectralHall
