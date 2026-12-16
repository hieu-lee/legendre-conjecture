module

public import LegendreConjecture.Erdos385Tensor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-! # Geometric price of a shared prime label in the divisor test

Keep each row index at the second site along with a possible obstruction.
The calculation works over every field, including every finite characteristic.
-/

@[expose] public section
noncomputable section

namespace LegendreConjecture.Erdos385

open Finset OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable (K : Type) [Field K]

open scoped Classical in
/-- A bipartite incidence matrix with the row label retained at the other site. -/
def labelledIncidence {I J : Type} (R : I → J → Prop) : Matrix I (I × J) K :=
  Matrix.of fun i z => if i = z.1 ∧ R i z.2 then 1 else 0

open scoped Classical in
/-- Row labels with at least one record. -/
def recordedRows {I J : Type} [Fintype I] (R : I → J → Prop) : Finset I :=
  univ.filter fun i => ∃ j, R i j

private theorem mem_recordedRows {I J : Type} [Fintype I] {R : I → J → Prop} {i : I} :
    i ∈ recordedRows R ↔ ∃ j, R i j := by
  classical
  simp [recordedRows]

/-- Selecting one column per supported row gives an identity minor. -/
theorem labelledIncidence_rank {I J : Type} [Fintype I] [Fintype J] (R : I → J → Prop) :
    (labelledIncidence K R).rank = (recordedRows R).card := by
  classical
  let S := recordedRows R
  apply le_antisymm
  · apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have h : ¬∃ j, R i j := mt mem_recordedRows.mpr hi
    funext z
    simp [Matrix.row, labelledIncidence, not_exists.mp h]
  · have hs : ∀ i : S, ∃ j, R i.1 j := fun i => mem_recordedRows.mp i.2
    choose f hf using hs
    let col (i : S) : I × J := (i.1, f i)
    have hid : (labelledIncidence K R).submatrix (fun i : S => i.val) col = 1 := by
      ext i j
      by_cases he : i = j
      · subst i
        simp [labelledIncidence, col, hf]
      · have hne : i.val ≠ j.val := fun h => he (Subtype.ext h)
        simp [labelledIncidence, col, he, hne]
    have h := Matrix.rank_submatrix_le (labelledIncidence K R) (fun i : S => i.val) col
    rwa [hid, Matrix.rank_one, Fintype.card_coe] at h

/-- The label zero keeps the obstruction matrix nonzero, including at small `n`. -/
abbrev WindowLabel (n : ℕ) := Fin ((n - 1).sqrt + 1)

/-- At an ineligible label, record zero. For an eligible prime `p`, record
every divisor of its quotient strictly between one and `p`. -/
def obstructionRecord (n h : ℕ) (i j : WindowLabel n) : Prop :=
  if i.val.Prime ∧ 0 < n % i.val ∧ h + n % i.val < i.val then
    2 ≤ j.val ∧ j.val < i.val ∧ quotientTensor n h i.val j.val 1 = 1
  else j.val = 0

theorem obstructionRecord_exists_iff (n h : ℕ) (i : WindowLabel n) :
    (∃ j, obstructionRecord n h i j) ↔
      ¬ (i.val.Prime ∧ 0 < n % i.val ∧ h + n % i.val < i.val ∧
        i.val ≤ (n / i.val).minFac) := by
  by_cases hi : i.val.Prime ∧ 0 < n % i.val ∧ h + n % i.val < i.val
  · have hiL : i.val ≤ (n - 1).sqrt := Nat.lt_succ_iff.mp i.isLt
    have hiq : i.val ≤ n / i.val :=
      (Nat.le_div_iff_mul_le hi.1.pos).mpr ((Nat.le_sqrt.mp hiL).trans (Nat.sub_le _ _))
    simp only [obstructionRecord, hi, ite_true, quotientTensor,
      true_and, mul_one, ite_eq_left_iff, zero_ne_one, imp_false, not_not, not_le]
    constructor
    · rintro ⟨j, hj, hji, hd⟩
      exact (Nat.minFac_le_of_dvd hj hd).trans_lt hji
    · intro hlt
      have hq := Nat.minFac_prime (show n / i.val ≠ 1 by have := hi.1.two_le; omega)
      exact ⟨⟨_, hlt.trans i.isLt⟩, hq.two_le, hlt, Nat.minFac_dvd _⟩
  · exact iff_of_true ⟨0, by simp [obstructionRecord, hi]⟩
      (fun h => hi ⟨h.1, h.2.1, h.2.2.1⟩)

/-- Row rank deficit of the obstruction matrix counts successful primes, over every field. -/
theorem obstruction_rank_add_count (n h : ℕ) :
    ((labelledIncidence K (obstructionRecord n h)).rank : ℤ) + tensorCount n h =
      ↑((n - 1).sqrt + 1 : ℕ) := by
  classical
  let W := fun i : WindowLabel n => i.val.Prime ∧ 0 < n % i.val ∧
    h + n % i.val < i.val ∧ i.val ≤ (n / i.val).minFac
  have he : tensorCount n h = ((univ.filter W).card : ℤ) := by
    rw [tensorCount_eq]
    congr 1
    symm
    apply card_bij (fun i _ => i.val)
    · intro i hi
      obtain ⟨hp, hv⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp i.isLt, hp⟩, hv⟩
    · exact fun _ _ _ _ h => Fin.ext h
    · intro p hp
      obtain ⟨hp, hv⟩ := mem_filter.mp hp
      obtain ⟨hpL, hpr⟩ := Nat.mem_primesLE.mp hp
      exact ⟨⟨p, Nat.lt_succ_iff.mpr hpL⟩, mem_filter.mpr ⟨mem_univ _, hpr, hv⟩, rfl⟩
  have hs : recordedRows (obstructionRecord n h) =
      univ.filter fun i => ¬W i := by
    ext i
    simp [mem_recordedRows, obstructionRecord_exists_iff, W]
  rw [labelledIncidence_rank, hs, he, add_comm, ← Nat.cast_add,
    card_filter_add_card_filter_not, card_fin]

theorem obstruction_rank_pos (n h : ℕ) :
    0 < (labelledIncidence K (obstructionRecord n h)).rank := by
  classical
  rw [labelledIncidence_rank, card_pos]
  exact ⟨0, mem_recordedRows.mpr ⟨0, by simp [obstructionRecord]⟩⟩

variable {K}

/-- The same identity minor works at every finite place. In the reverse
direction each site copies its label and applies a zero-one mask. Thus this
incidence construction loses no price locally, even for a nontrivial valuation. -/
theorem labelledIncidence_price {I J : Type} [Fintype I] [Fintype J] {v : AbsoluteValue K ℝ}
    (P : PlanePrice v) (a b : Plane) (R : I → J → Prop) (hne : (recordedRows R).Nonempty) :
    P.val ((Layout.atom a I).prod (Layout.atom b (I × J)))
      (fun z => labelledIncidence K R z.1 z.2) =
        ↑(dist a b * Real.log (labelledIncidence K R).rank) := by
  classical
  let S := recordedRows R
  have : Nonempty S := hne.to_subtype
  have hw := P.val_wire a b S
  rw [Flat.Cap.width_pair] at hw
  rw [labelledIncidence_rank, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← hw]
  apply le_antisymm
  · let f (i : I) : S := if hi : i ∈ S then ⟨i, hi⟩ else Classical.choice inferInstance
    let left (z : I × I × J) : K := if z.1 ∈ S then 1 else 0
    let right (z : I × I × J) : K := if R z.2.1 z.2.2 then 1 else 0
    refine P.val_le_of_pull_mul (f := fun z => (f z.1, f z.2.1)) (g := left * right) ?_
      (Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_)) ?_ ?_
    · intro s x y h
      exact ⟨fun e => congrArg f (h.1 e), fun e => congrArg f (congrArg Prod.fst (h.2 e))⟩
    · intro x y h
      simp only [left, h.1 rfl]
    · intro x y h
      simp only [right, h.2 rfl]
    · intro z
      simp only [Pi.mul_apply, left, right]
      split_ifs <;> simp
    · rintro ⟨i, j, k⟩
      by_cases hj : R j k
      · have hj' : j ∈ S := mem_recordedRows.mpr ⟨k, hj⟩
        by_cases hi : i ∈ S
        · by_cases he : i = j
          · subst i
            simp [labelledIncidence, wire, left, right, hj, hj']
          · have hne' : f i ≠ f j := by
              intro heq
              exact he (by simpa [f, hi, hj'] using congrArg Subtype.val heq)
            simp [labelledIncidence, wire, hne', he]
        · have he : i ≠ j := fun h => hi (h.symm ▸ hj')
          simp [labelledIncidence, left, hi, he]
      · by_cases he : i = j
        · subst i
          simp [labelledIncidence, right, hj]
        · simp [labelledIncidence, right, hj, he]
  · have hs : ∀ i : S, ∃ j, R i.1 j := fun i => mem_recordedRows.mp i.2
    choose f hf using hs
    refine P.val_le_of_pull (f := fun z : S × S => (z.1.val, z.2.val, f z.2)) ?_ ?_
    · intro s x y h
      exact ⟨fun e => congrArg Subtype.val (h.1 e),
        fun e => congrArg (fun i : S => (i.val, f i)) (h.2 e)⟩
    · rintro ⟨i, j⟩
      by_cases he : i = j
      · subst i
        simp [wire, labelledIncidence, hf]
      · have hne' : i.val ≠ j.val := fun h => he (Subtype.ext h)
        simp [wire, labelledIncidence, he, hne']

/-- A strict decrease from the price of an intact shared label is exactly a
strict overshoot. The price is the one from the OpenAI arithmetic tensor library. -/
theorem gain_iff_price_drop {v : AbsoluteValue K ℝ} (P : PlanePrice v)
    {a b : Plane} (hab : a ≠ b) (n h : ℕ) :
    n + h < F n ↔
      P.real ((Layout.atom a (WindowLabel n)).prod
        (Layout.atom b (WindowLabel n × WindowLabel n)))
        (fun z => labelledIncidence K (obstructionRecord n h) z.1 z.2) <
        dist a b * Real.log (↑((n - 1).sqrt + 1 : ℕ)) := by
  have hne : (recordedRows (obstructionRecord n h)).Nonempty := by
    rw [← card_pos, ← labelledIncidence_rank K]
    exact obstruction_rank_pos K n h
  rw [FlexPrice.real, labelledIncidence_price P a b _ hne, WithBot.unbotD_coe,
    mul_lt_mul_iff_right₀ (dist_pos.mpr hab), Real.log_lt_log_iff
      (Nat.cast_pos.mpr (obstruction_rank_pos K n h)) (Nat.cast_pos.mpr (Nat.succ_pos _)),
    Nat.cast_lt, gain_iff_tensorCount_pos]
  have := obstruction_rank_add_count K n h
  omega


/-- Arbitrary integer weights on the second copy of a label reduce to the
same diagonal at every nonarchimedean place. The restriction maps use
integer quotients and Bézout coefficients and require no direct sum law. -/
theorem weightedLabel_price_gcd {S I J : Type} [Finite I] [Fintype J] [DecidableEq I]
    {v : AbsoluteValue K ℝ} (P : FlexPrice S v) (a b : S) (w : I → J → ℤ) :
    P.val ((Layout.atom a I).prod (Layout.atom b (I × J)))
        (fun z => if z.1 = z.2.1 then (w z.1 z.2.2 : K) else 0) =
      P.val ((Layout.atom a I).prod (Layout.atom b I))
        (fun z => if z.1 = z.2 then (↑(univ.gcd (w z.1) : ℤ) : K) else 0) := by
  have hv : ∀ c : ℤ, v (c : K) ≤ 1 :=
    fun _ => P.ultra.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  apply le_antisymm
  · have hd : ∀ i j, ∃ d : ℤ, w i j = univ.gcd (w i) * d :=
      fun i j => Finset.gcd_dvd (f := w i) (mem_univ j)
    choose d hd using hd
    refine P.val_le_of_pull_mul (f := fun z => (z.1, z.2.1))
      (g := fun z => (d z.2.1 z.2.2 : K)) ?_ (Layout.At.pure (s := b) ?_) (fun _ => hv _) ?_
    · intro s x y h
      exact ⟨h.1, fun e => congrArg Prod.fst (h.2 e)⟩
    · intro x y h
      simp only [h.2 rfl]
    · rintro ⟨i, j, k⟩
      by_cases he : i = j
      · subst j
        simp only [ite_true, ← Int.cast_mul, hd i k]
      · simp [he]
  · choose c hc using fun i => Finset.gcd_eq_sum_mul univ (w i)
    refine P.val_le_of_pull_contract (Layout.atom b J)
      (fun z => (z.1.1, z.1.2, z.2)) (fun z => (c z.1.2 z.2 : K))
      ?_ (Layout.At.pure (s := b) ?_) (fun _ => hv _) ?_
    · intro s x y h
      exact ⟨h.1.1, fun e => Prod.ext (h.1.2 e) (h.2 e)⟩
    · intro x y h
      simp only [h.1.2 rfl, h.2 rfl]
    · rintro ⟨i, j⟩
      by_cases he : i = j
      · subst j
        simp [hc i]
      · simp [he]

/-- Move a deterministic record to an independent third site. Shared labels
with the same record form a two-site diagonal. The three-site direct sum law
combines their prices, including empty fibers and zero coefficients. -/
theorem thirdSite_price {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {v : AbsoluteValue K ℝ} (P : PlanePrice v) (a b c : Plane) (f : I → J) (w : I → K) :
    P.val ((Layout.wire a b I).prod (Layout.atom c J))
        (fun z => if z.1.1 = z.1.2 ∧ f z.1.1 = z.2 then w z.1.1 else 0) =
      soft (Flat.width {a, b, c}) (fun j : J =>
        soft (dist a b) (fun i : {i // f i = j} => logBot (v (w i.val)))) := by
  classical
  let D (j : J) (x : I × I) := if x.1 = x.2 ∧ f x.1 = j then w x.1 else 0
  have hd (j : J) : D j = ∑ i : {i // f i = j},
      w i.val • (fun x : I × I => if x = (i.val, i.val) then (1 : K) else 0) := by
    funext x
    rw [Finset.sum_apply]
    by_cases h : x.1 = x.2 ∧ f x.1 = j
    · let u : {i // f i = j} := ⟨x.1, h.2⟩
      rw [Fintype.sum_eq_single u]
      · have he : x = (u.val, u.val) := Prod.ext rfl h.1.symm
        simp only [Pi.smul_apply, ite_eq_left he, smul_eq_mul, mul_one]
        exact ite_eq_left h
      · intro i hi
        have hn : x.1 ≠ i.val := fun e => hi (Subtype.ext e.symm)
        simp [Prod.ext_iff, hn]
    · rw [sum_eq_zero]
      · simp [D, h]
      · intro i _
        have hn : x ≠ (i.val, i.val) := by
          rintro rfl
          exact h ⟨rfl, i.property⟩
        simp [hn]
  have hprice (j : J) : P.val (Layout.wire a b I) (D j) =
      soft (dist a b) (fun i : {i // f i = j} => logBot (v (w i.val))) := by
    rw [hd, P.direct (s := {a, b}) (by simp) (by
      exact (Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp)) ((Layout.supp_atom _ _).trans (by simp))))]
    · simp only [P.val_smul, P.val_delta, add_zero, Flat.Cap.width_pair]
    · intro d hmem i k x y hr hx hy
      have ex : x = (i.val, i.val) := by by_contra hn; simp [hn] at hx
      have ey : y = (k.val, k.val) := by by_contra hn; simp [hn] at hy
      subst x y
      apply Subtype.ext
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.elim hr.1 hr.2
  have he : (fun z : (I × I) × J =>
      if z.1.1 = z.1.2 ∧ f z.1.1 = z.2 then w z.1.1 else 0) =
      ∑ j : J, tmul (D j) (fun k => if k = j then (1 : K) else 0) := by
    funext z
    simp [tmul, D]
  rw [he, P.direct (s := {a, b, c}) (by simp) (by
    exact (Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp)) ((Layout.supp_atom _ _).trans (by simp))))
      ((Layout.supp_atom _ _).trans (by simp))))]
  · simp only [P.val_tmul, P.val_delta, add_zero, hprice]
  · intro d hmem j k x y hr hx hy
    have ex : x.1.1 = x.1.2 ∧ f x.1.1 = j := by by_contra hn; simp [tmul, D, hn] at hx
    have ey : y.1.1 = y.1.2 ∧ f y.1.1 = k := by by_contra hn; simp [tmul, D, hn] at hy
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact ex.2.symm.trans ((congrArg f (hr.1.1 h)).trans ey.2)
    · exact ex.2.symm.trans ((congrArg f (ex.1.trans ((hr.1.2 h).trans ey.1.symm))).trans ey.2)
    · have hx' : x.2 = j := by by_contra hn; simp [tmul, hn] at hx
      have hy' : y.2 = k := by by_contra hn; simp [tmul, hn] at hy
      exact hx'.symm.trans ((hr.2 h).trans hy')

section Loss

variable {I V : Type} [Fintype I] [Nonempty I] {d : ℝ}

/-- Direct sum price on the nonzero summands, which have real prices. -/
def sumPrice (d : ℝ) (x : I → ℝ) : ℝ :=
  (soft d (fun i => (x i : WithBot ℝ))).unbotD 0

private theorem coe_sumPrice (d : ℝ) (x : I → ℝ) :
    soft d (fun i => (x i : WithBot ℝ)) = ↑(sumPrice d x) := by
  have hn : soft d (fun i => (x i : WithBot ℝ)) ≠ ⊥ := by simp
  unfold sumPrice
  cases h : soft d (fun i => (x i : WithBot ℝ))
  · exact (hn h).elim
  · rfl

private theorem normalized_mass (hd : 0 < d) (x : I → ℝ) :
    ∑ i, Real.exp ((x i - sumPrice d x) / d) = 1 := by
  have hs := coe_sumPrice d x
  have he := expBot_soft hd.ne' (fun i => (x i : WithBot ℝ))
  rw [hs] at he
  simp only [scaleBot_coe, expBot_coe, ← div_eq_inv_mul] at he
  simp_rw [sub_div, Real.exp_sub]
  rw [← sum_div, ← he, div_self (Real.exp_pos _).ne']

private theorem price_tangent (hd : 0 < d) (x y : I → ℝ) :
    sumPrice d x - sumPrice d y ≤
      ∑ i, Real.exp ((x i - sumPrice d x) / d) * (x i - y i) := by
  let μ := fun (z : I → ℝ) i => Real.exp ((z i - sumPrice d z) / d)
  have hμ (z : I → ℝ) : ∑ i, μ z i = 1 := normalized_mass hd z
  have h (i : I) : μ x i * (sumPrice d x - sumPrice d y) ≤
      μ x i * (x i - y i) + d * (μ y i - μ x i) := by
    let u := (x i - sumPrice d x) / d
    let v := (y i - sumPrice d y) / d
    have ht := Real.add_one_le_exp (v - u)
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos u)] at ht
    have he : d * (v - u) = (y i - sumPrice d y) - (x i - sumPrice d x) := by
      unfold u v
      rw [mul_sub, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
    have hmul := mul_le_mul_of_nonneg_left ht hd.le
    rw [← mul_assoc, mul_add, he, mul_one] at hmul
    change Real.exp u * _ ≤ Real.exp u * _ + d * (Real.exp v - Real.exp u)
    linarith only [hmul]
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [← sum_mul, hμ, one_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib,
    hμ, hμ, sub_self, mul_zero, add_zero] at hsum
  exact hsum

/-- A bound on the total loss at each child passes unchanged through the
direct sum. The same weights, computed at the geometric price, work for
every place. Iterating this handles any number of direct sum levels. -/
theorem sumPrice_loss_le (hd : 0 < d) (s : Finset V) (x : I → ℝ) (y : V → I → ℝ)
    {C : ℝ} (h : ∀ i, (∑ v ∈ s, (x i - y v i)) ≤ C) :
    (∑ v ∈ s, (sumPrice d x - sumPrice d (y v))) ≤ C := by
  refine (sum_le_sum (s := s) fun v _ => price_tangent hd x (y v)).trans ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (Real.exp_pos _).le).trans ?_
  rw [← sum_mul, normalized_mass hd, one_mul]

variable {J : Type} [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Real price of a deterministic record at a third site. -/
def recordPrice {v : AbsoluteValue K ℝ} (P : PlanePrice v) (a b c : Plane)
    (f : I → J) (w : I → K) : ℝ :=
  P.real ((Layout.wire a b I).prod (Layout.atom c J))
    (fun z => if z.1.1 = z.1.2 ∧ f z.1.1 = z.2 then w z.1.1 else 0)

omit [Nonempty I] in
private theorem recordPrice_eq {v : AbsoluteValue K ℝ} (P : PlanePrice v) (a b c : Plane)
    (f : I → J) (hf : Function.Surjective f) (w : I → K) (hw : ∀ i, w i ≠ 0) :
    recordPrice P a b c f w = sumPrice (Flat.width {a, b, c}) (fun j : J =>
      sumPrice (dist a b) (fun i : {i // f i = j} => Real.log (v (w i.val)))) := by
  unfold recordPrice FlexPrice.real
  rw [thirdSite_price]
  unfold sumPrice
  apply congrArg (fun t : WithBot ℝ => t.unbotD 0)
  apply congrArg (soft _)
  funext j
  have : Nonempty {i // f i = j} := nonempty_subtype.mpr (hf j)
  simp only [logBot_of_ne_zero (v.pos (hw _)).ne']
  exact coe_sumPrice _ _

/-- No deterministic record amplifies the largest scalar loss across the
chosen finite places. Zero weights and unused records may be removed first. -/
theorem thirdSite_loss_le (G : ColdPrice K) {a b : Plane} (hab : a ≠ b) (c : Plane)
    (s : Finset V) (v : V → AbsoluteValue K ℝ) (P : ∀ t, PlanePrice (v t))
    (f : I → J) (hf : Function.Surjective f) (w : I → K) (hw : ∀ i, w i ≠ 0)
    {C : ℝ} (h : ∀ i, (∑ t ∈ s, -Real.log (v t (w i))) ≤ C) :
    (∑ t ∈ s, (recordPrice G.toPrice a b c f w - recordPrice (P t) a b c f w)) ≤ C := by
  have : Nonempty J := Nonempty.map f inferInstance
  have hd := dist_pos.mpr hab
  have hD : 0 < Flat.width {a, b, c} := by
    rw [Flat.Cap.width_triangle, perim3]
    exact div_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hd dist_nonneg)
      dist_nonneg) (by norm_num)
  simp_rw [recordPrice_eq _ a b c f hf w hw]
  apply sumPrice_loss_le hD
  intro j
  have : Nonempty {i // f i = j} := nonempty_subtype.mpr (hf j)
  apply sumPrice_loss_le hd
  intro i
  simpa only [trivAV_eq_one (hw i.val), Real.log_one, zero_sub] using h i.val

end Loss

end LegendreConjecture.Erdos385
