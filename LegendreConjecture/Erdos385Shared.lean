module

public import LegendreConjecture.Erdos385
public import LegendreConjecture.Erdos385DivisorSupport
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common divisor test and the cost of sharing coordinates

The same coefficient for a squarefree divisor is used at every candidate
and endpoint. The determinant estimate allows arbitrary integral mixing,
including extra rows that need not respect the divisor test.
-/

@[expose] public noncomputable section

namespace LegendreConjecture.Erdos385.Shared

open Finset Matrix

def blockers (n p : ℕ) := (n / p).primeFactors.filter (· < p)

/-- Each subset represents its squarefree product. -/
def test (b : ℤ) (n p : ℕ) : ℤ :=
  ∑ s ∈ (blockers n p).powerset, (b - 1) ^ s.card

theorem test_eq_pow (b : ℤ) (n p : ℕ) : test b n p = b ^ (blockers n p).card := by
  simpa [test] using (prod_add_one (f := fun _ : ℕ => b - 1) (blockers n p)).symm

def eligible (n h p : ℕ) : Prop :=
  p ∈ Icc 2 (n - 1).sqrt ∧ p.Prime ∧ 0 < n % p ∧ h + n % p < p

instance (n h p : ℕ) : Decidable (eligible n h p) := by unfold eligible; infer_instance

private theorem no_blockers {n h p : ℕ} (he : eligible n h p) :
    blockers n p = ∅ ↔ p ≤ (n / p).minFac := by
  have hp := he.2.1
  have hq : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    rw [← pow_two]
    exact (Nat.le_sqrt'.mp (mem_Icc.mp he.1).2).trans (Nat.sub_le ..))
  have hq' := hp.one_lt.trans_le hq
  constructor
  · intro hb
    by_contra! h
    have hm : (n / p).minFac ∈ blockers n p :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩, h⟩
    simp [hb] at hm
  · intro h
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hr, hrp⟩ := mem_filter.mp hr
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hr
    exact hrp.not_ge (h.trans (Nat.minFac_le_of_dvd hpr.two_le hd))

/-- The label zero always furnishes a reference value of b. -/
def entry (b : ℤ) (n h p : ℕ) : ℤ :=
  if eligible n h p then test b n p else b

theorem entry_zero (b : ℤ) (n h : ℕ) : entry b n h 0 = b := by
  simp [entry, eligible]

theorem dvd_entry_of_miss {n h : ℕ} (hm : F n ≤ n + h) (b : ℤ) (p : ℕ) :
    b ∣ entry b n h p := by
  unfold entry
  split
  · rename_i he
    have hn : blockers n p ≠ ∅ := fun hz => hm.not_gt <| gain_iff_quotient.mpr
      ⟨p, he.1, he.2.1, he.2.2.1, he.2.2.2, (no_blockers he).mp hz⟩
    rw [test_eq_pow]
    exact dvd_pow_self _ (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hn))
  · exact dvd_refl _

theorem entry_one_of_gain {n h : ℕ} (hg : n + h < F n) (b : ℤ) :
    ∃ p ∈ Icc 2 (n - 1).sqrt, entry b n h p = 1 := by
  obtain ⟨p, hp, hpr, hr, hh, hq⟩ := gain_iff_quotient.mp hg
  have he : eligible n h p := ⟨hp, hpr, hr, hh⟩
  refine ⟨p, hp, ?_⟩
  rw [entry, ite_eq_left he, test_eq_pow, (no_blockers he).mpr hq, card_empty, pow_zero]

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S]

/-- A correction through S shared coordinates can absorb at most one
factor of b per coordinate, even if its entries are chosen freely. -/
theorem shared_dvd (b : ℤ) (E : Finset I) (A : Matrix I I ℤ)
    (hA : ∀ i j, j ∈ E → b ∣ A i j) (U : Matrix I S ℤ) (V : Matrix S I ℤ) :
    b ^ E.card ∣ b ^ Fintype.card S * (A - U * V).det := by
  classical
  let M := Matrix.fromBlocks A U V 1
  let l : I ⊕ S → ℤ := Sum.elim (fun _ => 1) (fun _ => b)
  let d : I ⊕ S → ℤ := Sum.elim (fun j => if j ∈ E then b else 1) (fun _ => 1)
  have hl : (diagonal l).det = b ^ Fintype.card S := by
    rw [det_diagonal, Fintype.prod_sum_type]
    simp [l]
  have hd : (diagonal d).det = b ^ E.card := by
    rw [det_diagonal, Fintype.prod_sum_type]
    simp [d]
  have hm (i j) : d j ∣ (diagonal l * M) i j := by
    rw [diagonal_mul]
    cases j with
    | inr => exact one_dvd _
    | inl j =>
      by_cases hj : j ∈ E
      · change (if j ∈ E then b else 1) ∣ _
        rw [ite_eq_left hj]
        cases i with
        | inr => exact dvd_mul_right _ _
        | inl i => exact dvd_mul_of_dvd_right (hA i j hj) _
      · simp [d, hj]
  let Q : Matrix (I ⊕ S) (I ⊕ S) ℤ := of fun i j => (diagonal l * M) i j / d j
  have hq : diagonal l * M = Q * diagonal d := by
    ext i j
    rw [mul_diagonal]
    exact (Int.ediv_mul_cancel (hm i j)).symm
  have hdet := congrArg Matrix.det hq
  rw [det_mul, det_mul, hl, hd, show M.det = _ from det_fromBlocks_one₂₂ A U V] at hdet
  exact hdet.symm ▸ dvd_mul_left _ _

/-- Each column uses the same divisor coefficients. Row contractions may
choose independent integer coefficients for all candidates. -/
def contract (b : ℤ) (n h : I → ℕ) (w : I → I → ℕ → ℤ) : Matrix I I ℤ :=
  of fun i j => ∑ p ∈ Icc 0 (n j - 1).sqrt, w i j p * entry b (n j) (h j) p

def misses (n h : I → ℕ) : Finset I := univ.filter fun i => F (n i) ≤ n i + h i

theorem contract_dvd (b : ℤ) (n h : I → ℕ) (w : I → I → ℕ → ℤ)
    (U : Matrix I S ℤ) (V : Matrix S I ℤ) :
    b ^ (misses n h).card ∣ b ^ Fintype.card S * (contract b n h w - U * V).det := by
  apply shared_dvd
  intro i j hj
  rw [contract, of_apply]
  exact dvd_sum fun p _ => dvd_mul_of_dvd_right
    (dvd_entry_of_miss (mem_filter.mp hj).2 b p) (w i j p)

/-- The uncorrected lattice contains its diagonal lower bound exactly. -/
theorem exact_diagonal (b : ℤ) (n h : I → ℕ) :
    ∃ w, contract b n h w = diagonal (fun j => if j ∈ misses n h then b else 1) := by
  have hsel (j : I) : ∃ p ∈ Icc 0 (n j - 1).sqrt,
      entry b (n j) (h j) p = if j ∈ misses n h then b else 1 := by
    split
    · exact ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, entry_zero ..⟩
    · rename_i hj
      have hg : n j + h j < F (n j) := lt_of_not_ge fun hf =>
        hj (mem_filter.mpr ⟨mem_univ _, hf⟩)
      obtain ⟨p, hp, he⟩ := entry_one_of_gain hg b
      exact ⟨p, mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp hp).2⟩, he⟩
  choose p hp he using hsel
  refine ⟨fun i j k => if i = j ∧ p j = k then 1 else 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst i
    simp [contract, ite_mul, hp, he]
  · simp [contract, hij]

/-- The saving is sharp for unrestricted corrections. This construction
uses the missed locations as input. -/
theorem attain (b : ℤ) (n h : I → ℕ) (J : Finset I) (hj : J ⊆ misses n h) :
    ∃ (w : I → I → ℕ → ℤ) (U : Matrix I J ℤ) (V : Matrix J I ℤ),
      (contract b n h w - U * V).det = b ^ ((misses n h).card - J.card) := by
  obtain ⟨w, hw⟩ := exact_diagonal b n h
  let U : Matrix I J ℤ := of fun i s => if i = s.val then b - 1 else 0
  let V : Matrix J I ℤ := of fun s j => if s.val = j then 1 else 0
  have huv (i j : I) :
      (U * V) i j = if i = j ∧ j ∈ J then b - 1 else 0 := by
    rw [Matrix.mul_apply]
    by_cases hj' : j ∈ J
    · rw [sum_eq_single_of_mem (⟨j, hj'⟩ : J) (mem_univ _)]
      · simp [U, V, hj']
      · intro s _ hs
        have hne : s.val ≠ j := fun e => hs (Subtype.ext e)
        simp [V, hne]
    · have hn (s : J) : s.val ≠ j := fun e => hj' (e ▸ s.property)
      simp [V, hn, hj']
  have hd : contract b n h w - U * V =
      diagonal (fun i => if i ∈ misses n h \ J then b else 1) := by
    rw [hw]
    ext i j
    rw [Matrix.sub_apply, huv]
    by_cases hij : i = j
    · subst i
      by_cases hj' : j ∈ J
      · simp [hj', hj hj']
      · simp [hj']
    · simp [hij]
  refine ⟨w, U, V, ?_⟩
  rw [hd, det_diagonal]
  simp [-mem_sdiff, card_sdiff_of_subset hj]

/-- An upper bound on one nonzero determinant controls the whole set. -/
theorem misses_le {b : ℕ} (hb : 1 < b) (n h : I → ℕ) (w : I → I → ℕ → ℤ)
    (U : Matrix I S ℤ) (V : Matrix S I ℤ) {K : ℕ}
    (hne : (contract b n h w - U * V).det ≠ 0)
    (hu : (contract b n h w - U * V).det.natAbs ≤ b ^ K) :
    (misses n h).card ≤ Fintype.card S + K := by
  have hd := contract_dvd (b : ℤ) n h w U V
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast] at hd'
  apply (pow_le_pow_iff_right₀ hb).mp
  rw [pow_add]
  exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (by omega) _) (Int.natAbs_pos.mpr hne)) hd').trans
    (Nat.mul_le_mul_left _ hu)

open scoped Classical in
/-- A cell is counted on the first failure, regardless of the other endpoints. -/
def badCells (c : ℝ) (T : ℕ) : Finset ℕ :=
  (Ico T (2 * T)).filter fun t => ∃ n ∈ Ico (t ^ 2) ((t + 1) ^ 2),
    (F n : ℝ) ≤ n + c * Real.sqrt n

/-- Include the preceding r endpoints at the left edge of the block. -/
abbrev Domain (T r : ℕ) := ↥(Ico (T ^ 2 - r) ((2 * T) ^ 2))

def margin (r m : ℕ) := m.sqrt - r

private theorem backward {c : ℝ} {T r t n j : ℕ} (hc : 0 ≤ c) (hc' : c < 1)
    (hs : 2 * (r : ℝ) + 2 ≤ (1 - c) * T) (hr : r ≤ T)
    (ht : t ∈ Ico T (2 * T)) (hn : n ∈ Ico (t ^ 2) ((t + 1) ^ 2))
    (hf : (F n : ℝ) ≤ n + c * Real.sqrt n) (hj : j ≤ r) :
    n - j ∈ Ico (T ^ 2 - r) ((2 * T) ^ 2) ∧
    (n - j).sqrt ≤ t ∧ t ≤ (n - j).sqrt + 1 ∧
    F (n - j) ≤ n - j + margin r (n - j) := by
  rw [mem_Ico] at ht hn
  have ht₀ : 1 ≤ t := by omega
  have hu : (n - j).sqrt ≤ t := by
    by_contra! h
    have hm := Nat.pow_le_pow_left (show t + 1 ≤ (n - j).sqrt by omega) 2
    have := Nat.sqrt_le' (n - j)
    omega
  have hl : t ≤ (n - j).sqrt + 1 := by
    have h : (t - 1) ^ 2 ≤ n - j := by
      have h₁ : (t - 1) ^ 2 + t ≤ t ^ 2 := by
        have he : t - 1 + 1 = t := by omega
        nlinarith
      omega
    have := Nat.le_sqrt'.mpr h
    omega
  have ht₁ := Nat.pow_le_pow_left ht.1 2
  have ht₂ := Nat.pow_le_pow_left (show t + 1 ≤ 2 * T by omega) 2
  refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hu, hl, ?_⟩
  have hsq : Real.sqrt n < t + 1 := (Real.sqrt_lt' (by positivity)).mpr (by exact_mod_cast hn.2)
  have hg : F n + 2 * r + 1 ≤ n + t := by
    have hm := mul_le_mul_of_nonneg_left (show (T : ℝ) ≤ t by exact_mod_cast ht.1)
      (sub_nonneg.mpr hc'.le)
    have h : (F n : ℝ) + 2 * r + 1 ≤ (n : ℝ) + t := by
      linarith [mul_le_mul_of_nonneg_left hsq.le hc]
    exact_mod_cast h
  have hmon := monotone_F (Nat.sub_le n j)
  unfold margin
  omega

theorem count_backward {c : ℝ} {T r : ℕ} (hc : 0 ≤ c) (hc' : c < 1)
    (hs : 2 * (r : ℝ) + 2 ≤ (1 - c) * T) (hr : r ≤ T) :
    (badCells c T).card * (r + 1) ≤ 2 *
      (misses (fun m : Domain T r => m.val) (fun m => margin r m.val)).card := by
  let A := misses (fun m : Domain T r => m.val) (fun m => margin r m.val)
  have h (t : ↥(badCells c T)) : t.val ∈ Ico T (2 * T) ∧
      ∃ n ∈ Ico (t.val ^ 2) ((t.val + 1) ^ 2), (F n : ℝ) ≤ n + c * Real.sqrt n := by
    have hm : t.val ∈ badCells c T := t.property
    unfold badCells at hm
    simp only [mem_filter] at hm
    exact hm
  choose n hn hf using fun t => (h t).2
  let X := ↥(badCells c T) × Fin (r + 1)
  have back (x : X) := backward hc hc' hs hr (h x.1).1 (hn x.1) (hf x.1)
    (Nat.le_of_lt_succ x.2.isLt)
  let m (x : X) : Domain T r := ⟨n x.1 - x.2.val, (back x).1⟩
  have hmem (x : X) : m x ∈ A := mem_filter.mpr ⟨mem_univ _, (back x).2.2.2⟩
  let g (x : X) : ↥A × Fin 2 :=
    (⟨m x, hmem x⟩, ⟨x.1.val - (m x).val.sqrt, by
      have := (back x).2.2.1
      dsimp [m]
      omega⟩)
  have hinj : Function.Injective g := by
    rintro ⟨a, i⟩ ⟨b, j⟩ he
    have he₁ := congrArg (fun z : ↥A × Fin 2 => z.1.val.val) he
    have he₂ := congrArg (fun z : ↥A × Fin 2 => z.2.val) he
    have ha := (back (a, i)).2.1
    have hb := (back (b, j)).2.1
    dsimp [g, m] at he₁ he₂ ha hb
    rw [he₁] at ha he₂
    have hab : a = b := Subtype.ext (by omega)
    subst b
    have hT := (mem_Ico.mp (h a).1).1
    have hl := (mem_Ico.mp (hn a)).1
    have hs₁ : a.val ≤ a.val ^ 2 := by nlinarith
    have hij : i = j := Fin.ext (by omega)
    exact Prod.ext rfl hij
  simpa [X, A, mul_comm] using Fintype.card_le_of_injective g hinj

/-- A determinant of cost b^K after correction through S coordinates gives
a cell count proportional to (K + |S|) / (r + 1). -/
theorem badCells_le {c : ℝ} {T r b K : ℕ} (hc : 0 ≤ c) (hc' : c < 1)
    (hs : 2 * (r : ℝ) + 2 ≤ (1 - c) * T) (hr : r ≤ T) (hb : 1 < b)
    (w : Domain T r → Domain T r → ℕ → ℤ)
    (U : Matrix (Domain T r) S ℤ) (V : Matrix S (Domain T r) ℤ)
    (hne : (contract b (fun m => m.val) (fun m => margin r m.val) w - U * V).det ≠ 0)
    (hu : (contract b (fun m => m.val) (fun m => margin r m.val) w - U * V).det.natAbs ≤ b ^ K) :
    (badCells c T).card * (r + 1) ≤ 2 * (Fintype.card S + K) :=
  (count_backward hc hc' hs hr).trans
    (Nat.mul_le_mul_left _ (misses_le hb _ _ w U V hne hu))

/-- One determinant with a linear bound on the sum of the shared dimension
and the height exponent would suffice. All three required bounds are explicit. -/
theorem fixed_gain_of_linear_budget {c C : ℝ} {T b K : ℕ}
    (hc : 0 ≤ c) (hc' : c < 1) (hT : 4 ≤ (1 - c) * T) (hb : 1 < b)
    (w : Domain T ⌊(1 - c) * T / 4⌋₊ → Domain T ⌊(1 - c) * T / 4⌋₊ → ℕ → ℤ)
    (U : Matrix (Domain T ⌊(1 - c) * T / 4⌋₊) S ℤ)
    (V : Matrix S (Domain T ⌊(1 - c) * T / 4⌋₊) ℤ)
    (hne : (contract b (fun m => m.val) (fun m => margin ⌊(1 - c) * T / 4⌋₊ m.val)
      w - U * V).det ≠ 0)
    (hu : (contract b (fun m => m.val) (fun m => margin ⌊(1 - c) * T / 4⌋₊ m.val)
      w - U * V).det.natAbs ≤ b ^ K)
    (hcost : (Fintype.card S : ℝ) + K ≤ C * T) :
    ((badCells c T).card : ℝ) ≤ 8 * C / (1 - c) := by
  let r := ⌊(1 - c) * T / 4⌋₊
  have h₀ : 0 < (T : ℝ) := by nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) T)]
  have hm : (r : ℝ) ≤ (1 - c) * T / 4 := Nat.floor_le (by linarith)
  have hl : (1 - c) * T / 4 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : r ≤ T := by
    have h : (r : ℝ) ≤ T := by nlinarith [mul_nonneg hc h₀.le]
    exact_mod_cast h
  have hs : 2 * (r : ℝ) + 2 ≤ (1 - c) * T := by linarith
  have hd : ((badCells c T).card : ℝ) * ((r : ℝ) + 1) ≤
      2 * ((Fintype.card S : ℝ) + K) := by
    exact_mod_cast badCells_le hc hc' hs hr hb w U V hne hu
  apply (le_div_iff₀ (sub_pos.mpr hc')).mpr
  apply le_of_mul_le_mul_right _ h₀
  linarith [mul_le_mul_of_nonneg_left hl.le
    (show 0 ≤ ((badCells c T).card : ℝ) by positivity)]

private theorem factors_bound (q : ℕ) (hq : q ≠ 0) : 2 ^ q.primeFactorsList.length ≤ q := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, Nat.Prime d) : 2 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl d (by simp)).two_le (ih fun k hk => hl k (by simp [hk]))
  exact (aux _ fun _ hh => Nat.prime_of_mem_primeFactorsList hh).trans_eq
    (Nat.prod_primeFactorsList hq)

/-- One proper-subset test gives all eligible entries modulo b across the
entire block, with factors indexed by occurrence. -/
theorem proper_on_block {T r b : ℕ} [Fact b.Prime] (ht : 32 ≤ T) (hr : 2 * r ≤ T)
    (hb : 8 * T ≤ 2 ^ b) :
    ∃ f : ℕ → ZMod b, f 0 = 1 ∧ ∀ (m : Domain T r) (p : ℕ),
      eligible m.val (margin r m.val) p →
      DivisorSupport.proper (fun s => f s.card) (range (m.val / p).primeFactorsList.length) =
        (entry b m.val (margin r m.val) p : ZMod b) := by
  obtain ⟨f, hf, he⟩ := DivisorSupport.exists_quotient_test b
  refine ⟨f, hf, fun m p hp => ?_⟩
  obtain ⟨hl, hu⟩ := mem_Ico.mp m.property
  have hl' : T - 1 ≤ m.val.sqrt := by
    apply Nat.le_sqrt'.mpr
    have eh : T - 1 + 1 = T := by omega
    have : (T - 1) ^ 2 + r ≤ T ^ 2 := by nlinarith
    omega
  have hv := hp.2.2.2
  unfold margin at hv
  have htp : T ≤ 2 * p := by omega
  have hsq : p ^ 2 ≤ m.val :=
    (Nat.le_sqrt'.mp (mem_Icc.mp hp.1).2).trans (Nat.sub_le ..)
  have hcube : m.val < p ^ 3 := by
    have hs := Nat.pow_le_pow_left htp 2
    have he : 16 * p ^ 2 ≤ p ^ 3 := by
      rw [show p ^ 3 = p * p ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hq : p ≤ m.val / p := (Nat.le_div_iff_mul_le hp.2.1.pos).mpr (by
    simpa [pow_two] using hsq)
  have hu' : m.val / p < 8 * T := by
    apply (Nat.div_lt_iff_lt_mul hp.2.1.pos).mpr
    nlinarith [Nat.mul_le_mul_left (4 * T) htp]
  have hsize : (m.val / p).primeFactorsList.length < b := by
    apply (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp
    exact (factors_bound _ (by omega)).trans_lt (hu'.trans_le hb)
  rw [he _ hsize, entry, ite_eq_left hp, test_eq_pow, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_self]
  have hc := (no_blockers hp).trans (rough_quotient_iff_prime hp.2.1 hsq hcube)
  by_cases hn : (m.val / p).Prime
  · rw [ite_eq_left hn, hc.mpr hn, card_empty, pow_zero]
  · rw [ite_eq_right hn, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr (mt hc.mp hn)))]

end LegendreConjecture.Erdos385.Shared
