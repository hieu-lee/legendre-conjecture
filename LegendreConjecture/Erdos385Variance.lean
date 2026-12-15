module

public import LegendreConjecture.Erdos385LargeSieve
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

namespace LegendreConjecture.Erdos385

open Finset
open scoped BigOperators

noncomputable section

/-- Uniform variance bound for bounded real weights supported on divisor tests. -/
def DivisorVariance : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (R H a L : ℕ) (w : ℕ → ℝ), 1 ≤ R → H ≤ a →
      (∀ r ∈ Finset.Icc 1 R, |w r| ≤ 1) →
      (∑ t ∈ Finset.Ico a (a + L),
        ((∑ j ∈ Finset.Icc 1 H, ∑ r ∈ Finset.Icc 1 R,
          if r ∣ t - j then w r else 0) -
        (H : ℝ) * ∑ r ∈ Finset.Icc 1 R, w r / (r : ℝ)) ^ 2) ≤
        C * ((L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log R)) * H * (1 + Real.log R) ^ 3

private def frequencies (R : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioo 0 R) ×ˢ (Icc 1 R)).filter (fun x ↦ x.1 < x.2 ∧ Nat.Coprime x.1 x.2)

private theorem mem_frequencies {R : ℕ} {x : ℕ × ℕ} :
    x ∈ frequencies R ↔ 0 < x.1 ∧ x.1 < x.2 ∧ x.2 ≤ R ∧ Nat.Coprime x.1 x.2 := by
  simp only [frequencies, mem_filter, mem_product, mem_Ioo, mem_Icc]
  omega

private def negativePhase (x : ℕ × ℕ) (j : ℕ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * x.1 * j / x.2))

private def kernel (H : ℕ) (x : ℕ × ℕ) : ℂ :=
  ∑ j ∈ Icc 1 H, negativePhase x j

private def denominatorWeight (R : ℕ) (w : ℕ → ℝ) (b : ℕ) : ℂ :=
  ∑ r ∈ (Icc 1 R).filter (fun r ↦ b ∣ r), (w r : ℂ) / r

private theorem phase_sub (x : ℕ × ℕ) {j t : ℕ} (hjt : j ≤ t) :
    fareyPhase x (t - j) = negativePhase x j * fareyPhase x t := by
  rw [fareyPhase, negativePhase, fareyPhase, ← Complex.exp_add, Nat.cast_sub hjt]
  congr 1
  ring

private theorem phase_eq_char {r : ℕ} [NeZero r] (k n : ℕ) :
    fareyPhase (k, r) n = ZMod.stdAddChar ((k : ZMod r) * (n : ZMod r)) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast (R := ZMod r), ZMod.stdAddChar_coe]
  simp only [fareyPhase, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem negativePhase_eq_char {r : ℕ} [NeZero r] (k n : ℕ) :
    negativePhase (k, r) n = ZMod.stdAddChar (-((k : ZMod r) * (n : ZMod r))) := by
  rw [← Nat.cast_mul, ← Int.cast_natCast (R := ZMod r), ← Int.cast_neg, ZMod.stdAddChar_coe]
  simp only [negativePhase, Int.cast_neg, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem sum_zmod_cast {r : ℕ} [NeZero r] (f : ZMod r → ℂ) :
    ∑ k ∈ range r, f k = ∑ k : ZMod r, f k := by
  refine sum_bij' (fun k _ ↦ (k : ZMod r)) (fun k _ ↦ k.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · exact fun k _ ↦ mem_range.mpr (ZMod.val_lt k)
  · exact fun k hk ↦ ZMod.val_natCast_of_lt (mem_range.mp hk)
  · exact fun k _ ↦ ZMod.natCast_zmod_val k
  · intros
    rfl

private theorem character_orthogonality {r : ℕ} [NeZero r] (n : ZMod r) :
    ∑ k : ZMod r, ZMod.stdAddChar (k * n) = if n = 0 then (r : ℂ) else 0 := by
  simpa only [ZMod.card, apply_ite ((↑) : ℕ → ℂ), Nat.cast_zero] using
    AddChar.sum_mulShift n (ZMod.isPrimitive_stdAddChar r)

private theorem divisor_indicator {r : ℕ} (hr : 0 < r) (w : ℝ) (n : ℕ) :
    (if r ∣ n then (w : ℂ) else 0) =
      (w : ℂ) / r * ∑ k ∈ range r, fareyPhase (k, r) n := by
  let : NeZero r := ⟨hr.ne'⟩
  simp_rw [phase_eq_char]
  rw [sum_zmod_cast (fun k ↦ ZMod.stdAddChar (k * (n : ZMod r))),
    character_orthogonality]
  simp only [ZMod.natCast_eq_zero_iff]
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  split_ifs <;> simp [hrC]

private theorem range_decompose {r : ℕ} (hr : 0 < r) :
    range r = insert 0 (Ioo 0 r) := by
  ext k
  simp only [mem_range, mem_insert, mem_Ioo]
  omega

private theorem phase_scale (k b m n : ℕ) (hm : 0 < m) :
    fareyPhase (k * m, b * m) n = fareyPhase (k, b) n := by
  simp only [fareyPhase, Nat.cast_mul]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  congr 1
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℂ) * m) * n =
    (2 * (Real.pi : ℂ) * Complex.I * k * n) * m by ring, mul_div_mul_right _ _ hmC]

/-- For a fixed modulus, scaling each reduced fraction with denominator dividing the
modulus visits each nonzero character exactly once. -/
private theorem sum_reduce {R r : ℕ} (hr : r ∈ Icc 1 R) (f : ℕ × ℕ → ℂ)
    (scale : ∀ k b m : ℕ, 0 < m → f (k * m, b * m) = f (k, b)) :
    ∑ k ∈ Ioo 0 r, f (k, r) =
      ∑ x ∈ (frequencies R).filter (fun x ↦ x.2 ∣ r), f x := by
  have hrpos : 0 < r := (mem_Icc.mp hr).1
  have hrR := (mem_Icc.mp hr).2
  symm
  refine sum_bij' (fun x _ ↦ x.1 * (r / x.2))
    (fun k _ ↦ (k / k.gcd r, r / k.gcd r)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨ha, hab, _, _⟩ := mem_frequencies.mp hx
    have hb : 0 < x.2 := ha.trans hab
    have hm : 0 < r / x.2 := Nat.div_pos (Nat.le_of_dvd hrpos hd) hb
    refine mem_Ioo.mpr ⟨Nat.mul_pos ha hm, ?_⟩
    calc
      x.1 * (r / x.2) < x.2 * (r / x.2) := Nat.mul_lt_mul_of_pos_right hab hm
      _ = r := Nat.mul_div_cancel' hd
  · intro k hk
    obtain ⟨hk0, hkr⟩ := mem_Ioo.mp hk
    have hg : 0 < k.gcd r := Nat.gcd_pos_of_pos_left r hk0
    have hkd := Nat.gcd_dvd_left k r
    have hrd := Nat.gcd_dvd_right k r
    have hdiv : k / k.gcd r < r / k.gcd r := by
      by_contra! h
      have := Nat.mul_le_mul_right (k.gcd r) h
      rw [Nat.div_mul_cancel hrd, Nat.div_mul_cancel hkd] at this
      omega
    exact mem_filter.mpr ⟨mem_frequencies.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hk0 hkd) hg, hdiv, (Nat.div_le_self r _).trans hrR,
        Nat.coprime_div_gcd_div_gcd hg⟩, Nat.div_dvd_of_dvd hrd⟩
  · intro x hx
    obtain ⟨hx, m, hm⟩ := mem_filter.mp hx
    obtain ⟨ha, hab, _, hc⟩ := mem_frequencies.mp hx
    have hb : 0 < x.2 := ha.trans hab
    have hm0 : 0 < m := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hm
      omega
    have hd : r / x.2 = m := by rw [hm, Nat.mul_div_cancel_left _ hb]
    rw [hd, hm, Nat.gcd_mul_right, hc.gcd_eq_one, one_mul]
    rw [Nat.mul_div_cancel _ hm0, Nat.mul_div_cancel _ hm0]
  · intro k _
    have hrd := Nat.gcd_dvd_right k r
    have hkd := Nat.gcd_dvd_left k r
    have hb : 0 < r / k.gcd r :=
      Nat.div_pos (Nat.le_of_dvd hrpos hrd) (Nat.gcd_pos_of_pos_right k hrpos)
    rw [show r / (r / k.gcd r) = k.gcd r by
      calc
        _ = (r / k.gcd r * k.gcd r) / (r / k.gcd r) :=
          congrArg (fun z : ℕ ↦ z / (r / k.gcd r)) (Nat.div_mul_cancel hrd).symm
        _ = _ := Nat.mul_div_cancel_left _ hb]
    exact Nat.div_mul_cancel hkd
  · intro x hx
    obtain ⟨hx, hd⟩ := mem_filter.mp hx
    obtain ⟨ha, hab, _, _⟩ := mem_frequencies.mp hx
    have hm : 0 < r / x.2 := Nat.div_pos (Nat.le_of_dvd hrpos hd) (ha.trans hab)
    calc
      f x = f (x.1 * (r / x.2), x.2 * (r / x.2)) := (scale x.1 x.2 (r / x.2) hm).symm
      _ = f (x.1 * (r / x.2), r) := by rw [Nat.mul_div_cancel' hd]

private theorem shifted_divisor {R r j t : ℕ} (hr : r ∈ Icc 1 R) (hjt : j ≤ t) (w : ℝ) :
    (if r ∣ t - j then (w : ℂ) else 0) =
      (w : ℂ) / r +
        ∑ x ∈ (frequencies R).filter (fun x ↦ x.2 ∣ r),
          ((w : ℂ) / r) * (negativePhase x j * fareyPhase x t) := by
  have hrpos : 0 < r := (mem_Icc.mp hr).1
  rw [divisor_indicator hrpos, range_decompose hrpos, sum_insert (by simp), mul_add]
  have hzero : fareyPhase (0, r) (t - j) = 1 := by simp [fareyPhase]
  rw [hzero, mul_one]
  rw [← mul_sum, sum_reduce hr (fun x ↦ fareyPhase x (t - j))
    (fun k b m hm ↦ phase_scale k b m (t - j) hm)]
  simp_rw [phase_sub _ hjt]

/-- The constant Fourier term is the mean. Each other term is indexed by its reduced
fraction, with all multiples of the reduced denominator contributing to one coefficient. -/
private theorem fourier_decomposition (R H t : ℕ) (w : ℕ → ℝ) (hHt : H ≤ t) :
    (((∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R, if r ∣ t - j then w r else 0) -
      (H : ℝ) * ∑ r ∈ Icc 1 R, w r / (r : ℝ) : ℝ) : ℂ) =
      ∑ x ∈ frequencies R, (denominatorWeight R w x.2 * kernel H x) * fareyPhase x t := by
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero]
  have hexpand :
      (∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R, if r ∣ t - j then (w r : ℂ) else 0) =
      ∑ j ∈ Icc 1 H, ∑ r ∈ Icc 1 R,
        ((w r : ℂ) / r + ∑ x ∈ (frequencies R).filter (fun x ↦ x.2 ∣ r),
           (w r : ℂ) / r * (negativePhase x j * fareyPhase x t)) := by
    exact sum_congr rfl fun j hj ↦ sum_congr rfl fun r hr ↦
      shifted_divisor hr ((mem_Icc.mp hj).2.trans hHt) (w r)
  rw [hexpand]
  simp only [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    add_sub_cancel_left]
  rw [sum_comm]
  simp_rw [sum_comm (s := Icc 1 H), sum_filter]
  rw [sum_comm]
  simp_rw [← sum_filter]
  apply sum_congr rfl
  intro x hx
  simp only [denominatorWeight, kernel, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

private def residueKernel {b : ℕ} [NeZero b] (H : ℕ) (k : ZMod b) : ℂ :=
  ∑ j ∈ range H, ZMod.stdAddChar (k * -((j : ZMod b) + 1))

private theorem kernel_eq_residue {b : ℕ} [NeZero b] (H k : ℕ) :
    kernel H (k, b) = residueKernel H (k : ZMod b) := by
  symm
  refine sum_bij' (fun j _ ↦ j + 1) (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]
    omega
  · simp only [mem_range, mem_Icc]
    omega
  · simp
  · simp only [mem_Icc]
    omega
  · intro j _
    rw [negativePhase_eq_char, Nat.cast_add_one, mul_neg]

private theorem residueKernel_period {b : ℕ} [NeZero b] (H : ℕ) {k : ZMod b}
    (hk : k ≠ 0) : residueKernel (b + H) k = residueKernel H k := by
  have hzero : residueKernel b k = 0 := by
    calc
      residueKernel b k =
          (∑ j ∈ range b, ZMod.stdAddChar ((j : ZMod b) * -k)) *
            ZMod.stdAddChar (k * -1) := by
        rw [residueKernel, sum_mul]
        apply sum_congr rfl
        intro j _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = 0 := by
        rw [sum_zmod_cast (fun j ↦ ZMod.stdAddChar (j * -k)),
          character_orthogonality, ite_eq_right (neg_ne_zero.mpr hk), zero_mul]
  unfold residueKernel
  rw [sum_range_add]
  change residueKernel b k + _ = _
  rw [hzero, zero_add]
  simp [Nat.cast_add]

private theorem residueKernel_mod {b : ℕ} [NeZero b] (H : ℕ) {k : ZMod b}
    (hk : k ≠ 0) : residueKernel H k = residueKernel (H % b) k := by
  have aux (q : ℕ) : residueKernel (H % b + b * q) k = residueKernel (H % b) k := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show H % b + b * (q + 1) = b + (H % b + b * q) by rw [Nat.mul_succ]; omega,
        residueKernel_period _ hk, ih]
  simpa only [Nat.mod_add_div] using aux (H / b)

private theorem residueKernel_norm_square {b : ℕ} [NeZero b] (v : ℕ) (k : ZMod b) :
    (↑(‖residueKernel v k‖ ^ 2) : ℂ) =
      ∑ j ∈ range v, ∑ l ∈ range v, ZMod.stdAddChar (k * ((l : ZMod b) - (j : ZMod b))) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold residueKernel
  rw [map_sum, sum_mul]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  rw [AddChar.starComp_apply (by simpa only [ZMod.ringChar_zmod_n] using
    (Nat.pos_of_ne_zero (NeZero.ne b))), AddChar.inv_apply, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem residueKernel_energy {b : ℕ} [NeZero b] {v : ℕ} (hv : v ≤ b) :
    ∑ k : ZMod b, ‖residueKernel v k‖ ^ 2 = (b : ℝ) * v := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [residueKernel_norm_square]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (ZMod b))), character_orthogonality]
  have hdiag (j : ℕ) (hj : j ∈ range v) :
      (∑ l ∈ range v, if (l : ZMod b) - (j : ZMod b) = 0 then (b : ℂ) else 0) = b := by
    rw [sum_eq_single j]
    · simp
    · intro l hl hlj
      apply ite_eq_right
      intro heq
      apply hlj
      have hvals := congrArg ZMod.val (sub_eq_zero.mp heq)
      simpa only [ZMod.val_natCast_of_lt ((mem_range.mp hl).trans_le hv),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hv)] using hvals
    · exact fun h ↦ (h hj).elim
  rw [sum_congr rfl hdiag]
  simp [mul_comm]

/-- The nonzero characters see only the remainder of the interval modulo the denominator.
Their energy is exactly v(b - v), where v is the remainder. -/
private theorem nonzero_kernel_energy {b : ℕ} [NeZero b] (H : ℕ) :
    ∑ k ∈ (univ : Finset (ZMod b)).erase 0, ‖residueKernel H k‖ ^ 2 =
      ((H % b : ℕ) : ℝ) * ((b : ℝ) - ((H % b : ℕ) : ℝ)) := by
  let v := H % b
  have hv : v < b := Nat.mod_lt H (Nat.pos_of_ne_zero (NeZero.ne b))
  rw [sum_congr rfl (fun k hk ↦ by rw [residueKernel_mod H (mem_erase.mp hk).1])]
  have hsum := sum_erase_add (s := (univ : Finset (ZMod b)))
    (fun k ↦ ‖residueKernel v k‖ ^ 2) (mem_univ (0 : ZMod b))
  rw [residueKernel_energy hv.le] at hsum
  have hzero : ‖residueKernel v (0 : ZMod b)‖ ^ 2 = (v : ℝ) ^ 2 := by
    simp [residueKernel]
  rw [hzero] at hsum
  change _ = (v : ℝ) * ((b : ℝ) - v)
  linarith

private theorem kernel_energy_bound {b : ℕ} (hb : 0 < b) (H : ℕ) :
    ∑ k ∈ Ioo 0 b, ‖kernel H (k, b)‖ ^ 2 ≤ (b : ℝ) * H := by
  let : NeZero b := ⟨hb.ne'⟩
  have heq : ∑ k ∈ Ioo 0 b, ‖kernel H (k, b)‖ ^ 2 =
      ∑ k ∈ (univ : Finset (ZMod b)).erase 0, ‖residueKernel H k‖ ^ 2 := by
    refine sum_bij' (fun k _ ↦ (k : ZMod b)) (fun k _ ↦ k.val) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk0, hkb⟩ := mem_Ioo.mp hk
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro h
      have := congrArg ZMod.val h
      simp [ZMod.val_natCast_of_lt hkb, hk0.ne'] at this
    · intro k hk
      exact mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (by simpa using (mem_erase.mp hk).1), ZMod.val_lt k⟩
    · exact fun k hk ↦ ZMod.val_natCast_of_lt (mem_Ioo.mp hk).2
    · exact fun k _ ↦ ZMod.natCast_zmod_val k
    · simp [kernel_eq_residue]
  rw [heq, nonzero_kernel_energy]
  have hmod : ((H % b : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.mod_le H b
  calc
    _ ≤ ((H % b : ℕ) : ℝ) * b :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ (H : ℝ) * b := mul_le_mul_of_nonneg_right hmod (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

private theorem sum_reciprocal_le (R : ℕ) :
    ∑ r ∈ Icc 1 R, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log R := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    using harmonic_le_one_add_log R

private theorem sum_multiple_reciprocals (R b : ℕ) (hb : 0 < b) :
    ∑ r ∈ (Icc 1 R).filter (fun r ↦ b ∣ r), (1 : ℝ) / (r : ℝ) =
      (1 : ℝ) / b * ∑ m ∈ Icc 1 (R / b), (1 : ℝ) / (m : ℝ) := by
  symm
  rw [mul_sum]
  refine sum_bij' (fun m _ ↦ m * b) (fun r _ ↦ r / b) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm0, hmR⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.mul_pos hm0 hb, (Nat.le_div_iff_mul_le hb).mp hmR⟩, dvd_mul_left _ _⟩
  · intro r hr
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    obtain ⟨hr0, hrR⟩ := mem_Icc.mp hr
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr0 hd) hb, Nat.div_le_div_right hrR⟩
  · exact fun m _ ↦ Nat.mul_div_cancel m hb
  · exact fun r hr ↦ Nat.div_mul_cancel (mem_filter.mp hr).2
  · intro m _
    simp [Nat.cast_mul, mul_comm]

private theorem denominatorWeight_bound (R b : ℕ) (hb : 0 < b) (w : ℕ → ℝ)
    (hw : ∀ r ∈ Icc 1 R, |w r| ≤ 1) :
    ‖denominatorWeight R w b‖ ≤ (1 + Real.log R) / (b : ℝ) := by
  calc
    _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r ↦ b ∣ r), ‖(w r : ℂ) / (r : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ (Icc 1 R).filter (fun r ↦ b ∣ r), (1 : ℝ) / (r : ℝ) := by
      apply sum_le_sum
      intro r hr
      simpa only [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] using
        div_le_div_of_nonneg_right (hw r (mem_filter.mp hr).1) (Nat.cast_nonneg (α := ℝ) r)
    _ = (1 : ℝ) / b * ∑ m ∈ Icc 1 (R / b), (1 : ℝ) / (m : ℝ) :=
      sum_multiple_reciprocals R b hb
    _ ≤ (1 : ℝ) / b * ∑ m ∈ Icc 1 R, (1 : ℝ) / (m : ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg
          (Icc_subset_Icc_right (Nat.div_le_self R b)) (fun m _ _ ↦ by positivity))
        (by positivity)
    _ ≤ (1 : ℝ) / b * (1 + Real.log R) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_le R) (by positivity)
    _ = _ := by ring

private theorem squared_coefficient_bound (R H : ℕ) (w : ℕ → ℝ)
    (hw : ∀ r ∈ Icc 1 R, |w r| ≤ 1) :
    ∑ x ∈ frequencies R, ‖denominatorWeight R w x.2 * kernel H x‖ ^ 2 ≤
      (H : ℝ) * (1 + Real.log R) ^ 3 := by
  rw [sum_finset_product_right (frequencies R) (Icc 1 R)
    (fun b ↦ (Ioo 0 b).filter (fun k ↦ k.Coprime b)) (fun p ↦ by
      rw [mem_frequencies, mem_Icc, mem_filter, mem_Ioo]
      omega)]
  calc
    _ ≤ ∑ b ∈ Icc 1 R, (1 + Real.log R) ^ 2 * (H : ℝ) * (1 / (b : ℝ)) := by
      apply sum_le_sum
      intro b hb
      have hb0 : 0 < b := (mem_Icc.mp hb).1
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
      simp only [norm_mul, mul_pow, ← mul_sum]
      calc
        _ ≤ ((1 + Real.log R) / (b : ℝ)) ^ 2 *
            ∑ k ∈ (Ioo 0 b).filter (fun k ↦ k.Coprime b), ‖kernel H (k, b)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (denominatorWeight_bound R b hb0 w hw) _)
            (sum_nonneg (fun _ _ ↦ sq_nonneg _))
        _ ≤ ((1 + Real.log R) / (b : ℝ)) ^ 2 * ((b : ℝ) * H) := by
          have hsubset : ∑ k ∈ (Ioo 0 b).filter (fun k ↦ k.Coprime b), ‖kernel H (k, b)‖ ^ 2 ≤
              ∑ k ∈ Ioo 0 b, ‖kernel H (k, b)‖ ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
          exact mul_le_mul_of_nonneg_left (hsubset.trans (kernel_energy_bound hb0 H)) (sq_nonneg _)
        _ = _ := by field_simp
    _ = ((1 + Real.log R) ^ 2 * H) * ∑ b ∈ Icc 1 R, (1 : ℝ) / (b : ℝ) :=
      (mul_sum ..).symm
    _ ≤ ((1 + Real.log R) ^ 2 * H) * (1 + Real.log R) :=
      mul_le_mul_of_nonneg_left (sum_reciprocal_le R) (by positivity)
    _ = _ := by ring

theorem divisorVariance_of_largeSieve (hs : FareyLargeSieve) : DivisorVariance := by
  obtain ⟨C, hC, hS⟩ := hs
  refine ⟨C, hC, ?_⟩
  intro R H a L w hR hHa hw
  have hlog : 0 ≤ 1 + Real.log R := by
    have := Real.log_nonneg (by exact_mod_cast hR : (1 : ℝ) ≤ R)
    linarith
  calc
    _ = ∑ t ∈ Ico a (a + L),
        ‖∑ x ∈ frequencies R, (denominatorWeight R w x.2 * kernel H x) * fareyPhase x t‖ ^ 2 := by
      apply sum_congr rfl
      intro t ht
      rw [← fourier_decomposition R H t w (hHa.trans (mem_Ico.mp ht).1)]
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ C * ((L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log R)) *
        ∑ x ∈ frequencies R, ‖denominatorWeight R w x.2 * kernel H x‖ ^ 2 :=
      hS R a L _ _ hR (fun _ hx ↦ mem_frequencies.mp hx)
    _ ≤ C * ((L : ℝ) + (R : ℝ) ^ 2 * (1 + Real.log R)) *
        ((H : ℝ) * (1 + Real.log R) ^ 3) :=
      mul_le_mul_of_nonneg_left (squared_coefficient_bound R H w hw) (by positivity)
    _ = _ := by ring

end

end LegendreConjecture.Erdos385
