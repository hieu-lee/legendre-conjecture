module

public import LegendreConjecture.SieveHyperuniformity
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Bilinear covariance of Legendre sieve discrepancies

Conditional averaging over shared residues factors cross-covariance through an
antisymmetric space. Jacobi moments give explicit class-number laws at bases
two and three and control the prime-power moment and covariance tower.
The weighted covariance form diagonalizes over reduced rational frequencies.
-/

@[expose] public section

namespace LegendreConjecture.BilinearSieveCovariance

open Finset SieveHyperuniformity
open scoped NumberTheorySymbols

/-- Cross-covariance over the least common period of the two discrepancies. -/
noncomputable def crossCov (d₁ d₂ k : ℕ) : ℝ :=
  (∑ n ∈ range (Nat.lcm d₁ d₂), disc d₁ n * disc d₂ (n + k)) / Nat.lcm d₁ d₂

/-- Average discrepancy of modulus `g * a` in a residue class modulo `g`. -/
noncomputable def condExpDisc (g a n₀ : ℕ) : ℝ :=
  (∑ t ∈ range a, disc (g * a) (n₀ + g * t)) / a

/-- Average fractional square of modulus `g * a` in a residue class modulo `g`. -/
noncomputable def condExpFracSq (g a n₀ : ℕ) : ℝ :=
  (∑ t ∈ range a, fracSq (g * a) (n₀ + g * t)) / a

private theorem fracSq_congr {d n m : ℕ} (h : n ≡ m [MOD d]) :
    fracSq d n = fracSq d m := by
  unfold fracSq
  rw [h.pow 2]

private theorem disc_congr {d n m : ℕ} (h : n ≡ m [MOD d]) :
    disc d n = disc d m := by
  simp only [disc, fracSq_congr h, fracSq_congr (h.add_right 1)]

private theorem sum_range_fibers {A : Type*} [AddCommMonoid A] (g a : ℕ) (f : ℕ → A) :
    ∑ n ∈ range (g * a), f n = ∑ n ∈ range g, ∑ t ∈ range a, f (n + g * t) := by
  rw [Nat.mul_comm g a]
  simp only [← Fin.sum_univ_eq_sum_range]
  rw [sum_comm, ← Fintype.sum_prod_type (fun x : Fin a × Fin g ↦ f (x.2 + g * x.1))]
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl).symm

private theorem sum_range_zmod {N : ℕ} [NeZero N] {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) : ∑ n ∈ range N, f n = ∑ n : ZMod N, f n.val := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ N => exact (Fin.sum_univ_eq_sum_range f (N + 1)).symm

private theorem sum_range_crt {A : Type*} [CommSemiring A] {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (f h' : ℕ → A) :
    ∑ t ∈ range (a * b), f (t % a) * h' (t % b) =
      (∑ x ∈ range a, f x) * ∑ y ∈ range b, h' y := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a * b) := ⟨Nat.mul_ne_zero ha.ne' hb.ne'⟩
  rw [sum_range_zmod, sum_range_zmod, sum_range_zmod, sum_mul_sum,
    ← Fintype.sum_prod_type (fun x : ZMod a × ZMod b ↦ f x.1.val * h' x.2.val)]
  let e := ZMod.chineseRemainder h
  refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
  have h₁ : (e z).1.val = z.val % a := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact ZMod.val_natCast _ _
  have h₂ : (e z).2.val = z.val % b := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact ZMod.val_natCast _ _
  change _ = f (e z).1.val * h' (e z).2.val
  rw [h₁, h₂]

private theorem disc_fiber_mod (g a n t : ℕ) :
    disc (g * a) (n + g * (t % a)) = disc (g * a) (n + g * t) :=
  disc_congr (((Nat.mod_modEq t a).mul_left' g).add_left n)

private theorem condExpFracSq_periodic (g a : ℕ) :
    Function.Periodic (condExpFracSq g a) g := by
  intro n
  unfold condExpFracSq
  congr 1
  let f (t : ℕ) := fracSq (g * a) (n + g * t)
  have he : f a = f 0 :=
    fracSq_congr (by simp [Nat.ModEq, Nat.add_mod_right])
  change (∑ t ∈ range a, fracSq (g * a) (n + g + g * t)) = ∑ t ∈ range a, f t
  have ht (t : ℕ) : fracSq (g * a) (n + g + g * t) = f (t + 1) := by
    simp only [f, Nat.mul_succ]
    congr 1
    ac_rfl
  simp_rw [ht]
  have h₁ := Finset.sum_range_succ f a
  have h₂ := Finset.sum_range_succ' f a
  linarith

private theorem condExpDisc_eq_sub (g a n : ℕ) :
    condExpDisc g a n = condExpFracSq g a n - condExpFracSq g a (n + 1) := by
  unfold condExpDisc condExpFracSq disc
  simp only [sum_sub_distrib, sub_div, add_right_comm n]

/-- CRT separates the two discrepancies after conditioning on their common residue. -/
theorem crossCov_crt_factorization {g a b : ℕ} (hg : 0 < g) (ha : 0 < a)
    (hb : 0 < b) (hcop : Nat.Coprime a b) (k : ℕ) :
    crossCov (g * a) (g * b) k =
      (∑ n₀ ∈ range g, condExpDisc g a n₀ * condExpDisc g b (n₀ + k)) / g := by
  unfold crossCov condExpDisc
  rw [Nat.lcm_mul_left, hcop.lcm_eq_mul, sum_range_fibers]
  have hinner (n : ℕ) :
      (∑ t ∈ range (a * b), disc (g * a) (n + g * t) * disc (g * b) (n + g * t + k)) =
        (∑ t ∈ range a, disc (g * a) (n + g * t)) *
        ∑ t ∈ range b, disc (g * b) (n + k + g * t) := by
    simpa only [disc_fiber_mod, add_right_comm n] using
      sum_range_crt ha hb hcop (fun t ↦ disc (g * a) (n + g * t))
        (fun t ↦ disc (g * b) (n + k + g * t))
  simp_rw [hinner, div_mul_div_comm]
  rw [← sum_div]
  push_cast
  field_simp

private theorem fracSq_reflect {d n : ℕ} (hn : n ≤ d) :
    fracSq d (d - n) = fracSq d n := by
  have h : ((d - n : ℕ) : ℤ) ^ 2 ≡ (n : ℤ) ^ 2 [ZMOD (d : ℤ)] := by
    rw [Int.natCast_sub hn]
    rw [Int.modEq_iff_dvd]
    exact ⟨2 * (n : ℤ) - d, by ring⟩
  have hr : (((d - n) ^ 2 % d : ℕ) : ℤ) = ((n ^ 2 % d : ℕ) : ℤ) := by
    simpa [Int.ModEq, ← Int.natCast_emod] using h
  unfold fracSq
  rw [Int.natCast_inj.mp hr]

private theorem disc_reflect {d n : ℕ} (hn : n < d) :
    disc d (d - 1 - n) = -disc d n := by
  unfold disc
  rw [show d - 1 - n = d - (n + 1) by omega,
    show d - (n + 1) + 1 = d - n by omega,
    fracSq_reflect (by omega : n + 1 ≤ d), fracSq_reflect hn.le, neg_sub]

/-- Reflection through the middle of the base period negates the conditional discrepancy. -/
theorem condExpDisc_reflect {g a n₀ : ℕ} (hn : n₀ < g) :
    condExpDisc g a (g - 1 - n₀) = -condExpDisc g a n₀ := by
  unfold condExpDisc
  rw [← neg_div, ← sum_neg_distrib, ← sum_range_reflect]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hlt : t < a := mem_range.mp ht
  have hc : g * (a - 1 - t) + g * (t + 1) = g * a := by
    rw [← Nat.mul_add, show a - 1 - t + (t + 1) = a by omega]
  have hg : g * (t + 1) = g * t + g := Nat.mul_succ g t
  have heq : g - 1 - n₀ + g * (a - 1 - t) = g * a - 1 - (n₀ + g * t) := by
    omega
  rw [heq, disc_reflect (by omega)]

/-- On equal moduli, cross-covariance is autocovariance. -/
theorem crossCov_self (d k : ℕ) : crossCov d d k = sieveCov d k := by
  simp [crossCov, sieveCov]

/-! ### Rank of the projected covariance matrix -/

private theorem sum_reflection_pairs (g : ℕ) (f F : ℕ → ℝ)
    (h : ∀ i < g, f (g - 1 - i) = -f i) :
    (∑ i ∈ range g, f i * F i) =
      ∑ i ∈ range (g / 2), f i * (F i - F (g - 1 - i)) := by
  let m := g / 2
  let b := g - m
  have hm : b = m ∨ b = m + 1 := by dsimp [b, m]; omega
  have hfirst : (∑ i ∈ range b, f i * F i) = ∑ i ∈ range m, f i * F i := by
    obtain hb | hb := hm
    · rw [hb]
    · have hfix : g - 1 - m = m := by dsimp [b, m] at hb ⊢; omega
      have hlt : m < g := by dsimp [b, m] at hb ⊢; omega
      have hneg := h m hlt
      rw [hfix] at hneg
      have hz : f m = 0 := by linarith
      rw [hb, sum_range_succ, hz, zero_mul, add_zero]
  have htail : (∑ i ∈ range m, f (b + i) * F (b + i)) =
      ∑ i ∈ range m, -f i * F (g - 1 - i) := by
    rw [← sum_range_reflect (fun i ↦ f (b + i) * F (b + i)) m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hlt : i < g := by dsimp [m] at hi'; omega
    have he : b + (m - 1 - i) = g - 1 - i := by dsimp [b, m] at hi' ⊢; omega
    rw [he, h i hlt]
  conv_lhs =>
    rw [show g = b + m by dsimp [b, m]; omega, sum_range_add,
      hfirst, htail]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- Matrix of projected covariances for finite families of cofactors at a common base. -/
noncomputable def projectedCovarianceMatrix {m n : ℕ} (g k : ℕ)
    (a : Fin m → ℕ) (b : Fin n → ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ (∑ u ∈ range g, condExpDisc g (a i) u * condExpDisc g (b j) (u + k)) / g

/-- The projected pairing factors through the two-point reflection orbits. -/
theorem projectedCovarianceMatrix_rank_le {m n : ℕ} (g k : ℕ)
    (a : Fin m → ℕ) (b : Fin n → ℕ) : (projectedCovarianceMatrix g k a b).rank ≤ g / 2 := by
  let A : Matrix (Fin m) (Fin (g / 2)) ℝ := fun i u ↦ condExpDisc g (a i) u
  let B : Matrix (Fin (g / 2)) (Fin n) ℝ := fun u j ↦
    (condExpDisc g (b j) (u + k) - condExpDisc g (b j) (g - 1 - u + k)) / g
  have h : projectedCovarianceMatrix g k a b = A * B := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ u ∈ range g, condExpDisc g (a i) u * condExpDisc g (b j) (u + k)) / g =
      ∑ u : Fin (g / 2), condExpDisc g (a i) u *
        ((condExpDisc g (b j) (u + k) - condExpDisc g (b j) (g - 1 - u + k)) / g)
    rw [Fin.sum_univ_eq_sum_range (fun u ↦ condExpDisc g (a i) u *
      ((condExpDisc g (b j) (u + k) - condExpDisc g (b j) (g - 1 - u + k)) / g)) (g / 2),
      sum_reflection_pairs g _ _ (fun _ hu ↦ condExpDisc_reflect hu), sum_div]
    simp only [← mul_div_assoc]
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

private theorem sieveCov_mod_lag (g k : ℕ) : sieveCov g (k % g) = sieveCov g k := by
  unfold sieveCov
  simp only [disc_congr ((Nat.mod_modEq k g).add_left _)]

private theorem sieveCov_two_or_three_ne_zero {g : ℕ} (hg : g = 2 ∨ g = 3) (k : ℕ) :
    sieveCov g k ≠ 0 := by
  rw [← sieveCov_mod_lag g k]
  obtain rfl | rfl := hg
  · have hk := Nat.mod_lt k (by decide : 0 < 2)
    interval_cases (k % 2) <;> norm_num [sieveCov, sum_range_succ, disc, fracSq]
  · have hk := Nat.mod_lt k (by decide : 0 < 3)
    interval_cases (k % 3) <;> norm_num [sieveCov, sum_range_succ, disc, fracSq]

/-- At bases two and three the rank bound is attained when both families include cofactor one. -/
theorem projectedCovarianceMatrix_rank_one {m n g : ℕ} (hg : g = 2 ∨ g = 3) (k : ℕ)
    (a : Fin m → ℕ) (b : Fin n → ℕ) (i : Fin m) (j : Fin n)
    (ha : a i = 1) (hb : b j = 1) : (projectedCovarianceMatrix g k a b).rank = 1 := by
  let A := projectedCovarianceMatrix g k a b
  have hupper : A.rank ≤ 1 := by
    have h := projectedCovarianceMatrix_rank_le g k a b
    obtain rfl | rfl := hg <;> exact h
  have hval : A i j = sieveCov g k := by
    simp [A, projectedCovarianceMatrix, ha, hb, condExpDisc, sieveCov]
  let X : Matrix (Fin 1) (Fin 1) ℝ := A.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have hX : X = Matrix.diagonal (fun _ ↦ sieveCov g k) := by
    ext u v
    have huv : u = v := Subsingleton.elim _ _
    simp [X, hval, huv]
  have hrX : X.rank = 1 := by
    classical
    rw [hX, Matrix.rank_diagonal]
    simp [sieveCov_two_or_three_ne_zero hg k]
  have hl := Matrix.rank_submatrix_le A (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ j)
  exact le_antisymm hupper (hrX ▸ hl)

/-! ### Dyadic tower -/

private theorem sq_mod_two (n : ℕ) : n ^ 2 % 2 = n % 2 := by
  rw [pow_two, Nat.mul_mod]
  have h : n % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n % 2) <;> decide

private theorem fracSq_double {d : ℕ} (h : Odd d) (n : ℕ) :
    fracSq (2 * d) n + fracSq (2 * d) (n + d) = fracSq d n + 1 / 2 := by
  have hd : 0 < d := by have := Nat.odd_iff.mp h; omega
  let x := n ^ 2 % (2 * d)
  let y := (n + d) ^ 2 % (2 * d)
  let r := n ^ 2 % d
  have hxd : x % d = r := Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)
  have hyd : y % d = r := by
    change ((n + d) ^ 2 % (2 * d)) % d = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d 2)]
    exact ((Nat.modEq_add_modulus_iff).mpr (Nat.ModEq.refl n)).symm.pow 2
  have hx2 : x % 2 = n % 2 := by
    change (n ^ 2 % (2 * d)) % 2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d), sq_mod_two]
  have hy2 : y % 2 = (n + d) % 2 := by
    change ((n + d) ^ 2 % (2 * d)) % 2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 d), sq_mod_two]
  have hxy : x ≠ y := by
    have hh := Nat.odd_iff.mp h
    omega
  have hx : x < 2 * d := Nat.mod_lt _ (by omega)
  have hy : y < 2 * d := Nat.mod_lt _ (by omega)
  have hcases (z : ℕ) (hz : z < 2 * d) : z = z % d ∨ z = z % d + d := by
    by_cases hz' : z < d
    · exact Or.inl (Nat.mod_eq_of_lt hz').symm
    · rw [Nat.mod_eq_sub_mod (by omega : d ≤ z), Nat.mod_eq_of_lt (by omega : z - d < d)]
      exact Or.inr (by omega)
  have hs : x + y = 2 * r + d := by
    obtain h₁ | h₁ := hcases x hx <;> obtain h₂ | h₂ := hcases y hy <;> omega
  have hsR : (x : ℝ) + y = 2 * (r : ℝ) + d := by exact_mod_cast hs
  have hdR : (d : ℝ) ≠ 0 := by positivity
  change (x : ℝ) / ↑(2 * d) + (y : ℝ) / ↑(2 * d) = (r : ℝ) / d + 1 / 2
  push_cast
  field_simp
  linarith

private theorem lcm_double_right {d e : ℕ} (hd : Odd d) (he : Odd e) :
    Nat.lcm d (2 * e) = 2 * Nat.lcm d e := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd ((Nat.dvd_lcm_left d e).trans (dvd_mul_left _ _))
      (Nat.mul_dvd_mul_left 2 (Nat.dvd_lcm_right d e))
  · have hl := (hd.mul he).of_dvd_nat (Nat.lcm_dvd_mul d e)
    exact hl.coprime_two_left.mul_dvd_of_dvd_of_dvd
      ((dvd_mul_right 2 e).trans (Nat.dvd_lcm_right d (2 * e)))
      (Nat.lcm_dvd (Nat.dvd_lcm_left d (2 * e))
        ((dvd_mul_left e 2).trans (Nat.dvd_lcm_right d (2 * e))))

/-- Doubling an odd second modulus halves the cross-covariance at every lag. -/
theorem crossCov_dyadic_tower {d₁ d₂ : ℕ} (h₁ : Odd d₁) (h₂ : Odd d₂) (k : ℕ) :
    crossCov d₁ (2 * d₂) k = (1 / 2) * crossCov d₁ d₂ k := by
  let L := Nat.lcm d₁ d₂
  have hL₁ := Nat.dvd_lcm_left d₁ d₂
  have hL₂ : d₂ ∣ L := Nat.dvd_lcm_right d₁ d₂
  have hL₂odd : Odd (L / d₂) := by
    apply ((h₁.mul h₂).of_dvd_nat (Nat.lcm_dvd_mul d₁ d₂)).of_dvd_nat
    exact ⟨d₂, (Nat.div_mul_cancel hL₂).symm⟩
  have hd₁ (n : ℕ) : disc d₁ (n + L) = disc d₁ n :=
    disc_congr ((Nat.modEq_zero_iff_dvd.mpr hL₁).add_left n |>.trans (by rw [add_zero]))
  have hLmod : L ≡ d₂ [MOD 2 * d₂] := by
    have hmod : L / d₂ ≡ 1 [MOD 2] := Nat.odd_iff.mp hL₂odd
    simpa only [one_mul, Nat.div_mul_cancel hL₂] using hmod.mul_right' d₂
  have hd₂ (n : ℕ) :
      disc (2 * d₂) (n + k) + disc (2 * d₂) (n + L + k) = disc d₂ (n + k) := by
    rw [add_right_comm n, disc_congr (hLmod.add_left (n + k))]
    have hA := fracSq_double h₂ (n + k)
    have hB := fracSq_double h₂ (n + k + 1)
    simp only [disc]
    rw [add_right_comm (n + k)]
    linarith
  unfold crossCov
  rw [lcm_double_right h₁ h₂, show 2 * Nat.lcm d₁ d₂ = L * 2 from Nat.mul_comm 2 L,
    sum_range_fibers]
  simp only [sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one, hd₁,
    ← mul_add, hd₂]
  push_cast
  ring

/-- On the diagonal the dyadic law is half the original autocovariance. -/
theorem crossCov_dyadic_self {g : ℕ} (hg : Odd g) (k : ℕ) :
    crossCov g (2 * g) k = (1 / 2) * sieveCov g k := by
  rw [crossCov_dyadic_tower hg hg, crossCov_self]

/-! ### Prime-power means, variances, and cross-covariances -/

/-- The mean fractional square over a complete period. -/
noncomputable def meanFracSq (d : ℕ) : ℝ :=
  (∑ n ∈ range d, fracSq d n) / d

private theorem sum_Ico_fracSq_eq_mul_mean {p : ℕ} (hp : 0 < p) :
    ∑ t ∈ Ico 1 p, fracSq p t = (p : ℝ) * meanFracSq p := by
  unfold meanFracSq
  rw [← sum_range_add_sum_Ico _ hp, sum_range_one]
  have hpR : (p : ℝ) ≠ 0 := by positivity
  simp [fracSq]
  field_simp

private theorem unit_square_lift {p u a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : ¬p ∣ u) :
    condExpFracSq (p ^ (a + 1)) (p ^ b) u =
      fracSq (p ^ (a + 1)) u / (p : ℝ) ^ b +
        (1 - 1 / (p : ℝ) ^ b) / 2 := by
  let g := p ^ (a + 1)
  let s := p ^ b
  let j (t : ℕ) := ((u + g * t) ^ 2 % (g * s)) / g
  have hg : 0 < g := pow_pos hp.pos _
  have hs : 0 < s := pow_pos hp.pos _
  have hpg : p ∣ g := dvd_pow_self p (by omega)
  have hj (t : ℕ) : j t < s := by
    exact (Nat.div_lt_iff_lt_mul hg).mpr
      (by rw [mul_comm s]; exact Nat.mod_lt _ (Nat.mul_pos hg hs))
  have hf (t : ℕ) : (u + g * t) ^ 2 % (g * s) = u ^ 2 % g + g * j t := by
    have hc : u + g * t ≡ u [MOD g] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _)
    have hm : ((u + g * t) ^ 2 % (g * s)) % g = u ^ 2 % g :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_right g s)).trans (hc.pow 2)
    conv_lhs => rw [← Nat.mod_add_div ((u + g * t) ^ 2 % (g * s)) g, hm]
  have hinj (t v : ℕ) (ht : t < s) (hv : v < s) (heq : j t = j v) : t = v := by
    wlog htv : t ≤ v generalizing t v
    · exact (this v t hv ht heq.symm (by omega)).symm
    have hnv : u + g * t ≤ u + g * v := by gcongr
    have hmod : (u + g * t) ^ 2 ≡ (u + g * v) ^ 2 [MOD g * s] := by
      unfold Nat.ModEq
      rw [hf, hf, heq]
    have hsub : (u + g * v) ^ 2 - (u + g * t) ^ 2 =
        (u + g * v - (u + g * t)) * ((u + g * v) + (u + g * t)) := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hnv
      have hdiff : u + g * v - (u + g * t) = z := by omega
      rw [hdiff]
      apply Nat.sub_eq_of_eq_add
      conv_lhs => rw [hz]
      conv_rhs => rw [hz]
      ring
    have hndvd : ¬p ∣ (u + g * v) + (u + g * t) := by
      have hcon (x : ℕ) : u + g * x ≡ u [MOD p] :=
        (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl u)).of_dvd hpg
      have hmod' := (hcon v).add (hcon t)
      intro hbad
      have hbad' := Nat.modEq_zero_iff_dvd.mp (hmod'.symm.trans (Nat.modEq_zero_iff_dvd.mpr hbad))
      rw [← two_mul] at hbad'
      exact (hp.dvd_mul.mp hbad').elim (fun h₂ ↦ (ho.coprime_two_left.symm.dvd_of_dvd_mul_right
        (show p ∣ 1 * 2 by simpa using h₂) |> hp.not_dvd_one)) hu
    have hcop : (g * s).Coprime ((u + g * v) + (u + g * t)) := by
      change (p ^ (a + 1) * p ^ b).Coprime _
      rw [← pow_add]
      exact (hp.coprime_pow_of_not_dvd hndvd).symm
    have hdiv : g * s ∣ u + g * v - (u + g * t) :=
      hcop.dvd_of_dvd_mul_right (hsub ▸ (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hnv 2)).mp hmod)
    have hlt : u + g * v - (u + g * t) < g * s := by
      have hpv : g * v < g * s := Nat.mul_lt_mul_of_pos_left hv hg
      omega
    have hz : u + g * v - (u + g * t) = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    have he : g * t = g * v := by omega
    exact Nat.eq_of_mul_eq_mul_left hg he
  have hsum : ∑ t ∈ range s, (j t : ℝ) = ∑ t ∈ range s, (t : ℝ) := by
    have hj' : Set.MapsTo j (↑(range s) : Set ℕ) (↑(range s) : Set ℕ) :=
      fun t _ ↦ mem_range.mpr (hj t)
    have hi : Set.InjOn j (↑(range s) : Set ℕ) :=
      fun _ ht _ hv he ↦ hinj _ _ (mem_range.mp ht) (mem_range.mp hv) he
    have hsurj := (Finset.surjOn_of_injOn_of_card_le j hj' hi (le_refl (range s).card))
    exact Finset.sum_bij (fun t _ ↦ j t) (fun t ht ↦ hj' ht)
      (fun t ht v hv e ↦ hi ht hv e) (fun t ht ↦ by
        obtain ⟨v, hv, he⟩ := hsurj ht
        exact ⟨v, hv, he⟩) (fun _ _ ↦ rfl)
  have hsR : (s : ℝ) ≠ 0 := by positivity
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have hid : (∑ t ∈ range s, (t : ℝ)) * 2 = (s : ℝ) * (s - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two s)
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at h
    exact h
  rw [← Nat.cast_pow]
  change (∑ t ∈ range s, fracSq (g * s) (u + g * t)) / (s : ℝ) =
    fracSq g u / (s : ℝ) + (1 - 1 / (s : ℝ)) / 2
  unfold fracSq
  simp_rw [hf, Nat.cast_add, Nat.cast_mul, ← sum_div, sum_add_distrib, ← mul_sum, hsum,
    sum_const, card_range, nsmul_eq_mul]
  field_simp
  nlinarith

/-- The Jacobi moment contribution to the first moment at an odd prime. -/
noncomputable def primeMoment (p : ℕ) : ℝ :=
  if p % 4 = 3 then jacobiMoment p else 0

private theorem meanFracSq_one : meanFracSq 1 = 0 := by
  norm_num [meanFracSq, fracSq]

private theorem meanFracSq_prime {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    meanFracSq p = ((p : ℝ) - 1) / (2 * p) - primeMoment p / p := by
  have hp3 : 3 ≤ p := hp.odd_iff.mp ho
  have hdiv : ∑ e ∈ p.divisors with e % 4 = 3, jacobiMoment e = primeMoment p := by
    rw [hp.divisors, sum_filter, sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
    simp [primeMoment]
  unfold meanFracSq fracSq
  rw [← sum_div, sum_sq_mod_odd_squarefree hp3 ho hp.squarefree, hdiv]
  have hpR : (p : ℝ) ≠ 0 := by positivity
  field_simp

private theorem fracSq_mul_sq (p d n : ℕ) (hp : 0 < p) :
    fracSq (p ^ 2 * d) (p * n) = fracSq d n := by
  unfold fracSq
  rw [mul_pow, Nat.mul_mod_mul_left]
  push_cast
  have hpR : (p : ℝ) ≠ 0 := by positivity
  by_cases hd : d = 0
  · simp [hd]
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    field_simp

private theorem condExpFracSq_prime_zero {p : ℕ} (hp : p.Prime) (m : ℕ) :
    condExpFracSq p (p ^ (m + 1)) 0 = meanFracSq (p ^ m) := by
  have heq : p * p ^ (m + 1) = p ^ 2 * p ^ m := by
    rw [pow_succ, pow_two]
    ac_rfl
  unfold condExpFracSq meanFracSq
  rw [heq]
  simp only [zero_add, fracSq_mul_sq _ _ _ hp.pos]
  rw [pow_succ, sum_range_fibers]
  have hf (n t : ℕ) : fracSq (p ^ m) (n + p ^ m * t) = fracSq (p ^ m) n :=
    fracSq_congr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
  simp_rw [hf, sum_const, card_range, nsmul_eq_mul, ← mul_sum, Nat.cast_mul]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp

private theorem meanFracSq_prime_pow_step {p : ℕ} (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    meanFracSq (p ^ (m + 2)) =
      ((p : ℝ) - 1) / (2 * p) - primeMoment p / (p : ℝ) ^ (m + 2) +
        meanFracSq (p ^ m) / p := by
  let s := p ^ (m + 1)
  have heq : p ^ (m + 2) = p * s := pow_succ' p (m + 1)
  have hm : meanFracSq (p * s) = (∑ u ∈ range p, condExpFracSq p s u) / p := by
    unfold meanFracSq condExpFracSq
    rw [sum_range_fibers, ← sum_div, Nat.cast_mul]
    ring
  have hunit (u : ℕ) (hu : u ∈ Ico 1 p) :
      condExpFracSq p s u = fracSq p u / (s : ℝ) + (1 - 1 / (s : ℝ)) / 2 := by
    have hu' := mem_Ico.mp hu
    have hndvd : ¬p ∣ u := fun h ↦ (Nat.not_le_of_lt hu'.2) (Nat.le_of_dvd hu'.1 h)
    simpa only [pow_zero, zero_add, pow_one, Nat.cast_pow, s] using
      unit_square_lift (a := 0) (b := m + 1) hp ho hndvd
  rw [heq, hm, ← sum_range_add_sum_Ico _ hp.pos, sum_range_one,
    show condExpFracSq p s 0 = meanFracSq (p ^ m) from condExpFracSq_prime_zero hp m,
    sum_congr rfl hunit, sum_add_distrib, ← sum_div, sum_Ico_fracSq_eq_mul_mean hp.pos,
    sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one,
    meanFracSq_prime hp ho, pow_succ']
  have hs : (s : ℝ) = (p : ℝ) ^ (m + 1) := Nat.cast_pow p _
  rw [hs]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

/-- The first fractional-square moment at any odd prime power, including modulus one. -/
theorem sum_sq_mod_prime_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    meanFracSq (p ^ m) =
      (1 - 1 / (p : ℝ) ^ ((m + 1) / 2)) / 2 -
        primeMoment p * ((p : ℝ) ^ ((m + 1) / 2) - 1) /
          ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpR1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  induction m using Nat.twoStepInduction with
  | zero => norm_num [meanFracSq_one]
  | one =>
      norm_num only [Nat.reduceAdd, Nat.reduceDiv, pow_one]
      rw [meanFracSq_prime hp ho]
      field_simp
  | more m hm _ =>
      rw [meanFracSq_prime_pow_step hp ho, hm,
        show (m + 2 + 1) / 2 = (m + 1) / 2 + 1 by omega]
      simp only [pow_add, pow_one, pow_two]
      field_simp
      ring

private theorem midpoint_residue {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    4 * ((((d - 1) / 2) ^ 2 % d : ℕ) : ℝ) =
      if d % 4 = 1 then 3 * (d : ℝ) + 1 else (d : ℝ) + 1 := by
  split_ifs with h
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = 4 * t + 5 := ⟨d / 4 - 1, by omega⟩
    rw [show (4 * t + 5 - 1) / 2 = 2 * t + 2 by omega,
      show (2 * t + 2) ^ 2 = t * (4 * t + 5) + (3 * t + 4) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 * t + 4 < 4 * t + 5)]
    push_cast
    ring
  · have h' := Nat.odd_iff.mp ho
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = 4 * t + 3 := ⟨d / 4, by omega⟩
    rw [show (4 * t + 3 - 1) / 2 = 2 * t + 1 by omega,
      show (2 * t + 1) ^ 2 = t * (4 * t + 3) + (t + 1) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t + 1 < 4 * t + 3)]
    push_cast
    ring

private theorem variance_of_mean {d : ℕ} (hd : 3 ≤ d) (ho : Odd d) :
    sieveVar d = ((d : ℝ) ^ 2 - 1) / (6 * (d : ℝ) ^ 2) +
      (if d % 4 = 1 then 3 * (d : ℝ) + 1 else (d : ℝ) + 1) / (2 * (d : ℝ) ^ 2) -
      4 * meanFracSq d / d := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (d : ℝ) ≠ 0 := by positivity
  have h := congrArg (Int.cast (R := ℝ)) (variance_sum_odd hd1 ho)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Int.cast_sum] at h
  rw [discSqSum_eq_cube_mul_sieveVar hd1] at h
  have hm := midpoint_residue hd ho
  unfold meanFracSq fracSq
  rw [← sum_div]
  linear_combination (norm := (field_simp; ring)) h / (6 * (d : ℝ) ^ 3) +
    hm / (2 * (d : ℝ) ^ 2)

/-- The variance at every positive power of an odd prime. -/
theorem variance_odd_prime_pow {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hm : 1 ≤ m) :
    sieveVar (p ^ m) =
      ((p : ℝ) ^ (2 * m) - 1) / (6 * (p : ℝ) ^ (2 * m)) +
      (if p ^ m % 4 = 1 then 3 * (p : ℝ) ^ m + 1 else (p : ℝ) ^ m + 1) /
        (2 * (p : ℝ) ^ (2 * m)) -
      4 * ((1 - 1 / (p : ℝ) ^ ((m + 1) / 2)) / 2 -
        primeMoment p * ((p : ℝ) ^ ((m + 1) / 2) - 1) /
          ((p : ℝ) ^ m * ((p : ℝ) - 1))) / (p : ℝ) ^ m := by
  have hlarge : 3 ≤ p ^ m := (hp.odd_iff.mp ho).trans
    (by simpa using Nat.pow_le_pow_right hp.pos hm)
  rw [variance_of_mean hlarge ho.pow, sum_sq_mod_prime_pow hp ho, Nat.cast_pow,
    mul_comm 2 m, pow_mul]

/-- Zero-residue correction in projection from `p ^ (m + 2)` to `p`. -/
noncomputable def primePowerDelta (p m : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ) ^ (m + 1)) / 2 - meanFracSq (p ^ m)

/-- Closed correction term for every lag in the prime-to-power covariance. -/
theorem primePowerDelta_closed {p : ℕ} (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    primePowerDelta p m =
      ((p : ℝ) ^ ((m + 2) / 2) - 1) / (2 * (p : ℝ) ^ (m + 1)) +
        primeMoment p * ((p : ℝ) ^ ((m + 1) / 2) - 1) /
          ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
  rw [primePowerDelta, sum_sq_mod_prime_pow hp ho]
  have hpow : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ ((m + 1) / 2) * (p : ℝ) ^ ((m + 2) / 2) := by
    rw [← pow_add, show (m + 1) / 2 + (m + 2) / 2 = m + 1 by omega]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  rw [hpow]
  field_simp
  ring

private theorem condExpFracSq_prime_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (m n : ℕ) :
    condExpFracSq p (p ^ (m + 1)) n =
      fracSq p n / (p : ℝ) ^ (m + 1) + (1 - 1 / (p : ℝ) ^ (m + 1)) / 2 -
        if n % p = 0 then primePowerDelta p m else 0 := by
  rw [← (condExpFracSq_periodic p (p ^ (m + 1))).map_mod_nat n,
    ← fracSq_congr (Nat.mod_modEq n p)]
  split_ifs with h
  · rw [h, condExpFracSq_prime_zero hp]
    simp [fracSq, primePowerDelta]
  · have hndvd : ¬p ∣ n % p := by simpa [Nat.dvd_iff_mod_eq_zero] using h
    simpa only [zero_add, pow_one, sub_zero] using
      unit_square_lift (a := 0) (b := m + 1) hp ho hndvd

private theorem mod_succ_eq_zero_iff {p n : ℕ} (hp : 0 < p) :
    (n + 1) % p = 0 ↔ n % p = p - 1 := by
  rw [← (Nat.mod_modEq n p).add_right 1]
  have h := Nat.mod_lt n hp
  by_cases h' : n % p + 1 < p
  · rw [Nat.mod_eq_of_lt h']
    omega
  · have h'' : n % p + 1 = p := by omega
    rw [h'', Nat.mod_self]
    omega

private theorem condExpDisc_prime_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (m n : ℕ) :
    condExpDisc p (p ^ (m + 1)) n =
      disc p n / (p : ℝ) ^ (m + 1) +
        (if n % p = p - 1 then primePowerDelta p m else 0) -
        (if n % p = 0 then primePowerDelta p m else 0) := by
  rw [condExpDisc_eq_sub, condExpFracSq_prime_pow hp ho, condExpFracSq_prime_pow hp ho]
  simp only [mod_succ_eq_zero_iff hp.pos, disc, sub_div]
  ring

private theorem shifted_indicator_sum {p : ℕ} (hp : 0 < p) {r : ℕ} (hr : r < p)
    (k : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ n ∈ range p, f n * (if (n + k) % p = r then c else 0)) =
      f ((r + p - k % p) % p) * c := by
  let u := (r + p - k % p) % p
  have hu : u < p := Nat.mod_lt _ hp
  have hku : (u + k) % p = r := by
    have hk : k % p < p := Nat.mod_lt _ hp
    have he : (r + p - k % p) + k % p = r + p :=
      Nat.sub_add_cancel (by omega)
    calc
      (u + k) % p = ((r + p - k % p) + k % p) % p :=
        ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm)
      _ = r := by rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  have hiff (n : ℕ) (hn : n ∈ range p) : (n + k) % p = r ↔ n = u := by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hku⟩
    have hc : n + k ≡ u + k [MOD p] := h.trans hku.symm
    have hnu := hc.add_right_cancel' k
    unfold Nat.ModEq at hnu
    rw [Nat.mod_eq_of_lt (mem_range.mp hn), Nat.mod_eq_of_lt hu] at hnu
    exact hnu
  calc
    _ = ∑ n ∈ range p, if n = u then f n * c else 0 := by
      exact sum_congr rfl fun n hn ↦ by simp only [hiff n hn, mul_ite, mul_zero]
    _ = _ := by rw [sum_ite_eq', ite_eq_left (mem_range.mpr hu)]

/-- Every lag between an odd prime and a positive higher power of that prime. -/
theorem crossCov_prime_prime_pow {p : ℕ} (hp : p.Prime) (ho : Odd p) (m k : ℕ) :
    crossCov p (p ^ (m + 2)) k =
      sieveCov p k / (p : ℝ) ^ (m + 1) +
        (primePowerDelta p m / p) *
          (disc p ((p - 1 + p - k % p) % p) - disc p ((p - k % p) % p)) := by
  have h := crossCov_crt_factorization (g := p) (a := 1) (b := p ^ (m + 1))
    hp.pos (by decide) (pow_pos hp.pos _) (Nat.coprime_one_left _) k
  rw [Nat.mul_one, ← pow_succ'] at h
  rw [h]
  have hc (n : ℕ) : condExpDisc p 1 n = disc p n := by simp [condExpDisc]
  unfold sieveCov
  simp_rw [hc, condExpDisc_prime_pow hp ho, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib, ← mul_div_assoc, ← sum_div]
  rw [shifted_indicator_sum hp.pos (show p - 1 < p by have := hp.pos; omega),
    shifted_indicator_sum hp.pos hp.pos, zero_add]
  ring_nf
  simp only [add_comm k]
  ring

private theorem crossCov_self_zero (p : ℕ) : sieveCov p 0 = sieveVar p := by
  simp [sieveCov, sieveVar, sq]

private theorem disc_zero {p : ℕ} (hp : 1 < p) : disc p 0 = -1 / (p : ℝ) := by
  simp [disc, fracSq, Nat.mod_eq_of_lt hp, neg_div]

private theorem disc_last {p : ℕ} (hp : 1 < p) : disc p (p - 1) = 1 / (p : ℝ) := by
  have h := disc_reflect (n := 0) (show 0 < p by omega)
  simpa [disc_zero hp, neg_div] using h

/-- Zero-lag cross-covariance in the prime-power tower. -/
theorem crossCov_prime_prime_pow_zero {p : ℕ} (hp : p.Prime) (ho : Odd p) (m : ℕ) :
    crossCov p (p ^ (m + 2)) 0 =
      sieveVar p / (p : ℝ) ^ (m + 1) +
        ((p : ℝ) ^ ((m + 2) / 2) - 1) / (p : ℝ) ^ (m + 3) +
        2 * primeMoment p * ((p : ℝ) ^ ((m + 1) / 2) - 1) /
          ((p : ℝ) ^ (m + 2) * ((p : ℝ) - 1)) := by
  rw [crossCov_prime_prime_pow hp ho, crossCov_self_zero]
  simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_self,
    Nat.mod_eq_of_lt (show p - 1 < p by have := hp.pos; omega)]
  rw [disc_zero hp.one_lt, disc_last hp.one_lt, primePowerDelta, sum_sq_mod_prime_pow hp ho]
  have hpow : (p : ℝ) ^ (m + 1) = (p : ℝ) ^ ((m + 1) / 2) * (p : ℝ) ^ ((m + 2) / 2) := by
    rw [← pow_add, show (m + 1) / 2 + (m + 2) / 2 = m + 1 by omega]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  rw [show (p : ℝ) ^ (m + 3) = (p : ℝ) ^ (m + 1) * (p : ℝ) ^ 2 from
    pow_add (p : ℝ) (m + 1) 2, hpow, pow_add (p : ℝ) m 2]
  field_simp
  ring

/-- The first step in the zero-lag cross-covariance tower. -/
theorem crossCov_prime_square_zero {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    crossCov p (p ^ 2) 0 = sieveVar p / p + ((p : ℝ) - 1) / (p : ℝ) ^ 3 := by
  simpa using crossCov_prime_prime_pow_zero hp ho 0

/-- The second step includes the odd-character Jacobi moment. -/
theorem crossCov_prime_cube_zero {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    crossCov p (p ^ 3) 0 = sieveVar p / (p : ℝ) ^ 2 +
      ((p : ℝ) - 1) / (p : ℝ) ^ 4 + 2 * primeMoment p / (p : ℝ) ^ 3 := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  rw [crossCov_prime_prime_pow_zero hp ho 1]
  norm_num only [Nat.reduceAdd, Nat.reduceDiv, pow_one]
  field_simp

private theorem condExpFracSq_square_cube {p : ℕ} (hp : p.Prime) (ho : Odd p) (n : ℕ) :
    condExpFracSq (p ^ 2) p n =
      fracSq (p ^ 2) n / p + ((p : ℝ) - 1) / (2 * p) -
        if p ∣ n then ((p : ℝ) - 1) / (2 * p) - fracSq p (n / p) else 0 := by
  split_ifs with h
  · have hn := Nat.div_mul_cancel h
    obtain ⟨u, rfl⟩ := h
    have hu : p * u / p = u := Nat.mul_div_cancel_left _ hp.pos
    have h₀ : fracSq (p ^ 2) (p * u) = 0 := by simp [fracSq, mul_pow]
    have hf (t : ℕ) : fracSq (p ^ 2 * p) (p * u + p ^ 2 * t) = fracSq p u := by
      rw [show p * u + p ^ 2 * t = p * (u + p * t) by ring, fracSq_mul_sq _ _ _ hp.pos]
      exact fracSq_congr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl _))
    unfold condExpFracSq
    simp_rw [hf, sum_const, card_range, nsmul_eq_mul, hu, h₀]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring
  · have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    simpa only [Nat.reduceAdd, pow_one, sub_zero, show (1 - 1 / (p : ℝ)) / 2 =
      ((p : ℝ) - 1) / (2 * p) by field_simp] using
      unit_square_lift (a := 1) (b := 1) hp ho h

private theorem sum_shift_one {N : ℕ} (hN : 0 < N) (f g : ℕ → ℝ)
    (hg : Function.Periodic g N) :
    ∑ n ∈ range N, f n * g (n + 1) =
      ∑ n ∈ range N, f ((n + N - 1) % N) * g n := by
  let j (n : ℕ) := (n + 1) % N
  have hj : Set.MapsTo j (↑(range N) : Set ℕ) (↑(range N) : Set ℕ) :=
    fun n _ ↦ mem_range.mpr (Nat.mod_lt (n + 1) hN)
  have hi : Set.InjOn j (↑(range N) : Set ℕ) := by
    intro x hx y hy he
    have he' : x ≡ y [MOD N] :=
      (show x + 1 ≡ y + 1 [MOD N] from he).add_right_cancel' 1
    unfold Nat.ModEq at he'
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at he'
  have hsurj := Finset.surjOn_of_injOn_of_card_le j hj hi (le_refl (range N).card)
  refine Finset.sum_bij (fun n _ ↦ j n) (fun _ hn ↦ hj hn) (fun _ hx _ hy ↦ hi hx hy)
    (fun n hn ↦ by
      obtain ⟨v, hv, he⟩ := hsurj hn
      exact ⟨v, hv, he⟩) ?_
  intro n hn
  have hj' : j n ≡ n + 1 [MOD N] := Nat.mod_modEq _ _
  have hmod : (j n + N - 1) % N = n := by
    have he : j n + N - 1 + 1 = j n + N := by omega
    have hcon : j n + N - 1 + 1 ≡ n + 1 [MOD N] := by
      rw [he]
      exact (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl (j n))).symm.trans hj'
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hn)] using hcon.add_right_cancel' 1
  rw [hmod, hg.map_mod_nat]

private theorem fracSq_square_neighbor {p : ℕ} (hp : p.Prime) (t : ℕ) :
    fracSq (p ^ 2) (p * t + 1) = (1 + (p : ℝ) * ((2 * t) % p : ℕ)) / (p : ℝ) ^ 2 := by
  let v := (2 * t) % p
  have hv : v < p := Nat.mod_lt _ hp.pos
  have hlt : 1 + p * v < p ^ 2 := by
    have hle : p * (v + 1) ≤ p * p := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_succ] at hle
    nlinarith [hp.one_lt]
  have hc : (p * t + 1) ^ 2 ≡ 1 + p * v [MOD p ^ 2] := by
    rw [show (p * t + 1) ^ 2 = 1 + p * (2 * t) + p ^ 2 * t ^ 2 by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr (by
      simpa only [pow_two] using ((Nat.mod_modEq (2 * t) p).symm.mul_left' p).add_left 1)
  have he : (p * t + 1) ^ 2 % p ^ 2 = 1 + p * v :=
    by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt] using hc
  unfold fracSq
  rw [he]
  push_cast
  rfl

private theorem square_neighbor_sum {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : t < p) :
    disc (p ^ 2) ((p * t + p ^ 2 - 1) % p ^ 2) - disc (p ^ 2) (p * t) =
      if t = 0 then 2 / (p : ℝ) ^ 2 else ((p : ℝ) ^ 2 + 2) / (p : ℝ) ^ 2 := by
  have hp2 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
  have hpt : p * t < p ^ 2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left ht hp.pos
  split_ifs with h
  · subst t
    rw [mul_zero, zero_add, Nat.mod_eq_of_lt (by omega : p ^ 2 - 1 < p ^ 2),
      disc_last hp2, disc_zero hp2]
    push_cast
    ring
  · have hpos : 0 < p * t := Nat.mul_pos hp.pos (by omega)
    have hprev : (p * t + p ^ 2 - 1) % p ^ 2 = p * t - 1 := by
      rw [show p * t + p ^ 2 - 1 = (p * t - 1) + p ^ 2 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have hzero : fracSq (p ^ 2) (p * t) = 0 := by simp [fracSq, mul_pow]
    rw [hprev, disc, disc, show p * t - 1 + 1 = p * t by omega, hzero,
      show fracSq (p ^ 2) (p * t - 1) = fracSq (p ^ 2) (p * (p - t) + 1) by
        have hmul := Nat.mul_sub_left_distrib p p t
        have he : p ^ 2 - (p * t - 1) = p * (p - t) + 1 := by
          rw [pow_two] at hpt ⊢
          omega
        rw [← he, fracSq_reflect (by omega)], fracSq_square_neighbor hp,
      fracSq_square_neighbor hp]
    have hn (u : ℕ) (hu : 0 < u) (hu' : u < p) : 0 < (2 * u) % p := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hd := hp.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr hz)
      exact hd.elim (fun h₂ ↦ (ho.coprime_two_left.symm.dvd_of_dvd_mul_right
        (show p ∣ 1 * 2 by simpa using h₂) |> hp.not_dvd_one))
        (fun h' ↦ (Nat.not_le_of_lt hu') (Nat.le_of_dvd hu h'))
    have hs : (2 * (p - t)) % p + (2 * t) % p = p := by
      have hu := hn t (by omega) ht
      have hv := hn (p - t) (by omega) (by omega)
      have hul : (2 * t) % p < p := Nat.mod_lt _ hp.pos
      have hvl : (2 * (p - t)) % p < p := Nat.mod_lt _ hp.pos
      have hsum : ((2 * (p - t)) % p + (2 * t) % p) % p = 0 := by
        rw [← Nat.add_mod, show 2 * (p - t) + 2 * t = 2 * p by omega]
        simp
      by_cases hlt : (2 * (p - t)) % p + (2 * t) % p < p
      · rw [Nat.mod_eq_of_lt hlt] at hsum
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : p ≤ (2 * (p - t)) % p + (2 * t) % p),
          Nat.mod_eq_of_lt (by omega)] at hsum
        omega
    have hsR : (((2 * (p - t)) % p : ℕ) : ℝ) + (((2 * t) % p : ℕ) : ℝ) = p := by
      exact_mod_cast hs
    linear_combination ((p : ℝ) / (p : ℝ) ^ 2) * hsR

set_option maxHeartbeats 800000 in
-- The fiber-sum rearrangement and final real algebra share one proof.
/-- Zero-lag covariance between the square and cube of an odd prime. -/
theorem crossCov_prime_sq_cube {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    crossCov (p ^ 2) (p ^ 3) 0 = sieveVar (p ^ 2) / p + ((p : ℝ) - 1) / (p : ℝ) ^ 5 +
      ((p : ℝ) ^ 2 + 2) / (p : ℝ) ^ 4 * (-((p : ℝ) - 1) / (2 * p) + primeMoment p) := by
  let c := ((p : ℝ) - 1) / (2 * p)
  let B (n : ℕ) := if p ∣ n then c - fracSq p (n / p) else 0
  let f := disc (p ^ 2)
  let P := p ^ 2
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP : 0 < P := pow_pos hp.pos _
  have hF (n : ℕ) : condExpFracSq P p n = fracSq P n / p + c - B n :=
    condExpFracSq_square_cube hp ho n
  have hB : Function.Periodic B P := by
    intro n
    have hh := condExpFracSq_periodic P p n
    rw [hF, hF,
      fracSq_congr (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl n)).symm] at hh
    linarith
  have hD (n : ℕ) : condExpDisc P p n = f n / p + (B (n + 1) - B n) := by
    rw [condExpDisc_eq_sub, hF, hF]
    dsimp [f]
    rw [disc, sub_div]
    ring
  have hCRT := crossCov_crt_factorization (g := P) (a := 1) (b := p)
    hP (by decide) hp.pos (Nat.coprime_one_left p) 0
  rw [Nat.mul_one, ← pow_succ] at hCRT
  have hproj (n : ℕ) : condExpDisc P 1 n = f n := by simp [condExpDisc, f, P]
  have hCRT' :
      crossCov P (p ^ 3) 0 = sieveVar P / p +
        (∑ n ∈ range P, (f ((n + P - 1) % P) - f n) * B n) / P := by
    rw [hCRT]
    unfold sieveVar
    simp only [Nat.add_zero, hproj, hD, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      ← mul_div_assoc, ← sum_div, sum_shift_one hP f B hB]
    change ((∑ n ∈ range P, f n * f n) / (p : ℝ) + _) / (P : ℝ) =
      ((∑ n ∈ range P, f n ^ 2) / (P : ℝ)) / p + _
    simp only [sq, sub_mul, sum_sub_distrib]
    ring
  rw [hCRT']
  have hfib (u t : ℕ) : B (u + p * t) = if p ∣ u then c - fracSq p ((u + p * t) / p)
      else 0 := by
    have he : p ∣ u + p * t ↔ p ∣ u := by
      simp only [Nat.dvd_iff_mod_eq_zero, Nat.add_mul_mod_self_left]
    simp only [B, he]
  have hsum : (∑ n ∈ range P, (f ((n + P - 1) % P) - f n) * B n) =
      ∑ t ∈ range p, (f ((p * t + P - 1) % P) - f (p * t)) * (c - fracSq p t) := by
    calc
      _ = ∑ u ∈ range p, ∑ t ∈ range p,
          (f (((u + p * t) + P - 1) % P) - f (u + p * t)) * B (u + p * t) :=
        by simpa only [← pow_two p] using
          sum_range_fibers p p (fun n ↦ (f ((n + P - 1) % P) - f n) * B n)
      _ = _ := by
        rw [sum_eq_single 0]
        · simp [B, Nat.mul_div_cancel_left _ hp.pos]
        · intro u hu hne
          apply sum_eq_zero
          intro t _
          have hndvd : ¬p ∣ u := fun h ↦
            (Nat.not_le_of_lt (mem_range.mp hu)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h)
          simp [hfib, hndvd]
        · simp [hp.pos]
  rw [hsum]
  have hnbr (t : ℕ) (ht : t ∈ range p) :
      (f ((p * t + P - 1) % P) - f (p * t)) * (c - fracSq p t) =
        (if t = 0 then 2 / (p : ℝ) ^ 2 else ((p : ℝ) ^ 2 + 2) / (p : ℝ) ^ 2) *
          (c - fracSq p t) := by
    rw [show f ((p * t + P - 1) % P) - f (p * t) = _ from
      square_neighbor_sum hp ho (mem_range.mp ht)]
  rw [sum_congr rfl hnbr, ← sum_range_add_sum_Ico _ hp.pos, sum_range_one]
  have hs : ∑ t ∈ Ico 1 p, (c - fracSq p t) = -c + primeMoment p := by
    rw [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hp.pos,
      Nat.cast_one, sum_Ico_fracSq_eq_mul_mean hp.pos, meanFracSq_prime hp ho]
    dsimp [c]
    field_simp
    ring
  rw [sum_congr rfl (fun t ht ↦ by
    have hne : t ≠ 0 := by have := (mem_Ico.mp ht).1; omega
    rw [ite_eq_right hne]), ← mul_sum, hs]
  simp only [fracSq, zero_pow (by decide : (2 : ℕ) ≠ 0), Nat.zero_mod,
    Nat.cast_zero, zero_div, sub_zero, show (P : ℝ) = (p : ℝ) ^ 2 from Nat.cast_pow p _]
  dsimp [c]
  ring

/-! ### CRT projection and Jacobi moments -/

private lemma card_sqrts_zmod_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p) (x : ℕ) :
    (#{n : ZMod p | n ^ 2 = (x : ZMod p)} : ℤ) = 1 + jacobiSym (x : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  have h := legendreSym.card_sqrts p hp2 (x : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym] at h
  have hset : #{n : ZMod p | n ^ 2 = (x : ZMod p)} =
      {n : ZMod p | n ^ 2 = ((x : ℤ) : ZMod p)}.toFinset.card := by
    congr 1
    ext n
    simp
  rw [hset, h]
  ring

private lemma card_sqrts_zmod_mul_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hcop : a.Coprime b) (x : ℕ) :
    #{n : ZMod (a * b) | n ^ 2 = (x : ZMod (a * b))} =
      #{u : ZMod a | u ^ 2 = (x : ZMod a)} * #{v : ZMod b | v ^ 2 = (x : ZMod b)} := by
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun n _ ↦ e n) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_univ, true_and, mem_product] at hn ⊢
    have heq := congrArg e hn
    rw [map_pow, map_natCast] at heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro n₁ _ n₂ _ h
    exact e.injective h
  · intro ⟨u, v⟩ huv
    simp only [mem_product, mem_filter, mem_univ, true_and] at huv
    refine ⟨e.symm (u, v), ?_, e.apply_symm_apply (u, v)⟩
    simp only [mem_filter, mem_univ, true_and]
    apply e.injective
    rw [map_pow, map_natCast, e.apply_symm_apply]
    exact Prod.ext huv.1 huv.2

private lemma card_sqrts_odd_squarefree :
    ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ x : ℕ,
      (#{n : ZMod d | n ^ 2 = (x : ZMod d)} : ℤ) = ∑ e ∈ d.divisors, jacobiSym (x : ℤ) e := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro inst hodd hsf x
    by_cases hd1 : d = 1
    · subst hd1
      have hx (n : ZMod 1) : n ^ 2 = (x : ZMod 1) := Subsingleton.elim _ _
      simp [hx]
    · have hd0 : d ≠ 0 := hodd.pos.ne'
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d', rfl⟩ := hpd
      have hodd_p : Odd p := hodd.of_dvd_nat (dvd_mul_right p d')
      have hodd_d' : Odd d' := hodd.of_dvd_nat (dvd_mul_left d' p)
      have hsf_d' : Squarefree d' := hsf.squarefree_of_dvd (dvd_mul_left d' p)
      have hnotdvd : ¬ p ∣ d' := by
        intro h
        have hp2 : p * p ∣ p * d' := mul_dvd_mul_left p h
        exact hp.not_isUnit (hsf p hp2)
      have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
      have hd'_pos : 0 < d' := hodd_d'.pos
      have hd'_lt : d' < p * d' := lt_mul_of_one_lt_left hd'_pos hp.one_lt
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero d' := ⟨hd'_pos.ne'⟩
      have hmul := card_sqrts_zmod_mul_coprime hcop x
      rw [hmul, Nat.cast_mul, card_sqrts_zmod_prime hp hodd_p x,
        @ih d' hd'_lt inferInstance hodd_d' hsf_d' x]
      have hdiv_union : (p * d').divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
        ext e
        simp only [Nat.mem_divisors, mem_union, mem_image, ne_eq, mul_eq_zero, not_or]
        constructor
        · rintro ⟨he, hp0, hd'0⟩
          by_cases hpe : p ∣ e
          · right
            obtain ⟨k, rfl⟩ := hpe
            exact ⟨k, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp he, hd'0⟩, rfl⟩
          · left
            have hcop_pe : p.Coprime e := hp.coprime_iff_not_dvd.mpr hpe
            exact ⟨hcop_pe.symm.dvd_of_dvd_mul_left he, hd'0⟩
        · rintro (⟨he, hd'0⟩ | ⟨k, ⟨hk, hd'0⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right he p, hp.ne_zero, hd'0⟩
          · exact ⟨mul_dvd_mul_left p hk, hp.ne_zero, hd'0⟩
      have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro e he him
        obtain ⟨k, _, rfl⟩ := mem_image.mp him
        exact hnotdvd (dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors he))
      rw [hdiv_union, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel₀ hp.ne_zero h)]
      rw [add_mul, one_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro e' he'
      have he'0 : e' ≠ 0 := (Nat.pos_of_mem_divisors he').ne'
      rw [jacobiSym.mul_right' (x : ℤ) hp.ne_zero he'0]

private lemma sum_jacobiSym_prime_eq_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∑ r ∈ range p, jacobiSym (r : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  rw [sum_range_zmod]
  have hcast : ∀ x : ZMod p, jacobiSym (x.val : ℤ) p = quadraticChar (ZMod p) x := by
    intro x
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp
  simp_rw [hcast]
  exact quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp2)


private theorem jacobi_mod_congr {e x y : ℕ} (h : x ≡ y [MOD e]) :
    jacobiSym (x : ℤ) e = jacobiSym (y : ℤ) e := by
  apply jacobiSym.mod_left'
  unfold Nat.ModEq at h
  exact_mod_cast h

private theorem sum_jacobi_zero {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e) :
    ∑ r ∈ range e, (jacobiSym (r : ℤ) e : ℝ) = 0 := by
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  have hop := ho.of_dvd_nat (dvd_mul_right p m)
  have hom := ho.of_dvd_nat (dvd_mul_left m p)
  have hcop := hp.coprime_iff_not_dvd.mpr fun h ↦
    hp.not_isUnit (hs p (mul_dvd_mul_left p h))
  have h₀ : ∑ r ∈ range p, (jacobiSym (r : ℤ) p : ℝ) = 0 := by
    exact_mod_cast sum_jacobiSym_prime_eq_zero hp hop
  calc
    _ = ∑ r ∈ range (p * m), (jacobiSym ((r % p : ℕ) : ℤ) p : ℝ) *
        (jacobiSym ((r % m : ℕ) : ℤ) m : ℝ) := by
      apply sum_congr rfl
      intro r _
      rw [jacobiSym.mul_right' _ hp.ne_zero hom.pos.ne', Int.cast_mul,
        jacobi_mod_congr (Nat.mod_modEq r p), jacobi_mod_congr (Nat.mod_modEq r m)]
    _ = _ := by
      rw [sum_range_crt hp.pos hom.pos hcop (fun r ↦ (jacobiSym (r : ℤ) p : ℝ))
        (fun r ↦ (jacobiSym (r : ℤ) m : ℝ)), h₀, zero_mul]

private theorem zmod_pred_val {m : ℕ} [NeZero m] (z : ZMod m) :
    ((z - 1).val : ℝ) - z.val = -1 + if z = 0 then (m : ℝ) else 0 := by
  have hm := NeZero.pos m
  have h₁ : ∀ {m : ℕ} [NeZero m], ((-1 : ZMod m).val : ℝ) = (m : ℝ) - 1 := by
    intro m _
    cases m with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rw [ZMod.val_neg_one, Nat.cast_succ]; ring
  split_ifs with h
  · subst z
    rw [zero_sub, h₁, ZMod.val_zero, Nat.cast_zero]
    ring
  · have hlt : 1 < m := by
      by_contra! hle
      have he : m = 1 := by omega
      subst m
      exact h (Subsingleton.elim _ _)
    have hpos : 1 ≤ z.val := by
      exact Nat.one_le_iff_ne_zero.mpr (fun hz ↦ h ((ZMod.val_eq_zero z).mp hz))
    have hone : (1 : ZMod m).val = 1 := ZMod.val_one'' hlt.ne'
    rw [ZMod.val_sub (by simpa only [hone] using hpos), hone, Nat.cast_sub hpos, Nat.cast_one]
    ring

private theorem condExpFracSq_crt_sum {g m : ℕ} [NeZero m] (hg : 0 < g)
    (hcop : g.Coprime m) (n : ℕ) :
    condExpFracSq g m n = ((n ^ 2 % g : ℕ) : ℝ) / (g * m) +
      (∑ y : ZMod m, (((g : ZMod m)⁻¹ * y ^ 2 -
        ((g : ZMod m)⁻¹ * ((n ^ 2 % g : ℕ) : ZMod m))).val : ℝ)) / (m : ℝ) ^ 2 := by
  let x := n ^ 2 % g
  let u := ZMod.unitOfCoprime g hcop
  let c : ZMod m := (g : ZMod m)⁻¹ * (x : ZMod m)
  let W (y : ZMod m) : ℝ := ((((g : ZMod m)⁻¹ * y ^ 2 - c).val : ℕ) : ℝ)
  let e : ZMod m ≃ ZMod m := u.mulLeft.trans (Equiv.addRight (n : ZMod m))
  have he (z : ZMod m) : e z = (n : ZMod m) + g * z := by
    change (g : ZMod m) * z + n = _
    ring
  have hmul : (g : ZMod m) * (g : ZMod m)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one g hcop
  have hm := NeZero.pos m
  have hf (t : ℕ) :
      fracSq (g * m) (n + g * t) =
        ((x : ℝ) + g * W (e (t : ZMod m))) / ((g : ℝ) * m) := by
    let y := e (t : ZMod m)
    let v := ((g : ZMod m)⁻¹ * y ^ 2 - c).val
    have hlt : x + g * v < g * m := by
      have hx : x < g := Nat.mod_lt _ hg
      have hv : v < m := ZMod.val_lt _
      have hle : g * (v + 1) ≤ g * m := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at hle
      omega
    have h₁ : (n + g * t) ^ 2 ≡ x + g * v [MOD g] := by
      unfold Nat.ModEq
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x < g from Nat.mod_lt _ hg)]
      exact (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl n)).pow 2
    have h₂ : (n + g * t) ^ 2 ≡ x + g * v [MOD m] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      change ((n : ZMod m) + g * t) ^ 2 = (x : ZMod m) + g * (v : ZMod m)
      dsimp only [v]
      rw [ZMod.natCast_zmod_val]
      rw [mul_sub, ← mul_assoc, hmul, one_mul]
      dsimp only [c]
      rw [← mul_assoc, hmul, one_mul, show y = _ from he (t : ZMod m)]
      ring
    have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h₁, h₂⟩
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt hlt] at hmod
    unfold fracSq
    rw [hmod]
    push_cast
    rfl
  change condExpFracSq g m n = (x : ℝ) / ((g : ℝ) * m) + (∑ y : ZMod m, W y) / (m : ℝ) ^ 2
  have hsum : (∑ t ∈ range m, W (e (t : ZMod m))) = ∑ y : ZMod m, W y := by
    rw [sum_range_zmod]
    simp only [ZMod.natCast_zmod_val]
    exact Fintype.sum_equiv e _ _ fun t ↦ rfl
  unfold condExpFracSq
  simp_rw [hf, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hsum]
  have hgR : (g : ℝ) ≠ 0 := by positivity
  have hmR : (m : ℝ) ≠ 0 := by positivity
  field_simp

private theorem crt_legendre_step {g m : ℕ} [NeZero m] (hcop : g.Coprime m)
    (ho : Odd m) (hs : Squarefree m) (j : ℕ) :
    let F (k : ℕ) := ∑ y : ZMod m,
      (((g : ZMod m)⁻¹ * y ^ 2 - (k : ZMod m)).val : ℝ)
    F (j + 1) - F j =
      (m : ℝ) * ∑ e ∈ m.divisors.erase 1, (jacobiSym (g : ℤ) e : ℝ) *
        (jacobiSym (j : ℤ) e : ℝ) := by
  dsimp only
  rw [← sum_sub_distrib]
  simp only [Nat.cast_add, Nat.cast_one, ← sub_sub, zmod_pred_val, sum_add_distrib,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have heq (y : ZMod m) :
      (g : ZMod m)⁻¹ * y ^ 2 - (j : ZMod m) = 0 ↔ y ^ 2 = (g * j : ℕ) := by
    rw [sub_eq_zero, Nat.cast_mul]
    have hmul : (g : ZMod m) * (g : ZMod m)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one g hcop
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (fun x : ZMod m ↦ (g : ZMod m) * x) h
      simpa only [← mul_assoc, hmul, one_mul] using h'
    · simp only [h, ← mul_assoc, mul_comm ((g : ZMod m)⁻¹) (g : ZMod m), hmul, one_mul]
  simp only [heq, ← sum_filter, sum_const, nsmul_eq_mul]
  have hr : (#{n : ZMod m | n ^ 2 = (g * j : ℕ)} : ℝ) =
      ∑ e ∈ m.divisors, (jacobiSym ((g * j : ℕ) : ℤ) e : ℝ) := by
    exact_mod_cast card_sqrts_odd_squarefree m ho hs (g * j)
  rw [hr, ← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (NeZero.ne m))]
  simp only [jacobiSym.one_right, Int.cast_one, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  ring

/-- CRT subinterval projection for odd squarefree fibers. -/
theorem condExpFracSq_odd_squarefree_crt {g m : ℕ} (hg : 0 < g)
    (hcop : g.Coprime m) (ho : Odd m) (hs : Squarefree m) (n : ℕ) :
    let x := n ^ 2 % g
    let c := ((g : ZMod m)⁻¹ * (x : ZMod m)).val
    condExpFracSq g m n - condExpFracSq g m 0 = (x : ℝ) / (g * m) +
      (∑ e ∈ m.divisors.erase 1, (jacobiSym (g : ℤ) e : ℝ) *
        ∑ j ∈ range c, (jacobiSym (j : ℤ) e : ℝ)) / m := by
  let x := n ^ 2 % g
  let c := ((g : ZMod m)⁻¹ * (x : ZMod m)).val
  have : NeZero m := ⟨ho.pos.ne'⟩
  let F (k : ℕ) := ∑ y : ZMod m,
    (((g : ZMod m)⁻¹ * y ^ 2 - (k : ZMod m)).val : ℝ)
  have hn := condExpFracSq_crt_sum hg hcop n
  have hn₀ := condExpFracSq_crt_sum hg hcop 0
  have hF : condExpFracSq g m n = (x : ℝ) / (g * m) + F c / (m : ℝ) ^ 2 := by
    simpa only [F, c, x, ZMod.natCast_zmod_val] using hn
  have hF₀ : condExpFracSq g m 0 = F 0 / (m : ℝ) ^ 2 := by
    simpa [F] using hn₀
  have ht : F c - F 0 = (m : ℝ) *
      ∑ e ∈ m.divisors.erase 1, (jacobiSym (g : ℤ) e : ℝ) *
        ∑ j ∈ range c, (jacobiSym (j : ℤ) e : ℝ) := by
    calc
      _ = ∑ j ∈ range c, (F (j + 1) - F j) := by
        have h₁ := Finset.sum_range_sub' F c
        rw [sum_sub_distrib] at h₁ ⊢
        linarith
      _ = _ := by
        have hstep (j : ℕ) : F (j + 1) - F j = (m : ℝ) *
            ∑ e ∈ m.divisors.erase 1, (jacobiSym (g : ℤ) e : ℝ) *
              (jacobiSym (j : ℤ) e : ℝ) := crt_legendre_step hcop ho hs j
        simp_rw [hstep, ← mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  dsimp only
  rw [hF, hF₀]
  have hmR : (m : ℝ) ≠ 0 := by have := ho.pos; positivity
  linear_combination (norm := (field_simp; ring)) ht / (m : ℝ) ^ 2

/-- For an odd prime fiber the CRT projection uses one partial Legendre sum. -/
theorem condExpFracSq_odd_prime_crt {g q : ℕ} (hg : 0 < g)
    (hq : q.Prime) (ho : Odd q) (hcop : g.Coprime q) (n : ℕ) :
    let x := n ^ 2 % g
    let c := ((g : ZMod q)⁻¹ * (x : ZMod q)).val
    condExpFracSq g q n - condExpFracSq g q 0 = (x : ℝ) / (g * q) +
      (jacobiSym (g : ℤ) q : ℝ) * (∑ j ∈ range c, (jacobiSym (j : ℤ) q : ℝ)) / q := by
  have h := condExpFracSq_odd_squarefree_crt hg hcop ho hq.squarefree n
  dsimp only at h ⊢
  rw [hq.divisors, erase_insert (by simpa [eq_comm] using hq.ne_one)] at h
  simpa only [sum_singleton] using h

private theorem jacobi_reflected {e n : ℕ} (ho : Odd e) (hn : n ≤ e) :
    (jacobiSym ((e - n : ℕ) : ℤ) e : ℝ) =
      (ZMod.χ₄ (e : ℤ) : ℝ) * (jacobiSym (n : ℤ) e : ℝ) := by
  rw [Int.natCast_sub hn, jacobiSym.mod_left' (show ((e : ℤ) - n) % e = (-(n : ℤ)) % e by
    rw [show (e : ℤ) - n = -(n : ℤ) + e by ring, Int.add_emod_right]),
    jacobiSym.neg (n : ℤ) ho, Int.cast_mul, Int.cast_natCast]

private theorem sum_mul_mod_perm {e a : ℕ} {A : Type*} [AddCommMonoid A]
    (he : 0 < e) (ha : a.Coprime e) (f : ℕ → A) :
    ∑ n ∈ range e, f ((a * n) % e) = ∑ n ∈ range e, f n := by
  have : NeZero e := ⟨he.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  rw [sum_range_zmod, sum_range_zmod]
  refine Fintype.sum_equiv u.mulLeft _ _ ?_
  intro n
  change f ((a * n.val) % e) = f (((a : ZMod e) * n).val)
  rw [← ZMod.val_natCast (n := e) (a * n.val), Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem jacobi_weighted_multiplication {a e : ℕ} (he : 0 < e) (hc : a.Coprime e) :
    (∑ n ∈ range e, (((a * n) % e : ℕ) : ℝ) * (jacobiSym (n : ℤ) e : ℝ)) =
      (jacobiSym (a : ℤ) e : ℝ) * ∑ n ∈ range e, (n : ℝ) * (jacobiSym (n : ℤ) e : ℝ) := by
  have hs : (jacobiSym (a : ℤ) e : ℝ) ^ 2 = 1 := by
    exact_mod_cast jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast, hc.gcd_eq_one])
  rw [← sum_mul_mod_perm he hc (fun n ↦ (n : ℝ) * (jacobiSym (n : ℤ) e : ℝ)), mul_sum]
  apply sum_congr rfl
  intro n _
  rw [jacobi_mod_congr (Nat.mod_modEq (a * n) e), Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  linear_combination -((((a * n) % e : ℕ) : ℝ) * (jacobiSym (n : ℤ) e : ℝ)) * hs

private theorem jacobi_weighted_moment {e : ℕ} (he : 0 < e) :
    ∑ n ∈ range e, (n : ℝ) * (jacobiSym (n : ℤ) e : ℝ) = -(e : ℝ) * jacobiMoment e := by
  unfold jacobiMoment
  rw [← sum_range_add_sum_Ico _ he, sum_range_one, Nat.cast_zero, zero_mul, zero_add]
  have h : (e : ℝ) ≠ 0 := by positivity
  field_simp

private theorem jacobi_prefix_mod {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e)
    (k : ℕ) :
    ∑ j ∈ range k, (jacobiSym (j : ℤ) e : ℝ) =
      ∑ j ∈ range (k % e), (jacobiSym (j : ℤ) e : ℝ) := by
  let f (n : ℕ) := (jacobiSym (n : ℤ) e : ℝ)
  let t := k / e
  have hper (j r : ℕ) : f (j + e * r) = f j := by
    dsimp only [f]
    rw [jacobi_mod_congr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl j))]
  have hperiod : ∑ j ∈ range (e * t), f j = 0 := by
    rw [sum_range_fibers]
    simp_rw [hper, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    rw [show (∑ j ∈ range e, f j) = 0 from sum_jacobi_zero he ho hs, mul_zero]
  change ∑ j ∈ range k, f j = ∑ j ∈ range (k % e), f j
  conv_lhs => rw [← Nat.div_add_mod k e, sum_range_add, hperiod, zero_add]
  exact sum_congr rfl fun j _ ↦ by rw [Nat.add_comm (e * t), hper]

private theorem inverse_cutoff_mod {g m e c : ℕ} (hm : 0 < m) (hcop : g.Coprime m)
    (hed : e ∣ m) (hc : c < e) (hinv : g * c ≡ 1 [MOD e]) :
    ((g : ZMod m)⁻¹).val % e = c := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (ZMod.natCast_eq_natCast_iff (g * ((g : ZMod m)⁻¹).val) 1 m).mp (by
    simp only [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one g hcop)
  have hecop : e.Coprime g := hcop.symm.coprime_dvd_left hed
  have he := Nat.ModEq.cancel_left_of_coprime hecop.gcd_eq_one ((h.of_dvd hed).trans hinv.symm)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hc] using he

/-! ### The class-number laws at bases two and three -/

private theorem jacobi_upper_reflect {e r s : ℕ} (he : 1 < e) (ho : Odd e)
    (hr : 0 < r) (hrs : r + s = e + 1) :
    (∑ n ∈ Ico s e, (jacobiSym (n : ℤ) e : ℝ)) =
      (ZMod.χ₄ (e : ℤ) : ℝ) * ∑ n ∈ range r, (jacobiSym (n : ℤ) e : ℝ) := by
  rw [← sum_range_add_sum_Ico _ hr, sum_range_one, Nat.cast_zero, jacobiSym.zero_left he,
    Int.cast_zero, zero_add, mul_sum]
  symm
  refine sum_bij (fun n _ ↦ e - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Ico] at hn ⊢
    omega
  · intro n hn m hm heq
    simp only [mem_Ico] at hn hm
    omega
  · intro n hn
    simp only [mem_Ico] at hn
    exact ⟨e - n, by simp only [mem_Ico]; omega, by omega⟩
  · intro n hn
    exact (jacobi_reflected ho (by have := (mem_Ico.mp hn).2; omega)).symm

private theorem jacobi_half_prefix {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e) :
    ∑ j ∈ range ((e + 1) / 2), (jacobiSym (j : ℤ) e : ℝ) =
      if e % 4 = 3 then (2 - (jacobiSym (2 : ℤ) e : ℝ)) * jacobiMoment e else 0 := by
  let r := (e + 1) / 2
  let f (n : ℕ) := (jacobiSym (n : ℤ) e : ℝ)
  let ε := (ZMod.χ₄ (e : ℤ) : ℝ)
  let U := ∑ n ∈ Ico r e, f n
  let S := ∑ n ∈ range r, f n
  have ho' := Nat.odd_iff.mp ho
  have hr : r < e := by dsimp [r]; omega
  have hr' : 0 < r := by dsimp [r]; omega
  have htotal : S + U = 0 :=
    (sum_range_add_sum_Ico f hr.le).trans (sum_jacobi_zero he ho hs)
  have hreflect : U = ε * S :=
    jacobi_upper_reflect he ho hr' (by dsimp only [r]; omega)
  have htwice (n : ℕ) (hn : n ∈ range e) :
      (((2 * n) % e : ℕ) : ℝ) * f n =
        2 * ((n : ℝ) * f n) - if n ∈ Ico r e then (e : ℝ) * f n else 0 := by
    have hne := mem_range.mp hn
    by_cases h : n < r
    · have hlt : 2 * n < e := by dsimp [r] at h; omega
      simp [Nat.mod_eq_of_lt hlt, show n ∉ Ico r e by simp [not_le.mpr h]]
      ring
    · have hge : e ≤ 2 * n := by dsimp [r] at h; omega
      have hlt : 2 * n - e < e := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt, Nat.cast_sub hge,
        ite_eq_left (mem_Ico.mpr ⟨by omega, hne⟩)]
      push_cast
      ring
  have hweight := jacobi_weighted_multiplication ho.pos ho.coprime_two_left
  rw [sum_congr rfl htwice, sum_sub_distrib, ← mul_sum,
    show (∑ n ∈ range e, if n ∈ Ico r e then (e : ℝ) * f n else 0) = (e : ℝ) * U by
      have hfilt : (range e).filter (fun n ↦ n ∈ Ico r e) = Ico r e := by
        ext n
        simp only [mem_filter, mem_range, mem_Ico]
        tauto
      rw [← sum_filter, hfilt, ← mul_sum],
    jacobi_weighted_moment ho.pos] at hweight
  change S = _
  have hnR : (e : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · have hε : ε = -1 := by simp [ε, ZMod.χ₄_nat_three_mod_four h]
    rw [hε, neg_one_mul] at hreflect
    rw [hreflect] at hweight
    linear_combination (norm := (field_simp; ring_nf)) hweight / (e : ℝ)
  · have h₁ : e % 4 = 1 := by omega
    have hε : ε = 1 := by simp [ε, ZMod.χ₄_nat_one_mod_four h₁]
    rw [hε, one_mul] at hreflect
    linarith

private theorem condExpDisc_add_base (g a n : ℕ) :
    condExpDisc g a (n + g) = condExpDisc g a n := by
  rw [condExpDisc_eq_sub, condExpDisc_eq_sub, condExpFracSq_periodic g a n,
    add_right_comm n, condExpFracSq_periodic g a (n + 1)]

private theorem condExpDisc_two (a n : ℕ) :
    condExpDisc 2 a n = (-1 : ℝ) ^ n * condExpDisc 2 a 0 := by
  have h₁ : condExpDisc 2 a 1 = -condExpDisc 2 a 0 :=
    condExpDisc_reflect (n₀ := 0) (by decide : 0 < 2)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using h₁
  | more n hn _ => rw [condExpDisc_add_base, hn, pow_add]; ring

private theorem crossCov_two_scalar {a : ℕ} (ha : 0 < a) :
    crossCov 2 (2 * a) 0 = -condExpDisc 2 a 0 / 2 := by
  have h := crossCov_crt_factorization (g := 2) (a := 1) (b := a)
    (by decide) (by decide) ha (Nat.coprime_one_left a) 0
  rw [Nat.mul_one] at h
  rw [h, show range 2 = {0, 1} by decide]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton, add_zero]
  rw [condExpDisc_two a 1]
  have h₀ : condExpDisc 2 1 0 = -(1 / 2 : ℝ) := by norm_num [condExpDisc, disc, fracSq]
  have h₁ : condExpDisc 2 1 1 = (1 / 2 : ℝ) := by norm_num [condExpDisc, disc, fracSq]
  rw [h₀, h₁]
  ring

/-- At base two the projected lag kernel factors through one scalar per modulus. -/
theorem crossCov_two_rank_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) (k : ℕ) :
    crossCov (2 * a) (2 * b) k =
      (-1 : ℝ) ^ k * 4 * crossCov 2 (2 * a) 0 * crossCov 2 (2 * b) 0 := by
  rw [crossCov_crt_factorization (by decide) ha hb hcop, crossCov_two_scalar ha,
    crossCov_two_scalar hb, show range 2 = {0, 1} by decide]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton, zero_add]
  conv_lhs =>
    rw [condExpDisc_two a 1, condExpDisc_two b k, condExpDisc_two b (1 + k), pow_add]
  ring

/-- The base-two covariance in terms of Jacobi moments of odd squarefree divisors. -/
theorem crossCov_two_odd_squarefree {m : ℕ} (ho : Odd m) (hs : Squarefree m) :
    crossCov 2 (2 * m) 0 = (1 / (4 * (m : ℝ))) *
      (1 + 2 * ∑ e ∈ m.divisors with e % 4 = 3,
        (jacobiSym (2 : ℤ) e : ℝ) * (2 - (jacobiSym (2 : ℤ) e : ℝ)) * jacobiMoment e) := by
  have h := condExpFracSq_odd_squarefree_crt (by decide : 0 < 2)
    ho.coprime_two_left ho hs 1
  norm_num only [one_pow, Nat.reduceMod, Nat.cast_one, mul_one] at h
  have hsum : (∑ e ∈ m.divisors.erase 1, (jacobiSym (2 : ℤ) e : ℝ) *
      ∑ j ∈ range (((2 : ZMod m)⁻¹).val), (jacobiSym (j : ℤ) e : ℝ)) =
        ∑ e ∈ m.divisors with e % 4 = 3,
          (jacobiSym (2 : ℤ) e : ℝ) * (2 - (jacobiSym (2 : ℤ) e : ℝ)) * jacobiMoment e := by
    rw [sum_filter]
    have hmem := Nat.one_mem_divisors.mpr ho.pos.ne'
    conv_rhs => rw [← add_sum_erase _ _ hmem]
    norm_num only [Nat.reduceMod, Nat.reduceEqDiff, ite_false, zero_add]
    apply sum_congr rfl
    intro e he
    have hdiv := Nat.dvd_of_mem_divisors (mem_erase.mp he).2
    have hne := (mem_erase.mp he).1
    have hoe := ho.of_dvd_nat hdiv
    have heo := Nat.odd_iff.mp hoe
    have he1 : 1 < e := by have := hoe.pos; omega
    have hc : (e + 1) / 2 < e := by omega
    have hmod : 2 * ((e + 1) / 2) ≡ 1 [MOD e] := by
      unfold Nat.ModEq
      rw [show 2 * ((e + 1) / 2) = 1 + e by omega, Nat.add_mod_right]
    rw [jacobi_prefix_mod he1 hoe (hs.squarefree_of_dvd hdiv),
      show ((2 : ZMod m)⁻¹).val % e = (e + 1) / 2 by
        simpa only [Nat.cast_ofNat] using
          inverse_cutoff_mod ho.pos ho.coprime_two_left hdiv hc hmod,
      jacobi_half_prefix he1 hoe (hs.squarefree_of_dvd hdiv)]
    split_ifs <;> ring
  rw [crossCov_two_scalar ho.pos, condExpDisc_eq_sub]
  have h' : (-(condExpFracSq 2 m 0 - condExpFracSq 2 m 1)) = condExpFracSq 2 m 1 -
      condExpFracSq 2 m 0 := neg_sub _ _
  rw [h', h, hsum]
  ring

/-- The three residue-class branches of the base-two prime law. -/
theorem crossCov_two_prime {q : ℕ} (hq : q.Prime) (ho : Odd q) :
    crossCov 2 (2 * q) 0 = (1 / (4 * (q : ℝ))) *
      (if q % 4 = 1 then 1
        else if q % 8 = 3 then 1 - 6 * jacobiMoment q else 1 + 2 * jacobiMoment q) := by
  rw [crossCov_two_odd_squarefree ho hq.squarefree, hq.divisors, sum_filter,
    sum_insert (by simpa using hq.ne_one.symm), sum_singleton]
  have ho' := Nat.odd_iff.mp ho
  by_cases h : q % 4 = 1
  · simp [h]
  · have h' : q % 4 = 3 := by omega
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    by_cases h₃ : q % 8 = 3
    · simp [h', h₃, ho', hq.ne_zero]
      ring
    · have h₇ : q % 8 = 7 := by omega
      simp [h', h₇, ho', hq.ne_zero]
      ring

private theorem jacobi_three_residue (n : ℕ) :
    (jacobiSym (n : ℤ) 3 : ℝ) = if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  rw [← jacobi_mod_congr (Nat.mod_modEq n 3)]
  have hn : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have htwo : jacobiSym 2 3 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd (3 : ℕ)), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  interval_cases (n % 3) <;> norm_num [jacobiSym.zero_left (by decide : 1 < 3),
    jacobiSym.one_left, htwo]

private theorem sum_range_ite_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b e : ℕ}
    (h : b ≤ e) :
    (∑ n ∈ range e, if n ∈ Ico a b then f n else 0) = ∑ n ∈ Ico a b, f n := by
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_range, mem_Ico]
  omega

private theorem jacobi_three_block {e : ℕ} (hn : e % 3 ≠ 0) (n : ℕ) :
    (∑ j ∈ range 3, ((n + e * j : ℕ) : ℝ) * (jacobiSym ((n + e * j : ℕ) : ℤ) 3 : ℝ)) =
      (if e % 3 = 1 then (1 : ℝ) else -1) * (e : ℝ) *
        ((if n % 3 = 3 - e % 3 then 3 else 0) - 1) := by
  have hh (j : ℕ) : (n + e * j) % 3 = (n % 3 + e % 3 * j) % 3 := by
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
    simp only [Nat.add_mod_mod, Nat.mul_mod_mod]
  simp only [sum_range_succ, sum_range_zero, zero_add, jacobi_three_residue, hh]
  have h₁ : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have h₂ : e % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases (e % 3) <;> interval_cases (n % 3) <;> norm_num at * <;> ring

private theorem jacobi_three_moment {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e)
    (hc : Nat.Coprime 3 e) (hev : e % 4 = 1) :
    jacobiMoment (3 * e) = -(∑ n ∈ Ico ((e + 2) / 3) ((2 * e + 2) / 3),
      (jacobiSym (n : ℤ) e : ℝ)) := by
  let r := (e + 2) / 3
  let s := (2 * e + 2) / 3
  let f (n : ℕ) := (jacobiSym (n : ℤ) e : ℝ)
  let ε := (jacobiSym (3 : ℤ) e : ℝ)
  let σ : ℝ := if e % 3 = 1 then 1 else -1
  have hn : e % 3 ≠ 0 := fun h ↦
    (Nat.prime_three.coprime_iff_not_dvd.mp hc) (Nat.dvd_iff_mod_eq_zero.mpr h)
  have hε : ε = σ := by
    dsimp only [ε, σ]
    have h := jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hev
    norm_num only [Nat.cast_ofNat] at h
    rw [h, jacobi_three_residue]
    by_cases h₁ : e % 3 = 1
    · simp [h₁]
    · have h₂ : e % 3 = 2 := by omega
      simp [h₂]
  have hσ : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hsle : s ≤ e := by dsimp [s]; omega
  have hmid (n : ℕ) (hn' : n < e) : ((3 * n) % e) % 3 = 3 - e % 3 ↔ n ∈ Ico r s := by
    simp only [mem_Ico, r, s]
    by_cases hlow : 3 * n < e
    · rw [Nat.mod_eq_of_lt hlow, Nat.mul_mod_right]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : e ≤ 3 * n)]
      by_cases hmiddle : 3 * n < 2 * e
      · rw [Nat.mod_eq_of_lt (by omega : 3 * n - e < e)]
        omega
      · rw [Nat.mod_eq_sub_mod (by omega : e ≤ 3 * n - e),
          Nat.mod_eq_of_lt (by omega : 3 * n - e - e < e)]
        omega
  have hmask : (∑ n ∈ range e, if n % 3 = 3 - e % 3 then f n else 0) =
      ε * ∑ n ∈ Ico r s, f n := by
    rw [← sum_mul_mod_perm ho.pos hc (fun n ↦ if n % 3 = 3 - e % 3 then f n else 0)]
    rw [mul_sum]
    conv_rhs => rw [← sum_range_ite_Ico (fun n ↦ ε * f n) hsle]
    apply sum_congr rfl
    intro n hn'
    have hfn : f ((3 * n) % e) = ε * f n := by
      dsimp only [f, ε]
      rw [jacobi_mod_congr (Nat.mod_modEq (3 * n) e), Nat.cast_mul, jacobiSym.mul_left,
        Int.cast_mul, Nat.cast_ofNat]
    simp only [hmid n (mem_range.mp hn'), hfn]
  have htriple (n j : ℕ) :
      (jacobiSym ((n + e * j : ℕ) : ℤ) (3 * e) : ℝ) =
        (jacobiSym ((n + e * j : ℕ) : ℤ) 3 : ℝ) * f n := by
    rw [jacobiSym.mul_right' _ (by decide) ho.pos.ne', Int.cast_mul,
      jacobi_mod_congr (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl n))]
  have hT : (∑ n ∈ range (e * 3), (n : ℝ) * (jacobiSym (n : ℤ) (3 * e) : ℝ)) =
      (3 * (e : ℝ)) * ∑ n ∈ Ico r s, f n := by
    rw [sum_range_fibers]
    simp_rw [htriple, ← mul_assoc, ← sum_mul, jacobi_three_block hn]
    change (∑ n ∈ range e, (σ * (e : ℝ) *
      ((if n % 3 = 3 - e % 3 then 3 else 0) - 1)) * f n) = _
    have ht (n : ℕ) : (σ * (e : ℝ) *
      ((if n % 3 = 3 - e % 3 then 3 else 0) - 1)) * f n =
        (σ * (e : ℝ)) * (3 * (if n % 3 = 3 - e % 3 then f n else 0) - f n) := by
      split_ifs <;> ring
    simp_rw [ht, ← mul_sum, sum_sub_distrib, ← mul_sum, hmask,
      show (∑ n ∈ range e, f n) = 0 from sum_jacobi_zero he ho hs, sub_zero, hε]
    linear_combination (3 * (e : ℝ) * (∑ n ∈ Ico r s, f n)) * hσ
  rw [Nat.mul_comm e 3, jacobi_weighted_moment (Nat.mul_pos (by decide) ho.pos)] at hT
  push_cast at hT
  have heR : (e : ℝ) ≠ 0 := by positivity
  linear_combination (norm := (field_simp; ring)) -hT / (3 * (e : ℝ))

/-- The contribution of a single squarefree divisor to base-three covariance. -/
noncomputable def baseThreeMomentTerm (e : ℕ) : ℝ :=
  if e % 4 = 1 then -(3 / 2 : ℝ) * jacobiMoment (3 * e)
  else if e % 12 = 7 then -6 * jacobiMoment e
  else 3 * jacobiMoment e

private def thirdCutoff (e : ℕ) : ℕ :=
  if e % 3 = 1 then (2 * e + 2) / 3 else (e + 2) / 3

private theorem jacobi_third_prefix {e : ℕ} (he : 1 < e) (ho : Odd e) (hs : Squarefree e)
    (hc : Nat.Coprime 3 e) :
    3 * (jacobiSym (3 : ℤ) e : ℝ) * ∑ j ∈ range (thirdCutoff e), (jacobiSym (j : ℤ) e : ℝ) =
      baseThreeMomentTerm e := by
  let r := (e + 2) / 3
  let s := (2 * e + 2) / 3
  let f (n : ℕ) := (jacobiSym (n : ℤ) e : ℝ)
  let ε := (jacobiSym (3 : ℤ) e : ℝ)
  let S := ∑ n ∈ range r, f n
  let U := ∑ n ∈ Ico s e, f n
  let M := ∑ n ∈ Ico r s, f n
  have hn : e % 3 ≠ 0 := fun h ↦
    (Nat.prime_three.coprime_iff_not_dvd.mp hc) (Nat.dvd_iff_mod_eq_zero.mpr h)
  have heo := Nat.odd_iff.mp ho
  have hr : 0 < r := by dsimp [r]; omega
  have hrs : r ≤ s := by dsimp [r, s]; omega
  have hsle : s ≤ e := by dsimp [s]; omega
  have hrefl : U = (ZMod.χ₄ (e : ℤ) : ℝ) * S :=
    jacobi_upper_reflect he ho hr (by
      dsimp only [r, s]
      have hcases : e % 3 = 1 ∨ e % 3 = 2 := by omega
      rcases hcases with h | h <;> omega)
  have ht : S + M + U = 0 := by
    dsimp only [S, M, U]
    rw [sum_range_add_sum_Ico f hrs, sum_range_add_sum_Ico f hsle, sum_jacobi_zero he ho hs]
  have hcut : (∑ j ∈ range (thirdCutoff e), f j) = if e % 3 = 1 then S + M else S := by
    unfold thirdCutoff
    split_ifs
    · exact (sum_range_add_sum_Ico f hrs).symm
    · rfl
  change 3 * ε * (∑ j ∈ range (thirdCutoff e), f j) = _
  rw [hcut]
  have h₃ (n : ℕ) (hn' : n ∈ range e) :
      (((3 * n) % e : ℕ) : ℝ) * f n =
        3 * ((n : ℝ) * f n) - (if n ∈ Ico r s then (e : ℝ) * f n else 0) -
          (if n ∈ Ico s e then 2 * (e : ℝ) * f n else 0) := by
    have hne := mem_range.mp hn'
    by_cases h₁ : n < r
    · have hlt : 3 * n < e := by dsimp [r] at h₁; omega
      have hn₁ : n ∉ Ico r s := fun hmem ↦ (Nat.not_le_of_lt h₁) (mem_Ico.mp hmem).1
      have hn₂ : n ∉ Ico s e := fun hmem ↦
        (Nat.not_le_of_lt (h₁.trans_le hrs)) (mem_Ico.mp hmem).1
      simp only [Nat.mod_eq_of_lt hlt, Nat.cast_mul, Nat.cast_ofNat,
        ite_eq_right hn₁, ite_eq_right hn₂, sub_zero]
      ring
    · rw [Nat.mod_eq_sub_mod (by dsimp [r] at h₁; omega : e ≤ 3 * n)]
      by_cases h₂ : n < s
      · have hlt : 3 * n - e < e := by dsimp [s] at h₂; omega
        rw [Nat.mod_eq_of_lt hlt, Nat.cast_sub (by dsimp [r] at h₁; omega),
          ite_eq_left (mem_Ico.mpr ⟨by omega, h₂⟩),
          ite_eq_right (show n ∉ Ico s e by simp [not_le.mpr h₂])]
        push_cast
        ring
      · have hge : e ≤ 3 * n - e := by dsimp [s] at h₂; omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : 3 * n - e - e < e),
          Nat.cast_sub hge, Nat.cast_sub (by omega),
          ite_eq_right (show n ∉ Ico r s by simp [h₂]),
          ite_eq_left (mem_Ico.mpr ⟨by omega, hne⟩)]
        push_cast
        ring
  have hweight := jacobi_weighted_multiplication ho.pos hc
  rw [sum_congr rfl h₃, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    sum_range_ite_Ico _ hsle, sum_range_ite_Ico _ (le_refl e), ← mul_sum, ← mul_sum,
    jacobi_weighted_moment ho.pos] at hweight
  have heR : (e : ℝ) ≠ 0 := by positivity
  by_cases hev : e % 4 = 1
  · have hε : ε = if e % 3 = 1 then 1 else -1 := by
      dsimp only [ε]
      have h := jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) hev
      norm_num only [Nat.cast_ofNat] at h
      rw [h, jacobi_three_residue]
      by_cases h₁ : e % 3 = 1
      · simp [h₁]
      · have h₂ : e % 3 = 2 := by omega
        simp [h₂]
    have hU : U = S := by simpa [ZMod.χ₄_nat_one_mod_four hev] using hrefl
    have hM : jacobiMoment (3 * e) = -M := jacobi_three_moment he ho hs hc hev
    unfold baseThreeMomentTerm
    rw [ite_eq_left hev, hM, hε]
    split_ifs <;> linarith
  · have hod : e % 4 = 3 := by omega
    have hε : ε = if e % 3 = 1 then -1 else 1 := by
      dsimp only [ε]
      have h := jacobiSym.quadratic_reciprocity_three_mod_four (a := 3) (by decide) hod
      norm_num only [Nat.cast_ofNat] at h
      rw [h, Int.cast_neg, jacobi_three_residue]
      by_cases h₁ : e % 3 = 1
      · simp [h₁]
      · have h₂ : e % 3 = 2 := by omega
        simp [h₂]
    have hU : U = -S := by simpa [ZMod.χ₄_nat_three_mod_four hod] using hrefl
    have hM : M = 0 := by linarith
    change 3 * (-(e : ℝ) * jacobiMoment e) - (e : ℝ) * M - (2 * (e : ℝ)) * U =
      ε * (-(e : ℝ) * jacobiMoment e) at hweight
    unfold baseThreeMomentTerm
    rw [ite_eq_right hev, hM, add_zero, ite_self, hε]
    rw [hM, hU, hε] at hweight
    by_cases h₁ : e % 3 = 1
    · have h₇ : e % 12 = 7 := by omega
      rw [ite_eq_left h₁, ite_eq_left h₇]
      rw [ite_eq_left h₁] at hweight
      linear_combination (norm := (field_simp; ring)) -3 * hweight / (2 * (e : ℝ))
    · have h₇ : e % 12 ≠ 7 := by omega
      rw [ite_eq_right h₁, ite_eq_right h₇]
      rw [ite_eq_right h₁] at hweight
      linear_combination (norm := (field_simp; ring)) 3 * hweight / (2 * (e : ℝ))

private theorem crossCov_three_scalar {m : ℕ} (hm : 0 < m) :
    crossCov 3 (3 * m) 0 = (2 / 9) * (condExpFracSq 3 m 1 - condExpFracSq 3 m 0) := by
  have h := crossCov_crt_factorization (g := 3) (a := 1) (b := m)
    (by decide) (by decide) hm (Nat.coprime_one_left m) 0
  rw [Nat.mul_one] at h
  have h₀ : condExpDisc 3 1 0 = -(1 / 3 : ℝ) := by norm_num [condExpDisc, disc, fracSq]
  have h₁ : condExpDisc 3 1 1 = 0 := by norm_num [condExpDisc, disc, fracSq]
  have h₂ : condExpDisc 3 1 2 = 1 / 3 := by norm_num [condExpDisc, disc, fracSq]
  have h₂' : condExpDisc 3 m 2 = -condExpDisc 3 m 0 :=
    condExpDisc_reflect (n₀ := 0) (by decide : 0 < 3)
  rw [h]
  norm_num only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, h₀, h₁, h₂, h₂',
    zero_mul, add_zero]
  rw [condExpDisc_eq_sub]
  ring

/-- The base-three covariance in terms of odd Jacobi moments. -/
theorem crossCov_three_odd_squarefree {m : ℕ} (ho : Odd m) (hs : Squarefree m)
    (hc : ¬3 ∣ m) :
    crossCov 3 (3 * m) 0 = (2 / (27 * (m : ℝ))) *
      (1 + ∑ e ∈ m.divisors.erase 1, baseThreeMomentTerm e) := by
  have hcop := Nat.prime_three.coprime_iff_not_dvd.mpr hc
  have h := condExpFracSq_odd_squarefree_crt (by decide : 0 < 3) hcop ho hs 1
  norm_num only [one_pow, Nat.reduceMod, Nat.cast_one, mul_one] at h
  rw [crossCov_three_scalar ho.pos, h]
  have heq : (∑ e ∈ m.divisors.erase 1, 3 * ((jacobiSym (3 : ℤ) e : ℝ) *
      ∑ j ∈ range (((3 : ZMod m)⁻¹).val), (jacobiSym (j : ℤ) e : ℝ))) =
      ∑ e ∈ m.divisors.erase 1, baseThreeMomentTerm e := by
    apply sum_congr rfl
    intro e he
    have hed := Nat.dvd_of_mem_divisors (mem_erase.mp he).2
    have hne := (mem_erase.mp he).1
    have hoe := ho.of_dvd_nat hed
    have he1 : 1 < e := by have := hoe.pos; omega
    have hc' : Nat.Coprime 3 e := hcop.coprime_dvd_right hed
    have hn : e % 3 ≠ 0 := fun h' ↦
      (Nat.prime_three.coprime_iff_not_dvd.mp hc') (Nat.dvd_iff_mod_eq_zero.mpr h')
    have hlt : thirdCutoff e < e := by unfold thirdCutoff; split_ifs <;> omega
    have hmod : 3 * thirdCutoff e ≡ 1 [MOD e] := by
      unfold thirdCutoff Nat.ModEq
      split_ifs with h₁
      · rw [show 3 * ((2 * e + 2) / 3) = 1 + e * 2 by omega, Nat.add_mul_mod_self_left]
      · rw [show 3 * ((e + 2) / 3) = 1 + e by omega, Nat.add_mod_right]
    rw [jacobi_prefix_mod he1 hoe (hs.squarefree_of_dvd hed),
      show ((3 : ZMod m)⁻¹).val % e = thirdCutoff e by
        simpa only [Nat.cast_ofNat] using inverse_cutoff_mod ho.pos hcop hed hlt hmod,
      ← mul_assoc, jacobi_third_prefix he1 hoe (hs.squarefree_of_dvd hed) hc']
  rw [← heq, ← mul_sum]
  have hm : (m : ℝ) ≠ 0 := by have := ho.pos; positivity
  field_simp
  ring

/-- The base-three class-number law specialized to an odd prime distinct from three. -/
theorem crossCov_three_prime {q : ℕ} (hq : q.Prime) (ho : Odd q) (hne : q ≠ 3) :
    crossCov 3 (3 * q) 0 = (2 / (27 * (q : ℝ))) * (1 + baseThreeMomentTerm q) := by
  have hn : ¬3 ∣ q := fun hd ↦ hne ((Nat.dvd_prime hq).mp hd |>.resolve_left (by decide)).symm
  rw [crossCov_three_odd_squarefree ho hq.squarefree hn, hq.divisors,
    erase_insert (by simpa [eq_comm] using hq.ne_one), sum_singleton]

/-! ### Covariance Gram form and reduced rational frequencies -/

private theorem crossCov_common_period {d e L : ℕ} (hL : 0 < L)
    (hd : d ∣ L) (he : e ∣ L) (k : ℕ) :
    crossCov d e k = (∑ n ∈ range L, disc d n * disc e (n + k)) / L := by
  let N := Nat.lcm d e
  have hN : 0 < N := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd hd he) hL
  obtain ⟨a, ha⟩ := Nat.lcm_dvd hd he
  change L = N * a at ha
  have ha₀ : a ≠ 0 := by rintro rfl; simp [ha] at hL
  have hf (n t : ℕ) : disc d (n + N * t) * disc e (n + N * t + k) =
      disc d n * disc e (n + k) := by
    have hd' : d ∣ N * t := (Nat.dvd_lcm_left d e).trans (dvd_mul_right N t)
    have he' : e ∣ N * t := (Nat.dvd_lcm_right d e).trans (dvd_mul_right N t)
    have h₁ : n + N * t ≡ n [MOD d] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr hd').add_left n
    have h₂ : n + N * t ≡ n [MOD e] := by
      simpa using (Nat.modEq_zero_iff_dvd.mpr he').add_left n
    rw [disc_congr h₁, disc_congr (h₂.add_right k)]
  unfold crossCov
  change _ / (N : ℝ) = _
  rw [ha, sum_range_fibers]
  simp_rw [hf, sum_const, card_range, nsmul_eq_mul, ← mul_sum, Nat.cast_mul]
  have hNR : (N : ℝ) ≠ 0 := by positivity
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha₀
  field_simp
  rfl

private theorem gram_mean_square (D L : ℕ) (hL : 0 < L)
    (hdiv : ∀ d ∈ Icc 1 D, d ∣ L) (w : ℕ → ℝ) :
    (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, w d * w e * crossCov d e 0) =
      (∑ n ∈ range L, (∑ d ∈ Icc 1 D, w d * disc d n) ^ 2) / L := by
  conv_lhs =>
    apply_congr
    · skip
    · next d hd =>
        apply_congr
        · skip
        · next e he =>
            rw [crossCov_common_period hL (hdiv d hd) (hdiv e he)]
            simp only [Nat.add_zero, ← mul_div_assoc, mul_sum]
  simp only [← sum_div, sq, sum_mul_sum]
  congr 1
  calc
    _ = ∑ d ∈ Icc 1 D, ∑ n ∈ range L, ∑ e ∈ Icc 1 D,
        w d * w e * (disc d n * disc e n) := by
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ n ∈ range L, ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D,
        w d * w e * (disc d n * disc e n) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro e _
      ring

/-- The covariance matrix is positive semidefinite for every finite choice of weights. -/
theorem sieve_gram_posSemidef (D : ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, w d * w e * crossCov d e 0 := by
  have hL : 0 < ∏ d ∈ Icc 1 D, d := prod_pos fun d hd ↦ by
    have := (mem_Icc.mp hd).1
    omega
  rw [gram_mean_square D _ hL (fun d hd ↦ dvd_prod_of_mem id hd)]
  positivity

private noncomputable def fourierAt (L : ℕ) (f : ℕ → ℂ) (a q : ℕ) : ℂ :=
  (∑ n ∈ range L, f n * Complex.exp (-2 * Real.pi * Complex.I * a * n / q)) / L

private theorem parseval_real {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    (∑ k : ZMod N, ‖ZMod.dft (fun j ↦ (f j : ℂ)) k‖ ^ 2) =
      (N : ℝ) * ∑ j : ZMod N, f j ^ 2 := by
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  have hconj (x : ZMod N) : starRingEnd ℂ (χ x) = χ (-x) := by
    rw [AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm
  have hortho (t : ZMod N) : ∑ k : ZMod N, χ (t * k) = if t = 0 then (N : ℂ) else 0 := by
    split_ifs with h
    · simp [h, χ, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hnorm,
    Complex.ofReal_pow, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal]
  change (∑ k : ZMod N, (∑ j : ZMod N, χ (-(j * k)) * (f j : ℂ)) *
    (∑ l : ZMod N, starRingEnd ℂ (χ (-(l * k))) * (f l : ℂ))) = _
  simp_rw [hconj, neg_neg, sum_mul_sum]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl fun j _ ↦ sum_comm)
  simp_rw [show ∀ j l k : ZMod N, χ (-(j * k)) * (f j : ℂ) * (χ (l * k) * (f l : ℂ)) =
    ((f j : ℂ) * (f l : ℂ)) * χ ((l - j) * k) by
      intro j l k
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring,
    ← mul_sum, hortho, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

private theorem fourierAt_parseval {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    (∑ n ∈ range N, f n ^ 2) / N =
      ∑ j ∈ range N, ‖fourierAt N (fun n ↦ (f n : ℂ)) j N‖ ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hNC : (N : ℝ) ≠ 0 := by positivity
  have hcoef (j : ℕ) :
      fourierAt N (fun n ↦ (f n : ℂ)) j N =
        ZMod.dft (fun x : ZMod N ↦ (f x.val : ℂ)) (j : ZMod N) / N := by
    unfold fourierAt
    rw [sum_range_zmod, ZMod.dft_apply]
    congr 1
    apply sum_congr rfl
    intro x _
    have hx : -(x * (j : ZMod N)) = ((-((x.val : ℤ) * j) : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hx, ZMod.stdAddChar_coe, smul_eq_mul, mul_comm (f x.val : ℂ)]
    congr 2
    push_cast
    ring
  simp_rw [hcoef, norm_div, Complex.norm_natCast, div_pow]
  rw [← sum_div, sum_range_zmod, sum_range_zmod]
  simp only [ZMod.natCast_zmod_val]
  rw [parseval_real]
  field_simp

private theorem fourierAt_sum_mul (L a q : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) :
    fourierAt L (fun n ↦ (∑ d ∈ S, w d * f d n : ℝ)) a q =
      ∑ d ∈ S, (w d : ℂ) * fourierAt L (fun n ↦ (f d n : ℂ)) a q := by
  unfold fourierAt
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, ← mul_div_assoc,
    mul_sum, ← sum_div]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro n _
  ring

private theorem exp_neg_nat_div_eq_one_iff {q : ℕ} (hq : 0 < q) (n : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * n / q) = 1 ↔ q ∣ n := by
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hc : -(n : ℂ) / q = z := by
      apply mul_left_cancel₀ (show (2 * Real.pi * Complex.I : ℂ) ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpC) Complex.I_ne_zero)
      linear_combination hz
    have hzn : -(n : ℂ) = (z : ℂ) * q := (div_eq_iff hqC).mp hc
    have hzn' : -(n : ℤ) = z * (q : ℤ) := by exact_mod_cast hzn
    exact Int.natCast_dvd_natCast.mp (dvd_neg.mp ⟨z, by simpa [mul_comm] using hzn'⟩)
  · rintro ⟨z, rfl⟩
    refine ⟨-(z : ℤ), ?_⟩
    push_cast
    field_simp

private theorem fourierAt_period_lift {L d q a : ℕ} (hL : 0 < L) (hq : 0 < q)
    (hd : d ∣ L) (hqd : q ∣ L) (hcop : a.Coprime q) (f : ℕ → ℂ)
    (hper : Function.Periodic f d) :
    fourierAt L f a q = if q ∣ d then fourierAt d f a q else 0 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hL
  obtain ⟨s, rfl⟩ := hd
  have hspos : 0 < s := Nat.pos_of_mul_pos_left hL
  let z : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (a * d : ℕ) / q)
  have hz : z = 1 ↔ q ∣ d := by
    rw [exp_neg_nat_div_eq_one_iff hq]
    exact ⟨hcop.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h a⟩
  have hpow : z ^ s = 1 := by
    calc
      _ = Complex.exp (-2 * Real.pi * Complex.I * (a * (d * s) : ℕ) / q) := by
        dsimp [z]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = 1 := (exp_neg_nat_div_eq_one_iff hq _).mpr (dvd_mul_of_dvd_right hqd a)
  have hgeom : ∑ t ∈ range s, z ^ t = if q ∣ d then (s : ℂ) else 0 := by
    split_ifs with h
    · simp [hz.mpr h]
    · have hmul := geom_sum_mul z s
      rw [hpow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (mt hz.mp h))
  have hsummand (n t : ℕ) :
      f (n + d * t) * Complex.exp (-2 * Real.pi * Complex.I * a * (n + d * t : ℕ) / q) =
      (f n * Complex.exp (-2 * Real.pi * Complex.I * a * n / q)) * z ^ t := by
    dsimp [z]
    rw [show f (n + d * t) = f n by simpa [mul_comm d t] using hper.nat_mul t n,
      ← Complex.exp_nat_mul, mul_assoc (f n), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  unfold fourierAt
  rw [sum_range_fibers]
  simp_rw [hsummand, ← mul_sum, hgeom]
  split_ifs with h
  · rw [← sum_mul, Nat.cast_mul]
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
    field_simp
  · simp

private theorem ratio_cast_complex {d q : ℕ} (hq : 0 < q) (hd : 0 < d)
    (hqd : q ∣ d) (a : ℕ) :
    ((d / q * a : ℕ) : ℂ) / (d : ℂ) = (a : ℂ) / q := by
  have h : ((d / q : ℕ) : ℂ) * (q : ℂ) = d := by
    exact_mod_cast Nat.div_mul_cancel hqd
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  linear_combination (a : ℂ) * h

private theorem fourierAt_disc_local {d q a : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hqd : q ∣ d) :
    fourierAt d (fun n ↦ (disc d n : ℂ)) a q =
      (1 - Complex.exp (2 * Real.pi * Complex.I * a / q)) *
        ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ)) := by
  have hr := ratio_cast_complex hq hd hqd a
  have hphase (n : ℕ) : (-2 * Real.pi * Complex.I * a * n / q : ℂ) =
      -2 * Real.pi * Complex.I * ((d / q * a : ℕ) : ℂ) * n / d := by
    linear_combination (-2 * Real.pi * Complex.I * n) * -hr
  have hphase' : (2 * Real.pi * Complex.I * a / q : ℂ) =
      2 * Real.pi * Complex.I * ((d / q * a : ℕ) : ℂ) / d := by
    linear_combination (2 * Real.pi * Complex.I) * -hr
  unfold fourierAt
  simp_rw [hphase, ← Int.cast_natCast (R := ℂ) (d / q * a)]
  rw [← dftDisc, dft_disc_multiplier hd]
  simp only [Int.cast_natCast]
  rw [← hphase']
  ring

private theorem fourierAt_disc_weights {D L q a : ℕ} (hL : 0 < L)
    (hdiv : ∀ d ∈ Icc 1 D, d ∣ L) (hq : 0 < q) (hqd : q ∣ L)
    (hcop : a.Coprime q) (w : ℕ → ℝ) :
    ‖fourierAt L (fun n ↦ (∑ d ∈ Icc 1 D, w d * disc d n : ℝ)) a q‖ ^ 2 =
      4 * (Real.sin (Real.pi * a / q)) ^ 2 *
        ‖∑ d ∈ Icc 1 D with q ∣ d,
          (w d : ℂ) * ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ))‖ ^ 2 := by
  rw [fourierAt_sum_mul]
  have hperiod (d : ℕ) : Function.Periodic (fun n ↦ (disc d n : ℂ)) d := by
    intro n
    exact congrArg Complex.ofReal <|
      disc_congr (Nat.modEq_add_modulus_iff.mpr (Nat.ModEq.refl _)).symm
  have hs : (∑ d ∈ Icc 1 D, (w d : ℂ) * fourierAt L (fun n ↦ (disc d n : ℂ)) a q) =
      ∑ d ∈ Icc 1 D with q ∣ d, (w d : ℂ) * fourierAt d (fun n ↦ (disc d n : ℂ)) a q := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d hd
    rw [fourierAt_period_lift hL hq (hdiv d hd) hqd hcop _ (hperiod d), mul_ite, mul_zero]
  rw [hs]
  let M := (1 - Complex.exp (2 * Real.pi * Complex.I * a / q))
  have hlocal :
      (∑ d ∈ Icc 1 D with q ∣ d, (w d : ℂ) * fourierAt d (fun n ↦ (disc d n : ℂ)) a q) =
        M * ∑ d ∈ Icc 1 D with q ∣ d,
          (w d : ℂ) * ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    obtain ⟨hd, hqd'⟩ := mem_filter.mp hd
    rw [fourierAt_disc_local (mem_Icc.mp hd).1 hq hqd']
    dsimp [M]
    ring
  rw [hlocal, norm_mul, mul_pow]
  congr 1
  let t : ℝ := Real.pi * a / q
  have ht : (2 * Real.pi * Complex.I * a / q : ℂ) = Complex.I * ((2 * t : ℝ) : ℂ) := by
    push_cast [t]
    ring
  rw [show M = 1 - Complex.exp (Complex.I * ((2 * t : ℝ) : ℂ)) by simp only [M, ht],
    norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * t / 2 = t by ring, Real.norm_eq_abs, sq_abs]
  ring

private theorem sum_reduced_frequencies {A : Type*} [AddCommMonoid A] {L : ℕ}
    (hL : 0 < L) (f : ℕ → A) :
    ∑ j ∈ range L, f j =
      ∑ q ∈ L.divisors, ∑ a ∈ range q with a.Coprime q, f ((L / q) * a) := by
  classical
  rw [Finset.sum_sigma' L.divisors (fun q ↦ (range q).filter (fun a ↦ a.Coprime q))]
  refine (Finset.sum_bij (fun x _ ↦ (L / x.1) * x.2) ?_ ?_ ?_ ?_).symm
  · intro ⟨q, a⟩ hx
    obtain ⟨hq, ha⟩ := mem_sigma.mp hx
    have hqd := Nat.dvd_of_mem_divisors hq
    have hs : 0 < L / q := Nat.div_pos (Nat.le_of_dvd hL hqd) (Nat.pos_of_mem_divisors hq)
    apply mem_range.mpr
    calc
      _ < (L / q) * q := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp ha).1) hs
      _ = L := Nat.div_mul_cancel hqd
  · intro ⟨q, a⟩ hx ⟨r, b⟩ hy he
    obtain ⟨hq, ha⟩ := mem_sigma.mp hx
    obtain ⟨hr, hb⟩ := mem_sigma.mp hy
    have hqd := Nat.dvd_of_mem_divisors hq
    have hrd := Nat.dvd_of_mem_divisors hr
    change (L / q) * a = (L / r) * b at he
    have hG (q a : ℕ) (h : q ∣ L) (hc : a.Coprime q) :
        Nat.gcd ((L / q) * a) L = L / q := by
      calc
        _ = Nat.gcd ((L / q) * a) ((L / q) * q) :=
          congrArg (Nat.gcd ((L / q) * a)) (Nat.div_mul_cancel h).symm
        _ = _ := by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
    have hs : L / q = L / r := (hG q a hqd (mem_filter.mp ha).2).symm.trans
      ((congrArg (fun j ↦ Nat.gcd j L) he).trans (hG r b hrd (mem_filter.mp hb).2))
    have hspos : 0 < L / q := Nat.div_pos (Nat.le_of_dvd hL hqd) (Nat.pos_of_mem_divisors hq)
    have hqr : q = r := Nat.eq_of_mul_eq_mul_left hspos <|
      (Nat.div_mul_cancel hqd).trans (hs.symm ▸ (Nat.div_mul_cancel hrd).symm)
    have hab : a = b := Nat.eq_of_mul_eq_mul_left hspos (hs.symm ▸ he)
    subst r
    subst b
    rfl
  · intro j hj
    let s := Nat.gcd j L
    let q := L / s
    let a := j / s
    have hs : 0 < s := Nat.gcd_pos_of_pos_right j hL
    have hLs : s ∣ L := Nat.gcd_dvd_right j L
    have hjs : s ∣ j := Nat.gcd_dvd_left j L
    have hq : q * s = L := Nat.div_mul_cancel hLs
    have ha : a * s = j := Nat.div_mul_cancel hjs
    have hqpos : 0 < q := Nat.div_pos (Nat.le_of_dvd hL hLs) hs
    have hqL : q ∣ L := ⟨s, hq.symm⟩
    have haq : a < q := Nat.div_lt_div_of_lt_of_dvd hLs (mem_range.mp hj)
    have hc : a.Coprime q := Nat.coprime_div_gcd_div_gcd hs
    refine ⟨⟨q, a⟩, mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hqL, hL.ne'⟩,
      mem_filter.mpr ⟨mem_range.mpr haq, hc⟩⟩, ?_⟩
    change (L / q) * a = j
    rw [Nat.div_eq_of_eq_mul_right hqpos hq.symm, mul_comm, ha]
  · intro _ _
    rfl

/-- The covariance Gram form diagonalizes over reduced rational frequencies. -/
theorem sieve_gram_spectral_diagonalization (D : ℕ) (w : ℕ → ℝ) :
    (∑ d₁ ∈ Icc 1 D, ∑ d₂ ∈ Icc 1 D, w d₁ * w d₂ * crossCov d₁ d₂ 0) =
      ∑ q ∈ Icc 2 D, ∑ a ∈ range q with a.Coprime q,
        4 * (Real.sin (Real.pi * a / q)) ^ 2 *
          ‖∑ d ∈ Icc 1 D with q ∣ d,
            (w d : ℂ) * ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ))‖ ^ 2 := by
  let L := ∏ d ∈ Icc 1 D, d
  have hL : 0 < L := prod_pos fun d hd ↦ (mem_Icc.mp hd).1
  have hdiv : ∀ d ∈ Icc 1 D, d ∣ L := fun d hd ↦ dvd_prod_of_mem id hd
  rw [gram_mean_square D L hL hdiv, fourierAt_parseval hL, sum_reduced_frequencies hL]
  have hterm (q a : ℕ) (hq : q ∈ L.divisors) (ha : a.Coprime q) :
      ‖fourierAt L (fun n ↦ (∑ d ∈ Icc 1 D, w d * disc d n : ℝ)) (L / q * a) L‖ ^ 2 =
        4 * (Real.sin (Real.pi * a / q)) ^ 2 *
          ‖∑ d ∈ Icc 1 D with q ∣ d,
            (w d : ℂ) * ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ))‖ ^ 2 := by
    have hqpos := Nat.pos_of_mem_divisors hq
    have hqd := Nat.dvd_of_mem_divisors hq
    have hr := ratio_cast_complex hqpos hL hqd a
    have hc : fourierAt L (fun n ↦ (∑ d ∈ Icc 1 D, w d * disc d n : ℝ)) (L / q * a) L =
        fourierAt L (fun n ↦ (∑ d ∈ Icc 1 D, w d * disc d n : ℝ)) a q := by
      unfold fourierAt
      congr 1
      apply sum_congr rfl
      intro n _
      congr 2
      linear_combination (-2 * Real.pi * Complex.I * n) * hr
    rw [hc, fourierAt_disc_weights hL hdiv hqpos hqd ha]
  calc
    _ = ∑ q ∈ L.divisors, ∑ a ∈ range q with a.Coprime q,
        4 * (Real.sin (Real.pi * a / q)) ^ 2 *
          ‖∑ d ∈ Icc 1 D with q ∣ d,
            (w d : ℂ) * ((1 / d : ℂ) * dftFracSq d ((d / q) * a : ℕ))‖ ^ 2 := by
      apply sum_congr rfl
      intro q hq
      exact sum_congr rfl fun a ha ↦ hterm q a hq (mem_filter.mp ha).2
    _ = _ := by
      symm
      apply sum_subset (fun q hq ↦ Nat.mem_divisors.mpr ⟨hdiv q (by
        have h := mem_Icc.mp hq
        exact mem_Icc.mpr ⟨by omega, h.2⟩), hL.ne'⟩)
      intro q hq hnot
      have hqpos := Nat.pos_of_mem_divisors hq
      by_cases h : q = 1
      · subst q
        simp
      · have hlt : D < q := by
          simp only [mem_Icc, not_and_or] at hnot
          omega
        have hempty : ((Icc 1 D).filter (fun d ↦ q ∣ d)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro d hd
          obtain ⟨hd, hqd⟩ := mem_filter.mp hd
          obtain ⟨hd₁, hdD⟩ := mem_Icc.mp hd
          have hle := Nat.le_of_dvd hd₁ hqd
          omega
        simp [hempty]

end LegendreConjecture.BilinearSieveCovariance
