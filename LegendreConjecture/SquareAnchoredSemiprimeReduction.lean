module

public import LegendreConjecture.PowerClassIndependence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

/-!
# Square-anchored semiprime reduction and character energy

Finite character orthogonality, prime-mass criteria, Richert weights, and
quadratic completion at the moving square endpoint.
-/

@[expose] public section

namespace LegendreConjecture.SquareAnchoredSemiprimeReduction

open Finset PowerClassIndependence
open scoped ComplexConjugate

private theorem conj_character {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ZMod q}
    (hu : IsUnit u) : conj (χ u) = χ u⁻¹ := by
  have hn : ‖χ u‖ = 1 := χ.unit_norm_eq_one hu.unit
  have h : χ u * conj (χ u) = 1 := by rw [Complex.mul_conj', hn]; norm_num
  have h' : χ u * χ u⁻¹ = 1 := by
    rw [← map_mul, mul_comm, ZMod.inv_mul_of_unit _ hu, map_one]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)) (h.trans h'.symm)

theorem character_energy {ι : Type*} {q : ℕ} [NeZero q] (S : Finset ι)
    (u : ι → ZMod q) (a : ι → ℂ) (hu : ∀ i ∈ S, IsUnit (u i))
    (hi : Set.InjOn u ↑S) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ i ∈ S, a i * χ (u i)‖ ^ 2) / q.totient =
      ∑ i ∈ S, ‖a i‖ ^ 2 := by
  classical
  have hq : (q.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  apply (div_eq_iff hq).2
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.conj_mul', map_sum, map_mul, sum_mul_sum]
  have hsum (i j : ι) (hiS : i ∈ S) (hjS : j ∈ S) :
      (∑ χ : DirichletCharacter ℂ q, conj (a i) * conj (χ (u i)) * (a j * χ (u j))) =
        if i = j then conj (a i) * a i * q.totient else 0 := by
    calc
      _ = (conj (a i) * a j) *
          ∑ χ : DirichletCharacter ℂ q, χ (u i)⁻¹ * χ (u j) := by
        rw [mul_sum]
        exact sum_congr rfl fun χ _ ↦ by rw [conj_character χ (hu i hiS)]; ring
      _ = _ := by
        rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (hu i hiS)]
        by_cases h : i = j
        · simp [h]
        · have hne : u i ≠ u j := fun he ↦ h (hi hiS hjS he)
          simp [h, hne]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun i hiS ↦ ?_
  rw [sum_comm]
  rw [sum_congr rfl (fun j hjS ↦ hsum i j hiS hjS)]
  simp [hiS]

theorem nonprincipal_character_energy {ι : Type*} {q : ℕ} [NeZero q]
    (S : Finset ι) (u : ι → ZMod q) (a : ι → ℂ) (hu : ∀ i ∈ S, IsUnit (u i))
    (hi : Set.InjOn u ↑S) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖∑ i ∈ S, a i * χ (u i)‖ ^ 2) / q.totient =
        (∑ i ∈ S, ‖a i‖ ^ 2) - ‖∑ i ∈ S, a i‖ ^ 2 / q.totient := by
  classical
  let f (χ : DirichletCharacter ℂ q) := ‖∑ i ∈ S, a i * χ (u i)‖ ^ 2
  have hf : f 1 = ‖∑ i ∈ S, a i‖ ^ 2 := by
    simp only [f]
    rw [sum_congr rfl (fun i hiS ↦ by rw [MulChar.one_apply (hu i hiS), mul_one])]
  have hsplit := sum_erase_add (f := f) (s := univ) (mem_univ 1)
  have he := character_energy S u a hu hi
  change (∑ χ, f χ) / (q.totient : ℝ) = _ at he
  rw [← hsplit, add_div, hf] at he
  change (∑ χ ∈ univ.erase 1, f χ) / (q.totient : ℝ) = _
  linarith

theorem interval_cast_injective {n q : ℕ} (hq : 2 * n ≤ q) :
    Set.InjOn (fun m : ℕ ↦ (m : ZMod q)) (↑(interval n) : Set ℕ) := by
  intro m hm k hk heq
  have hm' := mem_Ioc.mp (show m ∈ interval n from hm)
  have hk' := mem_Ioc.mp (show k ∈ interval n from hk)
  have h := (ZMod.natCast_eq_natCast_iff m k q).mp heq
  wlog hmk : m ≤ k generalizing m k
  · exact (this hk hm heq.symm hk' hm' h.symm (by omega)).symm
  have hd := h.dvd
  have hnat : q ∣ k - m := by exact_mod_cast hd
  have hlt : k - m < q := by omega
  have := Nat.eq_zero_of_dvd_of_lt hnat hlt
  omega

theorem mollified_character_energy {ι κ : Type*} {q : ℕ} [NeZero q]
    (S : Finset ι) (D : Finset κ) (u : ι → ZMod q) (v : κ → ZMod q)
    (a : ι → ℂ) (c : κ → ℂ) (hu : ∀ i ∈ S, IsUnit (u i))
    (hv : ∀ j ∈ D, IsUnit (v j))
    (hinj : Set.InjOn (fun x : ι × κ ↦ u x.1 * v x.2) ↑(S ×ˢ D)) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ i ∈ S, a i * χ (u i)) * (∑ j ∈ D, c j * χ (v j))‖ ^ 2) / q.totient =
        (∑ i ∈ S, ‖a i‖ ^ 2) * (∑ j ∈ D, ‖c j‖ ^ 2) := by
  have h := character_energy (S ×ˢ D) (fun x ↦ u x.1 * v x.2) (fun x ↦ a x.1 * c x.2)
    (fun x hx ↦ (hu _ (mem_product.mp hx).1).mul (hv _ (mem_product.mp hx).2)) hinj
  have hexpand (χ : DirichletCharacter ℂ q) :
      (∑ x ∈ S ×ˢ D, a x.1 * c x.2 * χ (u x.1 * v x.2)) =
        (∑ i ∈ S, a i * χ (u i)) * ∑ j ∈ D, c j * χ (v j) := by
    rw [sum_product, sum_mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [map_mul, mul_mul_mul_comm]
  simpa only [hexpand, sum_product, norm_mul, mul_pow, ← sum_mul_sum] using h

theorem product_cast_injective {q : ℕ} (S D : Finset ℕ)
    (hS : ∀ m ∈ S, 0 < m)
    (hD : ∀ d ∈ D, 0 < d ∧ ∀ m ∈ S, d < m)
    (hc : Set.Pairwise (↑S : Set ℕ) Nat.Coprime)
    (hq : ∀ m ∈ S, ∀ d ∈ D, m * d < q) :
    Set.InjOn (fun x : ℕ × ℕ ↦ (x.1 : ZMod q) * (x.2 : ZMod q)) ↑(S ×ˢ D) := by
  rintro ⟨m, d⟩ hx ⟨k, e⟩ hy heq
  obtain ⟨hm, hd⟩ := mem_product.mp hx
  obtain ⟨hk, he⟩ := mem_product.mp hy
  simp only at heq
  rw [← Nat.cast_mul, ← Nat.cast_mul] at heq
  have hprod : m * d = k * e := by
    simpa only [ZMod.val_natCast_of_lt (hq m hm d hd), ZMod.val_natCast_of_lt (hq k hk e he)]
      using congrArg ZMod.val heq
  have hmk : m = k := by
    by_contra hne
    have hme : m ∣ e := (hc hm hk hne).dvd_of_dvd_mul_left (hprod ▸ dvd_mul_right m d)
    exact (not_le_of_gt ((hD e he).2 m hm)) (Nat.le_of_dvd (hD e he).1 hme)
  subst k
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hS m hm) hprod)

/-- Prime-only logarithmic mass in the open interval between consecutive squares. -/
noncomputable def primeMass (n : ℕ) : ℝ :=
  ∑ p ∈ (interval n).filter Nat.Prime, Real.log p

theorem single_threshold {ι : Type*} (A : Finset ι) (baseline mass : ι → ℝ)
    {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) (hbase : ∀ i ∈ A, t ≤ baseline i)
    (h : ∑ i ∈ A, (max 0 (baseline i - mass i)) ^ p < t ^ p) :
    ∀ i ∈ A, 0 < mass i := by
  intro i hi
  by_contra! hmass
  have hterm : t ^ p ≤ (max 0 (baseline i - mass i)) ^ p :=
    Real.rpow_le_rpow ht (le_max_of_le_right (by linarith [hbase i hi])) hp
  have hsum := single_le_sum
    (f := fun j ↦ (max 0 (baseline j - mass j)) ^ p)
    (fun j _ ↦ Real.rpow_nonneg (le_max_left _ _) _) hi
  exact (not_le_of_gt h) (hterm.trans hsum)

theorem aligned_moment {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Ico N (2 * N))
    (mass : ℕ → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∑ n ∈ A, (max 0 (2 * n - mass n)) ^ p < (2 * (N : ℝ)) ^ p) :
    ∀ n ∈ A, 0 < mass n :=
  single_threshold A (fun n ↦ 2 * n) mass (by positivity) hp
    (fun n hn ↦ by exact_mod_cast Nat.mul_le_mul_left 2 (mem_Ico.mp (hA hn)).1) h

theorem aligned_even_moment {A : Finset ℕ} {N k : ℕ} (hA : A ⊆ Ico N (2 * N))
    (mass : ℕ → ℝ)
    (h : ∑ n ∈ A, (max 0 (2 * n - mass n)) ^ (2 * k) < (2 * (N : ℝ)) ^ (2 * k)) :
    ∀ n ∈ A, 0 < mass n := by
  apply aligned_moment hA mass (p := ((2 * k : ℕ) : ℝ)) (by positivity)
  simpa only [Real.rpow_natCast] using h

theorem empty_moment_term {N n : ℕ} (hn : N ≤ n) (mass : ℕ → ℝ) (hz : mass n = 0)
    (k : ℕ) : (2 * (N : ℝ)) ^ (2 * k) ≤ (max 0 (2 * n - mass n)) ^ (2 * k) := by
  have hle : (2 * (N : ℝ)) ≤ 2 * (n : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hn
  rw [hz, sub_zero, max_eq_right (by positivity)]
  gcongr

theorem prime_of_positive_mass {n : ℕ} (h : 0 < primeMass n) :
    ∃ p ∈ interval n, Nat.Prime p := by
  obtain ⟨p, hp⟩ : ((interval n).filter Nat.Prime).Nonempty :=
    nonempty_of_ne_empty (fun he ↦ by simp [primeMass, he] at h)
  exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

theorem aligned_even_moment_primes {A : Finset ℕ} {N k : ℕ} (hA : A ⊆ Ico N (2 * N))
    (h : ∑ n ∈ A, (max 0 (2 * n - primeMass n)) ^ (2 * k) < (2 * (N : ℝ)) ^ (2 * k)) :
    ∀ n ∈ A, ∃ p ∈ interval n, Nat.Prime p :=
  fun n hn ↦ prime_of_positive_mass (aligned_even_moment hA primeMass h n hn)

private theorem interval_bounds {n m : ℕ} (hm : m ∈ interval n) :
    n ^ 2 < m ∧ m < (n + 1) ^ 2 := by
  rw [interval, mem_Ioc] at hm
  constructor
  · exact hm.1
  · nlinarith [hm.2]

theorem prime_power_interval_isUnit {n q m : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hwidth : 2 * n < q) (hqI : q ∉ interval n) (hm : m ∈ interval n)
    (hpow : IsPrimePow m) : IsUnit (m : ZMod q) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpow
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have hpq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  subst p
  by_cases hk1 : k = 1
  · exact hqI (by simpa [hk1] using hm)
  · have h₁ : (n + 1) ^ 2 ≤ q ^ 2 := by gcongr; omega
    have h₂ : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq.pos (by omega)
    exact (interval_bounds hm).2.not_ge (h₁.trans h₂)

theorem interval_prime_powers_pairwise_coprime {n : ℕ} (hn : 2 ≤ n) :
    Set.Pairwise (↑((interval n).filter IsPrimePow) : Set ℕ) Nat.Coprime := by
  intro m hm l hl hne
  obtain ⟨hmI, hmP⟩ := mem_filter.mp (show m ∈ (interval n).filter IsPrimePow from hm)
  obtain ⟨hlI, hlP⟩ := mem_filter.mp (show l ∈ (interval n).filter IsPrimePow from hl)
  obtain ⟨p, j, hp, _, rfl⟩ := (isPrimePow_nat_iff m).mp hmP
  obtain ⟨r, k, hr, _, rfl⟩ := (isPrimePow_nat_iff l).mp hlP
  by_cases hpr : p = r
  · subst r
    have hjk : j ≠ k := fun he ↦ hne (he ▸ rfl)
    have hdouble {a b : ℕ} (hab : a < b) : 2 * p ^ a ≤ p ^ b := by
      calc
        _ ≤ p ^ a * p := by simpa [mul_comm] using Nat.mul_le_mul_left (p ^ a) hp.two_le
        _ = p ^ (a + 1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    obtain h | h := lt_or_gt_of_ne hjk
    · have h₁ := hdouble h
      have h₂ := (interval_bounds hmI).1
      have h₃ := (interval_bounds hlI).2
      nlinarith [Nat.mul_le_mul_right n hn]
    · have h₁ := hdouble h
      have h₂ := (interval_bounds hlI).1
      have h₃ := (interval_bounds hmI).2
      nlinarith [Nat.mul_le_mul_right n hn]
  · exact ((hp.coprime_iff_not_dvd.mpr fun hd ↦
      hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)).pow_left _).pow_right _

private theorem vonMangoldt_sum_support {n q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ m ∈ (interval n).filter IsPrimePow,
      (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) =
    ∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q) := by
  refine sum_subset (filter_subset _ _) fun m hm hnot ↦ ?_
  have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    (fun hp ↦ hnot (mem_filter.mpr ⟨hm, hp⟩))
  simp [hz]

private theorem vonMangoldt_square_support (n : ℕ) :
    (∑ m ∈ (interval n).filter IsPrimePow, ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ ^ 2) =
    ∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m) ^ 2 := by
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine sum_subset (filter_subset _ _) fun m hm hnot ↦ ?_
  have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    (fun hp ↦ hnot (mem_filter.mpr ⟨hm, hp⟩))
  simp [hz]

theorem vonMangoldt_character_energy {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (hwidth : 2 * n < q) (hqI : q ∉ interval n) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)‖ ^ 2) /
      q.totient = ∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m) ^ 2 := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have he := character_energy ((interval n).filter IsPrimePow) (fun m ↦ (m : ZMod q))
    (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
    (fun m hm ↦ prime_power_interval_isUnit hn hq hwidth hqI
      (mem_filter.mp hm).1 (mem_filter.mp hm).2)
    (fun _ hm _ hk h ↦ interval_cast_injective hwidth.le
      (mem_filter.mp hm).1 (mem_filter.mp hk).1 h)
  simpa only [vonMangoldt_sum_support, vonMangoldt_square_support] using he

theorem vonMangoldt_character_average {n : ℕ} (hn : 1 ≤ n) (Q : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∑ q ∈ Q, w q = 1)
    (hQ : ∀ q ∈ Q, q.Prime ∧ 2 * n < q ∧ q ∉ interval n) :
    (∑ q ∈ Q, w q * ((∑ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)‖ ^ 2) /
      q.totient)) = ∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m) ^ 2 := by
  calc
    _ = ∑ q ∈ Q, w q * ∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m) ^ 2 := by
      refine sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hp, hwidth, hout⟩ := hQ q hq
      rw [vonMangoldt_character_energy hn hp hwidth hout]
    _ = _ := by rw [← sum_mul, hw, one_mul]

theorem interval_mollifier_no_alias {n q Y : ℕ} (hn : 2 ≤ n) (hY : Y ≤ n ^ 2)
    (hq : (n + 1) ^ 2 * Y < q) :
    Set.InjOn (fun x : ℕ × ℕ ↦ (x.1 : ZMod q) * (x.2 : ZMod q))
      (↑(((interval n).filter IsPrimePow) ×ˢ Icc 1 Y) : Set (ℕ × ℕ)) := by
  apply product_cast_injective
  · intro m hm
    exact (Nat.zero_le _).trans_lt (interval_bounds (mem_filter.mp hm).1).1
  · intro d hd
    refine ⟨(mem_Icc.mp hd).1, fun m hm ↦ ?_⟩
    exact ((mem_Icc.mp hd).2.trans hY).trans_lt (interval_bounds (mem_filter.mp hm).1).1
  · exact interval_prime_powers_pairwise_coprime hn
  · intro m hm d hd
    apply lt_of_le_of_lt _ hq
    exact Nat.mul_le_mul (interval_bounds (mem_filter.mp hm).1).2.le (mem_Icc.mp hd).2

theorem vonMangoldt_mollified_character_energy {n q Y : ℕ} (hn : 2 ≤ n) (hq : q.Prime)
    (hY : Y ≤ n ^ 2) (hheight : (n + 1) ^ 2 * Y < q) (c : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      ‖(∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q)) *
        (∑ d ∈ Icc 1 Y, c d * χ (d : ZMod q))‖ ^ 2) / q.totient =
      (∑ m ∈ interval n, (ArithmeticFunction.vonMangoldt m) ^ 2) *
        ∑ d ∈ Icc 1 Y, ‖c d‖ ^ 2 := by
  by_cases hzero : Y = 0
  · subst Y
    simp
  let _ : NeZero q := ⟨hq.ne_zero⟩
  have hlarge : (n + 1) ^ 2 < q := by
    exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hzero)).trans_lt hheight
  have hunit {m : ℕ} (hm : 0 < m) (hmq : m < q) : IsUnit (m : ZMod q) :=
    (ZMod.isUnit_iff_coprime m q).2
      ((hq.coprime_iff_not_dvd.mpr fun h ↦ hmq.not_ge (Nat.le_of_dvd hm h)).symm)
  have he := mollified_character_energy ((interval n).filter IsPrimePow) (Icc 1 Y)
    (fun m ↦ (m : ZMod q)) (fun d ↦ (d : ZMod q))
    (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) c
    (fun m hm ↦ by
      obtain ⟨hlo, hhi⟩ := interval_bounds (mem_filter.mp hm).1
      exact hunit ((Nat.zero_le _).trans_lt hlo) (hhi.trans hlarge))
    (fun d hd ↦ hunit (mem_Icc.mp hd).1
      (((mem_Icc.mp hd).2.trans hY).trans_lt (by nlinarith)))
    (interval_mollifier_no_alias hn hY hheight)
  simpa only [vonMangoldt_sum_support, vonMangoldt_square_support] using he

/-- The Richert weight on squarefree rough numbers, with the roughness assumed externally. -/
noncomputable def richertWeight (n m : ℕ) (b η : ℝ) : ℝ :=
  η - ∑ p ∈ m.primeFactors, max 0 (1 - Real.log p / (b * Real.log n))

theorem richert_prime {n p : ℕ} {b δ : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 ≤ δ) :
    richertWeight n p b (3 - 2 / b - δ) ≤ 1 := by
  have hs : 0 ≤ ∑ r ∈ p.primeFactors, max 0 (1 - Real.log r / (b * Real.log n)) :=
    sum_nonneg fun _ _ ↦ le_max_left _ _
  have h : (2 : ℝ) ≤ 2 / b := (le_div_iff₀ hb).2 (by linarith)
  unfold richertWeight
  linarith

theorem richert_semiprime {n p q : ℕ} (hn : 1 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) {b δ : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hδ : 0 ≤ δ) :
    richertWeight n (p * q) b (3 - 2 / b - δ) ≤ Real.log p / Real.log n := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hbl : 0 < b * Real.log n := mul_pos hb hlog
  have hfac : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    rfl
  have hpterm : max 0 (1 - Real.log p / (b * Real.log n)) ≥
      1 - Real.log p / (b * Real.log n) := le_max_right _ _
  have hqterm : 0 ≤ max 0 (1 - Real.log q / (b * Real.log n)) := le_max_left _ _
  rw [richertWeight, hfac, sum_insert (by simpa using hpq.ne), sum_singleton]
  let r := Real.log p / Real.log n
  have hr : Real.log p / (b * Real.log n) = r / b := by rw [mul_comm, div_mul_eq_div_div]
  rw [hr] at hpterm ⊢
  change _ ≤ r
  by_cases h : r ≤ b
  · have hmul : 0 ≤ (1 - b) * (2 - r) := mul_nonneg (by linarith) (by linarith)
    have hbound : 2 - 2 / b + r / b ≤ r := by
      have hh : (r - 2) / b ≤ r - 2 := (div_le_iff₀ hb).2 (by nlinarith)
      rw [sub_div] at hh
      linarith
    linarith
  · have hbound : 3 - 2 / b ≤ b := by
      have h : (3 - b) * b ≤ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hb') (by linarith : 0 ≤ 2 - b)]
      linarith [(le_div_iff₀ hb).2 h]
    linarith [le_max_left (0 : ℝ) (1 - r / b)]

theorem richert_squarefree_bound {n m : ℕ} (hm : Squarefree m)
    (b η : ℝ) :
    richertWeight n m b η ≤ η - m.primeFactors.card + Real.log m / (b * Real.log n) := by
  have hlog : ∑ p ∈ m.primeFactors, Real.log (p : ℝ) = Real.log m := by
    have hne (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [← Real.log_prod hne,
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  have hpen : (∑ p ∈ m.primeFactors, (1 - Real.log p / (b * Real.log n))) ≤
      ∑ p ∈ m.primeFactors, max 0 (1 - Real.log p / (b * Real.log n)) :=
    sum_le_sum fun _ _ ↦ le_max_right _ _
  rw [sum_sub_distrib, ← sum_div, hlog, sum_const, nsmul_eq_mul, mul_one] at hpen
  unfold richertWeight
  linarith

theorem richert_at_least_three {n m : ℕ} (hn : 1 < n) (hm : m ∈ interval n)
    (hs : Squarefree m) (hcard : 3 ≤ m.primeFactors.card) {b δ : ℝ} (hb : 0 < b) :
    richertWeight n m b (3 - 2 / b - δ) ≤
      (3 - 2 / b - δ) - 3 + Real.log m / (b * Real.log n) ∧
    (3 - 2 / b - δ) - 3 + Real.log m / (b * Real.log n) ≤
      -δ + 2 * Real.log (1 + 1 / n) / (b * Real.log n) := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hbl : 0 < b * Real.log n := mul_pos hb hlog
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · have hc : (3 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hcard
    linarith [richert_squarefree_bound (n := n) hs b (3 - 2 / b - δ)]
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hs.ne_zero
    have hle : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
      exact_mod_cast (interval_bounds hm).2.le
    have h := Real.log_le_log hmpos hle
    rw [Real.log_pow] at h
    have hsplit : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul hnR.ne' (by positivity)]
      congr 1
      field_simp
    rw [hsplit] at h
    have he : 2 * Real.log n / (b * Real.log n) = 2 / b := by field_simp
    calc
      _ ≤ (3 - 2 / b - δ) - 3 +
          (2 * Real.log n + 2 * Real.log (1 + 1 / n)) / (b * Real.log n) := by
        gcongr
        linarith
      _ = _ := by rw [add_div, he]; ring

theorem weighted_semiprime_reduction {n : ℕ} (hn : 1 < n) {π S c₀ c₁ : ℝ}
    (hlower : c₀ * n ≤ Real.log n * π + S) (hupper : S ≤ c₁ * n) (hmargin : c₁ < c₀) :
    0 < (c₀ - c₁) * n / Real.log n ∧ (c₀ - c₁) * n / Real.log n ≤ π := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ⟨by positivity, (div_le_iff₀ hlog).2 (by linarith)⟩

theorem weighted_prime_witness {n : ℕ} (hn : 1 < n) {S c₀ c₁ : ℝ}
    (hlower : c₀ * n ≤ Real.log n * ((interval n).filter Nat.Prime).card + S)
    (hupper : S ≤ c₁ * n) (hmargin : c₁ < c₀) :
    ∃ p ∈ interval n, Nat.Prime p := by
  obtain ⟨hpos, hle⟩ := weighted_semiprime_reduction hn hlower hupper hmargin
  have hcard : 0 < ((interval n).filter Nat.Prime).card := by exact_mod_cast hpos.trans_le hle
  obtain ⟨p, hp⟩ := card_pos.mp hcard
  exact ⟨p, (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩

/-- For positive moduli, the least positive divisor that must divide a square root. -/
def qFlat (q : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ ((q.factorization p + 1) / 2)

private theorem qFlat_eq_ceilRoot {q : ℕ} (hq : q ≠ 0) : qFlat q = Nat.ceilRoot 2 q := by
  unfold qFlat Nat.ceilRoot
  simp [hq, Finsupp.prod, Nat.support_factorization]

theorem dvd_square_iff_qFlat_dvd {q m : ℕ} (hq : q ≠ 0) :
    q ∣ m ^ 2 ↔ qFlat q ∣ m := by
  rw [qFlat_eq_ceilRoot hq, Nat.dvd_pow_iff_ceilRoot_dvd (by decide : 2 ≠ 0)]

theorem qFlat_dvd {q : ℕ} (hq : q ≠ 0) : qFlat q ∣ q :=
  (dvd_square_iff_qFlat_dvd hq).mp (by rw [pow_two]; exact dvd_mul_right q q)

theorem qFlat_least {q : ℕ} (hq : q ≠ 0) :
    IsLeast {d : ℕ | 0 < d ∧ q ∣ d ^ 2} (qFlat q) := by
  have hd : qFlat q ≠ 0 := fun h ↦ hq (by simpa [h] using qFlat_dvd hq)
  refine ⟨⟨Nat.pos_of_ne_zero hd, (dvd_square_iff_qFlat_dvd hq).2 dvd_rfl⟩, ?_⟩
  intro d hd'
  exact Nat.le_of_dvd hd'.1 ((dvd_square_iff_qFlat_dvd hq).1 hd'.2)

theorem qFlat_squarefree {q : ℕ} (hq : Squarefree q) : qFlat q = q := by
  calc
    qFlat q = ∏ p ∈ q.primeFactors, p := by
      unfold qFlat
      refine prod_congr rfl fun p hp ↦ ?_
      have h := Nat.factorization_eq_one_of_squarefree hq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
      simp [h]
    _ = q := Nat.prod_primeFactors_of_squarefree hq

/-- The fractional part of `n²/q`, represented as an exact rational. -/
def squareFraction (q n : ℕ) : ℚ := ((n ^ 2 % q : ℕ) : ℚ) / q

/-- Count of multiples in the open square interval, with the density term subtracted. -/
def squareRemainder (q n : ℕ) : ℚ :=
  (((n + 1) ^ 2 - 1) / q : ℕ) - (n ^ 2 / q : ℕ) - (2 * (n : ℚ)) / q

private theorem cast_div_sub_mod {a q : ℕ} (hq : q ≠ 0) :
    ((a / q : ℕ) : ℚ) = ((a : ℚ) - (a % q : ℕ)) / q := by
  apply (eq_div_iff (by exact_mod_cast hq)).2
  have h := congrArg (fun m : ℕ ↦ (m : ℚ)) (Nat.div_add_mod a q)
  push_cast at h
  linarith [mul_comm (q : ℚ) ((a / q : ℕ) : ℚ)]

private theorem quotient_step (d n : ℕ) :
    (((n + 1) / d : ℕ) : ℚ) - (n / d : ℕ) = if d ∣ n + 1 then 1 else 0 := by
  rw [Nat.succ_div]
  split <;> push_cast <;> ring

theorem quadratic_completion {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    squareRemainder q n = squareFraction q n - squareFraction q (n + 1) + 1 / q -
      (if qFlat q ∣ n + 1 then 1 else 0) := by
  have hnext : (n + 1) ^ 2 - 1 + 1 = (n + 1) ^ 2 :=
    Nat.sub_add_cancel (Nat.pow_pos (Nat.succ_pos n))
  have hstep := quotient_step q ((n + 1) ^ 2 - 1)
  simp only [hnext, dvd_square_iff_qFlat_dvd hq] at hstep
  simp only [squareRemainder, squareFraction, ← hstep]
  rw [cast_div_sub_mod (a := (n + 1) ^ 2) hq, cast_div_sub_mod (a := n ^ 2) hq]
  push_cast
  field_simp
  ring

theorem quadratic_period_bias {q : ℕ} (hq : q ≠ 0) :
    (∑ n ∈ range q, squareRemainder q n) / q = (1 : ℚ) / q - 1 / qFlat q := by
  have hflat : qFlat q ≠ 0 := fun h ↦ hq (by simpa [h] using qFlat_dvd hq)
  have hqR : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hdR : (qFlat q : ℚ) ≠ 0 := by exact_mod_cast hflat
  simp_rw [quadratic_completion hq, ← quotient_step]
  rw [sum_sub_distrib, sum_add_distrib, sum_range_sub']
  rw [sum_range_sub (fun n ↦ ((n / qFlat q : ℕ) : ℚ))]
  simp [squareFraction, pow_succ, cast_div_sub_mod hflat,
    Nat.mod_eq_zero_of_dvd (qFlat_dvd hq), hqR]
  field_simp

theorem quadratic_squarefree_zero_bias {q : ℕ} (hq : Squarefree q) :
    (∑ n ∈ range q, squareRemainder q n) / q = 0 := by
  rw [quadratic_period_bias hq.ne_zero, qFlat_squarefree hq, sub_self]

/-- The limiting exponent bound from one pair with capped reciprocal-phase coordinates. -/
def pairLevel (pair : ℚ × ℚ) (u : ℚ) : ℚ :=
  let (kp, lp) := pair
  let e := 1 - u
  e + (1 - 2 * kp - (3 + 2 * kp - 4 * lp) * e) / (4 * (lp - kp))

/-- The A transformation of an exponent pair. -/
def pairA (p : ℚ × ℚ) : ℚ × ℚ :=
  (p.1 / (2 * p.1 + 2), (p.1 + p.2 + 1) / (2 * p.1 + 2))

/-- The B transformation of an exponent pair. -/
def pairB (p : ℚ × ℚ) : ℚ × ℚ := (p.2 - 1 / 2, p.1 + 1 / 2)

/-- The envelope of the Bourgain pair and five transformed pairs. -/
def cofactorLevel (u : ℚ) : ℚ :=
  let start : ℚ × ℚ := (13 / 84, 55 / 84)
  (List.range 5).foldl (fun d j ↦ max d (pairLevel (pairB (pairA^[j + 1] start)) u))
    (pairLevel start u)

theorem bourgain_six_sevenths : cofactorLevel (6 / 7) = 43 / 98 := by
  rw [cofactorLevel, show List.range 5 = [0, 1, 2, 3, 4] by decide]
  norm_num [List.foldl, Function.iterate_succ_apply', pairLevel, pairA, pairB, max_def]

theorem bourgain_strict_margin : 5 / 14 < cofactorLevel (6 / 7) := by
  rw [bourgain_six_sevenths]
  norm_num

theorem cofactor_richert_margins :
    (9 / 10 : ℚ) + 1 / (199 / 1000) < 6 ∧
    (5 / 4 : ℚ) + (101 / 100) / (37 / 100) < 4 ∧
    (5 / 4 : ℚ) + (43 / 25) / (99 / 100) < 3 := by norm_num

theorem near_diagonal_exponent_margin :
    (19 / 50 : ℚ) < pairLevel (76 / 207, 110 / 207) 1 ∧
    (19 / 50 : ℚ) < pairLevel (76 / 207, 110 / 207) (99 / 100) := by
  norm_num [pairLevel]

private theorem reference_log_upper : Real.log (5000 / 3003) < 0.509826124 := by
  have h := Real.sum_range_sub_log_div_le
    (x := (1997 / 8003 : ℝ)) (by norm_num) 10
  have he : (1 + (1997 / 8003 : ℝ)) / (1 - 1997 / 8003) = 5000 / 3003 := by norm_num
  rw [he] at h
  norm_num [sum_range_succ] at h
  linarith [(abs_le.mp h).2]

private theorem dyadic_log_upper : Real.log (5 / 3) < 0.510825624 := by
  have h := Real.sum_range_sub_log_div_le (x := (1 / 4 : ℝ)) (by norm_num) 10
  have he : (1 + (1 / 4 : ℝ)) / (1 - 1 / 4) = 5 / 3 := by norm_num
  rw [he] at h
  norm_num [sum_range_succ] at h
  linarith [(abs_le.mp h).2]

theorem weighted_reduction_margins :
    0.01843 < Real.log 3 - 2 * Real.log (5000 / 3003) - 1 / 95 - 1 / 20 ∧
    0.00808 < Real.log 3 - 1 / 95 - 27 / 25 ∧
    1.07533 * (2 * Real.log (5 / 3)) < Real.log 3 := by
  constructor
  · linarith [Real.log_three_gt_d9, reference_log_upper]
  · constructor
    · linarith [Real.log_three_gt_d9]
    · linarith [Real.log_three_gt_d9, dyadic_log_upper]

end LegendreConjecture.SquareAnchoredSemiprimeReduction

end
