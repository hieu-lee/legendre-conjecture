module

public import LegendreConjecture.FermatSliceDependence
public import LegendreConjecture.KummerBinomialAnatomy
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! # Biquadratic fibers, real quadratic norm slices, and dilated square intervals -/

@[expose] public section

namespace LegendreConjecture.BiquadraticRapidityTowers

open Finset
open scoped Nat

/-- The open interval between consecutive squares. -/
def cell (n : ℕ) : Finset ℕ := Ioo (n ^ 2) ((n + 1) ^ 2)

/-- The positive integers in the dyadic band starting at (2^j). -/
def band (j : ℕ) : Finset ℕ := Ico (2 ^ j) (2 ^ (j + 1))

theorem band_max_lt_twice_min {j k l : ℕ} (hk : k ∈ band j) (hl : l ∈ band j) :
    max k l < 2 * min k l := by
  simp only [band, mem_Ico, pow_succ] at hk hl
  have hmin : 2 ^ j ≤ min k l := le_min hk.1 hl.1
  have hmax : max k l < 2 ^ j * 2 := max_lt_iff.mpr ⟨hk.2, hl.2⟩
  omega

theorem band_not_dvd {j k l : ℕ} (hk : k ∈ band j) (hl : l ∈ band j) (hne : k ≠ l) :
    ¬ min k l ∣ max k l := by
  rintro ⟨c, hc⟩
  have h₁ : min k l < max k l := by rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.le]
  have h₂ := band_max_lt_twice_min hk hl
  have h₃ : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all
  exact h₂.not_ge (hc ▸ by nlinarith)

theorem band_vonMangoldt_zero {j k l : ℕ} (hk : k ∈ band j) (hl : l ∈ band j)
    (hne : k ≠ l) : ArithmeticFunction.vonMangoldt (k * l / (k.gcd l) ^ 2) = 0 := by
  have hk₀ : 0 < k := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (mem_Ico.mp hk).1
  have hl₀ : 0 < l := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le (mem_Ico.mp hl).1
  let g := k.gcd l
  let u := k / g
  let v := l / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk₀
  have hu : u * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
  have hv : v * g = l := Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
  have hn := band_not_dvd hk hl hne
  have not_dvd₁ : ¬k ∣ l := by
    intro h
    have hkl := Nat.le_of_dvd hl₀ h
    exact hn (by simpa [min_eq_left hkl, max_eq_right hkl] using h)
  have not_dvd₂ : ¬l ∣ k := by
    intro h
    have hlk := Nat.le_of_dvd hk₀ h
    exact hn (by simpa [min_eq_right hlk, max_eq_left hlk] using h)
  have hu₁ : u ≠ 1 := by
    intro h
    have hgk : g = k := by simpa [h] using hu
    exact not_dvd₁ (hgk ▸ Nat.gcd_dvd_right k l)
  have hv₁ : v ≠ 1 := by
    intro h
    have hgl : g = l := by simpa [h] using hv
    exact not_dvd₂ (hgl ▸ Nat.gcd_dvd_left k l)
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hprod : k * l = (u * v) * g ^ 2 := by rw [← hu, ← hv]; ring
  change ArithmeticFunction.vonMangoldt (k * l / g ^ 2) = 0
  rw [hprod, Nat.mul_div_cancel _ (pow_pos hg _), ArithmeticFunction.vonMangoldt_eq_zero_iff,
    isPrimePow_nat_iff]
  rintro ⟨p, e, hp, _, h⟩
  have hp_dvd (w : ℕ) (hw : w ≠ 1) (hd : w ∣ p ^ e) : p ∣ w := by
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    exact dvd_pow_self p (by rintro rfl; exact hw rfl)
  have hd₁ := hp_dvd u hu₁ (h ▸ dvd_mul_right u v)
  have hd₂ := hp_dvd v hv₁ (h ▸ dvd_mul_left v u)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hd₁ hd₂)

/-- The square-root and squarefree coordinates, in that order. -/
noncomputable def squareDecomposition (m : ℕ) : ℕ × ℕ :=
  let h := exists_sq_mul_squarefree m
  (h.choose, h.choose_spec.choose)

/-- The squarefree factor of the square decomposition. -/
noncomputable def sqfPart (m : ℕ) : ℕ := (squareDecomposition m).2

/-- The positive square-root factor when the input is positive. -/
noncomputable def sqPart (m : ℕ) : ℕ := (squareDecomposition m).1

theorem sqfPart_squarefree (m : ℕ) : Squarefree (sqfPart m) :=
  (exists_sq_mul_squarefree m).choose_spec.choose_spec.2

theorem sqfPart_mul_sqPart (m : ℕ) : m = sqfPart m * sqPart m ^ 2 := by
  have h := (exists_sq_mul_squarefree m).choose_spec.choose_spec.1
  exact h.symm.trans (mul_comm _ _)

/-- The squarefree coordinates of the two offsets in the cell. -/
noncomputable def phi (n m : ℕ) : ℕ × ℕ :=
  (sqfPart (m - n ^ 2), sqfPart ((n + 1) ^ 2 - m))

theorem reducible_right_slice {n m s : ℕ} (hn : 3 ≤ n) (hs : 0 < s) (hm : m ∈ cell n)
    (he : m = (n + 1) ^ 2 - s ^ 2) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ m = a * b := by
  have hm' := mem_Ioo.mp hm
  have hlt : s < n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have : n ^ 2 + s ^ 2 < (n + 1) ^ 2 := by omega
    nlinarith
  refine ⟨n + 1 - s, n + 1 + s, by omega, by omega, ?_⟩
  have hs' : n + 1 - s + s = n + 1 := by omega
  have he' : m + s ^ 2 = (n + 1) ^ 2 := by omega
  nlinarith

theorem right_slice_isSquare {p E x s m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime x s) (hm : m + E * s ^ 2 = x ^ 2) (hd : p ∣ m) :
    IsSquare (E : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hd
  have he : (E : ZMod p) * (s : ZMod p) ^ 2 = (x : ZMod p) ^ 2 := by
    have h : (m : ZMod p) + (E : ZMod p) * (s : ZMod p) ^ 2 = (x : ZMod p) ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
        congrArg (fun y : ℕ ↦ (y : ZMod p)) hm
    simpa [hz] using h
  have hs : (s : ZMod p) ≠ 0 := by
    intro h
    have hx : (x : ZMod p) = 0 := by
      simpa [h, eq_comm] using he
    have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx)
      ((ZMod.natCast_eq_zero_iff s p).mp h)
    exact hp.not_dvd_one (hcop ▸ hg)
  refine ⟨(x : ZMod p) / (s : ZMod p), ?_⟩
  rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero _ hs)]
  exact he

theorem shared_slice_divisor {E x s t m₁ m₂ d : ℕ} (hst : s ≤ t)
    (h₁ : m₁ + E * s ^ 2 = x ^ 2) (h₂ : m₂ + E * t ^ 2 = x ^ 2)
    (hd₁ : d ∣ m₁) (hd₂ : d ∣ m₂) :
    d ∣ E * (t - s) * (t + s) := by
  have h : m₁ = m₂ + E * (t - s) * (t + s) := by
    zify [hst] at h₁ h₂ ⊢
    linear_combination h₁ - h₂
  have hadd : d ∣ m₂ + E * (t - s) * (t + s) := h ▸ hd₁
  exact (Nat.dvd_add_right hd₂).mp hadd

/-- The integral Brahmagupta identities for the positive binary form. -/
theorem binary_norm_identity (D E a b c d : ℤ) :
    (D * a ^ 2 + E * b ^ 2) * (D * c ^ 2 + E * d ^ 2) =
      (D * a * c + E * b * d) ^ 2 + D * E * (a * d - c * b) ^ 2 ∧
    (D * a ^ 2 + E * b ^ 2) * (D * c ^ 2 + E * d ^ 2) =
      (D * a * c - E * b * d) ^ 2 + D * E * (a * d + c * b) ^ 2 := by
  constructor <;> ring

private theorem cancel_prime_power {p e : ℕ} (hp : p.Prime) {x y : ℤ}
    (hx : ¬(p : ℤ) ∣ x) (h : (p : ℤ) ^ e ∣ x * y) :
    (p : ℤ) ^ e ∣ y := by
  apply Int.dvd_of_dvd_mul_right_of_gcd_one h
  have hn : ¬p ∣ x.natAbs := by
    intro hd
    exact hx (Int.natAbs_dvd_natAbs.mp (by simpa using hd))
  simpa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow] using
    (hp.coprime_pow_of_not_dvd (m := e) hn).symm

private theorem int_prime_dvd_mul {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (h : (p : ℤ) ∣ x * y) : (p : ℤ) ∣ x ∨ (p : ℤ) ∣ y := by
  by_cases hx : (p : ℤ) ∣ x
  · exact Or.inl hx
  · right
    simpa using cancel_prime_power hp (e := 1) hx (by simpa using h)

private theorem binary_signs {p e : ℕ} (hp : p.Prime)
    {D E a b c d : ℤ} (h₂ : ¬(p : ℤ) ∣ 2) (hE : ¬(p : ℤ) ∣ E)
    (ha : ¬(p : ℤ) ∣ a) (hd : ¬(p : ℤ) ∣ d)
    (h₁ : D * a ^ 2 + E * b ^ 2 = (p : ℤ) ^ e)
    (h₃ : D * c ^ 2 + E * d ^ 2 = (p : ℤ) ^ e) :
    ((p : ℤ) ^ e ∣ D * a * c + E * b * d) ∧ ((p : ℤ) ^ e ∣ a * d - c * b) ∨
    ((p : ℤ) ^ e ∣ D * a * c - E * b * d) ∧ ((p : ℤ) ^ e ∣ a * d + c * b) := by
  let M := (p : ℤ) ^ e
  let u := a * d - c * b
  let v := a * d + c * b
  have huv : M ∣ u * v := by
    apply cancel_prime_power hp hE
    refine ⟨a ^ 2 - c ^ 2, ?_⟩
    dsimp [M, u, v]
    linear_combination a ^ 2 * h₃ - c ^ 2 * h₁
  have method (hu : ¬(p : ℤ) ∣ u) : M ∣ v := cancel_prime_power hp hu huv
  by_cases hpu : (p : ℤ) ∣ u
  · have hnv : ¬(p : ℤ) ∣ v := by
      intro hpv
      have hh := dvd_add hpu hpv
      have heq : u + v = 2 * (a * d) := by dsimp [u, v]; ring
      rw [heq] at hh
      exact (int_prime_dvd_mul hp hh).elim h₂ fun h ↦ (int_prime_dvd_mul hp h).elim ha hd
    have hu : M ∣ u := cancel_prime_power hp hnv (mul_comm u v ▸ huv)
    refine Or.inl ⟨cancel_prime_power hp ha ?_, hu⟩
    have h : a * (D * a * c + E * b * d) = c * M + E * b * u := by
      dsimp [M, u]
      linear_combination c * h₁
    rw [h]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hu _)
  · have hv := method hpu
    refine Or.inr ⟨cancel_prime_power hp ha ?_, hv⟩
    have h : a * (D * a * c - E * b * d) = c * M - E * b * v := by
      dsimp [M, v]
      linear_combination c * h₁
    rw [h]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hv _)

private theorem proportional_binary_form {D E a b c d : ℤ}
    (hD : 0 < D) (hE : 0 < E) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hf : D * a ^ 2 + E * b ^ 2 = D * c ^ 2 + E * d ^ 2) (hdet : a * d = c * b) :
    a = c ∧ b = d := by
  have small {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
      (hf : D * a ^ 2 + E * b ^ 2 = D * c ^ 2 + E * d ^ 2) (hdet : a * d = c * b)
      (hac : a < c) : False := by
    have hbd : d < b := by
      by_contra! h
      have h₁ : a ^ 2 < c ^ 2 := by nlinarith
      have h₂ : b ^ 2 ≤ d ^ 2 := by nlinarith
      have := mul_lt_mul_of_pos_left h₁ hD
      have := mul_le_mul_of_nonneg_left h₂ hE.le
      linarith
    have := mul_lt_mul_of_pos_right hac hd
    have := mul_lt_mul_of_pos_left hbd hc
    linarith
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact (small ha hb hc hd hf hdet h).elim
    · exact h
    · exact (small hc hd ha hb hf.symm hdet.symm h).elim
  exact ⟨hac, mul_left_cancel₀ hc.ne' (hac ▸ hdet.symm)⟩

private theorem binary_norm_bounds {M D E X Y : ℤ} (hM : 0 < M) (hD : 0 < D) (hE : 0 < E)
    (hf : M ^ 2 = X ^ 2 + D * E * Y ^ 2) (hX : M ∣ X) (hY : M ∣ Y) :
    (Y = 0) ∨ (X = 0 ∧ D = 1 ∧ E = 1) := by
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  have he : M ^ 2 * (x ^ 2 + D * E * y ^ 2) = M ^ 2 * 1 := by
    linear_combination -hf
  have hone := mul_left_cancel₀ (pow_ne_zero 2 hM.ne') he
  by_cases hy : y = 0
  · exact Or.inl (by simp [hy])
  · have hysq : 1 ≤ y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h | h <;> nlinarith
    have hprod : D * E ≤ D * E * y ^ 2 := by
      simpa using mul_le_mul_of_nonneg_left hysq (by positivity : 0 ≤ D * E)
    have hxsq : x ^ 2 < 1 := by nlinarith
    have hx : x = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith
    have hD' : D ≤ D * E := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ E by omega) hD.le
    have hE' : E ≤ D * E := by
      simpa using mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) hE.le
    exact Or.inr ⟨by simp [hx], by nlinarith, by nlinarith⟩

private theorem binary_form_unramified {p e : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (he : 0 < e) (he₂ : e ≤ 2) {D E a b c d : ℕ}
    (hD : 0 < D) (hE : 0 < E) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hpD : ¬p ∣ D) (hpE : ¬p ∣ E)
    (h₁ : D * a ^ 2 + E * b ^ 2 = p ^ e) (h₂ : D * c ^ 2 + E * d ^ 2 = p ^ e) :
    (a = c ∧ b = d) ∨ (D = 1 ∧ E = 1 ∧ a = d ∧ b = c) := by
  have coord {A B x y : ℕ} (hA : 0 < A) (hx : 0 < x) (hy : 0 < y)
      (hpB : ¬p ∣ B) (hf : A * x ^ 2 + B * y ^ 2 = p ^ e) : ¬p ∣ x := by
    intro hpx
    have hleft := dvd_mul_of_dvd_right (dvd_pow hpx (by decide : 2 ≠ 0)) A
    have hsum : p ∣ A * x ^ 2 + B * y ^ 2 := hf ▸ dvd_pow_self _ he.ne'
    have hright := (Nat.dvd_add_right hleft).mp hsum
    have hpy := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hright).resolve_left hpB)
    have hdvd := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) B
    have hB : 0 < B := by
      by_contra! h
      exact hpB (by simp [show B = 0 by omega])
    have hle := Nat.le_of_dvd (show 0 < B * y ^ 2 by positivity) hdvd
    have hle' := Nat.pow_le_pow_right hp.pos he₂
    have hlt : 0 < A * x ^ 2 := by positivity
    omega
  have hpa := coord hD ha hb hpE h₁
  have hpd := coord hE hd hc hpD (by simpa [add_comm] using h₂)
  have hpn₂ : ¬p ∣ 2 := by
    intro h
    exact hp₂ (by have := Nat.le_of_dvd (by decide : 0 < 2) h; have := hp.two_le; omega)
  zify at hD hE ha hb hc hd hpE hpa hpd hpn₂ h₁ h₂ ⊢
  let M := (p : ℤ) ^ e
  have hM : 0 < M := by dsimp [M]; exact pow_pos (by exact_mod_cast hp.pos) _
  have norm := binary_norm_identity D E a b c d
  rw [h₁, h₂] at norm
  obtain ⟨hx, hy⟩ | ⟨hx, hy⟩ := binary_signs hp hpn₂ hpE hpa hpd h₁ h₂
  · obtain hy₀ | ⟨hx₀, _, _⟩ := binary_norm_bounds hM hD hE
        (by simpa [M, pow_two] using norm.1) hx hy
    · exact Or.inl (proportional_binary_form hD hE ha hb hc hd (h₁.trans h₂.symm)
        (sub_eq_zero.mp hy₀))
    · have hpos : 0 < (D : ℤ) * a * c + (E : ℤ) * b * d := by positivity
      omega
  · obtain hy₀ | ⟨hx₀, hD₁, hE₁⟩ := binary_norm_bounds hM hD hE
        (by simpa [M, pow_two] using norm.2) hx hy
    · have hpos : 0 < (a : ℤ) * d + (c : ℤ) * b := by positivity
      omega
    · have hf : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (d : ℤ) ^ 2 + (c : ℤ) ^ 2 := by
        simpa [hD₁, hE₁, add_comm] using h₁.trans h₂.symm
      have hdet : (a : ℤ) * c = (d : ℤ) * b := by
        simpa [hD₁, hE₁, mul_comm, sub_eq_zero] using hx₀
      exact Or.inr ⟨hD₁, hE₁, proportional_binary_form (E := 1) (by decide : (0 : ℤ) < 1)
        (by decide) ha hb hd hc (by simpa using hf) hdet⟩

private theorem binary_form_prime {p D E a b c d : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (hD : 0 < D) (hE : 0 < E) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : D * a ^ 2 + E * b ^ 2 = p) (h₂ : D * c ^ 2 + E * d ^ 2 = p) :
    (a = c ∧ b = d) ∨ (D = 1 ∧ E = 1 ∧ a = d ∧ b = c) := by
  have hb' : 0 < E * b ^ 2 := by positivity
  have ha' : 0 < D * a ^ 2 := by positivity
  have hD' : D ≤ D * a ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hE' : E ≤ E * b ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hpD : ¬p ∣ D := fun h ↦ by have := Nat.le_of_dvd hD h; omega
  have hpE : ¬p ∣ E := fun h ↦ by have := Nat.le_of_dvd hE h; omega
  exact binary_form_unramified hp hp₂ (e := 1) (by decide) (by decide)
    hD hE ha hb hc hd hpD hpE (by simpa using h₁) (by simpa using h₂)

private theorem no_inert_sum_squares {p e a b : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 3)
    (he : 0 < e) (he₂ : e ≤ 2) (ha : 0 < a) (hb : 0 < b) (h : a ^ 2 + b ^ 2 = p ^ e) :
    False := by
  have : Fact p.Prime := ⟨hp⟩
  have hpow : ((p ^ e : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ he.ne')
  have hf : (a : ZMod p) ^ 2 = -(b : ZMod p) ^ 2 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_pow] using
      (congrArg (fun x : ℕ ↦ (x : ZMod p)) h).trans hpow
  have hb₀ : (b : ZMod p) = 0 := by
    by_contra hb'
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hb' hf hp₄
  have hpb := (ZMod.natCast_eq_zero_iff b p).mp hb₀
  have hle := Nat.le_of_dvd (show 0 < b ^ 2 by positivity) (pow_dvd_pow_of_dvd hpb 2)
  have hle₂ := Nat.pow_le_pow_right hp.pos he₂
  have ha' : 0 < a ^ 2 := by positivity
  omega

private theorem binary_form_prime_sq {p D E a b c d : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 3)
    (hD : 0 < D) (hE : 0 < E) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h₁ : D * a ^ 2 + E * b ^ 2 = p ^ 2) (h₂ : D * c ^ 2 + E * d ^ 2 = p ^ 2) :
    a = c ∧ b = d := by
  have hp₂ : p ≠ 2 := by omega
  have ramified {A B x y : ℕ} (hA : 0 < A) (hx : 0 < x) (hy : 0 < y)
      (hpA : p ∣ A) (hf : A * x ^ 2 + B * y ^ 2 = p ^ 2) : p ∣ B := by
    by_contra hpB
    have hsum : p ∣ A * x ^ 2 + B * y ^ 2 := hf ▸ dvd_pow_self _ (by decide : 2 ≠ 0)
    have hright := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA (x ^ 2))).mp hsum
    have hpy := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hright).resolve_left hpB)
    have hsum₂ : p ^ 2 ∣ A * x ^ 2 + B * y ^ 2 := hf ▸ dvd_refl _
    have hright₂ := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpy 2) B
    have hleft := (Nat.dvd_add_left hright₂).mp hsum₂
    have hB : 0 < B := by
      by_contra! h
      exact hpB (by simp [show B = 0 by omega])
    have hleft' := Nat.le_of_dvd (show 0 < A * x ^ 2 by positivity) hleft
    have hright' : 0 < B * y ^ 2 := by positivity
    omega
  by_cases hpD : p ∣ D
  · have hpE := ramified hD ha hb hpD h₁
    obtain ⟨D', rfl⟩ := hpD
    obtain ⟨E', rfl⟩ := hpE
    have reduce {u v : ℕ} (h : p * D' * u ^ 2 + p * E' * v ^ 2 = p ^ 2) :
        D' * u ^ 2 + E' * v ^ 2 = p := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_two]
      exact h
    obtain heq | ⟨hD', hE', _, _⟩ := binary_form_prime hp hp₂
      (Nat.pos_of_mul_pos_left hD) (Nat.pos_of_mul_pos_left hE) ha hb hc hd
      (reduce h₁) (reduce h₂)
    · exact heq
    · exact (no_inert_sum_squares hp hp₄ (e := 1) (by decide) (by decide) ha hb
        (by simpa [hD', hE'] using reduce h₁)).elim
  · have hpE : ¬p ∣ E := fun h ↦ hpD (ramified hE hb ha h (by simpa [add_comm] using h₁))
    obtain heq | ⟨hd₁, he₁, _, _⟩ := binary_form_unramified hp hp₂
      (e := 2) (by decide) (by decide) hD hE ha hb hc hd hpD hpE h₁ h₂
    · exact heq
    · exact (no_inert_sum_squares hp hp₄ (e := 2) (by decide) (by decide) ha hb
        (by simpa [hd₁, he₁] using h₁)).elim

private theorem phi_coordinates {n m : ℕ} (hm : m ∈ cell n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (phi n m).1 * a ^ 2 + (phi n m).2 * b ^ 2 = 2 * n + 1 ∧
      m = n ^ 2 + (phi n m).1 * a ^ 2 ∧ m + (phi n m).2 * b ^ 2 = (n + 1) ^ 2 := by
  obtain ⟨hl, hh⟩ := mem_Ioo.mp hm
  let a := sqPart (m - n ^ 2)
  let b := sqPart ((n + 1) ^ 2 - m)
  have h₁ : (phi n m).1 * a ^ 2 = m - n ^ 2 := (sqfPart_mul_sqPart _).symm
  have h₂ : (phi n m).2 * b ^ 2 = (n + 1) ^ 2 - m := (sqfPart_mul_sqPart _).symm
  have ha : 0 < a := by
    by_contra! h
    simp [show a = 0 by omega] at h₁
    omega
  have hb : 0 < b := by
    by_contra! h
    simp [show b = 0 by omega] at h₂
    omega
  refine ⟨a, b, ha, hb, ?_, by omega, by omega⟩
  rw [h₁, h₂]
  have hwidth : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
  omega

theorem phi_prime_fiber {n p m₁ m₂ : ℕ} (hp : p.Prime) (hw : 2 * n + 1 = p)
    (hm₁ : m₁ ∈ cell n) (hm₂ : m₂ ∈ cell n) (hf : phi n m₁ = phi n m₂) :
    m₁ = m₂ ∨ (phi n m₁ = (1, 1) ∧ m₂ = n ^ 2 + ((n + 1) ^ 2 - m₁)) := by
  obtain ⟨a, b, ha, hb, h₁, hm₁', hm₁''⟩ := phi_coordinates hm₁
  obtain ⟨c, d, hc, hd, h₂, hm₂', _⟩ := phi_coordinates hm₂
  rw [← hf, hw] at h₂
  rw [← hf] at hm₂'
  rw [hw] at h₁
  have hD := Nat.pos_of_ne_zero (sqfPart_squarefree (m₁ - n ^ 2)).ne_zero
  have hE := Nat.pos_of_ne_zero (sqfPart_squarefree ((n + 1) ^ 2 - m₁)).ne_zero
  rcases binary_form_prime hp (by omega) hD hE ha hb hc hd h₁ h₂ with
    ⟨hac, _⟩ | ⟨hd₁, he₁, _, hbc⟩
  · exact Or.inl (hm₁'.trans (hac ▸ hm₂'.symm))
  · refine Or.inr ⟨Prod.ext hd₁ he₁, ?_⟩
    change (phi n m₁).1 = 1 at hd₁
    change (phi n m₁).2 = 1 at he₁
    simp only [hd₁, he₁, one_mul] at hm₂' hm₁''
    rw [← hbc] at hm₂'
    omega

theorem phi_injective_prime_three {n p : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 3)
    (hw : 2 * n + 1 = p) : Set.InjOn (phi n) (cell n : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ hf
  obtain h | ⟨h, _⟩ := phi_prime_fiber hp hw hm₁ hm₂ hf
  · exact h
  · obtain ⟨a, b, ha, hb, hform, _, _⟩ := phi_coordinates hm₁
    exact (no_inert_sum_squares hp hp₄ (e := 1) (by decide) (by decide) ha hb
      (by simpa [h, hw] using hform)).elim

theorem phi_injective_prime_sq_three {n p : ℕ}
    (hp : p.Prime) (hp₄ : p % 4 = 3)
    (hw : 2 * n + 1 = p ^ 2) : Set.InjOn (phi n) (cell n : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ hf
  obtain ⟨a, b, ha, hb, h₁, hm₁', _⟩ := phi_coordinates hm₁
  obtain ⟨c, d, hc, hd, h₂, hm₂', _⟩ := phi_coordinates hm₂
  rw [← hf, hw] at h₂
  rw [← hf] at hm₂'
  rw [hw] at h₁
  have hD := Nat.pos_of_ne_zero (sqfPart_squarefree (m₁ - n ^ 2)).ne_zero
  have hE := Nat.pos_of_ne_zero (sqfPart_squarefree ((n + 1) ^ 2 - m₁)).ne_zero
  have ⟨hac, _⟩ := binary_form_prime_sq hp hp₄ hD hE ha hb hc hd h₁ h₂
  exact hm₁'.trans (hac ▸ hm₂'.symm)

theorem phi_prime_collision_unique {n p m₁ m₂ m₃ m₄ : ℕ}
    (hp : p.Prime) (hw : 2 * n + 1 = p)
    (h₁ : m₁ ∈ cell n) (h₂ : m₂ ∈ cell n) (h₃ : m₃ ∈ cell n) (h₄ : m₄ ∈ cell n)
    (h₁₂ : m₁ ≠ m₂) (h₃₄ : m₃ ≠ m₄)
    (hf : phi n m₁ = phi n m₂) (hg : phi n m₃ = phi n m₄) :
    (m₁ = m₃ ∧ m₂ = m₄) ∨ (m₁ = m₄ ∧ m₂ = m₃) := by
  have ⟨k₁, k₂⟩ := (phi_prime_fiber hp hw h₁ h₂ hf).resolve_left h₁₂
  have ⟨k₃, k₄⟩ := (phi_prime_fiber hp hw h₃ h₄ hg).resolve_left h₃₄
  rcases phi_prime_fiber hp hw h₁ h₃ (k₁.trans k₃.symm) with h | ⟨_, h⟩
  · exact Or.inl ⟨h, by omega⟩
  · have hm₁ := (mem_Ioo.mp h₁).2
    have hm₃ := (mem_Ioo.mp h₃).2
    exact Or.inr ⟨by omega, by omega⟩

theorem shared_slice_prime_power_cutoff {p e E x s t T m₁ m₂ : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (he : 0 < e) (hpE : ¬p ∣ E) (hcop : Nat.Coprime x s)
    (hst : s < t) (ht : t ≤ T) (h₁ : m₁ + E * s ^ 2 = x ^ 2)
    (h₂ : m₂ + E * t ^ 2 = x ^ 2) (hd₁ : p ^ e ∣ m₁) (hd₂ : p ^ e ∣ m₂) :
    p ^ e ≤ 2 * T - 1 := by
  have hp₁ := (dvd_pow_self p he.ne').trans hd₁
  have hns : ¬p ∣ s := by
    intro hs
    have hh := dvd_add hp₁ (dvd_mul_of_dvd_right (dvd_pow hs (by decide : 2 ≠ 0)) E)
    rw [h₁] at hh
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hh) hs)
  have hp₂' : ¬p ∣ 2 := by
    intro hd
    exact hp₂ (by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega)
  have hpBoth : ¬ (p ∣ t - s ∧ p ∣ t + s) := by
    rintro ⟨hl, hh⟩
    have hdiff : t + s - (t - s) = 2 * s := by omega
    exact hns ((hp.dvd_mul.mp (hdiff ▸ Nat.dvd_sub hh hl)).resolve_left hp₂')
  have hd := shared_slice_divisor (d := p ^ e) hst.le h₁ h₂ hd₁ hd₂
  rw [mul_assoc] at hd
  have hprod := (hp.coprime_pow_of_not_dvd (m := e) hpE).symm.dvd_of_dvd_mul_left hd
  by_cases h : p ∣ t - s
  · have hn := fun hs ↦ hpBoth ⟨h, hs⟩
    have hpow := (hp.coprime_pow_of_not_dvd (m := e) hn).symm.dvd_of_dvd_mul_right hprod
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hst) hpow
    omega
  · have hpow := (hp.coprime_pow_of_not_dvd (m := e) h).symm.dvd_of_dvd_mul_left hprod
    have := Nat.le_of_dvd (by omega : 0 < t + s) hpow
    omega

theorem sqfPart_square {a : ℕ} (ha : 0 < a) : sqfPart (a ^ 2) = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  let D := sqfPart (a ^ 2)
  let b := sqPart (a ^ 2)
  have hD : Squarefree D := sqfPart_squarefree _
  have h : a ^ 2 = D * b ^ 2 := sqfPart_mul_sqPart _
  have hb : b ≠ 0 := by
    intro hz
    simp [hz, ha.ne'] at h
  have hval := congrArg (fun m : ℕ ↦ m.factorization p) h
  simp only [Nat.factorization_mul hD.ne_zero (pow_ne_zero _ hb), Nat.factorization_pow,
    Finsupp.coe_add, Pi.add_apply, Finsupp.coe_nsmul, Pi.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hD hp hd] at hval
  omega

theorem phi_prime_one_collision {n p : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 1)
    (hw : 2 * n + 1 = p) :
    ∃ a ∈ cell n, ∃ b ∈ cell n, a ≠ b ∧ phi n a = (1, 1) ∧ phi n b = (1, 1) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hab := hab.symm
  have hneSq (r : ℕ) : p ≠ r ^ 2 := by
    intro hr
    have hd : r ∣ p := hr ▸ dvd_pow_self _ (by decide : 2 ≠ 0)
    rcases (Nat.dvd_prime hp).mp hd with hr₁ | hr₂
    · simp [hr₁, hp.ne_one] at hr
    · rw [hr₂] at hr
      have := hp.two_le
      nlinarith
  have ha : 0 < a := by
    by_contra! h
    exact hneSq b (by simpa [show a = 0 by omega] using hab)
  have hb : 0 < b := by
    by_contra! h
    exact hneSq a (by simpa [show b = 0 by omega] using hab)
  have hne : a ≠ b := by
    intro h
    have h' : p = 2 * a ^ 2 := by rw [← h] at hab; omega
    exact (by omega : p % 2 ≠ 0) (by rw [h']; omega)
  have hwidth : (n + 1) ^ 2 = n ^ 2 + p := by nlinarith
  have data {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hf : p = x ^ 2 + y ^ 2) :
      n ^ 2 + x ^ 2 ∈ cell n ∧ phi n (n ^ 2 + x ^ 2) = (1, 1) := by
    have hx₂ : 0 < x ^ 2 := by positivity
    have hy₂ : 0 < y ^ 2 := by positivity
    refine ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, ?_⟩
    have he : (n + 1) ^ 2 - (n ^ 2 + x ^ 2) = y ^ 2 := by omega
    simp [phi, he, sqfPart_square hx, sqfPart_square hy]
  have hswap : p = b ^ 2 + a ^ 2 := by omega
  obtain ⟨hma, hfa⟩ := data ha hb hab
  obtain ⟨hmb, hfb⟩ := data hb ha hswap
  exact ⟨_, hma, _, hmb, by intro h; exact hne (Nat.pow_left_injective (by decide : 2 ≠ 0)
    (Nat.add_left_cancel h)), hfa, hfb⟩

/-- Integral points in the quadratic algebra with generator squaring to `E`. -/
abbrev RealQuadratic (E : ℤ) := QuadraticAlgebra ℤ E 0

/-- The norm `a ^ 2 - E * b ^ 2` in the integral quadratic algebra. -/
def realNorm {E : ℤ} (z : RealQuadratic E) : ℤ := z.re ^ 2 - E * z.im ^ 2

theorem realNorm_eq {E : ℤ} (z : RealQuadratic E) : realNorm z = z.norm := by
  simp [realNorm, QuadraticAlgebra.norm_def, pow_two, mul_assoc]

theorem realNorm_mul {E : ℤ} (z w : RealQuadratic E) :
    realNorm (z * w) = realNorm z * realNorm w := by
  simp only [realNorm_eq, map_mul]

theorem conjugate_difference_norm {E : ℤ} (z w : RealQuadratic E) :
    realNorm (z * star w) = realNorm z * realNorm w := by
  simp only [realNorm_eq, map_mul, QuadraticAlgebra.norm_star]

theorem conjugate_difference_cancel_norm {E r : ℤ} {z w q : RealQuadratic E}
    (h : (r : RealQuadratic E) * q = z * star w) :
    r ^ 2 * realNorm q = realNorm z * realNorm w := by
  simpa only [realNorm_mul, conjugate_difference_norm, realNorm_eq,
    map_mul, QuadraticAlgebra.norm_star, QuadraticAlgebra.norm_intCast, Int.cast_id] using
    congrArg realNorm h

/-- The residual quadratic product after canceling the common prime factors. -/
def realConjugateDifference {E : ℤ} (factor : ℕ → RealQuadratic E)
    (u v : RealQuadratic E) (A B : Finset ℕ) : RealQuadratic E :=
  (u * star v) * (∏ p ∈ A \ B, factor p) * ∏ p ∈ B \ A, star (factor p)

theorem real_conjugate_difference_residual_norm {E : ℤ}
    (factor : ℕ → RealQuadratic E) {u v : RealQuadratic E} {A B : Finset ℕ}
    (hu : realNorm u = 1) (hv : realNorm v = 1)
    (hf : ∀ p ∈ A ∪ B, realNorm (factor p) = (p : ℤ)) :
    realNorm (realConjugateDifference factor u v A B) =
      (∏ p ∈ A \ B, (p : ℤ)) * ∏ p ∈ B \ A, (p : ℤ) := by
  simp only [realNorm_eq] at hu hv hf
  simp only [realConjugateDifference, realNorm_eq, map_mul, map_prod,
    QuadraticAlgebra.norm_star, hu, hv, one_mul]
  congr 1
  · exact prod_congr rfl fun p hp ↦ hf p (mem_union_left _ (mem_sdiff.mp hp).1)
  · exact prod_congr rfl fun p hp ↦ hf p (mem_union_right _ (mem_sdiff.mp hp).1)

/-- A primitive right slice, indexed by positive offsets. -/
def realSlice (E n : ℕ) : Finset ℕ :=
  (Icc 1 (2 * n)).filter fun s ↦ E * s ^ 2 ≤ 2 * n ∧ Nat.Coprime (n + 1) s

/-- The value attached to an offset of the right slice. -/
def realSliceValue (E n s : ℕ) : ℕ := (n + 1) ^ 2 - E * s ^ 2

theorem real_slice_landing {E n s : ℕ} (hE : 0 < E) (hs : 0 < s)
    (hcop : Nat.Coprime (n + 1) s) (hgap : E * s ^ 2 ≤ 2 * n) :
    s ∈ realSlice E n ∧ realSliceValue E n s ∈ cell n := by
  have hs₂ : s ≤ s ^ 2 := by nlinarith
  have hs₃ : s ^ 2 ≤ E * s ^ 2 := Nat.le_mul_of_pos_left _ hE
  have hpos : 0 < E * s ^ 2 := by positivity
  have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hgap, hcop⟩,
    mem_Ioo.mpr (by unfold realSliceValue; omega)⟩

theorem conjugate_difference_lands {E a b : ℕ} (hE : 0 < E) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hsmall : E * b ^ 2 + 1 < 2 * a) :
    b ∈ realSlice E (a - 1) ∧ realSliceValue E (a - 1) b ∈ cell (a - 1) := by
  apply real_slice_landing hE hb
  · rwa [Nat.sub_add_cancel ha]
  · omega

/-- Points in one rapidity sector differ by less than the sector width. -/
theorem same_rapidity_sector {a b C : ℝ} {L : ℕ} (hC : 0 < C) (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌊a * L / C⌋₊ = ⌊b * L / C⌋₊) :
    |a - b| < C / L := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h₁ := Nat.floor_le (show 0 ≤ a * L / C by positivity)
  have h₂ := Nat.floor_le (show 0 ≤ b * L / C by positivity)
  have h₃ := Nat.lt_floor_add_one (a * L / C)
  have h₄ := Nat.lt_floor_add_one (b * L / C)
  rw [h] at h₁ h₃
  have h₅ : a * L / C - b * L / C < 1 := by linarith
  have h₆ : b * L / C - a * L / C < 1 := by linarith
  rw [← sub_div, ← sub_mul, div_lt_iff₀ hC, one_mul] at h₅ h₆
  have h₇ := (lt_div_iff₀ hL').mpr h₅
  have h₈ := (lt_div_iff₀ hL').mpr h₆
  exact abs_lt.mpr ⟨by linarith, h₇⟩

/-- The prime-valuation matrix on a set of right-slice offsets. -/
noncomputable def realValuationMap (E n : ℕ) (T primes : Finset ℕ) :
    (T → ℚ) →ₗ[ℚ] (primes → ℚ) where
  toFun x p := ∑ t : T, ((realSliceValue E n t).factorization p : ℚ) * x t
  map_add' x y := by
    ext p
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by
    ext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- The rank bound gives a quantitative kernel dimension for any supported slice subset. -/
theorem real_slice_nullity {E n : ℕ} {T primes : Finset ℕ} :
    T.card - primes.card ≤ Module.finrank ℚ (realValuationMap E n T primes).ker := by
  let f := realValuationMap E n T primes
  have hrange : Module.finrank ℚ f.range ≤ primes.card := by
    simpa [Module.finrank_pi] using
      (LinearMap.finrank_le_finrank_of_injective (f := f.range.subtype) Subtype.val_injective)
  have hdim := f.ker.finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange, Module.finrank_pi, Fintype.card_coe] at hdim
  change _ ≤ Module.finrank ℚ f.ker
  omega

/-- The rational relation dimension on the full primitive slice. -/
noncomputable def realSliceNullity (E n : ℕ) : ℕ :=
  Module.finrank ℚ
    (realValuationMap E n (realSlice E n)
      ((realSlice E n).biUnion fun s ↦ (realSliceValue E n s).primeFactors)).ker

theorem real_slice_full_nullity {E n : ℕ} {T primes : Finset ℕ}
    (hT : T ⊆ realSlice E n)
    (hprimes : ∀ s ∈ T, (realSliceValue E n s).primeFactors ⊆ primes) :
    T.card - primes.card ≤ realSliceNullity E n := by
  classical
  let f := realValuationMap E n T primes
  let S := realSlice E n
  let U := S.biUnion fun s ↦ (realSliceValue E n s).primeFactors
  let g := realValuationMap E n S U
  let extend : (T → ℚ) →ₗ[ℚ] (S → ℚ) :=
    { toFun := fun x t ↦ if h : (t : ℕ) ∈ T then x ⟨t, h⟩ else 0
      map_add' := fun x y ↦ by ext t; by_cases h : (t : ℕ) ∈ T <;> simp [h]
      map_smul' := fun a x ↦ by ext t; by_cases h : (t : ℕ) ∈ T <;> simp [h] }
  have hextend (x : T → ℚ) {t : ℕ} (ht : t ∈ T) :
      extend x ⟨t, hT ht⟩ = x ⟨t, ht⟩ := by simp [extend, ht]
  have hker : ∀ x : f.ker, extend x ∈ g.ker := by
    intro x
    rw [LinearMap.mem_ker]
    ext p
    change (g (extend x)) p = 0
    change (∑ t : S, ((realSliceValue E n t).factorization p : ℚ) *
      (if h : (t : ℕ) ∈ T then (x : T → ℚ) ⟨t, h⟩ else 0)) = 0
    rw [univ_eq_attach, sum_attach S
      (fun t ↦ ((realSliceValue E n t).factorization p : ℚ) *
        (if h : t ∈ T then (x : T → ℚ) ⟨t, h⟩ else 0))]
    rw [← sum_subset hT (fun _ _ hnt ↦ by simp [hnt])]
    rw [← sum_attach T, ← univ_eq_attach]
    simp only [Subtype.prop, ↓reduceDIte]
    by_cases hp : (p : ℕ) ∈ primes
    · exact congrFun (LinearMap.mem_ker.mp x.prop) ⟨p, hp⟩
    · apply sum_eq_zero
      intro t _
      have hzero : (realSliceValue E n t).factorization p = 0 := by
        by_contra hval
        apply hp
        apply hprimes t t.prop
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      simp [hzero]
  let lift : f.ker →ₗ[ℚ] g.ker := (extend.comp f.ker.subtype).codRestrict g.ker hker
  have hinj : Function.Injective lift := by
    intro x y heq
    apply Subtype.ext
    funext t
    have h := congrFun (congrArg Subtype.val heq) ⟨t, hT t.prop⟩
    change extend x ⟨t, hT t.prop⟩ = extend y ⟨t, hT t.prop⟩ at h
    simpa only [hextend _ t.prop] using h
  exact real_slice_nullity.trans (LinearMap.finrank_le_finrank_of_injective hinj)

/-- Positive nullity yields a nonzero vector annihilating the valuation at every prime. -/
theorem real_slice_relation_of_nullity {E n : ℕ} (h : 0 < realSliceNullity E n) :
    ∃ c : realSlice E n → ℚ, c ≠ 0 ∧
      ∀ p : ℕ, ∑ s : realSlice E n, ((realSliceValue E n s).factorization p : ℚ) * c s = 0 := by
  classical
  let S := realSlice E n
  let U := S.biUnion fun s ↦ (realSliceValue E n s).primeFactors
  let f := realValuationMap E n S U
  have hh : 0 < Module.finrank ℚ f.ker := h
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hh
  refine ⟨x, fun hz ↦ hx (Subtype.ext hz), fun p ↦ ?_⟩
  by_cases hp : p ∈ U
  · exact congrFun (LinearMap.mem_ker.mp x.prop) ⟨p, hp⟩
  · apply sum_eq_zero
    intro s _
    have hz : (realSliceValue E n s).factorization p = 0 := by
      by_contra hv
      apply hp
      refine mem_biUnion.mpr ⟨s, s.prop, ?_⟩
      rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
    simp [hz]

/-- Distinct landed outputs sharing a common prime support force a slice with large nullity. -/
theorem rapidity_pigeonhole {E N C : ℕ} {P : Finset ℕ} {outputs : Finset (ℕ × ℕ)}
    (hout : ∀ z ∈ outputs, z.1 ≤ N ∧ z.2 ∈ realSlice E z.1 ∧
      (realSliceValue E z.1 z.2).primeFactors ⊆ P)
    (hcard : (N + 1) * C < outputs.card) :
    ∃ n ≤ N, ∃ T ⊆ realSlice E n, C < T.card ∧
      (∀ s ∈ T, (realSliceValue E n s).primeFactors ⊆ P) ∧
      C + 1 - P.card ≤ realSliceNullity E n := by
  classical
  have hm : ∀ z ∈ outputs, z.1 ∈ range (N + 1) := fun z hz ↦
    mem_range.mpr (Nat.lt_succ_of_le (hout z hz).1)
  obtain ⟨n, hn, hfiber⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := Prod.fst) hm (by simpa using hcard)
  let fiber := outputs.filter fun z ↦ z.1 = n
  let T := fiber.image Prod.snd
  have hinj : Set.InjOn Prod.snd (fiber : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    exact Prod.ext (hx'.trans hy'.symm) he
  have ht : C < T.card := by rwa [card_image_of_injOn hinj]
  have hs (s : ℕ) (h : s ∈ T) :
      s ∈ realSlice E n ∧ (realSliceValue E n s).primeFactors ⊆ P := by
    obtain ⟨⟨a, b⟩, hz, rfl⟩ := mem_image.mp h
    obtain ⟨hz', he⟩ := mem_filter.mp hz
    change a = n at he
    subst a
    exact (hout (n, b) hz').2
  exact ⟨n, Nat.le_of_lt_succ (mem_range.mp hn), T, fun s h ↦ (hs s h).1,
    ht, fun s h ↦ (hs s h).2,
    (Nat.sub_le_sub_right (by omega : C + 1 ≤ T.card) _).trans
      (real_slice_full_nullity (fun s h ↦ (hs s h).1) (fun s h ↦ (hs s h).2))⟩

/-- Same-sector pair supply and a multiplicity cap yield the finite dependence bound. -/
theorem rapidity_pair_count {ι : Type*} (inputs : Finset ι) {L M : ℕ}
    (hL : 0 < L) (bucket : ι → ℕ) (hb : ∀ a ∈ inputs, bucket a < L)
    {outputs : Finset (ℕ × ℕ)}
    (hcap : (∑ j ∈ range L, ((#{a ∈ inputs | bucket a = j} : ℝ) ^ 2 -
      #{a ∈ inputs | bucket a = j}) / 2) ≤ (M : ℝ) * outputs.card) :
    (inputs.card : ℝ) ^ 2 / (2 * L) - inputs.card / 2 ≤ (M : ℝ) * outputs.card :=
  (FermatSliceDependence.finite_bucket_pair_lower_bound inputs hL bucket hb).trans hcap

/-- Sector excess implies a nonzero relation dimension when the target exceeds the prime count. -/
theorem rapidity_dependence {ι : Type*} (inputs : Finset ι) {L M E N C : ℕ}
    (hL : 0 < L) (hM : 0 < M) (bucket : ι → ℕ) (hb : ∀ a ∈ inputs, bucket a < L)
    {P : Finset ℕ} {outputs : Finset (ℕ × ℕ)} (hP : P.card ≤ C)
    (hout : ∀ z ∈ outputs, z.1 ≤ N ∧ z.2 ∈ realSlice E z.1 ∧
      (realSliceValue E z.1 z.2).primeFactors ⊆ P)
    (hcap : (∑ j ∈ range L, ((#{a ∈ inputs | bucket a = j} : ℝ) ^ 2 -
      #{a ∈ inputs | bucket a = j}) / 2) ≤ (M : ℝ) * outputs.card)
    (hexcess : (M : ℝ) * ((N + 1) * C : ℕ) <
      (inputs.card : ℝ) ^ 2 / (2 * L) - inputs.card / 2) :
    ∃ n ≤ N, C + 1 - P.card ≤ realSliceNullity E n ∧ 0 < realSliceNullity E n := by
  have hpair := rapidity_pair_count inputs hL bucket hb hcap
  have hcard := (lt_of_mul_lt_mul_left (hexcess.trans_le hpair)
    (show (0 : ℝ) ≤ M by exact_mod_cast hM.le))
  have hcard' : (N + 1) * C < outputs.card := by exact_mod_cast hcard
  obtain ⟨n, hn, _, _, _, _, hnull⟩ := rapidity_pigeonhole hout hcard'
  exact ⟨n, hn, hnull, by omega⟩

/-- The base binomial and the product of child binomials in the dilated interval. -/
abbrev B := KummerBinomialAnatomy.B

/-- The (k) adjacent child binomials, starting at index (kn). -/
def G (n k : ℕ) : ℕ := ∏ j ∈ range k, B (k * n + j)

/-- The factorial quotient in the open interval with both endpoints scaled by (K^2). -/
def P (n K : ℕ) : ℕ := (K ^ 2 * (n + 1) ^ 2 - 1)! / (K ^ 2 * n ^ 2)!

private def window (a b : ℕ) : ℕ := ∏ m ∈ Ioc a b, m

private theorem window_mul_factorial {a b : ℕ} (h : a ≤ b) :
    window a b * a ! = b ! := by
  induction b, h using Nat.le_induction with
  | base => simp [window]
  | succ b hb ih =>
    rw [window, prod_Ioc_succ_top hb, mul_right_comm, ← window, ih, Nat.factorial_succ, mul_comm]

private theorem window_B (n : ℕ) : window (n ^ 2) (n ^ 2 + 2 * n) = B n * (2 * n)! := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n ^ 2))
  rw [window_mul_factorial (Nat.le_add_right _ _)]
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (2 * n) (n ^ 2))
  rw [Nat.add_sub_cancel] at h
  exact h.symm

private theorem window_factorization (a b p : ℕ) :
    (window a b).factorization p = ∑ m ∈ Ioc a b, m.factorization p :=
  Nat.factorization_prod_apply fun _ hm ↦
    Nat.ne_of_gt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hm).1)

private theorem window_B_val {n p : ℕ} (hp : p.Prime) (h : 2 * n < p) :
    (window (n ^ 2) (n ^ 2 + 2 * n)).factorization p = (B n).factorization p := by
  rw [window_B, Nat.factorization_mul (KummerBinomialAnatomy.B_ne_zero _) (Nat.factorial_ne_zero _)]
  simp [Nat.factorization_eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le.mpr h))]

private theorem card_multiples {a b p : ℕ} (hp : 0 < p) :
    #((Ioc a b).filter (p ∣ ·)) = b / p - a / p := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij' (fun k _ ↦ p * k) (fun m _ ↦ m / p)
  · intro k hk
    have ⟨hl, hh⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨by simpa [mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp hl,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hh⟩, dvd_mul_right _ _⟩
  · intro m hm
    obtain ⟨hm, ⟨k, rfl⟩⟩ := mem_filter.mp hm
    have ⟨hl, hh⟩ := mem_Ioc.mp hm
    simp only [Nat.mul_div_cancel_left _ hp, mem_Ioc]
    exact ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hl),
      (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hh)⟩
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2

private theorem window_val_lower {a b p : ℕ} (hp : p.Prime) :
    b / p - a / p ≤ (window a b).factorization p := by
  rw [← card_multiples hp.pos, window_factorization, card_filter]
  apply sum_le_sum
  intro m hm
  split_ifs with h
  · exact (hp.dvd_iff_one_le_factorization (by have := (mem_Ioc.mp hm).1; omega)).mp h
  · exact Nat.zero_le _

private theorem window_val_of_lt_sq {a b p : ℕ} (hp : p.Prime) (h : b < p ^ 2) :
    (window a b).factorization p = b / p - a / p := by
  rw [← card_multiples hp.pos, window_factorization, card_filter]
  apply sum_congr rfl
  intro m hm
  have hm₀ : m ≠ 0 := by have := (mem_Ioc.mp hm).1; omega
  have hv : m.factorization p < 2 := by
    by_contra! h₂
    exact (not_le.mpr ((mem_Ioc.mp hm).2.trans_lt h))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm₀) ((hp.pow_dvd_iff_le_factorization hm₀).mpr h₂))
  split_ifs with hd
  · exact le_antisymm (by omega) ((hp.dvd_iff_one_le_factorization hm₀).mp hd)
  · exact Nat.factorization_eq_zero_of_not_dvd hd

private theorem P_eq_window {n K : ℕ} (h : 0 < K) :
    P n K = window (K ^ 2 * n ^ 2) (K ^ 2 * (n + 1) ^ 2 - 1) := by
  have hlt : K ^ 2 * n ^ 2 < K ^ 2 * (n + 1) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
  rw [P, ← window_mul_factorial (by omega : K ^ 2 * n ^ 2 ≤ K ^ 2 * (n + 1) ^ 2 - 1)]
  exact Nat.mul_div_cancel _ (Nat.factorial_pos _)

theorem factorial_length_cutoff {n : ℕ} (hn : 65 ≤ n) :
    3 * (n ^ 2 + 2 * n) ≤ 2 * ((n - 1).sqrt ^ 2 * (2 * n + 1) - 1) := by
  let t := (n - 1).sqrt
  have ht : 8 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have hlt : n - 1 < (t + 1) ^ 2 := Nat.lt_succ_sqrt' (n - 1)
  have hn' : n ≤ (t + 1) ^ 2 := by omega
  have hmargin : 3 * n + 6 ≤ 4 * t ^ 2 := by
    nlinarith [sq_nonneg ((t : ℤ) - 8)]
  have hmul := Nat.mul_le_mul_right n hmargin
  have hpos : 0 < t ^ 2 * (2 * n + 1) := by positivity
  change _ ≤ 2 * (t ^ 2 * (2 * n + 1) - 1)
  have heq : 2 * (t ^ 2 * (2 * n + 1) - 1) + 2 = 4 * t ^ 2 * n + 2 * t ^ 2 := by
    calc
      _ = 2 * (t ^ 2 * (2 * n + 1)) := by omega
      _ = _ := by ring
  nlinarith

theorem factorial_length_cutoff_fails_at_64 :
    2 * ((64 - 1 : ℕ).sqrt ^ 2 * (2 * 64 + 1) - 1) < 3 * (64 ^ 2 + 2 * 64) := by
  have h : (63 : ℕ).sqrt = 7 := (Nat.eq_sqrt'.mpr (by decide : 7 ^ 2 ≤ 63 ∧
    63 < (7 + 1) ^ 2)).symm
  rw [show (64 - 1 : ℕ) = 63 by decide, h]
  decide

private theorem exists_cell_multiple {n p : ℕ} (hp : p.Prime) (hd : p ∣ B n) :
    ∃ m ∈ cell n, p ∣ m := by
  have hd' : p ∣ window (n ^ 2) (n ^ 2 + 2 * n) :=
    window_B n ▸ dvd_mul_of_dvd_left hd _
  obtain ⟨m, hm, hpm⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd'
  exact ⟨m, mem_Ioo.mpr ⟨(mem_Ioc.mp hm).1, by nlinarith [(mem_Ioc.mp hm).2]⟩, hpm⟩

theorem zero_threshold {n p : ℕ} (hn : 65 ≤ n) (hp : p.Prime) (hd : p ∣ B n) :
    p ∈ cell n ↔ padicValNat p (P n (n - 1).sqrt) ≤ 2 := by
  let k := (n - 1).sqrt
  have hk : 0 < k := Nat.sqrt_pos.mpr (by omega)
  have hk₂ : k ^ 2 ≤ n - 1 := Nat.sqrt_le' _
  let a := k ^ 2 * n ^ 2
  let b := k ^ 2 * (n + 1) ^ 2 - 1
  have hgap : b - a = k ^ 2 * (2 * n + 1) - 1 := by
    dsimp [a, b]
    have he : k ^ 2 * (n + 1) ^ 2 = k ^ 2 * n ^ 2 + k ^ 2 * (2 * n + 1) := by ring
    rw [he]
    omega
  rw [KummerBinomialAnatomy.padicValNat_eq_factorization hp, P_eq_window hk]
  change p ∈ cell n ↔ (window a b).factorization p ≤ 2
  constructor
  · intro hm
    have hnp := (mem_Ioo.mp hm).1
    have hsq : b < p ^ 2 := by
      have hh := Nat.mul_le_mul_right ((n + 1) ^ 2) (show k ^ 2 ≤ n by omega)
      have hfour : n * (n + 1) ^ 2 < (n ^ 2) ^ 2 := by
        calc
          _ < n * n ^ 3 := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
          _ = _ := by ring
      exact (Nat.sub_le ..).trans_lt
        (hh.trans_lt (hfour.trans (Nat.pow_lt_pow_left hnp (by decide))))
    rw [window_val_of_lt_sq hp hsq]
    have htwo : b - a < 2 * p := by
      rw [hgap]
      have h := Nat.mul_le_mul_right (2 * n + 1) hk₂
      have he : (n - 1) * (2 * n + 1) + (2 * n + 1) = n * (2 * n + 1) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (show 1 ≤ n by omega)]
      have : (n - 1) * (2 * n + 1) < 2 * p := by nlinarith
      exact (Nat.sub_le ..).trans_lt (h.trans_lt this)
    have hb : b < a + p * 2 := by omega
    have hdiv := Nat.div_le_div_right (Nat.le_of_lt hb) (c := p)
    rw [Nat.add_mul_div_left _ _ hp.pos] at hdiv
    omega
  · intro hv
    by_contra hpCell
    obtain ⟨m, hm, t, rfl⟩ := exists_cell_multiple hp hd
    have ht : 2 ≤ t := by
      by_contra! h
      interval_cases t
      · simp [cell] at hm
      · exact hpCell (by simpa using hm)
    have hbound : 2 * p ≤ n ^ 2 + 2 * n := by
      have := Nat.mul_le_mul_left p ht
      nlinarith [(mem_Ioo.mp hm).2]
    have hthree : 3 * p ≤ b - a := by
      rw [hgap]
      have := factorial_length_cutoff hn
      change 3 * (n ^ 2 + 2 * n) ≤ 2 * (k ^ 2 * (2 * n + 1) - 1) at this
      omega
    have hpp := hp.pos
    have hdiv := Nat.div_le_div_right (show a + p * 3 ≤ b by omega) (c := p)
    rw [Nat.add_mul_div_left _ _ hp.pos] at hdiv
    have := window_val_lower (a := a) (b := b) hp
    omega

private theorem G_pos (n k : ℕ) : 0 < G n k :=
  prod_pos fun _ _ ↦ KummerBinomialAnatomy.B_pos _

private theorem tower_sum {p : ℕ} (hp : p.Prime) (a t : ℕ) (h : 2 * (a + t) < p) :
    ∑ j ∈ range t, (B (a + j)).factorization p =
      ∑ m ∈ Ioc (a ^ 2) ((a + t) ^ 2), m.factorization p := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih (by omega)]
    have he : (a + (t + 1)) ^ 2 = ((a + t) ^ 2 + 2 * (a + t)) + 1 := by ring
    rw [← sum_Ioc_consecutive _ (Nat.pow_le_pow_left (Nat.le_add_right a t) 2)
      (Nat.pow_le_pow_left (by omega : a + t ≤ a + (t + 1)) 2)]
    congr 1
    rw [he, sum_Ioc_succ_top (Nat.le_add_right _ _)]
    have hzero : ((a + (t + 1)) ^ 2).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact (not_le.mpr (by omega : a + (t + 1) < p))
        (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow hd))
    rw [← he, hzero, add_zero, ← window_factorization, window_B_val hp (by omega)]

private theorem tower_val {n k p : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : 2 * k * (n + 1) < p) :
    (G n k).factorization p =
      (window (k ^ 2 * n ^ 2) (k ^ 2 * (n + 1) ^ 2 - 1)).factorization p := by
  have he : k * n + k = k * (n + 1) := by ring
  have ha : (k * n) ^ 2 = k ^ 2 * n ^ 2 := by ring
  have hb : (k * n + k) ^ 2 = k ^ 2 * (n + 1) ^ 2 := by rw [he]; ring
  have hlt : k ^ 2 * n ^ 2 < k ^ 2 * (n + 1) ^ 2 :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
  have he' : k ^ 2 * (n + 1) ^ 2 - 1 + 1 = k ^ 2 * (n + 1) ^ 2 := by omega
  have hzero : ((k * (n + 1)) ^ 2).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hc := Nat.le_of_dvd (show 0 < k * (n + 1) by positivity) (hp.dvd_of_dvd_pow hd)
    nlinarith
  rw [G, Nat.factorization_prod_apply (fun _ _ ↦ KummerBinomialAnatomy.B_ne_zero _),
    tower_sum hp _ _ (by rw [he]; nlinarith), ha, hb, ← he', sum_Ioc_succ_top (by omega),
    he', ← hb, he, hzero, add_zero, ← window_factorization]

private theorem window_one_or_zero {a b p : ℕ} (hp : p.Prime) (hsq : b < p ^ 2)
    (hgap : b < a + p) :
    (window a b).factorization p = if ∃ m ∈ Ioc a b, p ∣ m then 1 else 0 := by
  rw [window_val_of_lt_sq hp hsq, ← card_multiples hp.pos]
  classical
  by_cases h : ∃ m ∈ Ioc a b, p ∣ m
  · obtain ⟨m, hm, hd⟩ := h
    have he : (Ioc a b).filter (p ∣ ·) = {m} := by
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨ht, ht'⟩
        obtain ⟨r, hr⟩ := hd
        obtain ⟨s, hs⟩ := ht'
        obtain ⟨hml, hmh⟩ := mem_Ioc.mp hm
        obtain ⟨htl, hth⟩ := mem_Ioc.mp ht
        rcases lt_trichotomy r s with hlt | rfl | hgt
        · have := Nat.mul_le_mul_left p (show r + 1 ≤ s by omega)
          rw [Nat.mul_add, mul_one, ← hr, ← hs] at this
          omega
        · exact hs.trans hr.symm
        · have := Nat.mul_le_mul_left p (show s + 1 ≤ r by omega)
          rw [Nat.mul_add, mul_one, ← hr, ← hs] at this
          omega
      · rintro rfl
        exact ⟨hm, hd⟩
    rw [ite_eq_left ⟨m, hm, hd⟩, he, card_singleton]
  · have he : (Ioc a b).filter (p ∣ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun m hm ↦ h ⟨m, (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
    rw [ite_eq_right h, he, card_empty]

private theorem simultaneous_scaled_multiples {a b L H p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b)
    (hLH : H = L + (H - L)) (hp : a * b * (H - L) < p) :
    ((∃ r, a * L < p * r ∧ p * r < a * H) ∧ (∃ s, b * L < p * s ∧ p * s < b * H)) ↔
      ∃ c, L < p * c ∧ p * c < H := by
  constructor
  · rintro ⟨⟨r, hrl, hrh⟩, ⟨s, hsl, hsh⟩⟩
    have h₁ := Nat.mul_lt_mul_of_pos_left hrl hb
    have h₂ := Nat.mul_lt_mul_of_pos_left hrh hb
    have h₃ := Nat.mul_lt_mul_of_pos_left hsl ha
    have h₄ := Nat.mul_lt_mul_of_pos_left hsh ha
    have hW : a * b * H = a * b * L + a * b * (H - L) := by
      conv_lhs => rw [hLH]
      ring
    have hl₁ : a * b * L < p * (b * r) := by simpa [mul_assoc, mul_comm, mul_left_comm] using h₁
    have hh₁ : p * (b * r) < a * b * H := by simpa [mul_assoc, mul_comm, mul_left_comm] using h₂
    have hl₂ : a * b * L < p * (a * s) := by simpa [mul_assoc, mul_comm, mul_left_comm] using h₃
    have hh₂ : p * (a * s) < a * b * H := by simpa [mul_assoc, mul_comm, mul_left_comm] using h₄
    have he : b * r = a * s := by
      rcases lt_trichotomy (b * r) (a * s) with hlt | heq | hgt
      · have := Nat.mul_le_mul_left p (show b * r + 1 ≤ a * s by omega)
        rw [Nat.mul_add, mul_one] at this
        omega
      · exact heq
      · have := Nat.mul_le_mul_left p (show a * s + 1 ≤ b * r by omega)
        rw [Nat.mul_add, mul_one] at this
        omega
    have had : a ∣ b * r := by rw [he]; exact dvd_mul_right _ _
    obtain ⟨c, rfl⟩ := hc.dvd_of_dvd_mul_left had
    refine ⟨c, Nat.lt_of_mul_lt_mul_left (a := a) ?_, Nat.lt_of_mul_lt_mul_left (a := a) ?_⟩
    · simpa [mul_assoc, mul_comm, mul_left_comm] using hrl
    · simpa [mul_assoc, mul_comm, mul_left_comm] using hrh
  · rintro ⟨c, hl, hh⟩
    refine ⟨⟨a * c, ?_, ?_⟩, ⟨b * c, ?_, ?_⟩⟩
    · simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_lt_mul_of_pos_left hl ha
    · simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_lt_mul_of_pos_left hh ha
    · simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_lt_mul_of_pos_left hl hb
    · simpa [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_lt_mul_of_pos_left hh hb

open Classical in
private theorem tower_indicator {n k p : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hd : 2 * k * (n + 1) < p) (hwidth : k ^ 2 * (2 * n + 1) < p) :
    (G n k).factorization p =
      if ∃ r, k ^ 2 * n ^ 2 < p * r ∧ p * r < k ^ 2 * (n + 1) ^ 2 then 1 else 0 := by
  have hl : k * (n + 1) < p := by nlinarith
  have hsq := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
  rw [mul_pow] at hsq
  have he : k ^ 2 * (n + 1) ^ 2 = k ^ 2 * n ^ 2 + k ^ 2 * (2 * n + 1) := by ring
  rw [tower_val hp hk hd, window_one_or_zero hp ((Nat.sub_le ..).trans_lt hsq) (by omega)]
  congr 1
  apply propext
  constructor
  · rintro ⟨m, hm, r, rfl⟩
    exact ⟨r, (mem_Ioc.mp hm).1, by
      have := (mem_Ioc.mp hm).1
      have := (mem_Ioc.mp hm).2
      omega⟩
  · rintro ⟨r, hr, hr'⟩
    exact ⟨p * r, mem_Ioc.mpr ⟨hr, by omega⟩, dvd_mul_right _ _⟩

private theorem min_indicator {A C D : Prop} [Decidable A] [Decidable C] [Decidable D]
    (h : (A ∧ C) ↔ D) :
    min (if A then 1 else 0) (if C then 1 else 0) = (if D then 1 else 0) := by
  by_cases hA : A
  · by_cases hC : C
    · rw [ite_eq_left hA, ite_eq_left hC, ite_eq_left (h.mp ⟨hA, hC⟩), min_self]
    · rw [ite_eq_left hA, ite_eq_right hC, ite_eq_right (fun hd ↦ hC (h.mpr hd).2)]
      rfl
  · rw [ite_eq_right hA, ite_eq_right (fun hd ↦ hA (h.mpr hd).1), Nat.zero_min]

theorem two_tower_valuation {n k l p : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hc : Nat.Coprime k l) (hp : p.Prime) (h : k ^ 2 * l ^ 2 * (2 * n + 1) < p) :
    padicValNat p (Nat.gcd (G n k) (G n l)) = padicValNat p (B n) := by
  classical
  have hw (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h' : a ^ 2 * b ^ 2 * (2 * n + 1) < p) :
      2 * a * (n + 1) < p ∧ a ^ 2 * (2 * n + 1) < p := by
    have hab : a ^ 2 ≤ a ^ 2 * b ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    have hwidth := (Nat.mul_le_mul_right (2 * n + 1) hab).trans_lt h'
    have hden := Nat.mul_le_mul (show 2 * a ≤ a ^ 2 by nlinarith)
      (show n + 1 ≤ 2 * n + 1 by omega)
    exact ⟨hden.trans_lt hwidth, hwidth⟩
  have ⟨hkd, hkw⟩ := hw k l hk hl h
  have ⟨hld, hlw⟩ := hw l k hl hk (by simpa [mul_comm (l ^ 2) (k ^ 2)] using h)
  have hbase : 2 * (n + 1) < p := by
    exact (Nat.mul_le_mul_right (n + 1) (show 2 ≤ 2 * k by omega)).trans_lt hkd
  have hsq := Nat.pow_lt_pow_left (show n + 1 < p by omega) (by decide : 2 ≠ 0)
  have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rw [KummerBinomialAnatomy.padicValNat_eq_factorization hp,
    KummerBinomialAnatomy.padicValNat_eq_factorization hp,
    Nat.factorization_gcd (G_pos n k).ne' (G_pos n l).ne']
  change min ((G n k).factorization p) ((G n l).factorization p) = (B n).factorization p
  rw [tower_indicator hp (by omega) hkd hkw, tower_indicator hp (by omega) hld hlw,
    ← window_B_val hp (by omega),
    window_one_or_zero hp (by omega : n ^ 2 + 2 * n < p ^ 2) (by omega)]
  have he' := simultaneous_scaled_multiples (a := k ^ 2) (b := l ^ 2)
    (L := n ^ 2) (H := (n + 1) ^ 2) (by positivity) (by positivity) (hc.pow 2 2)
    (by omega) (by rw [show (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 by omega]; exact h)
  have hc' : (∃ c, n ^ 2 < p * c ∧ p * c < (n + 1) ^ 2) ↔
      ∃ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), p ∣ m := by
    constructor
    · rintro ⟨c, hc₁, hc₂⟩
      exact ⟨p * c, mem_Ioc.mpr ⟨hc₁, by omega⟩, dvd_mul_right _ _⟩
    · rintro ⟨m, hm, c, rfl⟩
      exact ⟨c, (mem_Ioc.mp hm).1, by have := (mem_Ioc.mp hm).2; omega⟩
  exact min_indicator (he'.trans hc')

theorem two_tower_dvd {n k l p : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hc : Nat.Coprime k l) (hp : p.Prime) (h : k ^ 2 * l ^ 2 * (2 * n + 1) < p) :
    p ∣ Nat.gcd (G n k) (G n l) ↔ p ∣ B n := by
  have hg := Nat.gcd_ne_zero_left (n := G n l) (G_pos n k).ne'
  rw [hp.dvd_iff_one_le_factorization hg,
    hp.dvd_iff_one_le_factorization (KummerBinomialAnatomy.B_ne_zero n),
    ← KummerBinomialAnatomy.padicValNat_eq_factorization hp,
    ← KummerBinomialAnatomy.padicValNat_eq_factorization hp, two_tower_valuation hk hl hc hp h]

end LegendreConjecture.BiquadraticRapidityTowers

end
