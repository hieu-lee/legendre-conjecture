module

public import LegendreConjecture.IntervalSieve
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# The Fourier expansion of the square-interval sieve

Over a complete residue system the starting point changes each Fourier coefficient by a
factor of absolute value one. Fourier inversion retains these factors when counting
the offsets from 1 through `2 * n`. The principal Dirichlet character is the indicator
of residues coprime to the modulus.
-/

public section

namespace LegendreConjecture

open Finset

/-- Translating a weight modulo `q` multiplies each Fourier coefficient by a character value. -/
theorem dft_translate {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (a k : ZMod q) :
    ZMod.dft (fun j ↦ w (a + j)) k = ZMod.stdAddChar (a * k) * ZMod.dft w k := by
  let g (j : ZMod q) := ZMod.stdAddChar (a * k) * (ZMod.stdAddChar (-(j * k)) * w j)
  simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
  calc
    _ = ∑ j : ZMod q, g (a + j) := by
      apply sum_congr rfl
      intro j _
      dsimp only [g]
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, show a * k + -((a + j) * k) = -(j * k) by ring]
    _ = _ := Equiv.sum_comp (Equiv.addLeft a) g

/-- The magnitudes of the complete Fourier coefficients are independent of the starting point. -/
theorem norm_dft_translate {q : ℕ} [NeZero q] (w : ZMod q → ℂ) (a k : ZMod q) :
    ‖ZMod.dft (fun j ↦ w (a + j)) k‖ = ‖ZMod.dft w k‖ := by
  rw [dft_translate]
  simp [ZMod.stdAddChar_apply]

/-- Exact count for the first `H` offsets after a square, sieved by any positive modulus `q`. -/
theorem card_sieved_offsets_eq_fourier {q : ℕ} [NeZero q] (n H : ℕ) :
    (#{t ∈ Ioc 0 H | (n ^ 2 + t).Coprime q} : ℂ) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q,
        (ZMod.stdAddChar ((n : ZMod q) ^ 2 * k) * ZMod.dft (1 : DirichletCharacter ℂ q) k) *
          ∑ t ∈ Ioc 0 H, ZMod.stdAddChar (k * (t : ZMod q)) := by
  classical
  let w := (1 : DirichletCharacter ℂ q)
  let f (j : ZMod q) := w ((n : ZMod q) ^ 2 + j)
  have hinv (t : ℕ) : f t = (q : ℂ)⁻¹ *
      ∑ k : ZMod q, ZMod.stdAddChar (k * (t : ZMod q)) * ZMod.dft f k := by
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using
      (congrFun (ZMod.dft.symm_apply_apply f) (t : ZMod q)).symm
  have hlocal (t : ℕ) : (if (n ^ 2 + t).Coprime q then (1 : ℂ) else 0) = f t := by
    simp only [f, ← Nat.cast_pow, ← Nat.cast_add]
    split_ifs with h
    · exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 h)).symm
    · exact (MulChar.map_nonunit w (fun hu ↦ h ((ZMod.isUnit_iff_coprime _ _).1 hu))).symm
  rw [← sum_boole]
  simp_rw [hlocal, hinv]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_sum, ← dft_translate w ((n : ZMod q) ^ 2) k]
  exact sum_congr rfl fun t _ ↦ mul_comm _ _

/-- For the full primorial sieve the short Fourier sum counts exactly the primes between squares. -/
theorem card_primesBetweenSquares_eq_fourier {n : ℕ} (hn : 1 ≤ n) :
    let q := primorial n
    letI : NeZero q := ⟨primorial_ne_zero n⟩
    ((primesBetweenSquares n).card : ℂ) =
      (q : ℂ)⁻¹ * ∑ k : ZMod q,
        (ZMod.stdAddChar ((n : ZMod q) ^ 2 * k) * ZMod.dft (1 : DirichletCharacter ℂ q) k) *
          ∑ t ∈ Ioc 0 (2 * n), ZMod.stdAddChar (k * (t : ZMod q)) := by
  let q := primorial n
  let _ : NeZero q := ⟨primorial_ne_zero n⟩
  dsimp only
  rw [← card_sieved_offsets_eq_fourier (q := q) n (2 * n),
    primesBetweenSquares_eq_filter_coprime hn]
  have hs := map_add_left_Ioc 0 (2 * n) (n ^ 2)
  rw [add_zero] at hs
  rw [← hs, filter_map, card_map]
  rfl

/-- If all the prime moduli see the square of n as one of a prescribed set
of smaller squares, their product is bounded by the height of those differences. -/
theorem square_phase_product_bound (n : ℕ) (P R : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hr : ∀ r ∈ R, r < n)
    (hph : ∀ p ∈ P, ∃ r ∈ R, r ^ 2 ≡ n ^ 2 [MOD p]) :
    (∏ p ∈ P, p) ≤ (n ^ 2) ^ R.card := by
  let D := ∏ r ∈ R, (n ^ 2 - r ^ 2)
  have hD : 0 < D := prod_pos fun r h ↦ Nat.sub_pos_of_lt
    (Nat.pow_lt_pow_left (hr _ h) (by decide))
  have hdiv : (∏ p ∈ P, p) ∣ D := by
    apply Finset.prod_primes_dvd _ (fun p h ↦ (hp p h).prime)
    intro p h
    obtain ⟨r, hR, hmod⟩ := hph p h
    have hle : r ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (hr _ hR).le 2
    exact ((Nat.modEq_iff_dvd' hle).mp hmod).trans (dvd_prod_of_mem _ hR)
  calc
    _ ≤ D := Nat.le_of_dvd hD hdiv
    _ ≤ ∏ _r ∈ R, n ^ 2 := Finset.prod_le_prod (fun r _ ↦ Nat.sub_le (n ^ 2) (r ^ 2))
    _ = _ := Finset.prod_const _

private def coveredSquareRoot : ℕ :=
  1461557715673473827925045532513667281750851774166749779070

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- The finite certificate checks 298 offsets against the prime divisors up to 149.
private theorem covered_square_offsets :
    ∀ h : Fin 298, ∃ p : Fin 150,
      Nat.Prime (p : ℕ) ∧ (p : ℕ) ∣ coveredSquareRoot ^ 2 + h.val + 1 := by
  decide

set_option maxRecDepth 4096 in
/-- Arbitrarily large square starts have 298 consecutive successors all divisible by
a prime at most 149. The sieve cutoff here is independent of the square root. -/
theorem arbitrarily_large_square_starts_with_149_cover (B : ℕ) :
    ∃ u : ℕ, B < u ∧ ∀ h : ℕ, 1 ≤ h → h ≤ 298 →
      ∃ p : ℕ, p.Prime ∧ p ≤ 149 ∧ p ∣ u ^ 2 + h := by
  let k := primorial 149 * (B + 1)
  have hkle : B + 1 ≤ k := Nat.le_mul_of_pos_left _ (primorial_pos _)
  refine ⟨coveredSquareRoot + k, by omega, ?_⟩
  intro h hlo hhi
  let i : Fin 298 := ⟨h - 1, by omega⟩
  obtain ⟨p, hp, hd⟩ := covered_square_offsets i
  have hple : (p : ℕ) ≤ 149 := by have := p.isLt; omega
  have hpd : (p : ℕ) ∣ k := dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr hple) _
  have hi : i.val + 1 = h := by dsimp [i]; omega
  rw [Nat.add_assoc, hi] at hd
  refine ⟨p, hp, hple, ?_⟩
  convert dvd_add hd (dvd_mul_of_dvd_left hpd (2 * coveredSquareRoot + k)) using 1
  ring

end LegendreConjecture

/-- info: 'LegendreConjecture.card_primesBetweenSquares_eq_fourier' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.card_primesBetweenSquares_eq_fourier

/-- info: 'LegendreConjecture.arbitrarily_large_square_starts_with_149_cover' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.arbitrarily_large_square_starts_with_149_cover

/-- info: 'LegendreConjecture.square_phase_product_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.square_phase_product_bound
