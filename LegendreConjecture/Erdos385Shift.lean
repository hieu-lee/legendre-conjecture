module

public import LegendreConjecture.Erdos385Exceptions
public import LegendreConjecture.Erdos385Obstruction
public import LegendreConjecture.Erdos385Tensor

/-! # Exact first witness at a shifted even endpoint -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter

/-- Every prime divisor of the first unprotected predecessor exceeds the
missing prime by at least two. This also holds if the predecessor is prime. -/
theorem first_missing_minFac_gap {Y p : ℕ} (he : 2 ∣ Y) (hp : FirstMissingPrime Y p)
    (hsize : p + 1 < Y) : p + 2 ≤ (Y - p).minFac := by
  let r := (Y - p).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ Y - p := Nat.minFac_dvd _
  have hpo := hp.1.eq_two_or_odd.resolve_left (fun h => hp.2.1 (h.symm ▸ he))
  have hpr : p < r := by
    by_contra! hle
    rcases hle.eq_or_lt with h | h
    · rw [h] at hd
      exact hp.2.1 (by simpa [Nat.sub_add_cancel (by omega : p ≤ Y)]
        using Nat.dvd_add hd (dvd_refl p))
    · have hd' := Nat.dvd_sub (hp.2.2 r h hr) hd
      rw [show Y - (Y - p) = p by omega] at hd'
      exact h.ne (((Nat.dvd_prime hp.1).mp hd').resolve_left hr.ne_one)
  have hro := hr.eq_two_or_odd.resolve_left (by have := hp.1.two_le; omega)
  change p + 2 ≤ r
  omega

/-- For any shift `0 < k < p` to an even endpoint, inspect the first
`p - k` predecessors at either margin `k` or `k + 1`. Only the last
predecessor can work, and it works precisely when composite. -/
theorem shifted_first_window_iff {n k p B h : ℕ} (hk : 0 < k) (hkp : k < p)
    (he : 2 ∣ n + k) (hp : FirstMissingPrime (n + k) p) (hsize : p + 1 < n + k)
    (hB : B ≤ p - k) (hlo : k ≤ h) (hhi : h ≤ k + 1) :
    (∃ m : ℕ, n - B ≤ m ∧ m < n ∧ 1 < m ∧ ¬ m.Prime ∧ n + h < m + m.minFac) ↔
      B = p - k ∧ ¬ (n + k - p).Prime := by
  constructor
  · rintro ⟨m, hmb, hmn, _, hc, hw⟩
    have hm : m = n + k - p := by
      by_contra hne
      have hd : primorial ((p - 1 - k) + k) ∣ n + k := by
        rw [Nat.sub_add_cancel (by omega : k ≤ p - 1)]
        exact primorial_dvd_of_first_missing (by omega) hp
      have := shifted_primorial_obstructs hk hd (by omega : n - (p - 1 - k) ≤ m) hmn
      omega
    exact ⟨by omega, hm ▸ hc⟩
  · rintro ⟨hB', hc⟩
    have := first_missing_minFac_gap he hp hsize
    exact ⟨n + k - p, by omega, by omega, by omega, hc, by omega⟩

/-- Pointwise lower bound for the tensor count whenever the first missing
prime at the shifted endpoint leaves a composite. -/
theorem tensorCount_pos_of_shift {n k p : ℕ} (hk : 0 < k) (hkp : k < p)
    (he : 2 ∣ n + k) (hp : FirstMissingPrime (n + k) p) (hsize : p + 1 < n + k)
    (hc : ¬ (n + k - p).Prime) : 0 < tensorCount n (k + 1) := by
  obtain ⟨m, _, hmn, hm, hcomp, hw⟩ :=
    (shifted_first_window_iff hk hkp he hp hsize le_rfl (Nat.le_succ k) le_rfl).mpr ⟨rfl, hc⟩
  exact gain_iff_tensorCount_pos.mp (lt_F_iff.mpr ⟨m, hm, hmn, hcomp, hw⟩)

/-- At either parity, a failure at the indicated margin forces a prime
among the preceding `(1 + ε) log (n + k)` integers, at a specified offset. -/
theorem eventually_shift_prime_of_failure {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ 2 → 2 ∣ n + k → F n ≤ n + k + 1 →
      ∃ p : ℕ, FirstMissingPrime (n + k) p ∧ k < p ∧ (n + k - p).Prime ∧
        (↑(p - k : ℕ) : ℝ) ≤ (1 + ε) * Real.log (n + k : ℕ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_first_missing_log_bound hε)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 8] with n hn hn8 k hk hk₂ he hf
  obtain ⟨p, hp, hsize⟩ := exists_first_missing_lt_half (by omega : 8 ≤ n + k) he
  have hne : p ≠ 2 := fun h => hp.2.1 (h.symm ▸ he)
  have hkp : k < p := by have := hp.1.two_le; omega
  refine ⟨p, hp, hkp, ?_, (Nat.cast_le.mpr (show p - k ≤ p - 1 by omega)).trans
    (hN _ (by omega : N ≤ n + k) p hp)⟩
  by_contra hc
  have := gain_iff_tensorCount_pos.mpr
    (tensorCount_pos_of_shift hk hkp he hp (by omega) hc)
  omega

end LegendreConjecture.Erdos385
