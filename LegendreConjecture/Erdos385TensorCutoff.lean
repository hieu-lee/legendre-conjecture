module

public import LegendreConjecture.Erdos385Tensor
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring

/-! # Sharp exponent for two divisor coordinates with a bounded quotient -/

@[expose] public section

namespace LegendreConjecture.Erdos385

/-- The two parity classes of the subset cube on three primes. The prime
`u` keeps the empty and singleton products above the distinguished prime. -/
def cubeDifference (r s t u : ℕ) (f : ℕ → ℤ) : ℤ :=
  (f u + f (r * s) + f (r * t) + f (s * t)) -
    (f (r * u) + f (s * u) + f (t * u) + f (r * s * t))

private theorem misses_one {x a b r s t : ℕ}
    (ha : 0 < a) (ha' : a ≤ x ^ 2) (hb : 0 < b) (hb' : b ≤ x ^ 2)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hxr : x < r) (hrs : r < s) (hst : s < t) :
    (a * b).Coprime r ∨ (a * b).Coprime s ∨ (a * b).Coprime t := by
  have hpair : ∀ {d i j : ℕ}, 0 < d → d ≤ x ^ 2 → i.Prime → j.Prime →
      x < i → i < j → i ∣ d → j ∣ d → False := by
    intro d i j hd hd' hi hj hxi hij hid hjd
    have h := ((Nat.coprime_primes hi hj).mpr hij.ne).mul_dvd_of_dvd_of_dvd hid hjd
    rw [pow_two] at hd'
    exact (Nat.mul_lt_mul_of_lt_of_lt hxi (hxi.trans hij)).not_ge
      ((Nat.le_of_dvd hd h).trans hd')
  rw [Nat.coprime_comm, hr.coprime_iff_not_dvd, Nat.coprime_comm,
    hs.coprime_iff_not_dvd, Nat.coprime_comm, ht.coprime_iff_not_dvd]
  by_contra! h
  rcases hr.dvd_mul.mp h.1 with hra | hrb
  · have hsb := (hs.dvd_mul.mp h.2.1).resolve_left (hpair ha ha' hr hs hxr hrs hra)
    have htb := (ht.dvd_mul.mp h.2.2).resolve_left (hpair ha ha' hr ht hxr (hrs.trans hst) hra)
    exact hpair hb hb' hs ht (hxr.trans hrs) hst hsb htb
  · have hsa := (hs.dvd_mul.mp h.2.1).resolve_right (hpair hb hb' hr hs hxr hrs hrb)
    have hta := (ht.dvd_mul.mp h.2.2).resolve_right (hpair hb hb' hr ht hxr (hrs.trans hst) hrb)
    exact hpair ha ha' hs ht (hxr.trans hrs) hst hsa hta

private theorem cube_entry_zero {x p r s t u : ℕ} (hp : 1 < p)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hu : u.Prime)
    (hxr : x < r) (hrs : r < s) (hst : s < t) (hxu : x ^ 2 < u)
    (a : ℕ) (ha : a ≤ x ^ 2) (b : ℕ) (hb : b ≤ x ^ 2) :
    cubeDifference r s t u (fun q => quotientTensor (p * q + 1) 0 p a b) = 0 := by
  have hq : ∀ q, quotientTensor (p * q + 1) 0 p a b = if a * b ∣ q then 1 else 0 := by
    intro q
    simp [quotientTensor, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hp,
      Nat.mod_eq_of_lt hp, hp]
  simp only [cubeDifference, hq]
  by_cases h : a * b = 0
  · simp [h, hr.ne_zero, hs.ne_zero, ht.ne_zero, hu.ne_zero]
  have ha0 := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
  have hb0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
  have hcu : (a * b).Coprime u := by
    rw [Nat.coprime_comm, hu.coprime_iff_not_dvd, hu.dvd_mul]
    exact fun h => h.elim (fun d => hxu.not_ge ((Nat.le_of_dvd ha0 d).trans ha))
      (fun d => hxu.not_ge ((Nat.le_of_dvd hb0 d).trans hb))
  have hunit : a * b ∣ u ↔ a * b ∣ 1 := by simpa using hcu.dvd_mul_right (m := 1)
  simp only [hunit, hcu.dvd_mul_right]
  rcases misses_one ha0 ha hb0 hb hr hs ht hxr hrs hst with hc | hc | hc
  · simp only [mul_assoc r s t, hc.dvd_mul_left,
      show a * b ∣ r ↔ a * b ∣ 1 by simpa using hc.dvd_mul_right (m := 1)]
    ring
  · simp only [show r * s * t = s * (r * t) by ring, hc.dvd_mul_right, hc.dvd_mul_left,
      show a * b ∣ s ↔ a * b ∣ 1 by simpa using hc.dvd_mul_right (m := 1)]
    ring
  · simp only [hc.dvd_mul_right,
      show a * b ∣ t ↔ a * b ∣ 1 by simpa using hc.dvd_mul_right (m := 1)]
    ring

private theorem cube_response {p r s t u : ℕ} (hr : r.Prime) (hs : s.Prime)
    (ht : t.Prime) (hu : u.Prime) (hrp : r < p) (hsp : s < p)
    (htp : t < p) (hpu : p ≤ u) :
    cubeDifference r s t u (fun q => if p ≤ q.minFac then 1 else 0) = 1 := by
  have miss : ∀ {i j : ℕ}, i.Prime → i < p → ¬p ≤ (i * j).minFac := by
    intro i j hi hip hle
    exact hip.not_ge (hle.trans (Nat.minFac_le_of_dvd hi.two_le (dvd_mul_right _ _)))
  simp [cubeDifference, hu.minFac_eq, hpu, mul_assoc r s t,
    miss hr hrp, miss hs hsp, miss ht htp]

/-- The quotients in the two four-term sums defining `cubeDifference`. -/
def cubeQuotients (r s t u : ℕ) : Finset ℕ :=
  {u, r * s, r * t, s * t, r * u, s * u, t * u, r * s * t}

private theorem cube_sizes {x p r s t u : ℕ} (hx : 16 ≤ x) (hp : p ≤ 16 * x)
    (hxr : x < r) (hrs : r < s) (hst : s < t) (ht : t ≤ 8 * x)
    (hxu : x ^ 2 < u) (hu : u ≤ 2 * x ^ 2) :
    ∀ q ∈ cubeQuotients r s t u, p ≤ q ∧ q ≤ (8 * x) ^ 3 := by
  have hpx : p ≤ x ^ 2 := hp.trans (by rw [pow_two]; exact Nat.mul_le_mul_right x hx)
  have hx' : 1 ≤ 8 * x := by omega
  have hsq : 2 * x ^ 2 ≤ (8 * x) ^ 2 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (by decide)
  have hcube : (8 * x) ^ 2 ≤ (8 * x) ^ 3 := Nat.pow_le_pow_right hx' (by decide)
  have hpair : ∀ {i j : ℕ}, x ≤ i → i ≤ 8 * x → x ≤ j → j ≤ 8 * x →
      p ≤ i * j ∧ i * j ≤ (8 * x) ^ 2 := by
    intro i j hi hi' hj hj'
    rw [pow_two] at hpx ⊢
    exact ⟨hpx.trans (Nat.mul_le_mul hi hj), Nat.mul_le_mul hi' hj'⟩
  have hru : ∀ {i : ℕ}, 1 ≤ i → i ≤ 8 * x → p ≤ i * u ∧ i * u ≤ (8 * x) ^ 3 := by
    intro i hi hi'
    rw [show (8 * x) ^ 3 = 8 * x * (8 * x) ^ 2 by ring]
    exact ⟨(hpx.trans hxu.le).trans (Nat.le_mul_of_pos_left u hi),
      Nat.mul_le_mul hi' (hu.trans hsq)⟩
  have hrs' := hpair (i := r) (j := s) (by omega) (by omega) (by omega) (by omega)
  have hrt' := hpair (i := r) (j := t) (by omega) (by omega) (by omega) ht
  have hst' := hpair (i := s) (j := t) (by omega) (by omega) (by omega) ht
  intro q hq
  simp only [cubeQuotients, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hpx.trans hxu.le, hu.trans (hsq.trans hcube)⟩
  · exact ⟨hrs'.1, hrs'.2.trans hcube⟩
  · exact ⟨hrt'.1, hrt'.2.trans hcube⟩
  · exact ⟨hst'.1, hst'.2.trans hcube⟩
  · exact hru (by omega) (by omega)
  · exact hru (by omega) (by omega)
  · exact hru (by omega) ht
  · rw [pow_succ]
    exact ⟨hrs'.1.trans (Nat.le_mul_of_pos_right _ (by omega)), Nat.mul_le_mul hrs'.2 ht⟩

/-- Uniformly over quotients up to `(8x)³`, the exponent two in the coordinate
cutoff is necessary for additive measurements. The two collections have
identical sums at every entry up to `x²`, but differ by one successful test
at the same distinguished prime. Each entry comes from a genuine endpoint. -/
theorem quotientTensor_cutoff_collision (x : ℕ) (hx : 16 ≤ x) :
    ∃ p r s t u : ℕ, p.Prime ∧ 8 * x < p ∧ p ≤ 16 * x ∧
      (∀ q ∈ cubeQuotients r s t u, p ≤ q ∧ q ≤ (8 * x) ^ 3) ∧
      (∀ a ≤ x ^ 2, ∀ b ≤ x ^ 2,
        cubeDifference r s t u (fun q => quotientTensor (p * q + 1) 0 p a b) = 0) ∧
      cubeDifference r s t u (fun q => if p ≤ q.minFac then 1 else 0) = 1 := by
  obtain ⟨r, hr, hxr, hr'⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  obtain ⟨s, hs, hxs, hs'⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * x) (by omega)
  obtain ⟨t, ht, hxt, ht'⟩ := Nat.exists_prime_lt_and_le_two_mul (4 * x) (by omega)
  obtain ⟨p, hp, hxp, hp'⟩ := Nat.exists_prime_lt_and_le_two_mul (8 * x) (by omega)
  obtain ⟨u, hu, hxu, hu'⟩ := Nat.exists_prime_lt_and_le_two_mul (x ^ 2) (by
    exact pow_ne_zero _ (by omega))
  have hpx : 16 * x ≤ x ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right x hx
  refine ⟨p, r, s, t, u, hp, hxp, by omega, ?_, ?_, ?_⟩
  · exact cube_sizes hx (by omega) hxr (by omega) (by omega) (by omega) hxu hu'
  · exact cube_entry_zero hp.one_lt hr hs ht hu hxr (by omega) (by omega) hxu
  · exact cube_response hr hs ht hu (by omega) (by omega) (by omega) (by omega)

end LegendreConjecture.Erdos385
