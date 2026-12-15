module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! # Erdős problem 385: exceptional windows for the least-prime-factor overshoot -/

@[expose] public section

open Filter
open scoped BigOperators

namespace LegendreConjecture.Erdos385

/-- The largest reach of a composite below `n`, with zero for the empty maximum. -/
def F (n : ℕ) : ℕ :=
  ((Finset.Ioo 1 n).filter fun m => ¬ m.Prime).sup fun m => m + m.minFac

theorem lt_F_iff {a n : ℕ} :
    a < F n ↔ ∃ m, 1 < m ∧ m < n ∧ ¬ m.Prime ∧ a < m + m.minFac := by
  simp only [F, Finset.lt_sup_iff, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

theorem reach_le_F {m n : ℕ} (h₁ : 1 < m) (hm : m < n) (hc : ¬ m.Prime) :
    m + m.minFac ≤ F n :=
  Finset.le_sup (f := fun m : ℕ => m + m.minFac)
    (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h₁, hm⟩, hc⟩)

theorem monotone_F : Monotone F := by
  intro n N hn
  apply Finset.sup_mono
  exact Finset.filter_subset_filter _ (Finset.Ioo_subset_Ioo_right hn)

theorem F_le_window_cap (n : ℕ) : F n ≤ n - 1 + (n - 1).sqrt := by
  apply Finset.sup_le_iff.mpr
  intro m hm
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hm
  have hi := Finset.mem_Ioo.mp hm
  have hd := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hp : m.minFac ≤ (n - 1).sqrt := Nat.le_sqrt'.mpr (hd.trans (by omega))
  omega

theorem window_of_gain {n h : ℕ} (hg : n + h < F n) :
    ∃ m, 1 < m ∧ m < n ∧ ¬ m.Prime ∧
      n - m + h < m.minFac ∧ m.minFac ^ 2 < n := by
  obtain ⟨m, hm₁, hmn, hc, hr⟩ := lt_F_iff.mp hg
  exact ⟨m, hm₁, hmn, hc, by omega,
    (Nat.minFac_sq_le_self (by omega) hc).trans_lt hmn⟩

private theorem minFac_prime_mul {p q : ℕ} (hp : p.Prime) (hq : 1 < q)
    (hrough : p ≤ q.minFac) : (p * q).minFac = p := by
  have hpq : 1 < p * q := one_lt_mul_of_le_of_lt hp.one_lt.le hq
  have hr := Nat.minFac_prime (ne_of_gt hpq)
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _)) ?_
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact (((Nat.dvd_prime hp).mp h).resolve_left hr.ne_one).ge
  · exact hrough.trans (Nat.minFac_le_of_dvd hr.two_le h)

private theorem minFac_le_cofactor (p : ℕ) {q : ℕ} (hq : q ≠ 1) :
    (p * q).minFac ≤ q.minFac :=
  Nat.minFac_le_of_dvd (Nat.minFac_prime hq).two_le ((Nat.minFac_dvd q).mul_left p)

/-- One quotient test per prime suffices for every requested overshoot. -/
theorem gain_iff_quotient {n h : ℕ} :
    n + h < F n ↔
      ∃ p ∈ Finset.Icc 2 (n - 1).sqrt,
        p.Prime ∧ 0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac := by
  constructor
  · intro hg
    obtain ⟨m, hm₁, hmn, hc, hd, hs⟩ := window_of_gain hg
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (ne_of_gt hm₁)
    obtain ⟨q, hmq⟩ := Nat.minFac_dvd m
    change m = p * q at hmq
    have hd' : n - m + h < p := hd
    have hqp : n / p = q := Nat.div_eq_of_lt_le
      (by rw [mul_comm, ← hmq]; omega)
      (by rw [Nat.add_mul, one_mul, mul_comm q p, ← hmq]; omega)
    have hrem : n % p = n - m := by
      have he := Nat.div_add_mod n p
      rw [hqp, ← hmq] at he
      omega
    have hq₁ : q ≠ 1 := by
      intro hq
      rw [hq, mul_one] at hmq
      exact hc (hmq ▸ hp)
    have hpq : p ≤ q.minFac := by
      have h := minFac_le_cofactor p hq₁
      rwa [← hmq] at h
    refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt'.mpr ?_⟩,
      hp, by omega, by omega, ?_⟩
    · change p ^ 2 < n at hs
      omega
    · simpa only [hqp] using hpq
  · rintro ⟨p, hpI, hp, hr, hh, hrough⟩
    have hs := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hpI).2
    have hq : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by
      rw [← pow_two]
      omega)
    have hq₁ := hp.one_lt.trans_le hq
    have hm₁ : 1 < p * (n / p) := one_lt_mul_of_le_of_lt hp.one_lt.le hq₁
    have he := Nat.div_add_mod n p
    refine lt_F_iff.mpr ⟨p * (n / p), hm₁, by omega,
      Nat.not_prime_mul hp.ne_one (ne_of_gt hq₁), ?_⟩
    rw [minFac_prime_mul hp hq₁ hrough]
    omega

private theorem prime_of_rough_cofactor {p q : ℕ} (hq : 0 < q) (hr : p ≤ q.minFac)
    (hc : p * q < p ^ 3) : q.Prime := by
  by_contra hnp
  have hpq : p ^ 2 ≤ q := (Nat.pow_le_pow_left hr 2).trans (Nat.minFac_sq_le_self hq hnp)
  apply (not_le_of_gt hc)
  rw [show p ^ 3 = p * p ^ 2 by ring]
  exact Nat.mul_le_mul_left p hpq

/-- Above the cube-root cutoff the surviving quotient has to be prime. -/
theorem rough_quotient_iff_prime {n p : ℕ} (hp : p.Prime) (hs : p ^ 2 ≤ n)
    (hc : n < p ^ 3) : p ≤ (n / p).minFac ↔ (n / p).Prime := by
  have hq : p ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [pow_two] using hs)
  refine ⟨fun hr => prime_of_rough_cofactor (hp.pos.trans_le hq) hr ?_,
    fun h => by simpa only [h.minFac_eq] using hq⟩
  exact (Nat.mul_div_le n p).trans_lt hc

/-- Prime divisors of the endpoint cannot supply a strict overshoot. -/
theorem factor_dvd_endpoint_excludes {n p h : ℕ} (hp : p ∣ n) :
    ¬ (0 < n % p ∧ h + n % p < p ∧ p ≤ (n / p).minFac) := by
  simp [Nat.mod_eq_zero_of_dvd hp]

theorem baseline {n : ℕ} (hn : 6 ≤ n) : n ≤ F n := by
  let m := n - (2 - n % 2)
  have hnr := Nat.mod_lt n (by decide : 0 < 2)
  have hm : m % 2 = 0 := by dsimp [m]; omega
  have hm₂ : 2 < m := by dsimp [m]; omega
  have hd : 2 ∣ m := Nat.dvd_of_mod_eq_zero hm
  have hc : ¬ m.Prime := fun hp => by
    have := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide)
    omega
  have hmin : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hr := reach_le_F (by omega : 1 < m) (by dsimp [m]; omega : m < n) hc
  have hdistance : n ≤ m + 2 := by dsimp [m]; omega
  omega

theorem exception_shape {n : ℕ} (hn : 6 ≤ n) (he : F n ≤ n) :
    F n = n ∧ 2 ∣ n ∧ (n - 1).Prime := by
  have hpred : (n - 1).Prime := by
    by_contra hnp
    have hmin : 2 ≤ (n - 1).minFac := (Nat.minFac_prime (by omega)).two_le
    have hr := reach_le_F (by omega : 1 < n - 1) (by omega : n - 1 < n) hnp
    omega
  have hod := hpred.eq_two_or_odd.resolve_left (by omega)
  exact ⟨le_antisymm he (baseline hn), Nat.dvd_of_mod_eq_zero (by omega), hpred⟩

theorem primorial_obstructs_window {B n m : ℕ} (hdvd : primorial B ∣ n)
    (hpred : (n - 1).Prime) (hm : n - B ≤ m) (hmn : m < n)
    (hm₁ : 1 < m) (hc : ¬ m.Prime) : m + m.minFac ≤ n := by
  let d := n - m
  have hd : 1 < d := by
    by_contra! hd
    have heq : m = n - 1 := by dsimp [d] at hd; omega
    exact hc (heq.symm ▸ hpred)
  have hdB : d ≤ B := by dsimp [d]; omega
  have hp := Nat.minFac_prime (ne_of_gt hd)
  have hpd := Nat.minFac_dvd d
  have hple := Nat.minFac_le (by omega : 0 < d)
  have hpn := (hp.dvd_primorial_iff.mpr (hple.trans hdB)).trans hdvd
  have hpm := Nat.dvd_sub hpn hpd
  have hmn' : n - d = m := by dsimp [d]; omega
  rw [hmn'] at hpm
  have hf := Nat.minFac_le_of_dvd hp.two_le hpm
  have hsum : m + d = n := by dsimp [d]; omega
  exact (Nat.add_le_add_left (hf.trans hple) m).trans_eq hsum

/-- Any fixed-width search misses a strict witness at arbitrarily large endpoints. -/
theorem arbitrarily_large_truncated_exceptions (B N : ℕ) :
    ∃ n > N, primorial B ∣ n ∧ (n - 1).Prime ∧
      ∀ m, n - B ≤ m → m < n → 1 < m → ¬ m.Prime → m + m.minFac ≤ n := by
  have hM : primorial B - 1 + 1 = primorial B := by have := primorial_pos B; omega
  have hc : (primorial B - 1).Coprime (primorial B) := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (primorial B - 1))
    rwa [hM] at h
  obtain ⟨p, hpN, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (primorial_ne_zero B) hc
  have h := hmod.add_right 1
  rw [hM] at h
  have hd := Nat.modEq_zero_iff_dvd.mp
    (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (primorial B))))
  refine ⟨p + 1, by omega, hd, by simpa using hp, ?_⟩
  intro m hm hmn hm₁ hcomp
  exact primorial_obstructs_window hd (by simpa using hp) hm hmn hm₁ hcomp

theorem gain_of_semiprime {n h p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hm : p * q < n) (hr : n + h < p * q + p) : n + h < F n := by
  have hm₁ : 1 < p * q := one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt
  refine lt_F_iff.mpr ⟨_, hm₁, hm, Nat.not_prime_mul hp.ne_one hq.ne_one, ?_⟩
  rw [minFac_prime_mul hp hq.one_lt (by simpa only [hq.minFac_eq] using hpq)]
  exact hr

/-- A deficient endpoint forces a full block of weaker deficiencies immediately to its left. -/
theorem left_exception_block {n h L : ℕ} (he : F n ≤ n + h) {m : ℕ}
    (hm : m ∈ Finset.Icc (n - L) n) : F m ≤ m + (h + L) := by
  have h := Finset.mem_Icc.mp hm
  have hF := monotone_F h.2
  omega

theorem local_exception_card {n h L : ℕ} (hL : L ≤ n) (he : F n ≤ n + h) :
    (((Finset.Icc (n - L) n).filter fun m => F m ≤ m + (h + L)).card) = L + 1 := by
  rw [Finset.filter_eq_self.mpr (fun _ hm => left_exception_block he hm)]
  rw [Nat.card_Icc]
  omega

/-- The exact two questions in the original problem. -/
def EventuallyPositive : Prop := ∀ᶠ n : ℕ in atTop, n < F n

def OvershootDiverges : Prop := Tendsto (fun n : ℕ => F n - n) atTop atTop

theorem overshootDiverges_iff :
    OvershootDiverges ↔ ∀ h : ℕ, ∀ᶠ n : ℕ in atTop, n + h < F n := by
  rw [OvershootDiverges, tendsto_atTop]
  constructor
  · intro hd h
    filter_upwards [hd (h + 1)] with n hn
    omega
  · intro hd h
    filter_upwards [hd h] with n hn
    omega

theorem eventuallyPositive_of_overshootDiverges (h : OvershootDiverges) :
    EventuallyPositive := by
  simpa [EventuallyPositive] using overshootDiverges_iff.mp h 0

/-- Counts low reaches in a dyadic block, including both endpoints. -/
def dyadicExceptions (X h : ℕ) : Finset ℕ :=
  (Finset.Icc X (2 * X)).filter fun n => F n ≤ n + h

theorem dyadic_exception_card {X n h L : ℕ} (hleft : X + L ≤ n) (hright : n ≤ 2 * X)
    (he : F n ≤ n + h) : L + 1 ≤ (dyadicExceptions X (h + L)).card := by
  rw [← local_exception_card (by omega : L ≤ n) he]
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hm, hF⟩ := Finset.mem_filter.mp hm
  have hr := Finset.mem_Icc.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hF⟩

/-- A count at a fixed fraction of the square-root margin would settle both questions. -/
theorem overshootDiverges_of_dyadic_exception_count
    (hc : ∀ᶠ X : ℕ in atTop, (dyadicExceptions X (X.sqrt / 4)).card ≤ X.sqrt / 8) :
    OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro h
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hc
  refine eventually_atTop.mpr ⟨2 * max X₀ ((8 * h + 8) ^ 2), fun n hn => ?_⟩
  let X := (n + 1) / 2
  let L := X.sqrt / 8
  have hX : X₀ ≤ X := by
    have := le_max_left X₀ ((8 * h + 8) ^ 2)
    dsimp [X]
    omega
  have hX₂ : (8 * h + 8) ^ 2 ≤ X := by
    have := le_max_right X₀ ((8 * h + 8) ^ 2)
    dsimp [X]
    omega
  have hXbig : 2 ≤ X := by
    have hsmall : 2 ^ 2 ≤ (8 * h + 8) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hsmall := Nat.le_sqrt'.mpr hX₂
  have hlen : h + L ≤ X.sqrt / 4 := by dsimp [L]; omega
  have hleft : X + L ≤ n := by
    have := Nat.sqrt_le_self X
    change X + X.sqrt / 8 ≤ n
    have hcover : n ≤ 2 * X ∧ 2 * X ≤ n + 1 := by dsimp [X]; omega
    omega
  have hright : n ≤ 2 * X := by dsimp [X]; omega
  by_contra! he
  have hcard := dyadic_exception_card hleft hright he
  have hsub : dyadicExceptions X (h + L) ⊆ dyadicExceptions X (X.sqrt / 4) := by
    intro m hm
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hm, by omega⟩
  exact (Nat.not_succ_le_self L) (hcard.trans ((Finset.card_le_card hsub).trans (hX₀ X hX)))

/-- Composite witnesses in the last `H` positions with enough room for a strict margin `H`. -/
def roughWindowCount (n H : ℕ) : ℕ :=
  ((Finset.Ico (n - H) n).filter fun m => 1 < m ∧ ¬ m.Prime ∧ 2 * H < m.minFac).card

theorem roughWindowCount_eq_zero_of_exception {n H : ℕ} (he : F n ≤ n + H) :
    roughWindowCount n H = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hm, hm₁, hc, hp⟩ := Finset.mem_filter.mp hm
  have hr := Finset.mem_Ico.mp hm
  have hreach := reach_le_F hm₁ hr.2 hc
  omega

/-- Every exceptional endpoint contributes the full deficit at any reference count `A`. -/
theorem dyadic_exception_deficit_cost (X H A k : ℕ) :
    (dyadicExceptions X H).card * A ^ k ≤
      ∑ n ∈ Finset.Icc X (2 * X), (A - roughWindowCount n H) ^ k := by
  classical
  calc
    (dyadicExceptions X H).card * A ^ k =
        ∑ _n ∈ dyadicExceptions X H, A ^ k := by simp
    _ = ∑ n ∈ dyadicExceptions X H, (A - roughWindowCount n H) ^ k := by
      apply Finset.sum_congr rfl
      intro n hn
      have he := (Finset.mem_filter.mp hn).2
      simp [roughWindowCount_eq_zero_of_exception he]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by simp)

/-- A fourth-moment bound on actual short-window deficits would settle both questions. -/
theorem overshootDiverges_of_fourth_deficit (A : ℕ → ℕ)
    (hb : ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Finset.Icc X (2 * X), (A X - roughWindowCount n (X.sqrt / 4)) ^ 4) <
        (X.sqrt / 8 + 1) * A X ^ 4) : OvershootDiverges := by
  apply overshootDiverges_of_dyadic_exception_count
  filter_upwards [hb] with X hX
  exact Nat.lt_succ_iff.mp
    (Nat.lt_of_mul_lt_mul_right ((dyadic_exception_deficit_cost X _ _ 4).trans_lt hX))

/-- A Goldbach representation of `2 * t` whose squared deviation lies in `(u, u+w]`. -/
def GoldbachBand (t u w : ℕ) : Prop :=
  ∃ d, u < d ^ 2 ∧ d ^ 2 ≤ u + w ∧ (t - d).Prime ∧ (t + d).Prime

private theorem diagonal_product_add_sq {t d : ℕ} (hd : d ≤ t) :
    (t - d) * (t + d) + d ^ 2 = t ^ 2 := by
  zify [hd]
  ring

/-- The exact Goldbach coordinates of every witness above a cube-root cutoff. -/
theorem large_witness_iff_diagonals {n h b : ℕ} (hb : 3 ≤ b) (hcube : n ≤ b ^ 3) :
    (∃ m, 1 < m ∧ m < n ∧ ¬ m.Prime ∧ b ≤ m.minFac ∧ n + h < m + m.minFac) ↔
    ∃ t d : ℕ, b ≤ t - d ∧ (t - d).Prime ∧ (t + d).Prime ∧
      t ^ 2 < n + d ^ 2 ∧ n + h + d + d ^ 2 < t ^ 2 + t := by
  constructor
  · rintro ⟨m, hm₁, hmn, hcomp, hbm, hr⟩
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (ne_of_gt hm₁)
    obtain ⟨q, hmq⟩ := Nat.minFac_dvd m
    change m = p * q at hmq
    change b ≤ p at hbm
    change n + h < m + p at hr
    have hq₁ : 1 < q := by
      by_contra! h
      interval_cases q
      · simp at hmq
        omega
      · rw [mul_one] at hmq
        exact hcomp (hmq ▸ hp)
    have hrough : p ≤ q.minFac := by
      have h := minFac_le_cofactor p (ne_of_gt hq₁)
      rwa [← hmq] at h
    have hpq : p ≤ q := hrough.trans (Nat.minFac_le (by omega))
    have hq : q.Prime := prime_of_rough_cofactor (by omega) hrough
      (by rw [← hmq]; exact hmn.trans_le (hcube.trans (Nat.pow_le_pow_left hbm 3)))
    have hop := hp.eq_two_or_odd.resolve_left (by omega)
    have hoq := hq.eq_two_or_odd.resolve_left (by omega)
    let t := (p + q) / 2
    let d := (q - p) / 2
    have htd : d ≤ t := by dsimp [t, d]; omega
    have hleft : t - d = p := by dsimp [t, d]; omega
    have hright : t + d = q := by dsimp [t, d]; omega
    have he := diagonal_product_add_sq htd
    rw [hleft, hright, ← hmq] at he
    exact ⟨t, d, hleft.symm ▸ hbm, hleft.symm ▸ hp, hright.symm ▸ hq, by omega, by omega⟩
  · rintro ⟨t, d, hd, hp, hq, hbelow, hreach⟩
    have hdt : d ≤ t := by omega
    have he := diagonal_product_add_sq hdt
    have hm := minFac_prime_mul hp hq.one_lt (by rw [hq.minFac_eq]; omega)
    exact ⟨_, one_lt_mul_of_le_of_lt hp.one_lt.le hq.one_lt, by omega,
      Nat.not_prime_mul hp.ne_one hq.ne_one, hm.symm ▸ hd, by omega⟩

/-- At any center, a Goldbach pair in this band supplies an overshoot at the given endpoint. -/
theorem gain_of_goldbach_band {n t w D h : ℕ} (hn : n ≤ t ^ 2)
    (hwidth : t ^ 2 - n + w ≤ D ^ 2) (hreach : D + w + h < t)
    (hb : GoldbachBand t (t ^ 2 - n) w) : n + h < F n := by
  obtain ⟨d, hlo, hhi, hp, hq⟩ := hb
  have hd : d ≤ D := by
    have hd := Nat.le_sqrt'.mpr (hhi.trans hwidth)
    simpa only [Nat.sqrt_eq'] using hd
  have hdt : d ≤ t := by omega
  have he := diagonal_product_add_sq hdt
  exact gain_of_semiprime hp hq (by omega) (by omega) (by omega)

/-- The three bands used to cover the square interval below `t²`. -/
def ThreeGoldbachBands (t : ℕ) : Prop :=
  ∀ j < 3, GoldbachBand t ((j + 1) * ((2 * t + 2) / 3)) (t / 16)

/-- One exceptional endpoint rules out an entire specified Goldbach band for its square cell. -/
theorem forbidden_band_of_cell_exception {t n : ℕ} (ht : 1024 ≤ t)
    (hlo : (t - 1) ^ 2 ≤ n) (hhi : n < t ^ 2) (he : F n ≤ n + 2 * (t / 16)) :
    ∃ j < 3, ¬ GoldbachBand t ((j + 1) * ((2 * t + 2) / 3)) (t / 16) := by
  let L := (2 * t + 2) / 3
  let w := t / 16
  let u := t ^ 2 - n
  let j := u / L
  have hcell : (t - 1) ^ 2 + 2 * t = t ^ 2 + 1 := by
    zify [show 1 ≤ t by omega]
    ring
  have hu : u < 3 * L := by dsimp [u, L]; omega
  have hL : 0 < L := by dsimp [L]; omega
  have hjlo : j * L ≤ u := Nat.div_mul_le_self _ _
  have hjhi : u < (j + 1) * L := by
    have hmod := Nat.mod_lt u hL
    have hdiv : j * L + u % L = u := by rw [mul_comm]; exact Nat.div_add_mod _ _
    rw [Nat.add_mul, one_mul]
    omega
  have hj : j < 3 := by
    by_contra! h
    exact (not_le_of_gt hu) ((Nat.mul_le_mul_right L h).trans hjlo)
  refine ⟨j, hj, fun hb => ?_⟩
  obtain ⟨d, hdlo, hdhi, hp, hq⟩ := hb
  change d ^ 2 ≤ (j + 1) * L + w at hdhi
  have hbnd : (j + 1) * L ≤ 3 * L := Nat.mul_le_mul_right L (by omega)
  have hw : 64 ≤ w := by dsimp [w]; omega
  have hsq : 3 * L + w ≤ w ^ 2 := calc
    3 * L + w ≤ 34 * w := by dsimp [L, w] at *; omega
    _ ≤ w ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right w (by omega)
  have hd : d ≤ w := by
    have h := Nat.le_sqrt'.mpr (show d ^ 2 ≤ w ^ 2 by omega)
    simpa only [Nat.sqrt_eq'] using h
  have hfar : L + 4 * w < t := by dsimp [L, w]; omega
  have huv : (j + 1) * L ≤ u + L := by rw [Nat.add_mul, one_mul]; omega
  have hult : u < d ^ 2 := hjhi.trans hdlo
  have heq := diagonal_product_add_sq (show d ≤ t by omega)
  change t ^ 2 - n < d ^ 2 at hult
  change (j + 1) * L ≤ (t ^ 2 - n) + L at huv
  change F n ≤ n + 2 * w at he
  exact (not_lt_of_ge he) (gain_of_semiprime hp hq (by omega) (by omega) (by omega))

theorem gain_of_three_goldbach_bands {t n : ℕ} (ht : 1024 ≤ t)
    (hlo : (t - 1) ^ 2 ≤ n) (hhi : n < t ^ 2) (hb : ThreeGoldbachBands t) :
    n + 2 * (t / 16) < F n := by
  by_contra! he
  obtain ⟨j, hj, h⟩ := forbidden_band_of_cell_exception ht hlo hhi he
  exact h (hb j hj)

/-- Two products with least prime factors at most `t` cannot cover a whole square cell. -/
theorem two_reach_intervals_do_not_cover_cell {t a b : ℕ} (ht : 0 < t) :
    ¬ Finset.Ico ((t - 1) ^ 2) (t ^ 2) ⊆
      Finset.Ioo a (a + t) ∪ Finset.Ioo b (b + t) := by
  intro hs
  have hc := (Finset.card_le_card hs).trans
    (Finset.card_union_le (Finset.Ioo a (a + t)) (Finset.Ioo b (b + t)))
  rw [Nat.card_Ico, Nat.card_Ioo, Nat.card_Ioo] at hc
  have hcell : (t - 1) ^ 2 + 2 * t = t ^ 2 + 1 := by
    zify [show 1 ≤ t by omega]
    ring
  omega

theorem overshootDiverges_of_eventually_three_bands
    (hb : ∀ᶠ t : ℕ in atTop, ThreeGoldbachBands t) : OvershootDiverges := by
  rw [overshootDiverges_iff]
  intro h
  obtain ⟨T, hT⟩ := eventually_atTop.mp hb
  let U := max T (max 1024 (16 * h))
  refine eventually_atTop.mpr ⟨U ^ 2, fun n hn => ?_⟩
  let t := n.sqrt + 1
  have hU : U ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hlarge : max T (max 1024 (16 * h)) ≤ t := by dsimp [t, U] at *; omega
  have hlo : (t - 1) ^ 2 ≤ n := by simpa [t] using Nat.sqrt_le' n
  have hhi : n < t ^ 2 := by simpa [t, pow_two] using Nat.lt_succ_sqrt n
  have hg := gain_of_three_goldbach_bands (by omega : 1024 ≤ t) hlo hhi (hT t (by omega))
  omega

end LegendreConjecture.Erdos385
