module

public import LegendreConjecture.Erdos385
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-! # The first prime missing from an exceptional endpoint -/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter

/-- All smaller primes divide the endpoint, and this prime does not. -/
def FirstMissingPrime (n p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ n ∧ ∀ q < p, q.Prime → q ∣ n

private theorem prime_offset_parent {n q : ℕ} (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hsmall : q + 1 < n) (hreach : (n - q) + (n - q).minFac ≤ n) :
    let r := (n - q).minFac
    r.Prime ∧ r < q ∧ ¬ r ∣ n ∧ r ∣ n - q := by
  let r := (n - q).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ n - q := Nat.minFac_dvd _
  have hsum : n - q + q = n := by omega
  have hrq : r ≤ q := by change n - q + r ≤ n at hreach; omega
  have hrne : r ≠ q := by
    intro he
    rw [he] at hrd
    exact hqn (hsum ▸ Nat.dvd_add hrd (dvd_refl q))
  have hrn : ¬ r ∣ n := by
    intro hn
    have hd := Nat.dvd_sub hn hrd
    have he : n - (n - q) = q := by omega
    rw [he] at hd
    exact hrne (((Nat.dvd_prime hq).mp hd).resolve_left hr.ne_one)
  exact ⟨hr, lt_of_le_of_ne hrq hrne, hrn, hrd⟩

theorem prime_at_first_missing_of_local_failure {n p : ℕ} (hp : FirstMissingPrime n p)
    (hsmall : p + 1 < n)
    (he : ∀ m, n - p ≤ m → m < n → 1 < m → ¬ m.Prime → m + m.minFac ≤ n) :
    (n - p).Prime := by
  by_contra hc
  have hreach := he (n - p) le_rfl (by have := hp.1.pos; omega) (by omega) hc
  obtain ⟨hr, hrp, hrn, _⟩ := prime_offset_parent hp.1 hp.2.1 hsmall hreach
  exact hrn (hp.2.2 _ hrp hr)

/-- At the first missing prime the truncated problem is exactly a simultaneous primality test. -/
theorem first_missing_window_iff {n p : ℕ} (hp : FirstMissingPrime n p) (hsmall : p + 1 < n) :
    (∀ m, n - p ≤ m → m < n → 1 < m → ¬ m.Prime → m + m.minFac ≤ n) ↔
      (n - 1).Prime ∧ (n - p).Prime := by
  constructor
  · intro he
    refine ⟨?_, prime_at_first_missing_of_local_failure hp hsmall he⟩
    by_contra hc
    have hreach := he (n - 1) (by have := hp.1.pos; omega) (by omega) (by
      have := hp.1.two_le
      omega) hc
    have hmin := (Nat.minFac_prime (n := n - 1) (by have := hp.1.two_le; omega)).two_le
    omega
  · rintro ⟨hone, hlast⟩ m hmp hmn hm₁ hc
    let d := n - m
    have hd₁ : 1 < d := by
      by_contra! hd
      have h : m = n - 1 := by dsimp [d] at hd; omega
      exact hc (h.symm ▸ hone)
    have hdp : d < p := by
      by_contra! hd
      have h : m = n - p := by dsimp [d] at hd; omega
      exact hc (h.symm ▸ hlast)
    have hs : d.minFac ≤ d := Nat.minFac_le (by omega)
    have hpn := hp.2.2 _ (hs.trans_lt hdp) (Nat.minFac_prime (ne_of_gt hd₁))
    have hpm := Nat.dvd_sub hpn (Nat.minFac_dvd d)
    have hm : n - d = m := by dsimp [d]; omega
    rw [hm] at hpm
    have hmin := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (ne_of_gt hd₁)).two_le hpm
    have hsum : m + d = n := by dsimp [d]; omega
    exact (Nat.add_le_add_left (hmin.trans hs) m).trans_eq hsum

theorem exists_first_missing_lt_half {n : ℕ} (hn : 8 ≤ n) (hEven : 2 ∣ n) :
    ∃ p, FirstMissingPrime n p ∧ 2 * p < n := by
  let a := n / 2
  let m := if a % 2 = 0 then a - 1 else a - 2
  have hn₂ : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hEven
  have ha : a + a = n := by dsimp [a]; omega
  have hm₁ : 1 < m := by dsimp [m]; split <;> omega
  have hm₂ : m % 2 = 1 := by dsimp [m]; split <;> omega
  have hgap : n - 2 * m = 2 ∨ n - 2 * m = 4 := by dsimp [m]; split <;> omega
  have hp := Nat.minFac_prime (ne_of_gt hm₁)
  have hpₘ := Nat.minFac_dvd m
  have hp₂ : 2 * m.minFac < n := by
    have hle := Nat.minFac_le (show 0 < m by omega)
    omega
  have hpn : ¬ m.minFac ∣ n := by
    intro hd
    have hr := Nat.dvd_sub hd (hpₘ.mul_left 2)
    have hp2 : m.minFac ∣ 2 := by
      rcases hgap with h | h
      · rwa [h] at hr
      · rw [h, show (4 : ℕ) = 2 * 2 by decide] at hr
        exact (hp.dvd_mul.mp hr).elim id id
    have he := ((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one
    rw [he] at hpₘ
    have := Nat.mod_eq_zero_of_dvd hpₘ
    omega
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ n := ⟨_, hp, hpn⟩
  classical
  refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩, ?_⟩
  · intro q hq hprime
    by_contra hnd
    exact (Nat.find_min hex hq) ⟨hprime, hnd⟩
  · have := Nat.find_min' hex ⟨hp, hpn⟩
    omega

/-- In a true exception the smaller summand in the least Goldbach representation is the
first prime missing from the factorization of the endpoint. -/
theorem least_goldbach_of_exception {n : ℕ} (hn : 8 ≤ n) (he : F n ≤ n) :
    ∃ p, FirstMissingPrime n p ∧ 2 * p < n ∧ (n - p).Prime ∧
      ∀ q ≤ n / 2, q.Prime → (n - q).Prime → p ≤ q := by
  obtain ⟨_, hn₂, _⟩ := exception_shape (by omega) he
  obtain ⟨p, hp, hpbound⟩ := exists_first_missing_lt_half hn hn₂
  have hlocal : ∀ m, n - p ≤ m → m < n → 1 < m → ¬ m.Prime → m + m.minFac ≤ n := by
    intro m _ hm hm₁ hc
    exact (reach_le_F hm₁ hm hc).trans he
  refine ⟨p, hp, hpbound, (first_missing_window_iff hp (by have := hp.1.two_le; omega)).mp
    hlocal |>.2, ?_⟩
  intro q _ hq hprime
  by_contra! hqp
  have hqnd := Nat.dvd_sub (hp.2.2 q hqp hq) (dvd_refl q)
  have heq := ((Nat.dvd_prime hprime).mp hqnd).resolve_left hq.ne_one
  omega

theorem primorial_dvd_of_first_missing {n p : ℕ} (hn : n ≠ 0) (hp : FirstMissingPrime n p) :
    primorial (p - 1) ∣ n := by
  rw [primorial_eq_prod_primesLE]
  refine (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) ?_).trans
    (Nat.prod_primeFactors_dvd n)
  intro q hq
  have ⟨hqle, hqprime⟩ := Nat.mem_primesLE.mp hq
  have hqp : q < p := by have := hp.1.pos; omega
  exact Nat.mem_primeFactors.mpr ⟨hqprime, hp.2.2 q hqp hqprime, hn⟩

/-- The logarithmic size of the first missing prime follows from the primorial asymptotic. -/
theorem eventually_first_missing_log_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, FirstMissingPrime n p →
      (↑(p - 1 : ℕ) : ℝ) ≤ (1 + ε) * Real.log (n : ℝ) := by
  have hpos : 0 < 1 + ε := by linarith
  have hlt : 1 / (1 + ε) < (1 : ℝ) := (div_lt_iff₀ hpos).mpr (by linarith)
  have hθ : ∀ᶠ k : ℕ in atTop, 1 / (1 + ε) < Real.log (primorial k) / (k : ℝ) :=
    Nat.tendsto_log_primorial_div_atTop.eventually (eventually_gt_nhds hlt)
  obtain ⟨K, hK⟩ := eventually_atTop.mp hθ
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_atTop.mp hlog (K : ℝ), eventually_ge_atTop 2] with n hn hn₂ p hp
  by_cases hk : K ≤ p - 1
  · have hp₁ : (0 : ℝ) < (↑(p - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < p - 1 by have := hp.1.two_le; omega)
    have hθ := (lt_div_iff₀ hp₁).mp (hK (p - 1) hk)
    have hprod := Nat.le_of_dvd (show 0 < n by omega)
      (primorial_dvd_of_first_missing (by omega) hp)
    have hprim : Real.log (primorial (p - 1)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast primorial_pos (p - 1))
        (by exact_mod_cast hprod)
    have hh := (div_lt_iff₀ hpos).mp
      (show (↑(p - 1 : ℕ) : ℝ) / (1 + ε) < Real.log (n : ℝ) by
        simpa only [one_div_mul_eq_div] using hθ.trans_le hprim)
    exact le_of_lt (by simpa only [mul_comm] using hh)
  · have hsmall : (↑(p - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (show p - 1 ≤ K by omega)
    have hlognonneg : 0 ≤ Real.log (n : ℝ) := (Nat.cast_nonneg K).trans hn
    exact hsmall.trans (hn.trans (by nlinarith [mul_nonneg hε.le hlognonneg]))

theorem eventually_goldbach_log_bound_of_exception {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, F n ≤ n →
      ∃ p, p.Prime ∧ (n - p).Prime ∧ (p : ℝ) ≤ 1 + (1 + ε) * Real.log (n : ℝ) := by
  filter_upwards [eventually_first_missing_log_bound hε, eventually_ge_atTop 8] with n hb hn he
  obtain ⟨p, hp, _, hprime, _⟩ := least_goldbach_of_exception hn he
  have heq : (p : ℝ) = (↑(p - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hp.1.one_lt.le).symm
  refine ⟨p, hp.1, hprime, ?_⟩
  rw [heq]
  linarith [hb p hp]

/-- Prime offsets in one doubling interval which do not divide the endpoint. -/
def primeOffsets (n p : ℕ) : Finset ℕ :=
  (Finset.Ico p (2 * p)).filter fun q => q.Prime ∧ ¬ q ∣ n

/-- In this band a smaller prime can obstruct only the offset `r + n % r`. -/
theorem prime_offset_cover_iff {n p q : ℕ} (hp : FirstMissingPrime n p)
    (hsmall : q + 1 < n) (hq : q ∈ primeOffsets n p) :
    (n - q).minFac ≤ q ↔ q ∈ (primeOffsets n p).image (fun r => r + n % r) := by
  obtain ⟨hqI, hqp, hqnd⟩ := Finset.mem_filter.mp hq
  have hqhi := (Finset.mem_Ico.mp hqI).2
  constructor
  · intro he
    let r := (n - q).minFac
    have hreach : n - q + (n - q).minFac ≤ n := by omega
    obtain ⟨hr, hrq, hrn, hrd⟩ := prime_offset_parent hqp hqnd hsmall hreach
    have hpr : p ≤ r := le_of_not_gt fun h => hrn (hp.2.2 _ h hr)
    have hsum : n - q + q = n := by omega
    have hmod : n % r = q % r := by
      rw [← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hrd, zero_add, Nat.mod_mod]
    have heq : n % r = q - r := by
      rw [hmod, Nat.mod_eq_sub_mod hrq.le, Nat.mod_eq_of_lt (by omega)]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hpr, by omega⟩, hr, hrn⟩, by omega⟩
  · rintro himage
    obtain ⟨r, hr, hqr⟩ := Finset.mem_image.mp himage
    have hrp := (Finset.mem_filter.mp hr).2.1
    have heq : q % r = n % r := by
      rw [← hqr, Nat.add_mod]
      simp
    have hd : r ∣ n - q := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq heq.symm)
    exact (Nat.minFac_le_of_dvd hrp.two_le hd).trans (by omega)

/-- At a true exception, every prime with no successor in the band forces a distinct
Goldbach offset somewhere in that band. -/
theorem terminal_offsets_le_goldbach_count {n p : ℕ} (hp : FirstMissingPrime n p)
    (hn : 2 * p < n) (he : F n ≤ n) :
    let S := primeOffsets n p
    (S.filter fun r => r + n % r ∉ S).card ≤ (S.filter fun q => (n - q).Prime).card := by
  let S := primeOffsets n p
  let next := fun r : ℕ => r + n % r
  have hsub : S.filter (fun q => ¬ (n - q).Prime) ⊆
      (S.filter fun r => next r ∈ S).image next := by
    intro q hq
    obtain ⟨hq, hc⟩ := Finset.mem_filter.mp hq
    have hqb := (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).2
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hh := reach_le_F (by omega : 1 < n - q) (by have := hqp.pos; omega : n - q < n) hc
    have hlf : (n - q).minFac ≤ q := by omega
    obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp ((prime_offset_cover_iff hp (by omega) hq).mp hlf)
    refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, ?_⟩, heq⟩
    change r + n % r ∈ S
    rwa [heq]
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hterm := Finset.card_filter_add_card_filter_not (s := S) (fun r => next r ∈ S)
  have hgold := Finset.card_filter_add_card_filter_not (s := S) (fun q => (n - q).Prime)
  change (S.filter fun r => next r ∉ S).card ≤ (S.filter fun q => (n - q).Prime).card
  omega

/-- Odd quotients give terminals by parity alone at an even exceptional endpoint. -/
theorem odd_quotients_le_goldbach_count {n p : ℕ} (hp : FirstMissingPrime n p)
    (hn : 2 * p < n) (hev : 2 ∣ n) (he : F n ≤ n) :
    let S := primeOffsets n p
    (S.filter fun r => (n / r) % 2 = 1).card ≤ (S.filter fun q => (n - q).Prime).card := by
  apply le_trans _ (terminal_offsets_le_goldbach_count hp hn he)
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hr, hq⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨hr, ?_⟩
  have hp₃ : 3 ≤ p := by
    have hp₂ := hp.1.two_le
    by_contra! hb
    have : p = 2 := by omega
    exact hp.2.1 (this.symm ▸ hev)
  obtain ⟨hrI, hrp, _⟩ := Finset.mem_filter.mp hr
  have hr₃ := hp₃.trans (Finset.mem_Ico.mp hrI).1
  have hro := hrp.eq_two_or_odd.resolve_left (by omega)
  have hrem : (n % r) % 2 = 1 := by
    have h := congrArg (fun k : ℕ => k % 2) (Nat.div_add_mod n r)
    rw [Nat.add_mod, Nat.mul_mod, hq, hro, Nat.mod_eq_zero_of_dvd hev] at h
    have hlt : n % r % 2 < 2 := Nat.mod_lt _ (by decide)
    simp only [one_mul, Nat.one_mod] at h
    omega
  intro hs
  have hprime := (Finset.mem_filter.mp hs).2.1
  have hod := hprime.eq_two_or_odd.resolve_left (by omega)
  rw [Nat.add_mod, hro, hrem] at hod
  omega

/-- A monotone reach function with the same upper cap and persistent dyadic exceptions. -/
def modelReach (n : ℕ) : ℕ :=
  min (n - 1 + (n - 1).sqrt) (2 ^ Nat.clog 2 n)

theorem modelReach_monotone : Monotone modelReach := by
  intro n m h
  have hsub : n - 1 ≤ m - 1 := Nat.sub_le_sub_right h 1
  exact min_le_min (Nat.add_le_add hsub (Nat.sqrt_le_sqrt hsub))
    (Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 h))

theorem modelReach_bounds {n : ℕ} (hn : 2 ≤ n) :
    n ≤ modelReach n ∧ modelReach n ≤ n - 1 + (n - 1).sqrt := by
  have hs : 1 ≤ (n - 1).sqrt := Nat.le_sqrt'.mpr (by omega)
  exact ⟨le_min (by omega) (Nat.le_pow_clog (by decide) _), min_le_left _ _⟩

theorem modelReach_dyadic {k : ℕ} (hk : 0 < k) : modelReach (2 ^ k) = 2 ^ k := by
  have h : 2 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 1 ≤ k)
  have hl := (modelReach_bounds h).1
  have hu : modelReach (2 ^ k) ≤ 2 ^ k := by
    unfold modelReach
    rw [Nat.clog_pow 2 k (by decide)]
    exact min_le_right _ _
  exact le_antisymm hu hl

theorem modelReach_frequently_eq : ∃ᶠ n : ℕ in Filter.atTop, modelReach n = n := by
  rw [Filter.frequently_atTop]
  intro N
  have h := Nat.lt_two_pow_self (n := N + 1)
  exact ⟨2 ^ (N + 1), by omega, modelReach_dyadic (Nat.succ_pos _)⟩

/-- Monotonicity, the natural cap, and even almost-everywhere attainment of that cap
with only square-root many errors per block are compatible with infinitely many exceptions. -/
theorem modelReach_card_below_cap (X : ℕ) :
    ((Finset.Icc X (2 * X)).filter fun n => modelReach n < n - 1 + (n - 1).sqrt).card ≤
      2 * (2 * X).sqrt := by
  let k := Nat.clog 2 X
  let a := 2 ^ k
  let b := 2 ^ (k + 1)
  let L := (2 * X).sqrt
  have ha : X ≤ a := Nat.le_pow_clog (by decide) X
  have hb : 2 * X ≤ b := by
    change 2 * X ≤ 2 ^ (k + 1)
    rw [pow_succ, mul_comm 2 X]
    exact Nat.mul_le_mul_right 2 ha
  have hsub : ((Finset.Icc X (2 * X)).filter fun n => modelReach n < n - 1 + (n - 1).sqrt) ⊆
      Finset.Ioc (a - L) a ∪ Finset.Ioc (b - L) b := by
    intro n hn
    obtain ⟨hn, hg⟩ := Finset.mem_filter.mp hn
    have hi := Finset.mem_Icc.mp hn
    have hk₁ : k ≤ Nat.clog 2 n := Nat.clog_mono_right 2 hi.1
    have hk₂ : Nat.clog 2 n ≤ k + 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hi.2.trans hb)
    have hr : 2 ^ Nat.clog 2 n < n - 1 + (n - 1).sqrt := by
      unfold modelReach at hg
      exact (min_lt_iff.mp hg).resolve_left (lt_irrefl _)
    have hc : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
    have hs : (n - 1).sqrt ≤ L := Nat.sqrt_le_sqrt (by omega)
    have hpos : 0 < n := by
      by_contra! h
      have he : n = 0 := by omega
      simp [he, modelReach] at hg
    have hchoice : Nat.clog 2 n = k ∨ Nat.clog 2 n = k + 1 := by omega
    rw [Finset.mem_union]
    rcases hchoice with h | h
    · rw [h] at hr hc
      exact Or.inl (Finset.mem_Ioc.mpr ⟨by change a - L < n; omega, hc⟩)
    · rw [h] at hr hc
      exact Or.inr (Finset.mem_Ioc.mpr ⟨by change b - L < n; omega, hc⟩)
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_union_le _ _).trans
  rw [Nat.card_Ioc, Nat.card_Ioc]
  change a - (a - L) + (b - (b - L)) ≤ 2 * L
  omega

end LegendreConjecture.Erdos385
