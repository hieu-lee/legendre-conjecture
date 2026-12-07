module

public import LegendreConjecture.PowerClassIndependence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Small-Support Prime-Locking Classification and Word-Length Complexity on `I_n`

This file formalizes Breakthrough 11 on open Legendre intervals `I_n = (n², (n + 1)²)`:

1. **Universal Dyadic Multiples & Impossibility of Type-0 Star Locks**:
   Every `1 ≤ d ≤ n` admits a dyadic multiple `2^k * d * b ∈ I_n` (`1 ≤ k`, `1 ≤ b ≤ n`, which is
   `n`-smooth whenever `n ≥ 2`).
   For `n < 2 * d`, every even multiple `d * (2 * a) ∈ I_n` satisfies `a ≤ n`. Consequently,
   no rational functional `c_p v_p + ∑_{q > n} c_q v_q` with `c_p ≠ 0` can vanish on `I_n`,
   and over `ZMod 2` such a functional forces an `n`-smooth multiple of `p²` in `I_n` with even
   `p`-valuation.
2. **Pigeonhole Covering-Number Localization & Degree-1 Isolation of the `k = 2` Graph**:
   Any `ℚ`-lock `S` with `s = |S| ≥ 2` and `∀ p ∈ S, s ≤ p` satisfies `M_p(n) ≤ s - 1` and
   `2 * n < s * p` for all `p ∈ S`; any `𝔽₂`-lock `S` with `∀ p ∈ S, s + 1 ≤ p` satisfies
   `M_p(n) ≤ s` and `2 * n < (s + 1) * p`. For `n < 2 * p`, at most one odd `r` satisfies
   `2 * p * r ∈ I_n`.
3. **Complete Classification of Small-Support Locks (`∀ n ≥ 1`)**:
   - No singleton lock exists over either field. No 2-prime or 3-prime `ℚ`-lock exists.
   - A 2-prime set `S` is an `𝔽₂`-lock iff it is a Type-I Cunningham lock `{p, 2p ± 1}`.
   - No 3-prime `𝔽₂`-lock exists.
   - A 4-prime set `S` is a `ℚ`-lock iff it is a sign-synchronized Type-II Cunningham lock
     `{p₁, p₂, 2p₁ + ε, 2p₂ + ε}` (`ε ∈ {-1, +1}`).
4. **Multi-Defect and Mixed Free + 2-Torsion Witnesses**:
   - `n = 27060`: two disjoint Type-II `ℚ`-locks forcing `dim_ℚ ≤ |P| - 2`.
   - `n = 40204`: a Type-I `𝔽₂`-lock and a disjoint Type-II `ℚ`-lock from the 3-AP
     `(28411, 28429, 28447)` forcing `dim_ℚ ≤ |P| - 1` and `dim_𝔽₂ ≤ |P| - 2`.
5. **Exact `ℓ¹` Multiplicative Word-Length Complexity on `⟨I_n⟩`**:
   - Integer sandwich `(n² + 1)^A ≤ q * (n² + 2n)^B` and `q * (n² + 1)^B ≤ (n² + 2n)^A`.
   - Master real lower bound in terms of `D = A - B`.
   - Sharp `D = 0` crossover for `q > 1` with `q⁴ ≤ (n² + 1)(n² + 2n)`, yielding
     `A + B > (n + 1/2) log q` for every representing word, whether or not its imbalance is zero.
   - Sharp attainment witness `L₁(10, 2) = 10` and word-length-2 consecutive ratios
     `(n - a + 1)/(n - a)` for `1 ≤ a` and `a(a + 1) < n`.
-/

@[expose] public section

namespace LegendreConjecture.PrimeLockClassification

open Finset PowerClassIndependence

/-! ### Basic helpers on `interval n`, `primeSupport n`, and multiples -/

private lemma mem_interval_iff {n m : ℕ} : m ∈ interval n ↔ n ^ 2 < m ∧ m ≤ n ^ 2 + 2 * n := by
  rw [interval, Finset.mem_Ioc]

private lemma mem_interval_lt_sq {n m : ℕ} : m ∈ interval n ↔ n ^ 2 < m ∧ m < (n + 1) ^ 2 := by
  rw [mem_interval_iff, show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
  omega

private lemma interval_pos {n m : ℕ} (hm : m ∈ interval n) : 0 < m := by
  have := (mem_interval_iff.mp hm).1
  omega

private lemma prime_of_mem_primeSupport {n p : ℕ} (hp : p ∈ primeSupport n) : p.Prime := by
  obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
  exact Nat.prime_of_mem_primeFactors hp'

private lemma exists_multiple_of_mem_primeSupport {n p : ℕ} (hp : p ∈ primeSupport n) :
    ∃ m ∈ interval n, p ∣ m := by
  obtain ⟨m, hm, hp'⟩ := Finset.mem_biUnion.mp hp
  exact ⟨m, hm, (Nat.mem_primeFactors.mp hp').2.1⟩

private lemma mem_primeSupport_of_dvd {n m p : ℕ} (hm : m ∈ interval n) (hp : p.Prime)
    (hd : p ∣ m) : p ∈ primeSupport n :=
  Finset.mem_biUnion.mpr ⟨m, hm, Nat.mem_primeFactors.mpr ⟨hp, hd, (interval_pos hm).ne'⟩⟩

/-- Number of multiples of `p` in `I_n`. -/
def multCount (n p : ℕ) : ℕ := ((interval n).filter (p ∣ ·)).card

private lemma first_multiple_gt {n p : ℕ} (hp : 0 < p) :
    n ^ 2 < p * (n ^ 2 / p + 1) ∧ p * (n ^ 2 / p + 1) ≤ n ^ 2 + p := by
  have hmod : n ^ 2 % p < p := Nat.mod_lt _ hp
  have hdiv : p * (n ^ 2 / p) + n ^ 2 % p = n ^ 2 := Nat.div_add_mod (n ^ 2) p
  rw [mul_add, mul_one]
  omega

private lemma consecutive_multiples_mem {n p k : ℕ} (hp : 0 < p) (hk : k * p ≤ 2 * n) :
    ∀ i < k, p * (n ^ 2 / p + 1 + i) ∈ interval n := by
  intro i hi
  obtain ⟨hlo, hhi⟩ := first_multiple_gt (n := n) hp
  apply mem_interval_iff.mpr
  have hstep : p * (n ^ 2 / p + 1 + i) = p * (n ^ 2 / p + 1) + i * p := by ring
  have hle : (i + 1) * p ≤ k * p := Nat.mul_le_mul_right p hi
  constructor
  · omega
  · nlinarith only [hhi, hstep, hle, hk]

private lemma multCount_ge_of_mul_le {n p k : ℕ} (hp : 0 < p) (hk : k * p ≤ 2 * n) :
    k ≤ multCount n p := by
  let a := n ^ 2 / p + 1
  let f : ℕ → ℕ := fun i ↦ p * (a + i)
  have hsub : (Finset.range k).image f ⊆ (interval n).filter (p ∣ ·) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr
      ⟨consecutive_multiples_mem hp hk i (Finset.mem_range.mp hi), dvd_mul_right p _⟩
  have hinj : Set.InjOn f ↑(Finset.range k) := by
    intro i _ j _ hij
    have := mul_left_cancel₀ hp.ne' hij
    omega
  calc
    k = (Finset.range k).card := (Finset.card_range k).symm
    _ = ((Finset.range k).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ multCount n p := Finset.card_le_card hsub

private lemma lt_mul_of_multCount_lt {n p k : ℕ} (hp : 0 < p) (h : multCount n p < k) :
    2 * n < k * p := by
  by_contra hle
  push Not at hle
  exact absurd (multCount_ge_of_mul_le hp hle) (by omega)

private lemma filter_dvd_eq_image_range {n p : ℕ} (hp : 0 < p) :
    (interval n).filter (p ∣ ·) =
      (Finset.range (multCount n p)).image (fun i ↦ p * (n ^ 2 / p + 1 + i)) := by
  let a := n ^ 2 / p + 1
  let b := (n ^ 2 + 2 * n) / p
  have hfilter : (interval n).filter (p ∣ ·) = (Finset.Icc a b).image (fun t ↦ p * t) := by
    ext x
    simp only [Finset.mem_filter, mem_interval_iff, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, t, rfl⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · have h1 : p * (n ^ 2 / p) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) p
        have h2 : n ^ 2 / p < t := by
          by_contra! hle
          have := Nat.mul_le_mul_left p hle
          omega
        omega
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right p t⟩
      · have := (first_multiple_gt (n := n) hp).1
        change n ^ 2 / p + 1 ≤ t at ht1
        have hle := Nat.mul_le_mul_left p ht1
        omega
      · have := (Nat.le_div_iff_mul_le hp).mp ht2
        rwa [mul_comm] at this
  have hinj : Function.Injective (fun t : ℕ ↦ p * t) := fun x y h ↦ mul_left_cancel₀ hp.ne' h
  have hcard : multCount n p = b + 1 - a := by
    rw [multCount, hfilter, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
  rw [hfilter]
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range, hcard]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨t - a, by omega, by congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + i, ⟨by omega, by omega⟩, rfl⟩

private lemma exists_consecutive_multiples_of_le_multCount {n p k : ℕ} (hp : 0 < p)
    (hk : k ≤ multCount n p) :
    ∃ a : ℕ, ∀ i < k, p * (a + i) ∈ interval n := by
  refine ⟨n ^ 2 / p + 1, fun i hi ↦ ?_⟩
  have hmem : p * (n ^ 2 / p + 1 + i) ∈ (interval n).filter (p ∣ ·) := by
    rw [filter_dvd_eq_image_range hp]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hi.trans_le hk), rfl⟩
  exact (Finset.mem_filter.mp hmem).1

private lemma large_prime_val_eq_one {n q m : ℕ} (hm : m ∈ interval n) (hq : q.Prime)
    (hgt : n < q) (hd : q ∣ m) : m.factorization q = 1 := by
  have hm₀ : m ≠ 0 := (interval_pos hm).ne'
  have hge : 1 ≤ m.factorization q := hq.dvd_iff_one_le_factorization hm₀ |>.mp hd
  have hlt : m.factorization q < 2 := by
    by_contra! hge2
    have hsq : q ^ 2 ∣ m := (hq.pow_dvd_iff_le_factorization hm₀).mpr hge2
    have hle : q ^ 2 ≤ m := Nat.le_of_dvd (interval_pos hm) hsq
    have hhi := (mem_interval_lt_sq.mp hm).2
    have : (n + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hgt 2
    omega
  omega

/-! ### Section 1: Universal Dyadic `n`-Smooth Multiple Theorem & Impossibility of Type-0 Locks -/

/-- Every integer `1 ≤ d ≤ n` admits a dyadic multiple `2^k * d * b ∈ I_n`
with `1 ≤ k` and `1 ≤ b ≤ n` (which is `n`-smooth whenever `n ≥ 2`). -/
theorem legendre_dyadic_smooth_multiple {n d : ℕ} (_hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    ∃ k b : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ b ≤ n ∧ 2 ^ k * d * b ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := by
  have hex : ∃ k : ℕ, 2 * n < 2 ^ k * d := by
    refine ⟨2 * n + 1, ?_⟩
    have hpow : 2 * n + 1 ≤ 2 ^ (2 * n + 1) := (Nat.lt_two_pow_self).le
    nlinarith
  let k0 := Nat.find hex
  have hk0_gt : 2 * n < 2 ^ k0 * d := Nat.find_spec hex
  have hk0_ge2 : 2 ≤ k0 := by
    by_contra! hlt
    have hk0_le1 : k0 ≤ 1 := by omega
    have hpow : 2 ^ k0 ≤ 2 := by
      interval_cases k0 <;> norm_num
    nlinarith
  let k := k0 - 1
  have hk1 : 1 ≤ k := by omega
  have hk_succ : k + 1 = k0 := by omega
  have hkle : 2 ^ k * d ≤ 2 * n := by
    have := Nat.find_min hex (show k < k0 by omega)
    omega
  have hkgt : n < 2 ^ k * d := by
    have h2 : 2 ^ k0 * d = 2 * (2 ^ k * d) := by
      rw [← hk_succ, pow_succ]
      ring
    omega
  let m := 2 ^ k * d
  have hm_pos : 0 < m := by positivity
  let b := n ^ 2 / m + 1
  have hb1 : 1 ≤ b := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hlo, hhi⟩ := first_multiple_gt (n := n) hm_pos
  have hmem : m * b ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) := by
    rw [Finset.mem_Ioc]
    change n ^ 2 < m * (n ^ 2 / m + 1) ∧ m * (n ^ 2 / m + 1) ≤ n ^ 2 + 2 * n
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left hkle _)⟩
  have hbn : b ≤ n := by
    by_contra! hgt
    have h1 : (n + 1) * (n + 1) ≤ m * b := Nat.mul_le_mul hkgt hgt
    have h2 := (Finset.mem_Ioc.mp hmem).2
    nlinarith
  exact ⟨k, b, hk1, hb1, hbn, hmem⟩

/-- Whenever `n < 2 * d`, any even multiple `d * (2 * a) ∈ I_n` has `n`-smooth cofactor `a ≤ n`. -/
theorem legendre_even_cofactor_smooth {n d a : ℕ} (_hn : 1 ≤ n) (hd : n < 2 * d)
    (hm : d * (2 * a) ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) : a ≤ n := by
  have hhi := (Finset.mem_Ioc.mp hm).2
  by_contra! hgt
  have h1 : (n + 1) * (n + 1) ≤ (2 * d) * a := Nat.mul_le_mul hd hgt
  have h2 : (2 * d) * a = d * (2 * a) := by ring
  nlinarith

/-- Every prime `p ≤ n` has an `n`-smooth multiple in `I_n`. Consequently, no nontrivial
rational star functional `c_p v_p + ∑_{q > n} c_q v_q` vanishes on `I_n`, and over `ZMod 2`
any vanishing star functional with `c_p ≠ 0` forces an `n`-smooth multiple of `p²` in `I_n`
with even `p`-valuation. -/
theorem no_type0_star_lock {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ≤ n) :
    (∃ m ∈ interval n, p ∣ m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ n) ∧
    (∀ (c_p : ℚ) (c : ℕ → ℚ),
      (∀ m ∈ interval n, c_p * (m.factorization p : ℚ) +
        ∑ q ∈ (primeSupport n).filter (n < ·), c q * (m.factorization q : ℚ) = 0) →
      c_p = 0) ∧
    (∀ (c_p : ZMod 2) (c : ℕ → ZMod 2),
      (∀ m ∈ interval n, c_p * (m.factorization p : ZMod 2) +
        ∑ q ∈ (primeSupport n).filter (n < ·), c q * (m.factorization q : ZMod 2) = 0) →
      c_p ≠ 0 →
      ∃ m ∈ interval n, p ^ 2 ∣ m ∧ Even (m.factorization p) ∧
        ∀ q : ℕ, q.Prime → q ∣ m → q ≤ n) := by
  have hn2 : 2 ≤ n := hp.two_le.trans hpn
  obtain ⟨k, b, hk, hb1, hbn, hmem⟩ := legendre_dyadic_smooth_multiple hn hp.pos hpn
  let m0 := 2 ^ k * p * b
  have hm0_mem : m0 ∈ interval n := hmem
  have hm0_dvd : p ∣ m0 := ⟨2 ^ k * b, by dsimp [m0]; ring⟩
  have hm0_smooth : ∀ q : ℕ, q.Prime → q ∣ m0 → q ≤ n := by
    intro q hq hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · rcases hq.dvd_mul.mp h1 with hpow | hpq
      · have hq2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hpq
        omega
    · exact (Nat.le_of_dvd hb1 h2).trans hbn
  refine ⟨⟨m0, hm0_mem, hm0_dvd, hm0_smooth⟩, ?_, ?_⟩
  · intro c_p c hvan
    have h0 := hvan m0 hm0_mem
    have hsum : ∑ q ∈ (primeSupport n).filter (n < ·), c q * (m0.factorization q : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨hq_supp, hq_gt⟩ := Finset.mem_filter.mp hq
      have hq_prime := prime_of_mem_primeSupport hq_supp
      have hnd : ¬ q ∣ m0 := fun hd ↦ absurd (hm0_smooth q hq_prime hd) (by omega)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    rw [hsum, add_zero] at h0
    have hvpos : 0 < m0.factorization p :=
      hp.dvd_iff_one_le_factorization (interval_pos hm0_mem).ne' |>.mp hm0_dvd
    have hvne : (m0.factorization p : ℚ) ≠ 0 := by exact_mod_cast hvpos.ne'
    exact (mul_eq_zero.mp h0).resolve_right hvne
  · intro c_p c hvan hne
    have h0 := hvan m0 hm0_mem
    have hsum : ∑ q ∈ (primeSupport n).filter (n < ·), c q * (m0.factorization q : ZMod 2) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      obtain ⟨hq_supp, hq_gt⟩ := Finset.mem_filter.mp hq
      have hq_prime := prime_of_mem_primeSupport hq_supp
      have hnd : ¬ q ∣ m0 := fun hd ↦ absurd (hm0_smooth q hq_prime hd) (by omega)
      simp [Nat.factorization_eq_zero_of_not_dvd hnd]
    rw [hsum, add_zero] at h0
    have hc1 : c_p = 1 := by
      fin_cases c_p
      · exact (hne rfl).elim
      · rfl
    rw [hc1, one_mul] at h0
    have h2dvd : 2 ∣ m0.factorization p := (ZMod.natCast_eq_zero_iff _ 2).mp h0
    have hvpos : 1 ≤ m0.factorization p :=
      hp.dvd_iff_one_le_factorization (interval_pos hm0_mem).ne' |>.mp hm0_dvd
    have hv2 : 2 ≤ m0.factorization p := Nat.le_of_dvd hvpos h2dvd
    have hp2 : p ^ 2 ∣ m0 := (hp.pow_dvd_iff_le_factorization (interval_pos hm0_mem).ne').mpr hv2
    exact ⟨m0, hm0_mem, hp2, even_iff_two_dvd.mpr h2dvd, hm0_smooth⟩

/-! ### Section 2: Lock Definitions, Pigeonhole Localization & `k = 2` Degree-1 Isolation -/

/-- A nonempty subset `S ⊆ primeSupport n` supporting a rational valuation-annihilating
functional on `I_n`. -/
def IsQLock (n : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ primeSupport n ∧
    ∃ c : ℕ → ℚ, (∀ p ∈ S, c p ≠ 0) ∧ (∀ p, p ∉ S → c p = 0) ∧
      ∀ m ∈ interval n, ∑ p ∈ S, c p * (m.factorization p : ℚ) = 0

/-- A nonempty subset `S ⊆ primeSupport n` supporting a `ZMod 2` valuation-annihilating
functional on `I_n`. -/
def IsF2Lock (n : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ primeSupport n ∧
    ∃ c : ℕ → ZMod 2, (∀ p ∈ S, c p ≠ 0) ∧ (∀ p, p ∉ S → c p = 0) ∧
      ∀ m ∈ interval n, ∑ p ∈ S, c p * (m.factorization p : ZMod 2) = 0

private lemma isF2Lock_iff_even_sum {n : ℕ} {S : Finset ℕ} :
    IsF2Lock n S ↔
      S.Nonempty ∧ S ⊆ primeSupport n ∧
        ∀ m ∈ interval n, 2 ∣ ∑ p ∈ S, m.factorization p := by
  classical
  constructor
  · rintro ⟨hne, hsub, c, hc_ne, _, hvan⟩
    refine ⟨hne, hsub, fun m hm ↦ ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have heq : ∑ p ∈ S, (m.factorization p : ZMod 2) =
        ∑ p ∈ S, c p * (m.factorization p : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hc1 : c p = 1 := by
        have h := hc_ne p hp
        generalize c p = x at h ⊢
        fin_cases x
        · exact (h rfl).elim
        · rfl
      rw [hc1, one_mul]
    rw [heq, hvan m hm]
  · rintro ⟨hne, hsub, heven⟩
    refine ⟨hne, hsub, fun p ↦ if p ∈ S then (1 : ZMod 2) else 0, ?_, ?_, ?_⟩
    · intro p hp; simp [hp]
    · intro p hp; simp [hp]
    · intro m hm
      have h0 : ((∑ p ∈ S, m.factorization p : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ 2).mpr (heven m hm)
      push_cast at h0
      calc
        ∑ p ∈ S, (if p ∈ S then (1 : ZMod 2) else 0) * (m.factorization p : ZMod 2) =
            ∑ p ∈ S, (m.factorization p : ZMod 2) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [hp]
        _ = 0 := h0

/-- Pigeonhole localization for rational prime locks: if every prime in `S` is at least `s = |S|`,
then every `p ∈ S` has at most `s - 1` multiples in `I_n` and satisfies `2 * n < s * p`. -/
theorem legendre_lock_pigeonhole_Q {n : ℕ} {S : Finset ℕ} (hlock : IsQLock n S)
    (hs : 2 ≤ S.card) (hmin : ∀ p ∈ S, S.card ≤ p) :
    ∀ p ∈ S, multCount n p ≤ S.card - 1 ∧ 2 * n < S.card * p := by
  classical
  obtain ⟨_, hsub, c, hc_ne, _, hvan⟩ := hlock
  intro p hp
  have hp_prime : p.Prime := prime_of_mem_primeSupport (hsub hp)
  have hmult : multCount n p ≤ S.card - 1 := by
    by_contra! hge
    have hsle : S.card ≤ multCount n p := by omega
    obtain ⟨a, ha⟩ := exists_consecutive_multiples_of_le_multCount hp_prime.pos hsle
    have hcover : ∀ i ∈ Finset.range S.card, ∃ q ∈ S.erase p, q ∣ a + i := by
      intro i hi
      have hmi : p * (a + i) ∈ interval n := ha i (Finset.mem_range.mp hi)
      have h0 := hvan (p * (a + i)) hmi
      rw [← Finset.add_sum_erase S (fun r ↦ c r * ((p * (a + i)).factorization r : ℚ)) hp] at h0
      have hvp : 0 < (p * (a + i)).factorization p :=
        hp_prime.dvd_iff_one_le_factorization (interval_pos hmi).ne' |>.mp (dvd_mul_right p _)
      have hcp_ne : c p * ((p * (a + i)).factorization p : ℚ) ≠ 0 :=
        mul_ne_zero (hc_ne p hp) (by exact_mod_cast hvp.ne')
      have hsum_ne : ∑ q ∈ S.erase p, c q * ((p * (a + i)).factorization q : ℚ) ≠ 0 := by
        intro hz
        rw [hz, add_zero] at h0
        exact hcp_ne h0
      obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hq_val : ((p * (a + i)).factorization q : ℚ) ≠ 0 := right_ne_zero_of_mul hqne
      have hq_pos : 0 < (p * (a + i)).factorization q := by
        by_contra! hz
        have : (p * (a + i)).factorization q = 0 := by omega
        exact hq_val (by simp [this])
      have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hq).1
      have hq_mem : q ∈ S := (Finset.mem_erase.mp hq).2
      have hq_prime : q.Prime := prime_of_mem_primeSupport (hsub hq_mem)
      have hq_dvd : q ∣ p * (a + i) :=
        hq_prime.dvd_iff_one_le_factorization (interval_pos hmi).ne' |>.mpr hq_pos
      rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqa
      · exact (hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp)).elim
      · exact ⟨q, hq, hqa⟩
    let f : ℕ → ℕ := fun i ↦ if hi : i ∈ Finset.range S.card then (hcover i hi).choose else 0
    have hmaps : ∀ i ∈ Finset.range S.card, f i ∈ S.erase p := fun i hi ↦ by
      simp only [f, dite_eq_left hi]
      exact (hcover i hi).choose_spec.1
    have hlt : (S.erase p).card < (Finset.range S.card).card := by
      rw [Finset.card_erase_of_mem hp, Finset.card_range]
      omega
    obtain ⟨i, hi, j, hj, hij, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    let q := f i
    have hq_mem : q ∈ S.erase p := hmaps i hi
    have hqi : q ∣ a + i := by
      simpa only [q, f, dite_eq_left hi] using (hcover i hi).choose_spec.2
    have hqj : q ∣ a + j := by
      have : f j ∣ a + j := by simpa only [f, dite_eq_left hj] using (hcover j hj).choose_spec.2
      rwa [← hfeq] at this
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hq_ge : S.card ≤ q := hmin q (Finset.mem_erase.mp hq_mem).2
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · have hd : q ∣ j - i := by
        have hsub' := Nat.dvd_sub hqj hqi
        rwa [show a + j - (a + i) = j - i by omega] at hsub'
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : q ∣ i - j := by
        have hsub' := Nat.dvd_sub hqi hqj
        rwa [show a + i - (a + j) = i - j by omega] at hsub'
      have hle := Nat.le_of_dvd (by omega) hd
      omega
  exact ⟨hmult, lt_mul_of_multCount_lt hp_prime.pos (by omega)⟩

/-- Pigeonhole localization for `ZMod 2` prime locks: if every prime in `S` is at least `|S| + 1`,
then every `p ∈ S` has at most `|S|` multiples in `I_n` and satisfies `2 * n < (|S| + 1) * p`. -/
theorem legendre_lock_pigeonhole_F2 {n : ℕ} {S : Finset ℕ} (hlock : IsF2Lock n S)
    (_hs : 2 ≤ S.card) (hmin : ∀ p ∈ S, S.card + 1 ≤ p) :
    ∀ p ∈ S, multCount n p ≤ S.card ∧ 2 * n < (S.card + 1) * p := by
  classical
  obtain ⟨_, hsub, heven⟩ := isF2Lock_iff_even_sum.mp hlock
  intro p hp
  have hp_prime : p.Prime := prime_of_mem_primeSupport (hsub hp)
  have hmult : multCount n p ≤ S.card := by
    by_contra! hge
    obtain ⟨a, ha⟩ := exists_consecutive_multiples_of_le_multCount hp_prime.pos hge
    have hcover : ∀ i ∈ Finset.range (S.card + 1), ∃ q ∈ S, q ∣ a + i := by
      intro i hi
      by_cases hpa : p ∣ a + i
      · exact ⟨p, hp, hpa⟩
      · have hmi : p * (a + i) ∈ interval n := ha i (Finset.mem_range.mp hi)
        have h2 := heven (p * (a + i)) hmi
        have hai_ne : a + i ≠ 0 := by
          intro hz
          have := interval_pos hmi
          rw [hz, mul_zero] at this
          omega
        have hvp : (p * (a + i)).factorization p = 1 := by
          rw [Nat.factorization_mul hp_prime.ne_zero hai_ne, Finsupp.add_apply,
            hp_prime.factorization_self, Nat.factorization_eq_zero_of_not_dvd hpa, add_zero]
        rw [← Finset.add_sum_erase S (fun r ↦ (p * (a + i)).factorization r) hp, hvp] at h2
        have hsum_ne : ∑ q ∈ S.erase p, (p * (a + i)).factorization q ≠ 0 := by
          intro hz
          rw [hz, add_zero] at h2
          omega
        obtain ⟨q, hq, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
        have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hq).1
        have hq_mem : q ∈ S := (Finset.mem_erase.mp hq).2
        have hq_prime : q.Prime := prime_of_mem_primeSupport (hsub hq_mem)
        have hq_dvd : q ∣ p * (a + i) :=
          hq_prime.dvd_iff_one_le_factorization (interval_pos hmi).ne' |>.mpr (by omega)
        rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqa
        · exact (hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp)).elim
        · exact ⟨q, hq_mem, hqa⟩
    let f : ℕ → ℕ := fun i ↦ if hi : i ∈ Finset.range (S.card + 1) then (hcover i hi).choose else 0
    have hmaps : ∀ i ∈ Finset.range (S.card + 1), f i ∈ S := fun i hi ↦ by
      simp only [f, dite_eq_left hi]
      exact (hcover i hi).choose_spec.1
    have hlt : S.card < (Finset.range (S.card + 1)).card := by
      rw [Finset.card_range]
      omega
    obtain ⟨i, hi, j, hj, hij, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
    let q := f i
    have hq_mem : q ∈ S := hmaps i hi
    have hqi : q ∣ a + i := by
      simpa only [q, f, dite_eq_left hi] using (hcover i hi).choose_spec.2
    have hqj : q ∣ a + j := by
      have : f j ∣ a + j := by simpa only [f, dite_eq_left hj] using (hcover j hj).choose_spec.2
      rwa [← hfeq] at this
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hq_ge : S.card + 1 ≤ q := hmin q hq_mem
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · have hd : q ∣ j - i := by
        have hsub' := Nat.dvd_sub hqj hqi
        rwa [show a + j - (a + i) = j - i by omega] at hsub'
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    · have hd : q ∣ i - j := by
        have hsub' := Nat.dvd_sub hqi hqj
        rwa [show a + i - (a + j) = i - j by omega] at hsub'
      have hle := Nat.le_of_dvd (by omega) hd
      omega
  exact ⟨hmult, lt_mul_of_multCount_lt hp_prime.pos (by omega)⟩

/-- Degree-1 isolation of the `k = 2` product graph: for `n < 2 * p`, at most one odd `r`
satisfies `2 * p * r ∈ I_n`. -/
theorem legendre_k2_graph_deg_le_one {n p r₁ r₂ : ℕ} (_hn : 1 ≤ n) (hp : n < 2 * p)
    (hr₁ : Odd r₁) (hr₂ : Odd r₂)
    (h₁ : 2 * p * r₁ ∈ interval n) (h₂ : 2 * p * r₂ ∈ interval n) : r₁ = r₂ := by
  have hm₁ := mem_interval_iff.mp h₁
  have hm₂ := mem_interval_iff.mp h₂
  obtain ⟨k₁, rfl⟩ := hr₁
  obtain ⟨k₂, rfl⟩ := hr₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have : 2 * p * (2 * k₁ + 1) + 4 * p ≤ 2 * p * (2 * k₂ + 1) := by nlinarith
    omega
  · rfl
  · have : 2 * p * (2 * k₂ + 1) + 4 * p ≤ 2 * p * (2 * k₁ + 1) := by nlinarith
    omega

/-! ### Section 3: Complete Classification of Small-Support Locks (`∀ n ≥ 1`) -/

private lemma unit_valuation {n p : ℕ} (hp : p ∈ primeSupport n) :
    ∃ m ∈ interval n, m.factorization p = 1 := by
  have hp' := prime_of_mem_primeSupport hp
  by_cases hpn : p ≤ n
  · let a := n ^ 2 / p + 1
    have hm (i : ℕ) (hi : i < 2) : p * (a + i) ∈ interval n :=
      consecutive_multiples_mem hp'.pos (by omega) i hi
    have he : ∃ t, p * t ∈ interval n ∧ ¬ p ∣ t := by
      by_cases ha : p ∣ a
      · refine ⟨a + 1, hm 1 (by decide), fun hd ↦ hp'.ne_one ?_⟩
        have h := Nat.dvd_sub hd ha
        simpa using Nat.dvd_one.mp (show p ∣ 1 by simpa using h)
      · exact ⟨a, by simpa using hm 0 (by decide), ha⟩
    obtain ⟨t, ht, hnd⟩ := he
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp [mem_interval_iff] at ht
    refine ⟨p * t, ht, ?_⟩
    simp [Nat.factorization_mul hp'.ne_zero ht0, hp'.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hnd]
  · obtain ⟨m, hm, hd⟩ := exists_multiple_of_mem_primeSupport hp
    exact ⟨m, hm, large_prime_val_eq_one hm hp' (by omega) hd⟩

/-- A single prime has valuation one on some row and cannot support either kind of lock. -/
theorem legendre_no_single_prime_locks (n p : ℕ) :
    ¬ IsQLock n {p} ∧ ¬ IsF2Lock n {p} := by
  constructor
  · rintro ⟨_, hsub, c, hc, _, hv⟩
    have hp : p ∈ ({p} : Finset ℕ) := mem_singleton_self _
    obtain ⟨m, hm, hvp⟩ := unit_valuation (hsub hp)
    have hz : c p = 0 := by simpa [hvp] using hv m hm
    exact hc p hp hz
  · intro h
    obtain ⟨_, hsub, hv⟩ := isF2Lock_iff_even_sum.mp h
    obtain ⟨m, hm, hvp⟩ := unit_valuation (hsub (mem_singleton_self _))
    simpa [hvp] using hv m hm

private lemma q_cofactor_covered {n p t : ℕ} {S : Finset ℕ} (h : IsQLock n S)
    (hp : p ∈ S) (hm : p * t ∈ interval n) :
    ∃ r ∈ S.erase p, r ∣ t := by
  obtain ⟨_, hsub, c, hc, _, hv⟩ := h
  have hp' := prime_of_mem_primeSupport (hsub hp)
  have he := hv _ hm
  rw [← Finset.add_sum_erase S (fun r ↦ c r * ((p * t).factorization r : ℚ)) hp] at he
  have hz : ∑ r ∈ S.erase p, c r * ((p * t).factorization r : ℚ) ≠ 0 := by
    intro hz
    rw [hz, add_zero] at he
    have hpos := (hp'.dvd_iff_one_le_factorization (interval_pos hm).ne').mp (dvd_mul_right p t)
    have hne : ((p * t).factorization p : ℚ) ≠ 0 := by
      exact_mod_cast (show (p * t).factorization p ≠ 0 by omega)
    exact (mul_ne_zero (hc p hp) hne) he
  obtain ⟨r, hr, hvr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hr' := prime_of_mem_primeSupport (hsub (Finset.mem_erase.mp hr).2)
  have hd : r ∣ p * t := by
    by_contra hn
    simp [Nat.factorization_eq_zero_of_not_dvd hn] at hvr
  rcases hr'.dvd_mul.mp hd with hdp | hdt
  · exact ((Finset.mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq hr' hp').mp hdp)).elim
  · exact ⟨r, hr, hdt⟩

private lemma f2_cofactor_covered {n p t : ℕ} {S : Finset ℕ} (h : IsF2Lock n S)
    (hp : p ∈ S) (hm : p * t ∈ interval n) :
    ∃ r ∈ S, r ∣ t := by
  obtain ⟨_, hsub, hv⟩ := isF2Lock_iff_even_sum.mp h
  by_contra! hnone
  have hp' := prime_of_mem_primeSupport (hsub hp)
  have ht : t ≠ 0 := by
    rintro rfl
    simp [mem_interval_iff] at hm
  have hsum : ∑ r ∈ S, (p * t).factorization r = 1 := by
    rw [Finset.sum_eq_single p]
    · simp [Nat.factorization_mul hp'.ne_zero ht, hp'.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (hnone p hp)]
    · intro r hr hrp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      have hr' := prime_of_mem_primeSupport (hsub hr)
      rcases hr'.dvd_mul.mp hd with hdp | hdt
      · exact hrp ((Nat.prime_dvd_prime_iff_eq hr' hp').mp hdp)
      · exact hnone r hr hdt
    · simp [hp]
  have he := hv _ hm
  rw [hsum] at he
  omega

private def rowEval {K : Type} [Field K] (S : Finset ℕ) (c : ℕ → K) (m : ℕ) : K :=
  ∑ r ∈ S, c r * (m.factorization r : K)

private lemma rowEval_mul {K : Type} [Field K] (S : Finset ℕ) (c : ℕ → K)
    {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rowEval S c (a * b) = rowEval S c a + rowEval S c b := by
  simp [rowEval, Nat.factorization_mul ha hb, mul_add, Finset.sum_add_distrib]

private lemma rowEval_prime {K : Type} [Field K] {S : Finset ℕ} {c : ℕ → K}
    (hc : ∀ p, p ∉ S → c p = 0) {p : ℕ} (hp : p.Prime) : rowEval S c p = c p := by
  rw [rowEval, Finset.sum_eq_single p]
  · simp [hp.factorization_self]
  · intro r _ hr
    simp [hp.factorization, Finsupp.single_eq_of_ne hr]
  · intro h
    simp [hc p h]

private lemma small_lock_coefficients {K : Type} [Field K] {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hn' : n ≤ 7) {c : ℕ → K}
    (hodd : ∀ k : ℕ, Odd k → (k : K) ≠ 0)
    (hc : ∀ p, p ∉ S → c p = 0) (hv : ∀ m ∈ interval n, rowEval S c m = 0) :
    c 2 = 0 ∧ c 3 = 0 := by
  have h2 := rowEval_prime hc Nat.prime_two
  have h3 := rowEval_prime hc Nat.prime_three
  have h5 := rowEval_prime hc Nat.prime_five
  interval_cases n
  · exact ⟨h2 ▸ hv 2 (by decide), h3 ▸ hv 3 (by decide)⟩
  · have h8 := hv 8 (by decide)
    have h6 := hv 6 (by decide)
    change rowEval S c (2 * 2 * 2) = 0 at h8
    change rowEval S c (2 * 3) = 0 at h6
    simp only [rowEval_mul S c (by decide : 2 * 2 ≠ 0) (by decide : 2 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 3 ≠ 0), h2, h3] at h8 h6
    have h : (3 : K) * c 2 = 0 := by linear_combination h8
    have h' := (mul_eq_zero.mp h).resolve_left (hodd 3 (by decide))
    exact ⟨h', by simpa [h'] using h6⟩
  · have h10 := hv 10 (by decide)
    have h12 := hv 12 (by decide)
    have h15 := hv 15 (by decide)
    change rowEval S c (2 * 5) = 0 at h10
    change rowEval S c (2 * 2 * 3) = 0 at h12
    change rowEval S c (3 * 5) = 0 at h15
    simp only [rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 5 ≠ 0),
      rowEval_mul S c (by decide : 2 * 2 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 5 ≠ 0), h2, h3, h5] at h10 h12 h15
    have h : (3 : K) * c 2 = 0 := by linear_combination h12 + h10 - h15
    have h' := (mul_eq_zero.mp h).resolve_left (hodd 3 (by decide))
    exact ⟨h', by simpa [h'] using h12⟩
  · have h18 := hv 18 (by decide)
    have h24 := hv 24 (by decide)
    change rowEval S c (2 * (3 * 3)) = 0 at h18
    change rowEval S c (2 * (2 * 2) * 3) = 0 at h24
    simp only [rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 3 * 3 ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 * (2 * 2) ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 * 2 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0), h2, h3] at h18 h24
    have h : (5 : K) * c 2 = 0 := by linear_combination 2 * h24 - h18
    have h' := (mul_eq_zero.mp h).resolve_left (hodd 5 (by decide))
    exact ⟨h', by simpa [h'] using h24⟩
  · have h27 := hv 27 (by decide)
    have h32 := hv 32 (by decide)
    change rowEval S c (3 * (3 * 3)) = 0 at h27
    change rowEval S c (2 * ((2 * 2) * (2 * 2))) = 0 at h32
    simp only [rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 * 3 ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : (2 * 2) * (2 * 2) ≠ 0),
      rowEval_mul S c (by decide : 2 * 2 ≠ 0) (by decide : 2 * 2 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0), h2, h3] at h27 h32
    have h : (5 : K) * c 2 = 0 := by linear_combination h32
    have h' : (3 : K) * c 3 = 0 := by linear_combination h27
    exact ⟨(mul_eq_zero.mp h).resolve_left (hodd 5 (by decide)),
      (mul_eq_zero.mp h').resolve_left (hodd 3 (by decide))⟩
  · have h40 := hv 40 (by decide)
    have h45 := hv 45 (by decide)
    have h48 := hv 48 (by decide)
    change rowEval S c (2 * (2 * 2) * 5) = 0 at h40
    change rowEval S c (3 * 3 * 5) = 0 at h45
    change rowEval S c ((2 * 2) * (2 * 2) * 3) = 0 at h48
    simp only [rowEval_mul S c (by decide : 2 * (2 * 2) ≠ 0) (by decide : 5 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 * 2 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0),
      rowEval_mul S c (by decide : 3 * 3 ≠ 0) (by decide : 5 ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : (2 * 2) * (2 * 2) ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 * 2 ≠ 0) (by decide : 2 * 2 ≠ 0), h2, h3, h5] at h40 h45 h48
    have h : (11 : K) * c 2 = 0 := by linear_combination h40 - h45 + 2 * h48
    have h' := (mul_eq_zero.mp h).resolve_left (hodd 11 (by decide))
    exact ⟨h', by simpa [h'] using h48⟩
  · have h50 := hv 50 (by decide)
    have h54 := hv 54 (by decide)
    have h60 := hv 60 (by decide)
    change rowEval S c (2 * (5 * 5)) = 0 at h50
    change rowEval S c (2 * (3 * (3 * 3))) = 0 at h54
    change rowEval S c (2 * 2 * 3 * 5) = 0 at h60
    simp only [rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 5 * 5 ≠ 0),
      rowEval_mul S c (by decide : 5 ≠ 0) (by decide : 5 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 3 * (3 * 3) ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 * 3 ≠ 0),
      rowEval_mul S c (by decide : 3 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 * 2 * 3 ≠ 0) (by decide : 5 ≠ 0),
      rowEval_mul S c (by decide : 2 * 2 ≠ 0) (by decide : 3 ≠ 0),
      rowEval_mul S c (by decide : 2 ≠ 0) (by decide : 2 ≠ 0), h2, h3, h5] at h50 h54 h60
    have h : (7 : K) * c 2 = 0 := by linear_combination 6 * h60 - 3 * h50 - 2 * h54
    have h' : (7 : K) * c 3 = 0 := by linear_combination 3 * h54 - 2 * h60 + h50
    exact ⟨(mul_eq_zero.mp h).resolve_left (hodd 7 (by decide)),
      (mul_eq_zero.mp h').resolve_left (hodd 7 (by decide))⟩

private lemma small_q {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7)
    (h : IsQLock n S) : 2 ∉ S ∧ 3 ∉ S := by
  obtain ⟨_, _, c, hne, hc, hv⟩ := h
  have hz := small_lock_coefficients hn hn' (K := ℚ)
    (fun k hk ↦ by exact_mod_cast (show k ≠ 0 by rintro rfl; simp at hk)) hc hv
  exact ⟨fun hm ↦ hne 2 hm hz.1, fun hm ↦ hne 3 hm hz.2⟩

private lemma small_f2 {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hn' : n ≤ 7)
    (h : IsF2Lock n S) : 2 ∉ S ∧ 3 ∉ S := by
  obtain ⟨_, _, c, hne, hc, hv⟩ := h
  have hz := small_lock_coefficients hn hn' (K := ZMod 2)
    (fun k hk hz ↦ (Nat.not_even_iff_odd.mpr hk)
      (even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff k 2).mp hz))) hc hv
  exact ⟨fun hm ↦ hne 2 hm hz.1, fun hm ↦ hne 3 hm hz.2⟩

private lemma card_window_divisors {a step q lo hi : ℕ} (hstep : q.Coprime step)
    (hlen : hi ≤ lo + q) (T : Finset ℕ)
    (hT : ∀ i ∈ T, lo ≤ i ∧ i < hi ∧ q ∣ a + step * i) : T.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi' j hj'
  obtain ⟨hil, hiu, hid⟩ := hT i hi'
  obtain ⟨hjl, hju, hjd⟩ := hT j hj'
  have hnot (x y : ℕ) (hxy : x < y) (hyl : y < hi) (hxl : lo ≤ x)
      (hxd : q ∣ a + step * x) (hyd : q ∣ a + step * y) : False := by
    have hh := Nat.dvd_sub hyd hxd
    rw [show a + step * y - (a + step * x) = step * (y - x) by
      rw [Nat.mul_sub_left_distrib, Nat.add_sub_add_left]] at hh
    have hh' := hstep.dvd_of_dvd_mul_left hh
    have := Nat.le_of_dvd (show 0 < y - x by omega) hh'
    omega
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hnot i j hij hju hil hid hjd).elim
  · exact hij
  · exact (hnot j i hij hiu hjl hjd hid).elim

private lemma card_divisor_indices {a step k q : ℕ} (hstep : q.Coprime step) (hlen : k ≤ q) :
    ((range k).filter (fun i ↦ q ∣ a + step * i)).card ≤ 1 :=
  card_window_divisors (a := a) (lo := 0) (hi := k) hstep (by omega) _ (by simp)

private lemma card_divisor_indices_le_two {a step k q : ℕ} (hstep : q.Coprime step)
    (hlen : k ≤ 2 * q) : ((range k).filter (fun i ↦ q ∣ a + step * i)).card ≤ 2 := by
  let T := (range k).filter (fun i ↦ q ∣ a + step * i)
  have hlo : (T.filter (· < q)).card ≤ 1 :=
    card_window_divisors (a := a) (lo := 0) (hi := q) hstep (by simp) _ (by
      intro i hi
      simp only [T, mem_filter, mem_range] at hi
      exact ⟨Nat.zero_le _, hi.2, hi.1.2⟩)
  have hhi : (T.filter (fun i ↦ ¬ i < q)).card ≤ 1 :=
    card_window_divisors (lo := q) hstep (by omega : k ≤ q + q) _ (by
      intro i hi
      simp only [T, mem_filter, mem_range] at hi
      exact ⟨by omega, hi.1.1, hi.1.2⟩)
  have he := Finset.card_filter_add_card_filter_not (s := T) (· < q)
  change T.card ≤ 2
  omega

private lemma window_cover_bound {a step k : ℕ} {T : Finset ℕ} {cap : ℕ → ℕ}
    (hcover : ∀ i < k, ∃ q ∈ T, q ∣ a + step * i)
    (hcap : ∀ q ∈ T, ((range k).filter (fun i ↦ q ∣ a + step * i)).card ≤ cap q) :
    k ≤ ∑ q ∈ T, cap q := by
  have hsub : range k ⊆ T.biUnion (fun q ↦ (range k).filter (fun i ↦ q ∣ a + step * i)) := by
    intro i hi
    obtain ⟨q, hq, hd⟩ := hcover _ (mem_range.mp hi)
    exact Finset.mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hi, hd⟩⟩
  have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hcap))
  simpa only [Finset.card_range] using h

private lemma primes_q_large {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hs : S.card ≤ 4)
    (h : IsQLock n S) : ∀ p ∈ S, 5 ≤ p := by
  have hprime := fun p hp ↦ prime_of_mem_primeSupport (h.2.1 (show p ∈ S from hp))
  have h2 : 2 ∉ S := by
    intro hm
    by_cases hn' : n ≤ 7
    · exact (small_q hn hn' h).1 hm
    have h6 : 6 * 2 ≤ 2 * n := by omega
    let a := n ^ 2 / 2 + 1
    have hcover (i : ℕ) (hi : i < 6) : ∃ q ∈ S.erase 2, q ∣ a + 1 * i := by
      simpa only [one_mul] using q_cofactor_covered h hm
        (consecutive_multiples_mem (by decide) h6 i hi)
    have hcap (q : ℕ) (hq : q ∈ S.erase 2) :
        ((range 6).filter (fun i ↦ q ∣ a + 1 * i)).card ≤
          1 + (if q = 3 then 1 else 0) + (if q = 5 then 1 else 0) := by
      have hq' := hprime q (mem_erase.mp hq).2
      have hq2 := (mem_erase.mp hq).1
      by_cases hlt : q < 6
      · have he : q = 3 ∨ q = 5 := by
          have := hq'.two_le
          interval_cases q
          · exact (hq2 rfl).elim
          · exact Or.inl rfl
          · norm_num at hq'
          · exact Or.inr rfl
        rcases he with rfl | rfl <;>
          simpa using (card_divisor_indices_le_two (a := a) (Nat.coprime_one_right _) (by decide))
      · have hc := card_divisor_indices (a := a) (Nat.coprime_one_right q) (show 6 ≤ q by omega)
        exact hc.trans (by omega)
    have hc := window_cover_bound hcover hcap
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hc
    simp [Finset.card_erase_of_mem hm] at hc
    split at hc <;> split at hc <;> omega
  have h3 : 3 ∉ S := by
    intro hm
    by_cases hn' : n ≤ 7
    · exact (small_q hn hn' h).2 hm
    have h4 : 4 * 3 ≤ 2 * n := by omega
    let a := n ^ 2 / 3 + 1
    have hcover (i : ℕ) (hi : i < 4) : ∃ q ∈ S.erase 3, q ∣ a + 1 * i := by
      simpa only [one_mul] using q_cofactor_covered h hm
        (consecutive_multiples_mem (by decide) h4 i hi)
    have hcap (q : ℕ) (hq : q ∈ S.erase 3) :
        ((range 4).filter (fun i ↦ q ∣ a + 1 * i)).card ≤ 1 := by
      have hh := (mem_erase.mp hq)
      have := (hprime q hh.2).two_le
      have hq2 : q ≠ 2 := fun he ↦ h2 (he ▸ hh.2)
      exact card_divisor_indices (Nat.coprime_one_right q) (by omega)
    have hc := window_cover_bound hcover hcap
    simp [Finset.card_erase_of_mem hm] at hc
    omega
  intro p hp
  have h' := hprime p hp
  have h2' : p ≠ 2 := fun he ↦ h2 (he ▸ hp)
  have h3' : p ≠ 3 := fun he ↦ h3 (he ▸ hp)
  by_contra! hlt
  have := h'.two_le
  interval_cases p
  · exact h2' rfl
  · exact h3' rfl
  · norm_num at h'

private lemma primes_f2_large {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hs : S.card ≤ 3)
    (h : IsF2Lock n S) : (2 ∉ S) ∧ (S.card = 3 → 3 ∉ S) := by
  have hprime := fun p hp ↦ prime_of_mem_primeSupport (h.2.1 (show p ∈ S from hp))
  have h2 : 2 ∉ S := by
    intro hm
    by_cases hn' : n ≤ 7
    · exact (small_f2 hn hn' h).1 hm
    let a0 := n ^ 2 / 2 + 1
    let j := (a0 + 1) % 2
    let a := a0 + j
    have ha : a % 2 = 1 := by dsimp [a, j]; omega
    have h6 : 6 * 2 ≤ 2 * n := by omega
    have hcover (i : ℕ) (hi : i < 3) : ∃ q ∈ S.erase 2, q ∣ a + 2 * i := by
      have hmi : 2 * (a + 2 * i) ∈ interval n := by
        have hji : j + 2 * i < 6 := by dsimp [j]; omega
        simpa only [a, a0, add_assoc] using consecutive_multiples_mem (by decide) h6 _ hji
      obtain ⟨q, hq, hd⟩ := f2_cofactor_covered h hm hmi
      have hq₂ : q ≠ 2 := by
        rintro rfl
        rw [Nat.dvd_iff_mod_eq_zero] at hd
        omega
      exact ⟨q, mem_erase.mpr ⟨hq₂, hq⟩, hd⟩
    have hcap (q : ℕ) (hq : q ∈ S.erase 2) :
        ((range 3).filter (fun i ↦ q ∣ a + 2 * i)).card ≤ 1 := by
      have hq' := mem_erase.mp hq
      have hpr := hprime q hq'.2
      have h3 := hpr.two_le
      exact card_divisor_indices ((Nat.coprime_primes hpr Nat.prime_two).mpr hq'.1) (by omega)
    have hc := window_cover_bound hcover hcap
    simp [Finset.card_erase_of_mem hm] at hc
    omega
  refine ⟨h2, fun _ hm ↦ ?_⟩
  by_cases hn' : n ≤ 7
  · exact (small_f2 hn hn' h).2 hm
  let a := n ^ 2 / 3 + 1
  have h5 : 5 * 3 ≤ 2 * n := by omega
  have hcover (i : ℕ) (hi : i < 5) : ∃ q ∈ S, q ∣ a + 1 * i := by
    simpa only [one_mul] using f2_cofactor_covered h hm
      (consecutive_multiples_mem (by decide) h5 i hi)
  have hcap (q : ℕ) (hq : q ∈ S) :
      ((range 5).filter (fun i ↦ q ∣ a + 1 * i)).card ≤ 1 + (if q = 3 then 1 else 0) := by
    by_cases hq3 : q = 3
    · subst q
      simpa using card_divisor_indices_le_two (a := a)
        (Nat.coprime_one_right 3) (by decide : 5 ≤ 2 * 3)
    · have hq2 : q ≠ 2 := fun he ↦ h2 (he ▸ hq)
      have hq' := hprime q hq
      have hge : 5 ≤ q := by
        by_contra! hlt
        have := hq'.two_le
        interval_cases q
        · exact hq2 rfl
        · exact hq3 rfl
        · norm_num at hq'
      simpa [hq3] using card_divisor_indices (a := a) (Nat.coprime_one_right q) hge
  have hc := window_cover_bound hcover hcap
  rw [Finset.sum_add_distrib] at hc
  simp at hc
  split at hc <;> omega

private structure RoughLock (n : ℕ) (S : Finset ℕ) : Prop where
  primes : ∀ p ∈ S, p.Prime
  odd : ∀ p ∈ S, Odd p
  rough : ∀ p ∈ S, n < 2 * p
  support : ∀ p ∈ S, ∃ m ∈ interval n, p ∣ m
  cover : ∀ p ∈ S, ∀ t, p * t ∈ interval n → ∃ r ∈ S, r ∣ t

private lemma mul_mem_between {n p x y z : ℕ} (hx : p * x ∈ interval n)
    (hz : p * z ∈ interval n) (hxy : x ≤ y) (hyz : y ≤ z) : p * y ∈ interval n := by
  exact mem_interval_iff.mpr ⟨(mem_interval_iff.mp hx).1.trans_le (Nat.mul_le_mul_left p hxy),
    (Nat.mul_le_mul_left p hyz).trans (mem_interval_iff.mp hz).2⟩

private lemma rough_product_bound {n p r k : ℕ} (hp : n < 2 * p) (hr : n < 2 * r)
    (hm : p * r * k ∈ interval n) : k < 4 := by
  have hh := Nat.mul_le_mul (show n + 1 ≤ 2 * p by omega) (show n + 1 ≤ 2 * r by omega)
  have hhi := (mem_interval_lt_sq.mp hm).2
  by_contra! h
  have hh' := Nat.mul_le_mul_left (p * r) h
  nlinarith only [hh, hh', hhi]

private lemma cross_multiplier_eq_one {n p q k : ℕ} (hp : n < 2 * p) (hq : n < q)
    (hm : p * q * k ∈ interval n) : k = 1 := by
  have hk : 0 < k := by
    by_contra! h0
    have hz : k = 0 := by omega
    subst k
    simp [mem_interval_iff] at hm
  have hh := Nat.mul_le_mul (show n + 1 ≤ 2 * p by omega) (show n + 1 ≤ q by omega)
  have hhi := (mem_interval_lt_sq.mp hm).2
  by_contra h
  have hh' := Nat.mul_le_mul_left (p * q) (show 2 ≤ k by omega)
  nlinarith only [hh, hh', hhi]

private lemma small_pair_multiplier {n p r k : ℕ} (hp : p ≤ n) (hr : r ≤ n)
    (hm : p * r * k ∈ interval n) : 2 ≤ k := by
  have hlo := (mem_interval_iff.mp hm).1
  by_contra! h
  have hu := Nat.mul_le_mul (Nat.mul_le_mul hp hr) (show k ≤ 1 by omega)
  nlinarith only [hu, hlo]

private lemma rough_cross_unique {n p r q : ℕ} (hq : n < q) (hp : Odd p) (hr : Odd r)
    (hm : p * q ∈ interval n) (hm' : r * q ∈ interval n) : p = r := by
  have hlo := mem_interval_iff.mp hm
  have hhi := mem_interval_iff.mp hm'
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hr
  rcases lt_trichotomy p r with h | h | h
  · have hh := Nat.mul_le_mul_right q (show p + 2 ≤ r by omega)
    exfalso
    nlinarith only [hh, hlo.1, hhi.2, hq]
  · exact h
  · have hh := Nat.mul_le_mul_right q (show r + 2 ≤ p by omega)
    exfalso
    nlinarith only [hh, hlo.2, hhi.1, hq]

private lemma RoughLock.large_row {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {q t : ℕ} (hq : q ∈ S) (hqn : n < q) (hm : q * t ∈ interval n) :
    t ∈ S ∧ t ≤ n := by
  obtain ⟨r, hr, k, hk⟩ := h.cover q hq t hm
  have hm' : r * q * k ∈ interval n := by
    simpa only [hk, mul_assoc, mul_comm, mul_left_comm] using hm
  have hk' := cross_multiplier_eq_one (h.rough r hr) hqn hm'
  have he : t = r := by simpa [hk'] using hk
  rw [he] at hm ⊢
  refine ⟨hr, ?_⟩
  by_contra! hnr
  have hh := Nat.mul_le_mul hqn hnr
  have hhi := (mem_interval_lt_sq.mp hm).2
  nlinarith only [hh, hhi]

private lemma even_cofactor_exists {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n) :
    ∃ t, p * (2 * t) ∈ interval n := by
  obtain ⟨hl, hu⟩ := first_multiple_gt (n := n) (show 0 < 2 * p by omega)
  refine ⟨n ^ 2 / (2 * p) + 1, mem_interval_iff.mpr ⟨?_, ?_⟩⟩
  · simpa only [mul_assoc, mul_comm 2 p] using hl
  · have he := hu.trans (Nat.add_le_add_left (show 2 * p ≤ 2 * n by omega) _)
    simpa only [mul_assoc, mul_comm 2 p] using he

private lemma RoughLock.even_row {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p a : ℕ} (hp : p ∈ S) (hm : p * (2 * a) ∈ interval n) : a ∈ S ∧ a ≤ n := by
  obtain ⟨r, hr, k, hk⟩ := h.cover p hp _ hm
  have hm' : p * r * k ∈ interval n := by simpa only [mul_assoc, ← hk] using hm
  have hk4 := rough_product_bound (h.rough p hp) (h.rough r hr) hm'
  obtain ⟨b, hb⟩ := h.odd r hr
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp [mem_interval_iff] at hm'
  have hk2 : k = 2 := by
    interval_cases k <;> simp_all <;> omega
  have ha : a = r := by rw [hk2, mul_comm r 2] at hk; omega
  subst a
  have hn : 1 ≤ n := by
    by_contra! h0
    interval_cases n
    simp [mem_interval_iff] at hm
    omega
  exact ⟨hr, legendre_even_cofactor_smooth hn (h.rough p hp) hm⟩

private lemma RoughLock.even_unique {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p r s : ℕ} (hp : p ∈ S) (hr : p * (2 * r) ∈ interval n)
    (hs : p * (2 * s) ∈ interval n) : r = s :=
  legendre_k2_graph_deg_le_one (by
    by_contra! h0
    interval_cases n
    simp [mem_interval_iff] at hr
    omega)
    (h.rough p hp) (h.odd r (h.even_row hp hr).1) (h.odd s (h.even_row hp hs).1)
    (by simpa only [mul_assoc, mul_comm 2 p] using hr)
    (by simpa only [mul_assoc, mul_comm 2 p] using hs)

private lemma adjacent_exists {n p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r)
    (hpn : p ≤ n) (hc : p * (2 * r) ∈ interval n) :
    p * (2 * r - 1) ∈ interval n ∨ p * (2 * r + 1) ∈ interval n := by
  have hc' := mem_interval_iff.mp hc
  by_contra! h
  obtain ⟨hl, hu⟩ := h
  simp only [mem_interval_iff] at hl hu
  have hel : p * (2 * r - 1) + p = p * (2 * r) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, show 2 * r - 1 + 1 = 2 * r by omega]
  have heu : p * (2 * r + 1) = p * (2 * r) + p := by ring
  omega

private lemma RoughLock.odd_row_adjacent {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p r t : ℕ} (hp : p ∈ S) (hr : 1 ≤ r) (hc : p * (2 * r) ∈ interval n)
    (hm : p * t ∈ interval n) (ht : Odd t) : t = 2 * r - 1 ∨ t = 2 * r + 1 := by
  obtain ⟨u, hu⟩ := ht
  by_contra! hh
  rcases lt_or_ge t (2 * r) with hl | hl
  · have he : 2 * (r - 1) < 2 * r := by omega
    have hm' := mul_mem_between hm hc (show t ≤ 2 * (r - 1) by omega) he.le
    have := h.even_unique hp hm' hc
    omega
  · have he : 2 * r < 2 * (r + 1) := by omega
    have hm' := mul_mem_between hc hm he.le (show 2 * (r + 1) ≤ t by omega)
    have := h.even_unique hp hm' hc
    omega

private lemma RoughLock.odd_row {n : ℕ} {S : Finset ℕ} (h : RoughLock n S) {p t r : ℕ}
    (hp : p ∈ S) (hpn : p ≤ n) (hr : r ∈ S) (hd : r ∣ t)
    (hm : p * t ∈ interval n) (ht : Odd t) :
    (n < r ∧ t = r) ∨ (r ≤ n ∧ t = 3 * r) := by
  obtain ⟨k, rfl⟩ := hd
  have hm' : p * r * k ∈ interval n := by simpa only [mul_assoc] using hm
  by_cases hrn : n < r
  · exact Or.inl ⟨hrn, by rw [cross_multiplier_eq_one (h.rough p hp) hrn hm', mul_one]⟩
  have hkl := small_pair_multiplier hpn (by omega : r ≤ n) hm'
  have hku := rough_product_bound (h.rough p hp) (h.rough r hr) hm'
  have hkodd := (Nat.odd_mul.mp ht).2
  obtain ⟨j, hj⟩ := hkodd
  right
  exact ⟨by omega, by rw [show k = 3 by omega, mul_comm]⟩

private lemma RoughLock.first_cross {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p r : ℕ} (hp : p ∈ S) (hpn : p ≤ n) (hr : r ∈ S) (hc : p * (2 * r) ∈ interval n)
    (hmin : ∀ s ∈ S, s ≤ n → r ≤ s) :
    ∃ q ∈ S, n < q ∧ (q = 2 * r - 1 ∨ q = 2 * r + 1) ∧ p * q ∈ interval n := by
  have hr' := (h.primes r hr).two_le
  obtain ⟨t, hsign, hm⟩ : ∃ t, (t = 2 * r - 1 ∨ t = 2 * r + 1) ∧ p * t ∈ interval n := by
    rcases adjacent_exists (h.primes p hp).pos (by omega) hpn hc with hl | hu
    · exact ⟨_, Or.inl rfl, hl⟩
    · exact ⟨_, Or.inr rfl, hu⟩
  have ht : Odd t := by
    rcases hsign with rfl | rfl
    · exact ⟨r - 1, by omega⟩
    · exact ⟨r, rfl⟩
  obtain ⟨s, hs, hd⟩ := h.cover p hp t hm
  rcases h.odd_row hp hpn hs hd hm ht with ⟨hsn, htq⟩ | ⟨hsn, he⟩
  · exact ⟨s, hs, hsn, htq ▸ hsign, htq ▸ hm⟩
  · have := hmin s hs hsn
    rcases hsign with he' | he' <;> omega

private lemma exists_small {n : ℕ} {S : Finset ℕ} (h : RoughLock n S) (hne : S.Nonempty) :
    (S.filter (· ≤ n)).Nonempty := by
  obtain ⟨p, hp⟩ := hne
  by_cases hpn : p ≤ n
  · exact ⟨p, mem_filter.mpr ⟨hp, hpn⟩⟩
  obtain ⟨m, hm, t, rfl⟩ := h.support p hp
  obtain ⟨ht, htn⟩ := h.large_row hp (by omega) hm
  exact ⟨t, mem_filter.mpr ⟨ht, htn⟩⟩

private lemma q_rough {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h : IsQLock n S)
    (hs : 2 ≤ S.card) (hs' : S.card ≤ 4) : RoughLock n S := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp ↦ prime_of_mem_primeSupport (h.2.1 hp)
  have h5 := primes_q_large hn hs' h
  refine ⟨hpr, ?_, ?_, fun _ hp ↦ exists_multiple_of_mem_primeSupport (h.2.1 hp), ?_⟩
  · intro p hp
    have hh := (hpr p hp).eq_two_or_odd
    have := h5 p hp
    exact ⟨p / 2, by omega⟩
  · intro p hp
    have hmin (q : ℕ) (hq : q ∈ S) : S.card ≤ q := by
      have := h5 q hq
      omega
    have hh := (legendre_lock_pigeonhole_Q h hs hmin p hp).2
    have hm := Nat.mul_le_mul_right p hs'
    omega
  · intro p hp t ht
    obtain ⟨r, hr, hd⟩ := q_cofactor_covered h hp ht
    exact ⟨r, (mem_erase.mp hr).2, hd⟩

private lemma f2_rough {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (h : IsF2Lock n S)
    (hs : 2 ≤ S.card) (hs' : S.card ≤ 3) : RoughLock n S := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp ↦ prime_of_mem_primeSupport (h.2.1 hp)
  obtain ⟨h2, h3⟩ := primes_f2_large hn hs' h
  have hmin (p : ℕ) (hp : p ∈ S) : S.card + 1 ≤ p := by
    have hp₂ := (hpr p hp).two_le
    have hpne : p ≠ 2 := fun he ↦ h2 (he ▸ hp)
    by_contra! hlt
    have hp3 : p = 3 := by omega
    exact h3 (by omega) (hp3 ▸ hp)
  refine ⟨hpr, ?_, ?_, fun _ hp ↦ exists_multiple_of_mem_primeSupport (h.2.1 hp),
    fun _ hp _ hm ↦ f2_cofactor_covered h hp hm⟩
  · intro p hp
    have hh := (hpr p hp).eq_two_or_odd
    have hpne : p ≠ 2 := fun he ↦ h2 (he ▸ hp)
    exact ⟨p / 2, by omega⟩
  · intro p hp
    have hh := (legendre_lock_pigeonhole_F2 h hs hmin p hp).2
    have hm := Nat.mul_le_mul_right p (show S.card + 1 ≤ 4 by omega)
    omega

private lemma mul_even_swap {n p r : ℕ} (hm : p * (2 * r) ∈ interval n) :
    r * (2 * p) ∈ interval n := by simpa only [mul_assoc, mul_comm, mul_left_comm] using hm

private lemma prime_odd_ne_two {p : ℕ} (hp : Odd p) : p ≠ 2 := by
  obtain ⟨a, ha⟩ := hp
  omega

private lemma RoughLock.even_mate {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p : ℕ} (hp : p ∈ S) (hpn : p ≤ n) :
    ∃ r ∈ S, r ≤ n ∧ p * (2 * r) ∈ interval n := by
  obtain ⟨r, hr⟩ := even_cofactor_exists (h.primes p hp).pos hpn
  exact ⟨r, (h.even_row hp hr).1, (h.even_row hp hr).2, hr⟩

private lemma RoughLock.pick_first {n : ℕ} {S : Finset ℕ} (h : RoughLock n S) (hne : S.Nonempty) :
    ∃ p ∈ S, p ≤ n ∧ (∀ t ∈ S, t ≤ n → p ≤ t) := by
  let T := S.filter (· ≤ n)
  have he : T.Nonempty := exists_small h hne
  let p := T.min' he
  obtain ⟨hp, hpn⟩ := mem_filter.mp (T.min'_mem he)
  exact ⟨p, hp, hpn, fun t ht htn ↦ T.min'_le t (mem_filter.mpr ⟨ht, htn⟩)⟩

private lemma no_q_even_loop {n : ℕ} {S : Finset ℕ} (h : IsQLock n S) (hR : RoughLock n S)
    {p : ℕ} (hp : p ∈ S) (hm : p * (2 * p) ∈ interval n) : False := by
  obtain ⟨r, hr, hd⟩ := q_cofactor_covered h hp hm
  obtain ⟨hne, hrS⟩ := mem_erase.mp hr
  have hpr := hR.primes r hrS
  rcases hpr.dvd_mul.mp hd with h2 | hdp
  · exact prime_odd_ne_two (hR.odd r hrS) ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h2)
  · exact hne ((Nat.prime_dvd_prime_iff_eq hpr (hR.primes p hp)).mp hdp)

private lemma RoughLock.large_only {n : ℕ} {S : Finset ℕ} (h : RoughLock n S)
    {p q m : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hqn : n < q)
    (hc : p * q ∈ interval n) (hm : m ∈ interval n) (hd : q ∣ m) : m = p * q := by
  obtain ⟨t, rfl⟩ := hd
  have ht := (h.large_row hq hqn hm).1
  have hm' : t * q ∈ interval n := by rwa [mul_comm]
  have he := rough_cross_unique hqn (h.odd t ht) (h.odd p hp) hm' hc
  rw [he, mul_comm]

private lemma odd_adjacent_cofactor {r : ℕ} (hr : 1 ≤ r) {t : ℕ}
    (ht : t = 2 * r - 1 ∨ t = 2 * r + 1) : Odd t := by
  rcases ht with rfl | rfl
  · exact ⟨r - 1, by omega⟩
  · exact ⟨r, rfl⟩

private lemma exists_odd_neighbor {n p r : ℕ} (hp : 0 < p) (hr : 1 ≤ r)
    (hpn : p ≤ n) (hc : p * (2 * r) ∈ interval n) :
    ∃ t, Odd t ∧ p * t ∈ interval n := by
  rcases adjacent_exists hp hr hpn hc with hl | hu
  · exact ⟨_, odd_adjacent_cofactor hr (Or.inl rfl), hl⟩
  · exact ⟨_, odd_adjacent_cofactor hr (Or.inr rfl), hu⟩

private lemma f2_type1_forward {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hs : S.card = 2)
    (h : IsF2Lock n S) :
    ∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ (q = 2 * p + 1 ∨ q = 2 * p - 1) ∧ S = {p, q} ∧
      (interval n).filter (p ∣ ·) = {2 * p ^ 2, p * q} := by
  have hR := f2_rough hn h (by omega) (by omega)
  obtain ⟨p, hp, hpn, hmin⟩ := hR.pick_first h.1
  obtain ⟨r, hr, hrn, hc⟩ := hR.even_mate hp hpn
  obtain ⟨q, hq, hqn, hsign, hcross⟩ :=
    hR.first_cross hr hrn hp (mul_even_swap hc) hmin
  have hpq : p ≠ q := by omega
  have hset : S = {p, q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hp, hq]
    · simp [hs, hpq]
  have he : r = p := by
    have hh : r = p ∨ r = q := by simpa [hset] using hr
    omega
  subst r
  refine ⟨p, q, hR.primes p hp, hR.primes q hq, hR.odd p hp, hsign.symm, hset, ?_⟩
  have hp' := (hR.primes p hp).two_le
  have hc' : 2 * p ^ 2 = p * (2 * p) := by ring
  ext m
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hm, t, rfl⟩
    rcases Nat.even_or_odd t with ⟨u, hu⟩ | ht
    · rw [hu, ← two_mul] at hm ⊢
      have hh := hR.even_unique hp hm hc
      exact Or.inl (by rw [hh, hc'])
    · have hnear := hR.odd_row_adjacent hp (by omega) hc hm ht
      obtain ⟨s, hs', hd⟩ := hR.cover p hp _ hm
      rcases hR.odd_row hp hpn hs' hd hm ht with ⟨hsn, htq⟩ | ⟨hsn, htq⟩
      · have : s = p ∨ s = q := by simpa [hset] using hs'
        have : s = q := by omega
        exact Or.inr (by rw [htq, this])
      · have : s = p ∨ s = q := by simpa [hset] using hs'
        have : s = p := by omega
        rcases hnear with hnear | hnear <;> omega
  · rintro (rfl | rfl)
    · rw [hc']
      exact ⟨hc, dvd_mul_right _ _⟩
    · exact ⟨hcross, dvd_mul_right _ _⟩

private lemma type_one_f2_from_cross {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hB : p * q ∈ interval n)
    (he : ∀ m ∈ interval n, 2 ∣ m.factorization p + m.factorization q) : IsF2Lock n {p, q} := by
  apply isF2Lock_iff_even_sum.mpr
  refine ⟨by simp, ?_, fun m hm ↦ ?_⟩
  · have hpS := mem_primeSupport_of_dvd hB hp (dvd_mul_right p q)
    have hqS := mem_primeSupport_of_dvd hB hq (dvd_mul_left q p)
    simp [Finset.insert_subset_iff, hpS, hqS]
  · simpa [Finset.sum_insert, hpq] using he m hm

/-- Two-prime parity locks are exactly the Type I Cunningham incidences. -/
theorem legendre_two_prime_F2_lock_iff_type1 {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hs : S.card = 2) :
    IsF2Lock n S ↔
      ∃ p q, p.Prime ∧ q.Prime ∧ Odd p ∧ (q = 2 * p + 1 ∨ q = 2 * p - 1) ∧ S = {p, q} ∧
        (interval n).filter (p ∣ ·) = {2 * p ^ 2, p * q} := by
  refine ⟨f2_type1_forward hn hs, ?_⟩
  rintro ⟨p, q, hp, hq, hodd, hsign, rfl, hfilter⟩
  have hpq : p ≠ q := by
    have := hp.two_le
    rcases hsign with hh | hh <;> omega
  have hA : 2 * p ^ 2 ∈ interval n := by
    have hm : 2 * p ^ 2 ∈ (interval n).filter (p ∣ ·) := by rw [hfilter]; simp
    exact (mem_filter.mp hm).1
  have hB : p * q ∈ interval n := by
    have hm : p * q ∈ (interval n).filter (p ∣ ·) := by rw [hfilter]; simp
    exact (mem_filter.mp hm).1
  have honly (m : ℕ) (hm : m ∈ interval n) (hd : p ∣ m) :
      m = 2 * p ^ 2 ∨ m = p * q := by
    have hh := mem_filter.mpr ⟨hm, hd⟩
    rw [hfilter] at hh
    simpa using hh
  have hrel : q = 2 * p + 1 ∨ q + 1 = 2 * p := by
    have := hp.two_le
    rcases hsign with hh | hh <;> omega
  have he := (cunningham_type1_exact_multiples hp hq (prime_odd_ne_two hodd) hrel hA hB honly).2
  exact type_one_f2_from_cross hp hq hpq hB he

/-- The Type I lock at 705 gives a characteristic-two star with a nonzero small-prime
coefficient. The rational star exclusion cannot be extended to characteristic two. -/
theorem type0_star_F2_counterexample :
    IsF2Lock 705 {499, 997} ∧ 499 ≤ (705 : ℕ) ∧ 705 < (997 : ℕ) := by
  obtain ⟨hp, hq, hinc, _, _, _⟩ := cunningham_type1_witness_705
  refine ⟨(legendre_two_prime_F2_lock_iff_type1 (by decide) (by decide)).mpr ?_,
    by decide, by decide⟩
  refine ⟨499, 997, hp, hq, by decide, Or.inr (by decide), rfl, ?_⟩
  ext m
  simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · exact fun ⟨hm, hd⟩ ↦ (hinc m hm).mp hd
  · intro hm
    have hi : m ∈ interval 705 := by
      rcases hm with rfl | rfl <;> norm_num [mem_interval_iff]
    exact ⟨hi, (hinc m hi).mpr hm⟩

private lemma cunningham_sign_unique {p q s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hs : s.Prime) (hq' : q = 2 * p - 1 ∨ q = 2 * p + 1)
    (hs' : s = 2 * p - 1 ∨ s = 2 * p + 1) : q = s := by
  have hnd (x : ℕ) (hx : x.Prime) (hgt : 3 < x) : x % 3 ≠ 0 := by
    intro hz
    have hd := (Nat.dvd_iff_mod_eq_zero).mpr hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hx).mp hd
    omega
  have hp3 := hnd p hp (by omega)
  have hq3 := hnd q hq (by omega)
  have hs3 := hnd s hs (by omega)
  have hdiv : 3 ∣ 2 * p - 1 ∨ 3 ∣ 2 * p + 1 := by
    have hdecomp := Nat.mod_add_div p 3
    have hmod := Nat.mod_lt p (by decide : 0 < 3)
    have hh : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hh with hh | hh
    · exact Or.inr ⟨2 * (p / 3) + 1, by omega⟩
    · exact Or.inl ⟨2 * (p / 3) + 1, by omega⟩
  rcases hq' with hh | hh <;> rcases hs' with hh' | hh'
  · exact hh.trans hh'.symm
  · rw [hh] at hq3
    rw [hh'] at hs3
    exact (hdiv.elim (fun h ↦ hq3 (Nat.dvd_iff_mod_eq_zero.mp h))
      (fun h ↦ hs3 (Nat.dvd_iff_mod_eq_zero.mp h))).elim
  · rw [hh] at hq3
    rw [hh'] at hs3
    exact (hdiv.elim (fun h ↦ hs3 (Nat.dvd_iff_mod_eq_zero.mp h))
      (fun h ↦ hq3 (Nat.dvd_iff_mod_eq_zero.mp h))).elim
  · exact hh.trans hh'.symm

/-- Prime squares with multiplier three only occur once the interval contains at
least three multiples of the prime. -/
private lemma three_mul_sq_lower {n p : ℕ} (hp : 3 ≤ p) (hodd : Odd p)
    (hm : p * (3 * p) ∈ interval n) : 3 * p ≤ 2 * n := by
  have hhi := (mem_interval_lt_sq.mp hm).2
  obtain ⟨a, ha⟩ := hodd
  by_contra! h
  have hle : 2 * (n + 1) ≤ 3 * p + 1 := by omega
  have hm' := Nat.pow_le_pow_left hle 2
  nlinarith only [hm', hhi, hp, Nat.mul_le_mul_right p hp]

/-- Three primes never support a parity lock. -/
theorem legendre_no_three_prime_F2_lock {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hs : S.card = 3) : ¬ IsF2Lock n S := by
  intro h
  have hR := f2_rough hn h (by omega) hs.le
  obtain ⟨p, hp, hpn, hmin⟩ := hR.pick_first h.1
  obtain ⟨r, hr, hrn, hc⟩ := hR.even_mate hp hpn
  obtain ⟨q, hq, hqn, hsign, hcross⟩ :=
    hR.first_cross hr hrn hp (mul_even_swap hc) hmin
  have hpq : p ≠ q := by omega
  by_cases hrp : r = p
  · subst r
    have hex : ∃ t ∈ S, t ≠ p ∧ t ≠ q := by
      by_contra! hnone
      have hsub : S ⊆ {p, q} := by
        intro t ht
        by_cases he : t = p
        · simp [he]
        · simp [hnone t ht he]
      have hle := card_le_card hsub
      simp [hpq, hs] at hle
    obtain ⟨t, ht, htp, htq⟩ := hex
    have hset : S = {p, q, t} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, hp, hq, ht]
      · simp [hs, hpq, htp.symm, htq.symm]
    have hpm := (hR.primes p hp).two_le
    by_cases htn : t ≤ n
    · obtain ⟨v, hv, hvn, hvt⟩ := hR.even_mate ht htn
      have hv' : v = p ∨ v = q ∨ v = t := by simpa [hset] using hv
      have he : v = t := by
        rcases hv' with hv' | hv' | hv'
        · rw [hv'] at hvt
          exact (htp (hR.even_unique hp (mul_even_swap hvt) hc)).elim
        · omega
        · exact hv'
      rw [he] at hvt
      have htm := (hR.primes t ht).two_le
      obtain ⟨u, huo, hu⟩ := exists_odd_neighbor (hR.primes t ht).pos (by omega) htn hvt
      have hun := hR.odd_row_adjacent ht (by omega) hvt hu huo
      obtain ⟨s, hs', hd⟩ := hR.cover t ht u hu
      have hcases : s = p ∨ s = q ∨ s = t := by simpa [hset] using hs'
      rcases hR.odd_row ht htn hs' hd hu huo with ⟨hsl, hue⟩ | ⟨hss, hue⟩
      · have : s = q := by omega
        rw [hue, this] at hu
        exact htp (rough_cross_unique hqn (hR.odd t ht) (hR.odd p hp) hu hcross)
      · have : s = p ∨ s = t := by omega
        rcases this with hsp | hst
        · have hm : p * (3 * t) ∈ interval n := by
            rw [hue, hsp] at hu
            simpa only [mul_assoc, mul_comm, mul_left_comm] using hu
          have hodd : Odd (3 * t) := Nat.odd_mul.mpr ⟨by decide, hR.odd t ht⟩
          have hadj := hR.odd_row_adjacent hp (by omega) hc hm hodd
          have := hmin t ht htn
          rcases hadj with ha | ha <;> omega
        · rcases hun with ha | ha <;> omega
    · obtain ⟨m, hm, u, rfl⟩ := hR.support t ht
      obtain ⟨hu, hun⟩ := hR.large_row ht (by omega) hm
      have : u = p ∨ u = q ∨ u = t := by simpa [hset] using hu
      have hue : u = p := by omega
      have htrow : p * t ∈ interval n := by simpa only [hue, mul_comm] using hm
      have htnear := hR.odd_row_adjacent hp (by omega) hc htrow (hR.odd t ht)
      have hp5 : 5 ≤ p := by
        have hno2 := prime_odd_ne_two (hR.odd p hp)
        have hno3 : p ≠ 3 := fun he ↦ (primes_f2_large hn hs.le h).2 hs (he ▸ hp)
        have hprime := hR.primes p hp
        by_contra! hlt
        interval_cases p
        · exact hno2 rfl
        · exact hno3 rfl
        · norm_num at hprime
      exact htq (cunningham_sign_unique (hR.primes p hp) hp5
        (hR.primes t ht) (hR.primes q hq) htnear hsign)
  · have hset : S = {p, r, q} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, hp, hr, hq]
      · simp [hs, Ne.symm hrp, hpq, show r ≠ q by omega]
    have hp' := (hR.primes p hp).two_le
    have hr' := (hR.primes r hr).two_le
    have hodd (u : ℕ) (huo : Odd u) (hu : p * u ∈ interval n) : u = 3 * p := by
      have hun := hR.odd_row_adjacent hp (by omega) hc hu huo
      obtain ⟨s, hs', hd⟩ := hR.cover p hp u hu
      have hcases : s = p ∨ s = r ∨ s = q := by simpa [hset] using hs'
      rcases hR.odd_row hp hpn hs' hd hu huo with ⟨hsl, hue⟩ | ⟨hss, hue⟩
      · have : s = q := by omega
        rw [hue, this] at hu
        exact (hrp (rough_cross_unique hqn (hR.odd p hp) (hR.odd r hr) hu hcross).symm).elim
      · rcases hun with ha | ha <;> omega
    obtain ⟨u, huo, hu⟩ := exists_odd_neighbor (hR.primes p hp).pos (by omega) hpn hc
    rw [hodd u huo hu] at hu
    have hcount : multCount n p ≤ 2 := by
      have hsub : (interval n).filter (p ∣ ·) ⊆ {p * (2 * r), p * (3 * p)} := by
        intro m hm
        obtain ⟨hm, u, rfl⟩ := mem_filter.mp hm
        rcases Nat.even_or_odd u with ⟨v, hv⟩ | huo
        · rw [hv, ← two_mul] at hm ⊢
          have he := hR.even_unique hp hm hc
          simp [he]
        · simp [hodd u huo hm]
      exact (card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
    have hlow := three_mul_sq_lower (by
      have := prime_odd_ne_two (hR.odd p hp)
      omega) (hR.odd p hp) hu
    have hhigh := lt_mul_of_multCount_lt (hR.primes p hp).pos (show multCount n p < 3 by omega)
    omega

private lemma q_cross_for_pair {n : ℕ} {S : Finset ℕ} (h : IsQLock n S) (hR : RoughLock n S)
    {p r t : ℕ} (hp : p ∈ S) (hpn : p ≤ n) (hr : r ∈ S)
    (hc : p * (2 * r) ∈ interval n) (hsmall : ∀ s ∈ S, s ≤ n → s = p ∨ s = r)
    (ht : Odd t) (hm : p * t ∈ interval n) :
    t ∈ S ∧ n < t ∧ (t = 2 * r - 1 ∨ t = 2 * r + 1) := by
  have hr' := (hR.primes r hr).two_le
  have hadj := hR.odd_row_adjacent hp (by omega) hc hm ht
  obtain ⟨s, hs, hd⟩ := q_cofactor_covered h hp hm
  obtain ⟨hne, hs'⟩ := mem_erase.mp hs
  rcases hR.odd_row hp hpn hs' hd hm ht with ⟨hsl, hue⟩ | ⟨hss, hue⟩
  · exact ⟨hue ▸ hs', by omega, hadj⟩
  · have he := (hsmall s hs' hss).resolve_left hne
    rcases hadj with ha | ha <;> omega

private lemma q_two_small_crosses {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n)
    (hs : 2 ≤ S.card) (hs' : S.card ≤ 4) (h : IsQLock n S) :
    ∃ p r q s, p ∈ S ∧ r ∈ S ∧ q ∈ S ∧ s ∈ S ∧ p < r ∧ r ≤ n ∧ n < q ∧ n < s ∧ q ≠ s ∧
      p * (2 * r) ∈ interval n ∧ r * q ∈ interval n ∧ p * s ∈ interval n ∧
      (∀ a ∈ S, a ≤ n → a = p ∨ a = r) ∧
      (∀ m ∈ interval n, (p ∣ m ∨ r ∣ m ∨ q ∣ m ∨ s ∣ m) →
        m = p * (2 * r) ∨ m = p * s ∨ m = r * q) ∧
      (q = 2 * p - 1 ∨ q = 2 * p + 1) ∧ (s = 2 * r - 1 ∨ s = 2 * r + 1) := by
  have hR := q_rough hn h hs hs'
  obtain ⟨p, hp, hpn, hmin⟩ := hR.pick_first h.1
  obtain ⟨r, hr, hrn, hc⟩ := hR.even_mate hp hpn
  have hpr : p < r := by
    have hle := hmin r hr hrn
    by_contra! hge
    have he : r = p := by omega
    rw [he] at hc
    exact no_q_even_loop h hR hp hc
  obtain ⟨q, hq, hqn, hqnear, hqcross⟩ :=
    hR.first_cross hr hrn hp (mul_even_swap hc) hmin
  have hsmall (a : ℕ) (ha : a ∈ S) (han : a ≤ n) : a = p ∨ a = r := by
    by_contra! hnone
    have he : S = {p, r, q, a} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, hp, hr, hq, ha]
      · simpa [ne_of_lt hpr, show p ≠ q by omega, show r ≠ q by omega,
          hnone.1.symm, hnone.2.symm, show q ≠ a by omega] using hs'
    obtain ⟨b, hb, hbn, hm⟩ := hR.even_mate ha han
    have hcases : b = p ∨ b = r ∨ b = q ∨ b = a := by simpa [he] using hb
    rcases hcases with hbp | hbr | hbq | hba
    · rw [hbp] at hm
      exact hnone.2 (hR.even_unique hp (mul_even_swap hm) hc)
    · rw [hbr] at hm
      exact hnone.1 (hR.even_unique hr (mul_even_swap hm) (mul_even_swap hc))
    · omega
    · rw [hba] at hm
      exact no_q_even_loop h hR ha hm
  obtain ⟨s, hsodd, hscross⟩ := exists_odd_neighbor (hR.primes p hp).pos
    (by have := (hR.primes r hr).two_le; omega) hpn hc
  obtain ⟨hsS, hsn, hsnear⟩ := q_cross_for_pair h hR hp hpn hr hc hsmall hsodd hscross
  have hqs : q ≠ s := by
    intro he
    rw [← he] at hscross
    exact (ne_of_lt hpr) (rough_cross_unique hqn (hR.odd p hp) (hR.odd r hr) hscross hqcross)
  have he : S = {p, r, q, s} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hp, hr, hq, hsS]
    · simpa [ne_of_lt hpr, show p ≠ q by omega, show p ≠ s by omega,
        show r ≠ q by omega, show r ≠ s by omega, hqs] using hs'
  have hcross_only (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
      (han : a ≤ n) (hab : a ≠ b) (hcen : a * (2 * b) ∈ interval n)
      (m : ℕ) (hm : m ∈ interval n) (hd : a ∣ m) :
      m = a * (2 * b) ∨ m = p * s ∨ m = r * q := by
    obtain ⟨t, rfl⟩ := hd
    rcases Nat.even_or_odd t with ⟨v, hv⟩ | hodd
    · rw [hv, ← two_mul] at hm ⊢
      exact Or.inl (by rw [hR.even_unique ha hm hcen])
    · have hsm (x : ℕ) (hx : x ∈ S) (hxn : x ≤ n) : x = a ∨ x = b := by
        have haa := hsmall a ha han
        have hbb := hsmall b hb (hR.even_row ha hcen).2
        have hxx := hsmall x hx hxn
        rcases hxx with hh | hh <;> rcases hbb with hh' | hh' <;> omega
      obtain ⟨ht, htn, _⟩ := q_cross_for_pair h hR ha han hb hcen hsm hodd hm
      have hcases : t = p ∨ t = r ∨ t = q ∨ t = s := by simpa [he] using ht
      have hcases' : t = q ∨ t = s := by omega
      rcases hcases' with rfl | rfl
      · exact Or.inr (Or.inr (hR.large_only hr hq hqn hqcross hm (dvd_mul_left _ _)))
      · exact Or.inr (Or.inl (hR.large_only hp hsS hsn hscross hm (dvd_mul_left _ _)))
  refine ⟨p, r, q, s, hp, hr, hq, hsS, hpr, hrn, hqn, hsn, hqs, hc, hqcross, hscross,
    hsmall, ?_, hqnear, hsnear⟩
  intro m hm hd
  rcases hd with hd | hd | hd | hd
  · exact hcross_only p r hp hr hpn (ne_of_lt hpr) hc m hm hd
  · simpa only [mul_assoc, mul_comm, mul_left_comm] using
      hcross_only r p hr hp hrn (ne_of_gt hpr) (mul_even_swap hc) m hm hd
  · exact Or.inr (Or.inr (hR.large_only hr hq hqn hqcross hm hd))
  · exact Or.inr (Or.inl (hR.large_only hp hsS hsn hscross hm hd))

private lemma q_support_ge_four {n : ℕ} {S : Finset ℕ} (hn : 1 ≤ n) (hs : 2 ≤ S.card)
    (hs' : S.card ≤ 4) (h : IsQLock n S) : 4 ≤ S.card := by
  obtain ⟨p, r, q, s, hp, hr, hq, hz, hpr, hrn, hqn, hsn, hqs, _⟩ :=
    q_two_small_crosses hn hs hs' h
  have hsub : ({p, r, q, s} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, hr, hq, hz]
  simpa [ne_of_lt hpr, show p ≠ q by omega, show p ≠ s by omega,
    show r ≠ q by omega, show r ≠ s by omega, hqs] using card_le_card hsub

/-- Two primes never support a rational lock. -/
theorem legendre_no_two_prime_Q_lock {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hs : S.card = 2) : ¬ IsQLock n S := by
  intro h
  have := q_support_ge_four hn (by omega) (by omega) h
  omega

/-- Three primes never support a rational lock. -/
theorem legendre_no_three_prime_Q_lock {n : ℕ} (hn : 1 ≤ n) {S : Finset ℕ}
    (hs : S.card = 3) : ¬ IsQLock n S := by
  intro h
  have := q_support_ge_four hn (by omega) (by omega) h
  omega

private lemma sync_cunningham_signs {n p r q s : ℕ} (hpr : p < r) (hp : 0 < p) (hr : 1 ≤ r)
    (hc : p * (2 * r) ∈ interval n) (_hl : p * s ∈ interval n) (hu : r * q ∈ interval n)
    (ha : q = 2 * p - 1 ∨ q = 2 * p + 1) (hb : s = 2 * r - 1 ∨ s = 2 * r + 1)
    (honly : ∀ m ∈ interval n, (p ∣ m ∨ r ∣ m ∨ q ∣ m ∨ s ∣ m) →
      m = p * (2 * r) ∨ m = p * s ∨ m = r * q) :
    (q = 2 * p + 1 ∧ s = 2 * r + 1) ∨ (q = 2 * p - 1 ∧ s = 2 * r - 1) := by
  have hsub (x y : ℕ) (hy : 1 ≤ y) : x * (2 * y - 1) + x = x * (2 * y) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, show 2 * y - 1 + 1 = 2 * y by omega]
  have hplus (x y : ℕ) : x * (2 * y + 1) = x * (2 * y) + x := by ring
  have he : r * (2 * p) = p * (2 * r) := by ring
  rcases ha with hq | hq <;> rcases hb with hs | hs
  · exact Or.inr ⟨hq, hs⟩
  · obtain ⟨hc₁, hc₂⟩ := mem_interval_iff.mp hc
    obtain ⟨hu₁, _⟩ := mem_interval_iff.mp hu
    have e₁ := hsub p r hr
    have e₂ := hsub r p hp
    have e₃ := hplus p r
    have hd : p * (2 * r - 1) ∈ interval n := by
      rw [hq] at hu₁
      exact mem_interval_iff.mpr ⟨by omega, by omega⟩
    have hh := honly _ hd (Or.inl (dvd_mul_right _ _))
    rw [hq, hs] at hh
    rcases hh with hh | hh | hh <;> omega
  · obtain ⟨hc₁, hc₂⟩ := mem_interval_iff.mp hc
    obtain ⟨_, hu₂⟩ := mem_interval_iff.mp hu
    have e₁ := hplus p r
    have e₂ := hplus r p
    have e₃ := hsub p r hr
    have hd : p * (2 * r + 1) ∈ interval n := by
      rw [hq] at hu₂
      exact mem_interval_iff.mpr ⟨by omega, by omega⟩
    have hh := honly _ hd (Or.inl (dvd_mul_right _ _))
    rw [hq, hs] at hh
    rcases hh with hh | hh | hh <;> omega
  · exact Or.inl ⟨hq, hs⟩

private lemma center_not_sq {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hp₂ : p ≠ 2)
    (hpr : p ≠ r) : ¬ p ^ 2 ∣ 2 * p * r := by
  intro hd
  rw [pow_two, show 2 * p * r = p * (2 * r) by ring, Nat.mul_dvd_mul_iff_left hp.pos] at hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  · exact hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp hd)

private lemma type_two_val {n p r q s : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hs : s.Prime) (hpr : p ≠ r) (hpq : p ≠ q) (hps : p ≠ s)
    (hrq : r ≠ q) (hrs : r ≠ s) (hqs : q ≠ s) (hpat : TypeTwoPattern n p r q s)
    {K : Type} [Field K] (m : ℕ) (hm : m ∈ interval n) :
    (m.factorization p : K) - (m.factorization r : K) +
      (m.factorization q : K) - (m.factorization s : K) = 0 := by
  have hv := (cunningham_type2_q_lock hp hr hq hs hpr hpq hps hrq hrs hqs hpat).1 m hm
  simpa using congrArg (Int.castRingHom K) hv

private def IsLock (K : Type) [Field K] (n : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S ⊆ primeSupport n ∧
    ∃ c : ℕ → K, (∀ p ∈ S, c p ≠ 0) ∧ (∀ p, p ∉ S → c p = 0) ∧
      ∀ m ∈ interval n, ∑ p ∈ S, c p * (m.factorization p : K) = 0

private lemma type_two_lock_from_pattern {K : Type} [Field K] {n p r q s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hs : s.Prime) (hpr : p ≠ r) (hpq : p ≠ q) (hps : p ≠ s)
    (hrq : r ≠ q) (hrs : r ≠ s) (hqs : q ≠ s) (hpat : TypeTwoPattern n p r q s) :
    IsLock K n {p, r, q, s} := by
  let c : ℕ → K := fun t ↦ if t = p then 1 else if t = r then -1
    else if t = q then 1 else if t = s then -1 else 0
  have hcp : p ∈ primeSupport n := mem_primeSupport_of_dvd hpat.2.1 hp (dvd_mul_right _ _)
  have hcr : r ∈ primeSupport n := mem_primeSupport_of_dvd hpat.2.2.1 hr (dvd_mul_right _ _)
  have hcq : q ∈ primeSupport n := mem_primeSupport_of_dvd hpat.2.2.1 hq (dvd_mul_left _ _)
  have hcs : s ∈ primeSupport n := mem_primeSupport_of_dvd hpat.2.1 hs (dvd_mul_left _ _)
  refine ⟨by simp, by simp [Finset.insert_subset_iff, hcp, hcr, hcq, hcs], c, ?_, ?_, ?_⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [c, Ne.symm hpr, Ne.symm hpq,
      Ne.symm hps, Ne.symm hrq, Ne.symm hrs, Ne.symm hqs]
  · intro t ht
    simp only [mem_insert, mem_singleton, not_or] at ht
    simp [c, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  · intro m hm
    have hv := type_two_val hp hr hq hs hpr hpq hps hrq hrs hqs hpat (K := K) m hm
    simp [Finset.sum_insert, hpr, hpq, hps, hrq, hrs, hqs, c, Ne.symm hpr, Ne.symm hpq,
      Ne.symm hps, Ne.symm hrq, Ne.symm hrs, Ne.symm hqs]
    linear_combination hv

/-- Four-prime rational locks are exactly the synchronized Type II Cunningham incidences. -/
theorem legendre_four_prime_Q_lock_iff_type2_synced {n : ℕ} {S : Finset ℕ}
    (hn : 1 ≤ n) (hcard : S.card = 4) :
    IsQLock n S ↔
      ∃ p r q s, p.Prime ∧ r.Prime ∧ q.Prime ∧ s.Prime ∧ p < r ∧ r ≤ n ∧ n < q ∧ q < s ∧
        ((q = 2 * p + 1 ∧ s = 2 * r + 1) ∨ (q = 2 * p - 1 ∧ s = 2 * r - 1)) ∧
        S = {p, r, q, s} ∧
        (interval n).filter (fun m ↦ p ∣ m ∨ r ∣ m ∨ q ∣ m ∨ s ∣ m) =
          {2 * p * r, p * s, r * q} := by
  constructor
  · intro h
    obtain ⟨p, r, q, s, hp, hr, hq, hs, hpr, hrn, hqn, hsn, hqs, hc, hqc, hsc, _,
      honly, hnear₁, hnear₂⟩ := q_two_small_crosses hn (by omega) hcard.le h
    have hpp := prime_of_mem_primeSupport (h.2.1 hp)
    have hrr := prime_of_mem_primeSupport (h.2.1 hr)
    have hqq := prime_of_mem_primeSupport (h.2.1 hq)
    have hss := prime_of_mem_primeSupport (h.2.1 hs)
    have hsign := sync_cunningham_signs hpr hpp.pos hrr.pos hc hsc hqc hnear₁ hnear₂ honly
    have hlt : q < s := by rcases hsign with hh | hh <;> omega
    refine ⟨p, r, q, s, hpp, hrr, hqq, hss, hpr, hrn, hqn, hlt, hsign, ?_, ?_⟩
    · symm
      apply Finset.eq_of_subset_of_card_le
      · simp [Finset.insert_subset_iff, hp, hr, hq, hs]
      · simp [hcard, ne_of_lt hpr, show p ≠ q by omega, show p ≠ s by omega,
          show r ≠ q by omega, show r ≠ s by omega, hqs]
    · have he : 2 * p * r = p * (2 * r) := by ring
      rw [he]
      ext m
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · exact fun ⟨hm, hd⟩ ↦ honly m hm hd
      · rintro (rfl | rfl | rfl)
        · exact ⟨hc, Or.inl (dvd_mul_right _ _)⟩
        · exact ⟨hsc, Or.inl (dvd_mul_right _ _)⟩
        · exact ⟨hqc, Or.inr (Or.inl (dvd_mul_right _ _))⟩
  · rintro ⟨p, r, q, s, hp, hr, hq, hs, hpr, hrn, hqn, hqs, hsign, rfl, hf⟩
    have honly (m : ℕ) (hm : m ∈ interval n) (hd : p ∣ m ∨ r ∣ m ∨ q ∣ m ∨ s ∣ m) :
        m = 2 * p * r ∨ m = p * s ∨ m = r * q := by
      have hh : m ∈ (interval n).filter (fun m ↦ p ∣ m ∨ r ∣ m ∨ q ∣ m ∨ s ∣ m) :=
        mem_filter.mpr ⟨hm, hd⟩
      rw [hf] at hh
      simpa using hh
    have hmem (m : ℕ) (hm : m ∈ ({2 * p * r, p * s, r * q} : Finset ℕ)) :
        m ∈ interval n := by
      rw [← hf] at hm
      exact (mem_filter.mp hm).1
    have hc := hmem (2 * p * r) (by simp)
    have hp2 := hp.two_le
    have hpne : p ≠ 2 := by
      rintro rfl
      have hqn' : n < 5 := by rcases hsign with hh | hh <;> omega
      have he : r = 3 := by
        have hr4 : r ≤ 4 := by omega
        have hr3 : 3 ≤ r := by omega
        interval_cases r
        · rfl
        · norm_num at hr
      subst r
      have hc' := mem_interval_iff.mp hc
      have hn' : n = 3 := by nlinarith
      subst n
      have hq' : q = 5 := by rcases hsign with hh | hh <;> omega
      have hs' : s = 7 := by rcases hsign with hh | hh <;> omega
      subst q
      subst s
      have hbad := honly 10 (by decide) (Or.inl (by decide))
      norm_num at hbad
    have hrne : r ≠ 2 := by omega
    apply type_two_lock_from_pattern (K := ℚ) hp hr hq hs (ne_of_lt hpr) (by omega) (by omega)
      (by omega) (by omega) (ne_of_lt hqs)
    refine ⟨hc, hmem _ (by simp), hmem _ (by simp), center_not_sq hp hr hpne (ne_of_lt hpr), ?_,
      honly⟩
    exact fun hd ↦ center_not_sq hr hp hrne (ne_of_gt hpr)
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hd)

private lemma rank_le_sub_two {K : Type} [Field K] {n : ℕ}
    (L M : (↥(primeSupport n) → K) →ₗ[K] K)
    (u v : ↥(primeSupport n) → K) (hLu : L u = 1) (hLv : L v = 0)
    (hMu : M u = 0) (hMv : M v = 1)
    (hL : ∀ m ∈ interval n, L (valuationVector K n m) = 0)
    (hM : ∀ m ∈ interval n, M (valuationVector K n m) = 0) :
    valuationRank K n ≤ (primeSupport n).card - 2 := by
  let F := L.prod M
  have hrange : F.range = ⊤ := LinearMap.range_eq_top.mpr (by
    rintro ⟨x, y⟩
    refine ⟨x • u + y • v, ?_⟩
    simp [F, hLu, hLv, hMu, hMv])
  have hspan : Submodule.span K (valuationVector K n '' (↑(interval n) : Set ℕ)) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    simp [F, LinearMap.mem_ker, hL m hm, hM m hm]
  have hdim := LinearMap.finrank_range_add_finrank_ker F
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi, Fintype.card_coe] at hdim
  exact (Submodule.finrank_mono hspan).trans (by omega)

private def coefficientLinear {K : Type} [Field K] {n : ℕ} (c : ℕ → K) :
    (↥(primeSupport n) → K) →ₗ[K] K :=
  ∑ p : ↥(primeSupport n), c p.val • LinearMap.proj p

private lemma coefficientLinear_apply {K : Type} [Field K] {n : ℕ} (c : ℕ → K)
    (v : ↥(primeSupport n) → K) :
    coefficientLinear c v = ∑ p : ↥(primeSupport n), c p.val * v p := by
  simp [coefficientLinear, LinearMap.sum_apply]

private lemma coefficientLinear_single {K : Type} [Field K] {n : ℕ} [DecidableEq ↥(primeSupport n)]
    (c : ℕ → K) (i : ↥(primeSupport n)) (x : K) :
    coefficientLinear c (Pi.single i x) = c i.val * x := by
  rw [coefficientLinear_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma rank_le_sub_two_of_locks {K : Type} [Field K] {n : ℕ} {S T : Finset ℕ}
    (hS : IsLock K n S) (hT : IsLock K n T) (hd : Disjoint S T) :
    valuationRank K n ≤ (primeSupport n).card - 2 := by
  classical
  obtain ⟨⟨p, hp⟩, hsubS, c, hc, hc0, hvS⟩ := hS
  obtain ⟨⟨q, hq⟩, hsubT, d, hd', hd0, hvT⟩ := hT
  let i : ↥(primeSupport n) := ⟨p, hsubS hp⟩
  let j : ↥(primeSupport n) := ⟨q, hsubT hq⟩
  have hSo : q ∉ S := fun h ↦ Finset.disjoint_left.mp hd h hq
  have hTo : p ∉ T := fun h ↦ Finset.disjoint_left.mp hd hp h
  refine rank_le_sub_two (coefficientLinear c) (coefficientLinear d)
    (Pi.single i (c p)⁻¹) (Pi.single j (d q)⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [coefficientLinear_single]
    exact mul_inv_cancel₀ (hc p hp)
  · rw [coefficientLinear_single]
    change c q * (d q)⁻¹ = 0
    simp [hc0 q hSo]
  · rw [coefficientLinear_single]
    change d p * (c p)⁻¹ = 0
    simp [hd0 p hTo]
  · rw [coefficientLinear_single]
    exact mul_inv_cancel₀ (hd' q hq)
  · intro m hm
    rw [coefficientLinear_apply]
    change (∑ p : ↥(primeSupport n), c p.val * (m.factorization p.val : K)) = 0
    rw [Finset.sum_coe_sort (primeSupport n) (fun p ↦ c p * (m.factorization p : K)),
      ← Finset.sum_subset hsubS (by
      intro p _ hp
      simp [hc0 p hp])]
    exact hvS m hm
  · intro m hm
    rw [coefficientLinear_apply]
    change (∑ p : ↥(primeSupport n), d p.val * (m.factorization p.val : K)) = 0
    rw [Finset.sum_coe_sort (primeSupport n) (fun p ↦ d p * (m.factorization p : K)),
      ← Finset.sum_subset hsubT (by
      intro p _ hp
      simp [hd0 p hp])]
    exact hvT m hm

private lemma typeTwo_numerical_pattern {n p r q s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hp₂ : p ≠ 2) (hr₂ : r ≠ 2) (hpr : p ≠ r)
    (hc : 2 * p * r ∈ interval n) (hA : p * s ∈ interval n) (hB : r * q ∈ interval n)
    (ep : ∀ k, p * k ∈ interval n → k = 2 * r ∨ k = s)
    (er : ∀ k, r * k ∈ interval n → k = 2 * p ∨ k = q)
    (eq : ∀ k, q * k ∈ interval n → k = r)
    (es : ∀ k, s * k ∈ interval n → k = p) :
    TypeTwoPattern n p r q s := by
  refine ⟨hc, hA, hB, center_not_sq hp hr hp₂ hpr, ?_, ?_⟩
  · intro hd
    exact center_not_sq hr hp hr₂ (Ne.symm hpr)
      (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hd)
  · intro m hm hd
    rcases hd with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rcases ep k hm with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl rfl)
    · rcases er k hm with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr (by rw [eq k hm, mul_comm]))
    · exact Or.inr (Or.inl (by rw [es k hm, mul_comm]))

private lemma pattern_27060_negative : TypeTwoPattern 27060 18787 19489 37573 38977 := by
  refine typeTwo_numerical_pattern (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  all_goals
    intro k hk
    norm_num [mem_interval_iff] at hk ⊢
    omega

private lemma pattern_27060_positive : TypeTwoPattern 27060 18899 19373 37799 38747 := by
  refine typeTwo_numerical_pattern (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  all_goals
    intro k hk
    norm_num [mem_interval_iff] at hk ⊢
    omega

private lemma pattern_40204_mixed : TypeTwoPattern 40204 28411 28447 56821 56893 := by
  refine typeTwo_numerical_pattern (by norm_num) (by norm_num) (by decide) (by decide)
    (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  · norm_num [mem_interval_iff]
  all_goals
    intro k hk
    norm_num [mem_interval_iff] at hk ⊢
    omega

/-- Two disjoint Type II supports give two independent rational rank defects at 27060. -/
theorem cunningham_defect2_witness_27060 :
    TypeTwoPattern 27060 18899 19373 37799 38747 ∧
    TypeTwoPattern 27060 18787 19489 37573 38977 ∧
    IsQLock 27060 {18899, 19373, 37799, 38747} ∧
    IsQLock 27060 {18787, 19489, 37573, 38977} ∧
    Disjoint ({18899, 19373, 37799, 38747} : Finset ℕ) {18787, 19489, 37573, 38977} ∧
    valuationRank ℚ 27060 ≤ (primeSupport 27060).card - 2 := by
  have hp : (18899 : ℕ).Prime := by norm_num
  have hr : (19373 : ℕ).Prime := by norm_num
  have hq : (37799 : ℕ).Prime := by norm_num
  have hs : (38747 : ℕ).Prime := by norm_num
  have ha : (18787 : ℕ).Prime := by norm_num
  have hb : (19489 : ℕ).Prime := by norm_num
  have hc : (37573 : ℕ).Prime := by norm_num
  have hd : (38977 : ℕ).Prime := by norm_num
  have h₁ := pattern_27060_positive
  have h₂ := pattern_27060_negative
  have hq₁ := type_two_lock_from_pattern (K := ℚ) hp hr hq hs (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₁
  have hq₂ := type_two_lock_from_pattern (K := ℚ) ha hb hc hd (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h₂
  refine ⟨h₁, h₂, hq₁, hq₂, by decide, ?_⟩
  exact rank_le_sub_two_of_locks hq₁ hq₂ (by decide)

/-- At 40204 an independent Type I parity lock coexists with a Type II rational lock. -/
theorem cunningham_mixed_witness_40204 :
    IsF2Lock 40204 {28429, 56857} ∧
    TypeTwoPattern 40204 28411 28447 56821 56893 ∧
    IsQLock 40204 {28411, 28447, 56821, 56893} ∧
    Disjoint ({28429, 56857} : Finset ℕ) {28411, 28447, 56821, 56893} ∧
    valuationRank ℚ 40204 ≤ (primeSupport 40204).card - 1 ∧
    valuationRank (ZMod 2) 40204 ≤ (primeSupport 40204).card - 2 := by
  have hp : (28429 : ℕ).Prime := by norm_num
  have hq : (56857 : ℕ).Prime := by norm_num
  have ha : (28411 : ℕ).Prime := by norm_num
  have hb : (28447 : ℕ).Prime := by norm_num
  have hc : (56821 : ℕ).Prime := by norm_num
  have hd : (56893 : ℕ).Prime := by norm_num
  have hpat := pattern_40204_mixed
  have hQ := type_two_lock_from_pattern (K := ℚ) ha hb hc hd (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hpat
  have hRank := (cunningham_type2_q_lock ha hb hc hd (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hpat).2.1
  have hA : 2 * 28429 ^ 2 ∈ interval 40204 := by norm_num [mem_interval_iff]
  have hB : 28429 * 56857 ∈ interval 40204 := by norm_num [mem_interval_iff]
  have hI := (cunningham_type1_exact_multiples hp hq (by decide) (Or.inr (by decide))
    hA hB (by
      intro m hm hm'
      obtain ⟨k, rfl⟩ := hm'
      norm_num [mem_interval_iff] at hm ⊢
      omega)).2
  have hF := type_one_f2_from_cross hp hq (by decide) hB hI
  refine ⟨hF, hpat, hQ, by decide, hRank, ?_⟩
  have hF₂ := type_two_lock_from_pattern (K := ZMod 2) ha hb hc hd (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hpat
  exact rank_le_sub_two_of_locks (show IsLock (ZMod 2) 40204 {28429, 56857} from hF) hF₂
    (by decide)

/-- A word uses the letters of `interval n`, with numerator and denominator letters
listed separately. We count repeated letters with multiplicity. -/
def WordRepresents (n : ℕ) (q : ℝ) (xs ys : List ℕ) : Prop :=
  (∀ m ∈ xs, m ∈ interval n) ∧ (∀ m ∈ ys, m ∈ interval n) ∧
    (xs.prod : ℝ) = q * (ys.prod : ℝ)

private lemma word_prod_bounds {n : ℕ} {xs : List ℕ} (hx : ∀ m ∈ xs, m ∈ interval n) :
    (n ^ 2 + 1) ^ xs.length ≤ xs.prod ∧ xs.prod ≤ (n ^ 2 + 2 * n) ^ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hl, hu⟩ := mem_interval_iff.mp (hx a (by simp))
    obtain ⟨hl', hu'⟩ := ih (fun m hm ↦ hx m (by simp [hm]))
    simp only [List.length_cons, List.prod_cons]
    rw [pow_succ' (n ^ 2 + 1), pow_succ' (n ^ 2 + 2 * n)]
    exact ⟨Nat.mul_le_mul (Nat.succ_le_of_lt hl) hl', Nat.mul_le_mul hu hu'⟩

/-- The interval endpoints bound both uncancelled products. -/
theorem legendre_word_length_integer_sandwich {n : ℕ} {q : ℝ} {xs ys : List ℕ}
    (hq : 0 ≤ q) (h : WordRepresents n q xs ys) :
    ((n ^ 2 + 1 : ℕ) : ℝ) ^ xs.length ≤ q * ((n ^ 2 + 2 * n : ℕ) : ℝ) ^ ys.length ∧
      q * ((n ^ 2 + 1 : ℕ) : ℝ) ^ ys.length ≤ ((n ^ 2 + 2 * n : ℕ) : ℝ) ^ xs.length := by
  obtain ⟨hx, hy, he⟩ := h
  obtain ⟨hxl, hxu⟩ := word_prod_bounds hx
  obtain ⟨hyl, hyu⟩ := word_prod_bounds hy
  exact ⟨(show _ ≤ (xs.prod : ℝ) by exact_mod_cast hxl).trans
      (he ▸ mul_le_mul_of_nonneg_left (by exact_mod_cast hyu) hq),
    (mul_le_mul_of_nonneg_left (show _ ≤ (ys.prod : ℝ) by exact_mod_cast hyl) hq).trans
      (he ▸ (show (xs.prod : ℝ) ≤ _ by exact_mod_cast hxu))⟩

/-- The distance from the logarithm of the target to the lattice point indexed by
the numerator-denominator imbalance is at most the length times the log half-width. -/
theorem legendre_word_length_master_lower {n : ℕ} {q : ℝ} {xs ys : List ℕ}
    (hn : 1 ≤ n) (hq : 0 < q) (h : WordRepresents n q xs ys) :
    let a : ℝ := ↑(n ^ 2 + 1 : ℕ)
    let b : ℝ := ↑(n ^ 2 + 2 * n : ℕ)
    |Real.log q - ((xs.length : ℝ) - ys.length) * ((Real.log a + Real.log b) / 2)| ≤
      ((xs.length : ℝ) + ys.length) * ((Real.log b - Real.log a) / 2) := by
  dsimp only
  let a : ℝ := ↑(n ^ 2 + 1 : ℕ)
  let b : ℝ := ↑(n ^ 2 + 2 * n : ℕ)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hb : 0 < b := by
    dsimp [b]
    positivity
  obtain ⟨hl, hu⟩ := legendre_word_length_integer_sandwich hq.le h
  change a ^ xs.length ≤ q * b ^ ys.length at hl
  change q * a ^ ys.length ≤ b ^ xs.length at hu
  have hl' := Real.log_le_log (pow_pos ha _) hl
  have hu' := Real.log_le_log (mul_pos hq (pow_pos ha _)) hu
  rw [Real.log_mul hq.ne' (pow_ne_zero _ hb.ne'), Real.log_pow, Real.log_pow] at hl'
  rw [Real.log_mul hq.ne' (pow_ne_zero _ ha.ne'), Real.log_pow, Real.log_pow] at hu'
  change |Real.log q - ((xs.length : ℝ) - ys.length) * ((Real.log a + Real.log b) / 2)| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- In the crossover regime zero is a nearest integer lattice index. The resulting
bound holds for every representation, including words with nonzero imbalance. -/
theorem legendre_word_length_d0_crossover {n : ℕ} {q : ℝ}
    (hn : 1 ≤ n) (hq : 1 < q)
    (hc : q ^ 4 ≤ ((n ^ 2 + 1 : ℕ) : ℝ) * ((n ^ 2 + 2 * n : ℕ) : ℝ)) :
    let a : ℝ := ↑(n ^ 2 + 1 : ℕ)
    let b : ℝ := ↑(n ^ 2 + 2 * n : ℕ)
    (∀ D : ℤ, Real.log q ≤ |Real.log q - (D : ℝ) * ((Real.log a + Real.log b) / 2)|) ∧
      ∀ xs ys, WordRepresents n q xs ys →
        ((n : ℝ) + 1 / 2) * Real.log q < (xs.length : ℝ) + ys.length := by
  let a : ℝ := ↑(n ^ 2 + 1 : ℕ)
  let b : ℝ := ↑(n ^ 2 + 2 * n : ℕ)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hab : a < b := by
    change ((n ^ 2 + 1 : ℕ) : ℝ) < ((n ^ 2 + 2 * n : ℕ) : ℝ)
    exact_mod_cast (show n ^ 2 + 1 < n ^ 2 + 2 * n by omega)
  have hb := ha.trans hab
  have hq0 : 0 < q := by linarith
  have hlog := Real.log_le_log (pow_pos hq0 4) hc
  change Real.log (q ^ 4) ≤ Real.log (a * b) at hlog
  rw [Real.log_pow, Real.log_mul ha.ne' hb.ne'] at hlog
  norm_num at hlog
  have hqlog := Real.log_pos hq
  let μ := (Real.log a + Real.log b) / 2
  have hμ : 2 * Real.log q ≤ μ := by dsimp [μ]; linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hnearest (D : ℤ) : Real.log q ≤ |Real.log q - (D : ℝ) * μ| := by
    by_cases hD : D ≤ 0
    · have hD' : (D : ℝ) ≤ 0 := by exact_mod_cast hD
      have hm := mul_nonpos_of_nonpos_of_nonneg hD' hμ0
      exact (by linarith : Real.log q ≤ Real.log q - (D : ℝ) * μ).trans (le_abs_self _)
    · have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
      have hm := mul_le_mul_of_nonneg_right hD' hμ0
      exact (by linarith : Real.log q ≤ -(Real.log q - (D : ℝ) * μ)).trans (neg_le_abs _)
  refine ⟨hnearest, fun xs ys hw ↦ ?_⟩
  have hw' := legendre_word_length_master_lower hn hq0 hw
  have hlen : Real.log q ≤ ((xs.length : ℝ) + ys.length) * ((Real.log b - Real.log a) / 2) := by
    apply le_trans (hnearest ((xs.length : ℤ) - ys.length))
    push_cast
    exact hw'
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) + 1 / 2 := by linarith
  have hba : 1 < b / a := (one_lt_div ha).mpr hab
  have hδ₁ := Real.log_lt_sub_one_of_pos (by positivity : 0 < b / a) (ne_of_gt hba)
  rw [Real.log_div hb.ne' ha.ne'] at hδ₁
  have hδ₂ : (b / a - 1) * ((n : ℝ) + 1 / 2) < 2 := by
    rw [sub_mul, div_mul_eq_mul_div, sub_lt_iff_lt_add, div_lt_iff₀ ha]
    dsimp [a, b]
    push_cast
    nlinarith
  have hδ : ((Real.log b - Real.log a) / 2) * ((n : ℝ) + 1 / 2) < 1 := by
    linarith [mul_lt_mul_of_pos_right hδ₁ ht]
  have hL : 0 < (xs.length : ℝ) + ys.length := by
    by_contra! hL
    have hz : (xs.length : ℝ) + ys.length = 0 := le_antisymm hL (by positivity)
    rw [hz, zero_mul] at hlen
    linarith
  have hh := mul_le_mul_of_nonneg_right hlen ht.le
  have hh' := mul_lt_mul_of_pos_left hδ hL
  calc
    _ ≤ (((xs.length : ℝ) + ys.length) * ((Real.log b - Real.log a) / 2)) *
          ((n : ℝ) + 1 / 2) := by simpa only [mul_comm (Real.log q)] using hh
    _ < _ := by simpa only [mul_assoc, mul_one] using hh'

/-- The explicit balanced word for 2 at n = 10 attains the endpoint lower bound. -/
theorem legendre_word_length_sharp_witness_10_2 :
    (117 * 119 ^ 2 * 120 ^ 2 : ℚ) / (102 ^ 2 * 104 * 105 ^ 2) = 2 ∧
      (∃ xs ys, WordRepresents 10 2 xs ys ∧ xs.length + ys.length = 10) ∧
      ∀ xs ys, WordRepresents 10 2 xs ys → 10 ≤ xs.length + ys.length := by
  refine ⟨by norm_num, ⟨[117, 119, 119, 120, 120], [102, 102, 104, 105, 105],
    ?_, rfl⟩, ?_⟩
  · norm_num [WordRepresents, mem_interval_iff, List.prod_cons, List.prod_nil]
  · intro xs ys h
    obtain ⟨hl, hu⟩ := legendre_word_length_integer_sandwich (by norm_num : (0 : ℝ) ≤ 2) h
    by_contra! hlt
    have hx : xs.length ≤ 9 := by omega
    have hy : ys.length ≤ 9 := by omega
    generalize xs.length = A at *
    generalize ys.length = B at *
    interval_cases A <;> interval_cases B
    all_goals first | (solve | norm_num at hl) | (solve | norm_num at hu) | omega

/-- Consecutive ratios in the indicated range have least length two, with the two
letters obtained by multiplication by the same cofactor. -/
theorem legendre_consecutive_ratio_word_length_two {n a : ℕ} (ha : 1 ≤ a)
    (han : a * (a + 1) < n) :
    let q : ℝ := ((n - a + 1 : ℕ) : ℝ) / (n - a : ℕ)
    (∃ xs ys, WordRepresents n q xs ys ∧ xs.length + ys.length = 2) ∧
      ∀ xs ys, WordRepresents n q xs ys → 2 ≤ xs.length + ys.length := by
  have ha₁ : a ≤ a * (a + 1) := by nlinarith
  have ha₂ : a + 1 ≤ a * (a + 1) := by nlinarith
  have hna : 2 ≤ n - a := by omega
  have he : n - a + a = n := by omega
  let k := n + a + 1
  let u := n - a
  let q : ℝ := ((u + 1 : ℕ) : ℝ) / (u : ℕ)
  have hu : (0 : ℝ) < (u : ℕ) := by exact_mod_cast (show 0 < u by omega)
  have hlo : u * k ∈ interval n := by
    apply mem_interval_iff.mpr
    dsimp [u, k]
    have hb : (n - a) * (n + a + 1) + a * (a + 1) = n ^ 2 + n := by nlinarith
    omega
  have hhi : (u + 1) * k ∈ interval n := by
    apply mem_interval_iff.mpr
    dsimp [u, k]
    have hb : (n - a + 1) * (n + a + 1) + a ^ 2 = n ^ 2 + 2 * n + 1 := by nlinarith
    have hs : 1 ≤ a ^ 2 := by nlinarith
    have hs' : a ^ 2 < n := by nlinarith
    omega
  refine ⟨⟨[(u + 1) * k], [u * k], ?_, rfl⟩, ?_⟩
  · change WordRepresents n q [(u + 1) * k] [u * k]
    refine ⟨by simpa, by simpa, ?_⟩
    simp only [List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul]
    dsimp [q]
    field_simp
  · intro xs ys h
    change WordRepresents n q xs ys at h
    have hq1 : 1 < q := by
      dsimp [q]
      rw [lt_div_iff₀ hu]
      push_cast
      linarith
    have hq2 : q < 2 := by
      dsimp [q]
      rw [div_lt_iff₀ hu]
      push_cast
      have : (2 : ℝ) ≤ (u : ℕ) := by exact_mod_cast hna
      linarith
    have hm2 (m : ℕ) (hm : m ∈ interval n) : (2 : ℝ) ≤ m := by
      have := (mem_interval_iff.mp hm).1
      have hn : 1 ≤ n := by omega
      exact_mod_cast (show 2 ≤ m by nlinarith)
    obtain ⟨hx, hy, heq⟩ := h
    by_contra! hl
    cases xs with
    | nil =>
      cases ys with
      | nil =>
        simp at heq
        linarith
      | cons y ys =>
        have hy' := hm2 y (hy y (by simp))
        cases ys with
        | nil =>
          simp at heq
          nlinarith
        | cons z zs => simp at hl
    | cons x xs =>
      cases ys with
      | nil =>
        have hx' := hm2 x (hx x (by simp))
        cases xs with
        | nil =>
          simp at heq
          linarith
        | cons z zs => simp at hl
      | cons y ys => simp at hl; omega

end LegendreConjecture.PrimeLockClassification
