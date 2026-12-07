module

public import LegendreConjecture.Basic
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Chebyshev
import LegendreConjecture.Frontier.FiniteChecks
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Exact Kummer Carry-Split Anatomy of `B n = choose (n ^ 2 + 2 * n) (2 * n)`

This file formalizes the three-regime `p`-adic anatomy of the Legendre binomial
coefficient `B n = Nat.choose (n ^ 2 + 2 * n) (2 * n)`, its Kummer carry-split
`v_p(B n) = c₁(n, p) + v_hi(n, p)`, elementary `O(n ^ (2/3) log n)` higher-carry bounds,
the exact `θ(2n)`-cancellation inequality `log (B n) ≤ θ(P^+(I_n)) + E(n)`,
a self-contained proof of Erdős's `∏_{p ≤ N} p ≤ 4 ^ N`, elementary lower bounds on
the `2n`-rough prime-product mass `log R_n`, the non-`2n`-smooth count `|S_n|`,
and the all-`n ≥ 1` zero-epsilon bound
`(1 / log 2) * n * log n < P^+(I_n)`.
-/

@[expose] public section

namespace LegendreConjecture.KummerBinomialAnatomy

open Finset

/-! ### Core definitions -/

/-- The Legendre binomial coefficient `B_n = choose (n² + 2n) (2n)`. -/
def B (n : ℕ) : ℕ :=
  Nat.choose (n ^ 2 + 2 * n) (2 * n)

/-- The non-`2n`-smooth integers in the open square interval `I_n = (n², (n+1)²)`,
i.e. those `m ∈ I_n` divisible by a prime `p > 2n` (equivalently `P⁺(m) > 2n`). -/
noncomputable def S (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m ↦ ∃ p, p.Prime ∧ 2 * n < p ∧ p ∣ m)

@[simp]
theorem mem_S {n m : ℕ} :
    m ∈ S n ↔ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧ ∃ p, p.Prime ∧ 2 * n < p ∧ p ∣ m := by
  classical
  simp [S]

/-- The rough prime product `R_n = ∏_{p ∣ B_n, p > 2n} p`. -/
def R (n : ℕ) : ℕ :=
  ∏ p ∈ (B n).primeFactors with 2 * n < p, p

/-- The first-order base-`p` Kummer carry in the addition `n² + 2n`. -/
def c₁ (n p : ℕ) : ℕ :=
  (n ^ 2 + 2 * n) / p - n ^ 2 / p - (2 * n) / p

/-- The higher-order (`k ≥ 2`) Kummer carry contribution `v_p(B_n) - c₁(n, p)`. -/
def v_hi (n p : ℕ) : ℕ :=
  padicValNat p (B n) - c₁ n p

/-- The total higher-carry logarithmic error `E(n) = ∑_{p ∣ B_n, p ≤ n} v_hi(n, p) log p`. -/
noncomputable def E (n : ℕ) : ℝ :=
  ∑ p ∈ (B n).primeFactors with p ≤ n, (v_hi n p : ℝ) * Real.log p

/-- The largest prime factor of `m` (with `0` for `m ≤ 1`). -/
def maxPrimeFactor (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- The largest prime factor occurring anywhere in `I_n = (n², (n+1)²)`. -/
def largestPrimeFactorInterval (n : ℕ) : ℕ :=
  (Ioc (n ^ 2) (n ^ 2 + 2 * n)).sup maxPrimeFactor

/-! ### Basic helpers -/

theorem B_pos (n : ℕ) : 0 < B n :=
  Nat.choose_pos (Nat.le_add_left (2 * n) (n ^ 2))

theorem B_ne_zero (n : ℕ) : B n ≠ 0 :=
  (B_pos n).ne'

theorem R_pos (n : ℕ) : 0 < R n :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

theorem padicValNat_eq_factorization {p m : ℕ} (hp : p.Prime) :
    padicValNat p m = m.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def _ hp]

private theorem card_multiples_Ioc {a b p : ℕ} (hp : 0 < p) :
    ((Ioc a b).filter (p ∣ ·)).card = b / p - a / p := by
  have hbij : ((Ioc a b).filter (p ∣ ·)).card = (Ioc (a / p) (b / p)).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ p * k) ?_ ?_ ?_
    · intro k hk
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hk
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right p k⟩
      · exact (Nat.div_lt_iff_lt_mul hp).mp hlo |> fun h ↦ by rwa [Nat.mul_comm] at h
      · exact (Nat.le_div_iff_mul_le hp).mp hhi |> fun h ↦ by rwa [Nat.mul_comm] at h
    · intro k₁ _ k₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hp heq
    · intro m hm
      obtain ⟨hmem, ⟨k, rfl⟩⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hmem
      refine ⟨k, mem_Ioc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [Nat.mul_comm])
      · exact (Nat.le_div_iff_mul_le hp).mpr (by rwa [Nat.mul_comm])
  rw [hbij, Nat.card_Ioc]

theorem c₁_eq_ite {n p : ℕ} (hp : 0 < p) :
    c₁ n p = if p ≤ (2 * n) % p + n ^ 2 % p then 1 else 0 := by
  unfold c₁
  rw [Nat.add_div hp]
  have hcomm : n ^ 2 % p + (2 * n) % p = (2 * n) % p + n ^ 2 % p := Nat.add_comm _ _
  rw [hcomm]
  split_ifs <;> omega

theorem c₁_le_one (n p : ℕ) : c₁ n p ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [c₁]
  · rw [c₁_eq_ite hp]
    split_ifs <;> omega

theorem c₁_eq_zero_or_one (n p : ℕ) : c₁ n p = 0 ∨ c₁ n p = 1 := by
  have := c₁_le_one n p
  omega

private theorem padicValNat_B_eq_kummer {n p : ℕ} (hp : p.Prime) :
    padicValNat p (B n) =
      #{i ∈ Ico 1 (Nat.log p (n ^ 2 + 2 * n) + 1) |
        p ^ i ≤ (2 * n) % p ^ i + n ^ 2 % p ^ i} := by
  rw [padicValNat_eq_factorization hp, B, Nat.factorization_choose' hp (Nat.lt_add_one _)]

private theorem padicValNat_B_split_kummer {n p : ℕ} (hp : p.Prime) :
    padicValNat p (B n) = c₁ n p +
      #{i ∈ Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1) |
        p ^ i ≤ (2 * n) % p ^ i + n ^ 2 % p ^ i} := by
  rw [padicValNat_B_eq_kummer hp]
  set b := Nat.log p (n ^ 2 + 2 * n)
  rcases Nat.eq_zero_or_pos b with hb | hb
  · have hlt : n ^ 2 + 2 * n < p := by
      have hor := Nat.log_eq_zero_iff.mp hb
      rcases hor with h | h
      · exact h
      · exfalso; have := hp.one_lt; omega
    have hc1 : c₁ n p = 0 := by
      unfold c₁
      rw [Nat.div_eq_of_lt hlt, Nat.div_eq_of_lt (show n ^ 2 < p by omega),
        Nat.div_eq_of_lt (show 2 * n < p by omega)]
    simp [hb, hc1]
  · have hIco : Ico 1 (b + 1) = insert 1 (Ico 2 (b + 1)) := by
      ext i
      simp only [mem_Ico, mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Ico 2 (b + 1) := by simp
    rw [hIco, filter_insert, c₁_eq_ite hp.pos]
    simp only [pow_one]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hmem ↦ h1not (mem_filter.mp hmem).1)]
      omega
    · simp

/-! ### Part 2 (early): Kummer carry-split identity -/

/-- Exact Kummer carry-split identity: `v_p(B_n) = c₁(n, p) + v_hi(n, p)`. -/
theorem kummer_carry_split_identity {n p : ℕ} (hp : p.Prime) :
    padicValNat p (B n) = c₁ n p + v_hi n p := by
  have h := padicValNat_B_split_kummer (n := n) hp
  unfold v_hi
  omega

/-- The higher-carry term `v_hi(n, p)` equals the count of base-`p` carries at digits `i ≥ 2`. -/
theorem v_hi_eq_kummer {n p : ℕ} (hp : p.Prime) :
    v_hi n p =
      #{i ∈ Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1) |
        p ^ i ≤ (2 * n) % p ^ i + n ^ 2 % p ^ i} := by
  have h := padicValNat_B_split_kummer (n := n) hp
  unfold v_hi
  omega

/-- Every prime `p > n` has zero higher carries (`v_hi(n, p) = 0`). -/
theorem v_hi_eq_zero_of_gt {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    v_hi n p = 0 := by
  rw [v_hi_eq_kummer hp]
  have hlt : n ^ 2 + 2 * n < p ^ 2 := by
    have : n + 1 ≤ p := hnp
    nlinarith
  have hlog : Nat.log p (n ^ 2 + 2 * n) < 2 := by
    rcases Nat.eq_zero_or_pos (n ^ 2 + 2 * n) with h0 | hpos
    · simp [h0]
    · exact Nat.log_lt_of_lt_pow hpos.ne' hlt
  have hempty : Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1) = ∅ := by
    ext i
    simp only [mem_Ico, notMem_empty, iff_false]
    omega
  simp [hempty]

theorem padicValNat_B_eq_c₁_of_gt {n p : ℕ} (hp : p.Prime) (hnp : n < p) :
    padicValNat p (B n) = c₁ n p := by
  rw [kummer_carry_split_identity hp, v_hi_eq_zero_of_gt hp hnp, add_zero]

/-! ### Part 1: Exact 3-regime `p`-adic anatomy of `B_n` -/

/-- Every integer in `I_n = (n², (n+1)²)` has at most one prime factor `> n`,
counted with multiplicity. -/
theorem unique_large_prime_factor {n m : ℕ} (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    (∀ q, q.Prime → n < q → padicValNat q m ≤ 1) ∧
    (∀ p₁ p₂, p₁.Prime → p₂.Prime → n < p₁ → n < p₂ → p₁ ∣ m → p₂ ∣ m → p₁ = p₂) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := Nat.zero_lt_of_lt hlo
  constructor
  · intro q hq hnq
    by_contra! hgt
    have h2 : 2 ≤ padicValNat q m := hgt
    have hdvd : q ^ 2 ∣ m :=
      (Nat.pow_dvd_pow q h2).trans (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd q m)
    have hle : q ^ 2 ≤ m := Nat.le_of_dvd hm0 hdvd
    nlinarith
  · intro p₁ p₂ hp₁ hp₂ hn₁ hn₂ hd₁ hd₂
    by_contra hne
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
    have hmul : p₁ * p₂ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have hle : p₁ * p₂ ≤ m := Nat.le_of_dvd hm0 hmul
    nlinarith

/-- **Rough regime (`p > 2n`):** `v_p(B_n) ∈ {0, 1}`, and `v_p(B_n) = 1` iff `p` divides
a unique integer in `I_n`. -/
theorem kummer_rough_regime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (h2n : 2 * n < p) :
    (padicValNat p (B n) = 0 ∨ padicValNat p (B n) = 1) ∧
    (padicValNat p (B n) = 1 ↔ ∃! m, m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧ p ∣ m) := by
  have hnp : n < p := by omega
  have hval : padicValNat p (B n) = ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (p ∣ ·)).card := by
    rw [padicValNat_B_eq_c₁_of_gt hp hnp, c₁, Nat.div_eq_of_lt h2n, Nat.sub_zero,
      card_multiples_Ioc hp.pos]
  refine ⟨?_, ?_⟩
  · rw [padicValNat_B_eq_c₁_of_gt hp hnp]
    exact c₁_eq_zero_or_one n p
  · rw [hval, Finset.card_eq_one]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_, ?_⟩
      · have hmem : m ∈ (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (p ∣ ·) := by
          rw [hm]; exact mem_singleton_self m
        exact mem_filter.mp hmem
      · intro y hy
        have hy' : y ∈ (Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (p ∣ ·) := mem_filter.mpr hy
        rw [hm] at hy'
        exact mem_singleton.mp hy'
    · rintro ⟨m, hm, huniq⟩
      refine ⟨m, ?_⟩
      ext y
      simp only [mem_filter, mem_singleton]
      exact ⟨fun hy ↦ huniq y hy, fun hy ↦ hy ▸ hm⟩

/-- The rough part `R_n` is squarefree. -/
theorem rough_part_squarefree (n : ℕ) : Squarefree (R n) := by
  unfold R
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mpr hpq
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).squarefree

/-- Every prime `p > 2n` dividing `B_n` occurs with exponent `1`, so `R_n` is the exact
rough part of `B_n`. -/
theorem rough_part_eq_prod_pow {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ (B n).primeFactors with 2 * n < p, p ^ padicValNat p (B n) = R n := by
  unfold R
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨hpf, h2n⟩ := mem_filter.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hpf
  have hne : padicValNat p (B n) ≠ 0 := by
    rw [padicValNat_eq_factorization hpr]
    exact Finsupp.mem_support_iff.mp (Nat.support_factorization (B n) ▸ hpf)
  rcases (kummer_rough_regime hn hpr h2n).1 with h0 | h1
  · exact absurd h0 hne
  · rw [h1, pow_one]

/-- If `m ∈ I_n` has a prime factor `p > n`, then `p` is the largest prime factor of `m`. -/
theorem maxPrimeFactor_eq_of_gt_n {n m p : ℕ}
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hp : p.Prime) (hnp : n < p) (hdvd : p ∣ m) :
    maxPrimeFactor m = p := by
  have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1).ne'
  apply le_antisymm
  · refine Finset.sup_le fun q hq ↦ ?_
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    dsimp only [id]
    by_cases hqn : n < q
    · exact ((unique_large_prime_factor hm).2 q p hqp hp hqn hnp hqd hdvd).le
    · omega
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm0⟩)

/-- `m ↦ maxPrimeFactor m` is a bijection from `S_n` onto `{p ∈ (B n).primeFactors : 2n < p}`. -/
theorem rough_bijection {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn maxPrimeFactor (S n : Set ℕ)
      (((B n).primeFactors.filter (2 * n < ·)) : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hmI, p, hp, h2n, hdvd⟩ := mem_S.mp (Finset.mem_coe.mp hm)
    have hmax : maxPrimeFactor m = p :=
      maxPrimeFactor_eq_of_gt_n hmI hp (by omega) hdvd
    rw [Finset.mem_coe, mem_filter, hmax]
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, ?_, B_ne_zero n⟩, h2n⟩
    have huniq : ∃! x, x ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) ∧ p ∣ x := by
      refine ⟨m, ⟨hmI, hdvd⟩, fun y ⟨hyI, hyd⟩ ↦ ?_⟩
      obtain ⟨hlo₁, hhi₁⟩ := mem_Ioc.mp hmI
      obtain ⟨hlo₂, hhi₂⟩ := mem_Ioc.mp hyI
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : p ≤ m - y := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdvd hyd)
        omega
      · have hle : p ≤ y - m := Nat.le_of_dvd (by omega) (Nat.dvd_sub hyd hdvd)
        omega
    have hv1 : padicValNat p (B n) = 1 := (kummer_rough_regime hn hp h2n).2.mpr huniq
    have hp1 : p ^ 1 ∣ B n := by
      rw [← hv1, Nat.padicValNat_def]
      exact pow_multiplicity_dvd p (B n)
    simpa using hp1
  · intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨hm₁I, p₁, hp₁, h2n₁, hd₁⟩ := mem_S.mp (Finset.mem_coe.mp hm₁)
    obtain ⟨hm₂I, p₂, hp₂, h2n₂, hd₂⟩ := mem_S.mp (Finset.mem_coe.mp hm₂)
    have heq₁ : maxPrimeFactor m₁ = p₁ := maxPrimeFactor_eq_of_gt_n hm₁I hp₁ (by omega) hd₁
    have heq₂ : maxPrimeFactor m₂ = p₂ := maxPrimeFactor_eq_of_gt_n hm₂I hp₂ (by omega) hd₂
    rw [heq₁, heq₂] at heq
    subst heq
    obtain ⟨hlo₁, hhi₁⟩ := mem_Ioc.mp hm₁I
    obtain ⟨hlo₂, hhi₂⟩ := mem_Ioc.mp hm₂I
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : p₁ ≤ m₂ - m₁ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd₂ hd₁)
      omega
    · have hle : p₁ ≤ m₁ - m₂ := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd₁ hd₂)
      omega
  · intro p hp
    obtain ⟨hpf, h2n⟩ := mem_filter.mp (Finset.mem_coe.mp hp)
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne : padicValNat p (B n) ≠ 0 := by
      rw [padicValNat_eq_factorization hpr]
      exact Finsupp.mem_support_iff.mp (Nat.support_factorization (B n) ▸ hpf)
    have hv1 : padicValNat p (B n) = 1 :=
      (kummer_rough_regime hn hpr h2n).1.resolve_left hne
    obtain ⟨m, ⟨hmI, hdvd⟩, _⟩ := (kummer_rough_regime hn hpr h2n).2.mp hv1
    refine ⟨m, Finset.mem_coe.mpr (mem_S.mpr ⟨hmI, p, hpr, h2n, hdvd⟩), ?_⟩
    exact maxPrimeFactor_eq_of_gt_n hmI hpr (by omega) hdvd

theorem card_S_eq {n : ℕ} (hn : 1 ≤ n) :
    (S n).card = ((B n).primeFactors.filter (2 * n < ·)).card := by
  have hbij := rough_bijection hn
  exact Finset.card_bij (fun m _ ↦ maxPrimeFactor m)
    (fun m hm ↦ Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hm)))
    (fun m₁ hm₁ m₂ hm₂ h ↦ hbij.injOn (Finset.mem_coe.mpr hm₁) (Finset.mem_coe.mpr hm₂) h)
    (fun p hp ↦ by
      obtain ⟨m, hm, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hp)
      exact ⟨m, Finset.mem_coe.mp hm, rfl⟩)

theorem prod_maxPrimeFactor_S {n : ℕ} (hn : 1 ≤ n) :
    ∏ m ∈ S n, maxPrimeFactor m = R n := by
  unfold R
  have hbij := rough_bijection hn
  exact Finset.prod_bij (fun m _ ↦ maxPrimeFactor m)
    (fun m hm ↦ Finset.mem_coe.mp (hbij.mapsTo (Finset.mem_coe.mpr hm)))
    (fun m₁ hm₁ m₂ hm₂ h ↦ hbij.injOn (Finset.mem_coe.mpr hm₁) (Finset.mem_coe.mpr hm₂) h)
    (fun p hp ↦ by
      obtain ⟨m, hm, rfl⟩ := hbij.surjOn (Finset.mem_coe.mpr hp)
      exact ⟨m, Finset.mem_coe.mp hm, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Mid regime (`n < p ≤ 2n`):** `v_p(B_n)` equals the count of multiples of `p` in `I_n`
minus `1`, is at most `1`, and equals `1` iff `2p - 2n ≤ n² % p`. -/
theorem kummer_mid_regime {n p : ℕ} (hp : p.Prime) (hlo : n < p) (hhi : p ≤ 2 * n) :
    padicValNat p (B n) = ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (p ∣ ·)).card - 1 ∧
    padicValNat p (B n) ≤ 1 ∧
    (padicValNat p (B n) = 1 ↔ 2 * p - 2 * n ≤ n ^ 2 % p) := by
  have hdiv : (2 * n) / p = 1 := by
    have h1 : 1 ≤ (2 * n) / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have h2 : (2 * n) / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega)
    omega
  have hmod : (2 * n) % p = 2 * n - p := by
    have hdm := Nat.div_add_mod (2 * n) p
    rw [hdiv, mul_one] at hdm
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [padicValNat_B_eq_c₁_of_gt hp hlo, c₁, hdiv, card_multiples_Ioc hp.pos]
  · rw [padicValNat_B_eq_c₁_of_gt hp hlo]
    exact c₁_le_one n p
  · rw [padicValNat_B_eq_c₁_of_gt hp hlo, c₁_eq_ite hp.pos, hmod]
    split_ifs with h
    · simp only [true_iff]; omega
    · simp only [false_iff]; omega

/-- **Mid-regime lower exclusion:** if `n + 1` is prime, then `v_{n+1}(B_n) = 0`. -/
theorem kummer_mid_lower_exclusion {n : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime (n + 1)) :
    padicValNat (n + 1) (B n) = 0 := by
  have hmid := kummer_mid_regime (n := n) hp (by omega) (by omega)
  have hmod : n ^ 2 % (n + 1) = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsq : (k + 1) ^ 2 = k * (k + 1 + 1) + 1 := by ring
    rw [hsq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hne : padicValNat (n + 1) (B n) ≠ 1 := by
    intro h1
    have hcond := hmid.2.2.mp h1
    rw [hmod] at hcond
    omega
  have hle := hmid.2.1
  omega

/-- **Mid-regime forced band:** if `p = n + a` is prime with `a ≥ 2` and `a² - a < n`,
then `v_p(B_n) = 1`. -/
theorem kummer_mid_forced_band {n a : ℕ} (ha : 2 ≤ a) (han : a ^ 2 - a < n)
    (hp : Nat.Prime (n + a)) :
    padicValNat (n + a) (B n) = 1 := by
  have ha2_ge : 2 * a ≤ a ^ 2 := by
    have : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha
    simpa [sq] using this
  have ha_lt_n : a < n := by omega
  have hmid := kummer_mid_regime (n := n) hp (by omega) (by omega)
  apply hmid.2.2.mpr
  have hsq : n ^ 2 = (n - a) * (n + a) + a ^ 2 := by
    have hna : a ≤ n := ha_lt_n.le
    zify [hna]
    ring
  have ha2_lt : a ^ 2 < n + a := by omega
  have hmod : n ^ 2 % (n + a) = a ^ 2 := by
    rw [hsq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha2_lt]
  rw [hmod]
  omega

/-- **Mid-regime upper exclusion:** if `n ≥ 4` and `2n - 1` is prime, then `v_{2n-1}(B_n) = 0`. -/
theorem kummer_mid_upper_exclusion {n : ℕ} (hn : 4 ≤ n) (hp : Nat.Prime (2 * n - 1)) :
    padicValNat (2 * n - 1) (B n) = 0 := by
  have hmid := kummer_mid_regime (n := n) hp (by omega) (by omega)
  have hne : padicValNat (2 * n - 1) (B n) ≠ 1 := by
    intro h1
    have hcond := hmid.2.2.mp h1
    have hlt := Nat.mod_lt (n ^ 2) hp.pos
    have hmod : n ^ 2 % (2 * n - 1) = 2 * n - 2 := by omega
    have hdvd : (2 * n - 1) ∣ (n ^ 2 + 1) := by
      have hdm := Nat.div_add_mod (n ^ 2) (2 * n - 1)
      rw [hmod] at hdm
      refine ⟨n ^ 2 / (2 * n - 1) + 1, ?_⟩
      rw [Nat.mul_add, mul_one]
      omega
    have hmul : (2 * n - 1) ∣ 4 * (n ^ 2 + 1) := dvd_mul_of_dvd_right hdvd 4
    have hid : 4 * (n ^ 2 + 1) = (2 * n - 1) * (2 * n + 1) + 5 := by
      zify [show 1 ≤ 2 * n by omega]
      ring
    rw [hid] at hmul
    have hdvd5 : (2 * n - 1) ∣ 5 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hmul
    have hle5 : 2 * n - 1 ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
    omega
  have hle := hmid.2.1
  omega

/-- The unique upper-edge exception `(n, p) = (3, 5)` has `v_5(B_3) = 1`. -/
theorem kummer_mid_upper_exception : padicValNat 5 (B 3) = 1 := by
  have hmid := kummer_mid_regime (n := 3) (p := 5) (by decide) (by decide) (by decide)
  exact hmid.2.2.mpr (by decide)

/-- Complete characterization of the upper edge `p = 2n - 1` for `n ≥ 2`. -/
theorem kummer_mid_upper_iff {n : ℕ} (hn : 2 ≤ n) (hp : Nat.Prime (2 * n - 1)) :
    padicValNat (2 * n - 1) (B n) = 1 ↔ n = 3 := by
  constructor
  · intro h1
    rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
    · exfalso
      have hmid := kummer_mid_regime (n := 2) (p := 3) (by decide) (by decide) (by decide)
      have hcond := hmid.2.2.mp h1
      norm_num at hcond
    · rfl
    · exfalso
      have h0 := kummer_mid_upper_exclusion h4 hp
      omega
  · rintro rfl
    exact kummer_mid_upper_exception

/-- **Small regime (`p ≤ n`):** strict prime-power bound `p ^ v_p(B_n) ≤ n² + 2n - 1`. -/
theorem kummer_small_regime_strict {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hpn : p ≤ n) :
    p ^ padicValNat p (B n) ≤ n ^ 2 + 2 * n - 1 := by
  have hle : p ^ padicValNat p (B n) ≤ n ^ 2 + 2 * n := by
    rw [padicValNat_eq_factorization hp, B]
    exact (Nat.pow_le_pow_right hp.pos Nat.factorization_choose_le_log).trans
      (Nat.pow_log_le_self p (by positivity))
  suffices hne : p ^ padicValNat p (B n) ≠ n ^ 2 + 2 * n by omega
  intro heq
  have hn2 : 2 ≤ n := hp.two_le.trans hpn
  have hndvd : n ∣ p ^ padicValNat p (B n) := by
    rw [heq]
    exact ⟨n + 2, by ring⟩
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : n.minFac ∣ p ^ padicValNat p (B n) := (Nat.minFac_dvd n).trans hndvd
  have hmin_eq : n.minFac = p := (Nat.prime_dvd_prime_iff_eq hmin_prime hp).mp
    (hmin_prime.dvd_of_dvd_pow hmin_dvd)
  have hpdvd_n : p ∣ n := hmin_eq ▸ Nat.minFac_dvd n
  have hpdvd_2n : p ∣ 2 * n := dvd_mul_of_dvd_right hpdvd_n 2
  have h1 : 1 ≤ (2 * n).factorization p := by
    have hmem : p ∈ (2 * n).factorization.support := by
      rw [Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd_2n, by omega⟩
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)
  have hadd := Nat.factorization_add_factorization_choose_le_log
    (n := n ^ 2 + 2 * n) (k := 2 * n) (p := p) (by omega)
  rw [← B, ← padicValNat_eq_factorization (m := B n) hp, ← heq, Nat.log_pow hp.one_lt] at hadd
  omega

/-! ### Part 2: Elementary `O(n ^ (2/3) log n)` higher-carry bounds -/

/-- For each `j ≥ 1`, at most one integer `p` satisfies `j * p² ∈ I_n`. -/
theorem unique_square_multiple_in_interval {n j p₁ p₂ : ℕ} (hj : 1 ≤ j)
    (h₁ : j * p₁ ^ 2 ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (h₂ : j * p₂ ^ 2 ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) : p₁ = p₂ := by
  wlog hle : p₁ ≤ p₂ generalizing p₁ p₂
  · exact (this h₂ h₁ (by omega)).symm
  by_contra hne
  have hlt : p₁ + 1 ≤ p₂ := by omega
  obtain ⟨hlo₁, _⟩ := mem_Ioc.mp h₁
  obtain ⟨_, hhi₂⟩ := mem_Ioc.mp h₂
  have h2n : 2 * n < 2 * j * p₁ := by
    have hsq : (2 * n) ^ 2 < (2 * j * p₁) ^ 2 := by
      have : j * p₁ ^ 2 ≤ j ^ 2 * p₁ ^ 2 := by nlinarith
      nlinarith
    by_contra! hle2
    have := Nat.pow_le_pow_left hle2 2
    omega
  have hstep : j * (p₁ + 1) ^ 2 ≤ j * p₂ ^ 2 :=
    Nat.mul_le_mul_left j (Nat.pow_le_pow_left hlt 2)
  nlinarith

private theorem v_hi_le_one_and_square_multiple {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hp3 : n ^ 2 + 2 * n < p ^ 3) :
    v_hi n p ≤ 1 ∧
    (v_hi n p = 1 →
      1 ≤ (n ^ 2 + 2 * n) / p ^ 2 ∧
      ((n ^ 2 + 2 * n) / p ^ 2) * p ^ 2 ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) := by
  have hlog : Nat.log p (n ^ 2 + 2 * n) < 3 :=
    Nat.log_lt_of_lt_pow (by positivity) hp3
  have hsub : Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1) ⊆ {2} := by
    intro i hi
    simp only [mem_Ico, mem_singleton] at hi ⊢
    omega
  rw [v_hi_eq_kummer hp]
  have hle1 : #{i ∈ Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1) |
      p ^ i ≤ (2 * n) % p ^ i + n ^ 2 % p ^ i} ≤ 1 := by
    calc
      _ ≤ (Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1)).card := card_filter_le _ _
      _ ≤ ({2} : Finset ℕ).card := card_le_card hsub
      _ = 1 := card_singleton 2
  refine ⟨hle1, fun h1 ↦ ?_⟩
  have hne : (Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1)).filter
      (fun i ↦ p ^ i ≤ (2 * n) % p ^ i + n ^ 2 % p ^ i) |>.Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨i, hi⟩ := hne
  have hi2 : i = 2 := mem_singleton.mp (hsub (mem_filter.mp hi).1)
  have hcarry : p ^ 2 ≤ (2 * n) % p ^ 2 + n ^ 2 % p ^ 2 := hi2 ▸ (mem_filter.mp hi).2
  have hdiv : (n ^ 2 + 2 * n) / p ^ 2 = n ^ 2 / p ^ 2 + (2 * n) / p ^ 2 + 1 := by
    rw [Nat.add_div (pow_pos hp.pos 2)]
    have hcomm : n ^ 2 % p ^ 2 + (2 * n) % p ^ 2 = (2 * n) % p ^ 2 + n ^ 2 % p ^ 2 :=
      Nat.add_comm _ _
    rw [hcomm]
    simp [hcarry]
  have hlo : n ^ 2 < ((n ^ 2 + 2 * n) / p ^ 2) * p ^ 2 := by
    have hlt := Nat.lt_mul_div_succ (n ^ 2) (pow_pos hp.pos 2)
    have hge : n ^ 2 / p ^ 2 + 1 ≤ (n ^ 2 + 2 * n) / p ^ 2 := by
      rw [hdiv]
      exact Nat.add_le_add_right (Nat.le_add_right _ _) 1
    have hmul : p ^ 2 * (n ^ 2 / p ^ 2 + 1) ≤ ((n ^ 2 + 2 * n) / p ^ 2) * p ^ 2 := by
      rw [Nat.mul_comm (p ^ 2)]
      exact Nat.mul_le_mul_right (p ^ 2) hge
    exact hlt.trans_le hmul
  have hhi : ((n ^ 2 + 2 * n) / p ^ 2) * p ^ 2 ≤ n ^ 2 + 2 * n :=
    Nat.div_mul_le_self (n ^ 2 + 2 * n) (p ^ 2)
  have hjpos : 1 ≤ (n ^ 2 + 2 * n) / p ^ 2 := by
    by_contra! h0
    have hz : (n ^ 2 + 2 * n) / p ^ 2 = 0 := Nat.lt_one_iff.mp h0
    rw [hz, zero_mul] at hlo
    exact Nat.not_lt_zero _ hlo
  exact ⟨hjpos, mem_Ioc.mpr ⟨hlo, hhi⟩⟩

private theorem card_large_v_hi_le {n L : ℕ} (hn : 2 ≤ n) (hLpos : 1 ≤ L)
    (hL : n ^ 2 + 2 * n < L ^ 3) :
    (((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter (fun p ↦ v_hi n p = 1)).card ≤
      (n ^ 2 + 2 * n) / L ^ 2 := by
  let T := ((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter (fun p ↦ v_hi n p = 1)
  have hcard : T.card ≤ (Icc 1 ((n ^ 2 + 2 * n) / L ^ 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (n ^ 2 + 2 * n) / p ^ 2) ?_ ?_
    · intro p hp
      obtain ⟨hp', hv1⟩ := mem_filter.mp hp
      obtain ⟨hpf, hLp, _⟩ := mem_filter.mp hp'
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hp3 : n ^ 2 + 2 * n < p ^ 3 := hL.trans (Nat.pow_lt_pow_left hLp (by decide))
      have hsm := (v_hi_le_one_and_square_multiple hn hpr hp3).2 hv1
      refine Finset.mem_coe.mpr (mem_Icc.mpr ⟨hsm.1, ?_⟩)
      exact Nat.div_le_div_left (Nat.pow_le_pow_left hLp.le 2) (by positivity)
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁', hv₁⟩ := mem_filter.mp hp₁
      obtain ⟨hpf₁, hLp₁, _⟩ := mem_filter.mp hp₁'
      obtain ⟨hp₂', hv₂⟩ := mem_filter.mp hp₂
      obtain ⟨hpf₂, hLp₂, _⟩ := mem_filter.mp hp₂'
      have hpr₁ := Nat.prime_of_mem_primeFactors hpf₁
      have hpr₂ := Nat.prime_of_mem_primeFactors hpf₂
      have hsm₁ := (v_hi_le_one_and_square_multiple hn hpr₁
        (hL.trans (Nat.pow_lt_pow_left hLp₁ (by decide)))).2 hv₁
      have hsm₂ := (v_hi_le_one_and_square_multiple hn hpr₂
        (hL.trans (Nat.pow_lt_pow_left hLp₂ (by decide)))).2 hv₂
      dsimp only at heq
      rw [← heq] at hsm₂
      exact unique_square_multiple_in_interval hsm₁.1 hsm₁.2 hsm₂.2
  simpa [Nat.card_Icc] using hcard

/-- Multiplicative form of the `O(n ^ (2/3) log n)` higher-carry bound. -/
theorem higher_carry_bound_nat {n L : ℕ} (hn : 2 ≤ n) (hLpos : 1 ≤ L)
    (hL : n ^ 2 + 2 * n < L ^ 3) :
    ∏ p ∈ (B n).primeFactors with p ≤ n, p ^ v_hi n p ≤
      (n ^ 2 + 2 * n) ^ Nat.primeCounting L * n ^ ((n ^ 2 + 2 * n) / L ^ 2) := by
  let P := (B n).primeFactors.filter (· ≤ n)
  let P_lo := P.filter (· ≤ L)
  let P_hi := P.filter (fun p ↦ ¬ p ≤ L)
  have hsplit : ∏ p ∈ P, p ^ v_hi n p =
      (∏ p ∈ P_lo, p ^ v_hi n p) * (∏ p ∈ P_hi, p ^ v_hi n p) :=
    (Finset.prod_filter_mul_prod_filter_not P (· ≤ L) _).symm
  rw [hsplit]
  apply Nat.mul_le_mul
  · calc
      ∏ p ∈ P_lo, p ^ v_hi n p ≤ ∏ _p ∈ P_lo, (n ^ 2 + 2 * n) := by
        refine Finset.prod_le_prod fun p hp ↦ ?_
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1
        have hle : v_hi n p ≤ padicValNat p (B n) := Nat.sub_le _ _
        calc
          p ^ v_hi n p ≤ p ^ padicValNat p (B n) := Nat.pow_le_pow_right hpr.pos hle
          _ ≤ n ^ 2 + 2 * n := by
            rw [padicValNat_eq_factorization hpr, B]
            exact (Nat.pow_le_pow_right hpr.pos Nat.factorization_choose_le_log).trans
              (Nat.pow_log_le_self p (by positivity))
      _ = (n ^ 2 + 2 * n) ^ P_lo.card := Finset.prod_const _
      _ ≤ (n ^ 2 + 2 * n) ^ Nat.primeCounting L := by
        apply Nat.pow_le_pow_right (by positivity)
        rw [← Nat.primesLE_card_eq_primeCounting]
        refine Finset.card_le_card fun p hp ↦ ?_
        obtain ⟨hpP, hpL⟩ := mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨hpL, Nat.prime_of_mem_primeFactors (mem_filter.mp hpP).1⟩
  · let T := ((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter (fun p ↦ v_hi n p = 1)
    have hP_hi : P_hi = (B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n) := by
      ext p
      simp only [P_hi, P, mem_filter, not_le]
      tauto
    have hprod_T : ∏ p ∈ P_hi, p ^ v_hi n p = ∏ p ∈ T, p := by
      rw [hP_hi]
      rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p ↦ v_hi n p = 1)]
      have h1 : ∏ p ∈ T, p ^ v_hi n p = ∏ p ∈ T, p :=
        Finset.prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2, pow_one]
      have h0 : ∏ p ∈ ((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter
          (fun p ↦ ¬ v_hi n p = 1), p ^ v_hi n p = 1 := by
        refine Finset.prod_eq_one fun p hp ↦ ?_
        obtain ⟨hp', hne1⟩ := mem_filter.mp hp
        obtain ⟨hpf, hLp, _⟩ := mem_filter.mp hp'
        have hpr := Nat.prime_of_mem_primeFactors hpf
        have hvle := (v_hi_le_one_and_square_multiple hn hpr
          (hL.trans (Nat.pow_lt_pow_left hLp (by decide)))).1
        have hv0 : v_hi n p = 0 := by omega
        rw [hv0, pow_zero]
      rw [h1, h0, mul_one]
    rw [hprod_T]
    calc
      ∏ p ∈ T, p ≤ ∏ _p ∈ T, n :=
        Finset.prod_le_prod fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2.2
      _ = n ^ T.card := Finset.prod_const _
      _ ≤ n ^ ((n ^ 2 + 2 * n) / L ^ 2) :=
        Nat.pow_le_pow_right (by omega) (card_large_v_hi_le hn hLpos hL)

/-- Logarithmic form of the `O(n ^ (2/3) log n)` higher-carry bound. -/
theorem higher_carry_bound_real {n L : ℕ} (hn : 2 ≤ n) (hLpos : 1 ≤ L)
    (hL : n ^ 2 + 2 * n < L ^ 3) :
    E n ≤ (Nat.primeCounting L : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) +
      (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * Real.log n := by
  have hnat := higher_carry_bound_nat hn hLpos hL
  have hposL : (0 : ℝ) < ((∏ p ∈ (B n).primeFactors with p ≤ n, p ^ v_hi n p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have hlog := Real.log_le_log hposL (by exact_mod_cast hnat :
    ((∏ p ∈ (B n).primeFactors with p ≤ n, p ^ v_hi n p : ℕ) : ℝ) ≤
      (((n ^ 2 + 2 * n) ^ Nat.primeCounting L * n ^ ((n ^ 2 + 2 * n) / L ^ 2) : ℕ) : ℝ))
  have hE : Real.log ((∏ p ∈ (B n).primeFactors with p ≤ n, p ^ v_hi n p : ℕ) : ℝ) = E n := by
    unfold E
    push_cast
    rw [Real.log_prod fun p hp ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Real.log_pow]
  rw [hE] at hlog
  refine hlog.trans_eq ?_
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

/-- Refined three-band higher-carry bound isolating `p ≤ M`, `M < p ≤ L`, and `L < p ≤ n`. -/
theorem higher_carry_bound_three_split {n M L₁ L : ℕ} (hn : 2 ≤ n)
    (hL₁pos : 1 ≤ L₁) (hL₁L : L₁ ≤ L)
    (hM4 : n ^ 2 + 2 * n < M ^ 4) (hL₁3 : n ^ 2 + 2 * n < L₁ ^ 3) :
    E n ≤ (Nat.primeCounting M : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) +
      Chebyshev.theta L₁ + Chebyshev.theta L +
      (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * Real.log n := by
  let P := (B n).primeFactors.filter (· ≤ n)
  have hsplit1 : E n =
      (∑ p ∈ P.filter (· ≤ L), (v_hi n p : ℝ) * Real.log p) +
      (∑ p ∈ P.filter (fun p ↦ ¬ p ≤ L), (v_hi n p : ℝ) * Real.log p) := by
    unfold E
    exact (Finset.sum_filter_add_sum_filter_not P (· ≤ L) _).symm
  have hsplit2 : ∑ p ∈ P.filter (· ≤ L), (v_hi n p : ℝ) * Real.log p =
      (∑ p ∈ (P.filter (· ≤ L)).filter (· ≤ M), (v_hi n p : ℝ) * Real.log p) +
      (∑ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M), (v_hi n p : ℝ) * Real.log p) :=
    (Finset.sum_filter_add_sum_filter_not _ (· ≤ M) _).symm
  rw [hsplit1, hsplit2]
  have hpart1 : ∑ p ∈ (P.filter (· ≤ L)).filter (· ≤ M), (v_hi n p : ℝ) * Real.log p ≤
      (Nat.primeCounting M : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) := by
    calc
      _ ≤ ∑ _p ∈ (P.filter (· ≤ L)).filter (· ≤ M), Real.log (n ^ 2 + 2 * n : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpr := Nat.prime_of_mem_primeFactors
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hle : p ^ v_hi n p ≤ n ^ 2 + 2 * n := by
          calc
            p ^ v_hi n p ≤ p ^ padicValNat p (B n) :=
              Nat.pow_le_pow_right hpr.pos (Nat.sub_le _ _)
            _ ≤ n ^ 2 + 2 * n := by
              rw [padicValNat_eq_factorization hpr, B]
              exact (Nat.pow_le_pow_right hpr.pos Nat.factorization_choose_le_log).trans
                (Nat.pow_log_le_self p (by positivity))
        rw [← Real.log_pow]
        exact Real.log_le_log (pow_pos hppos _) (by exact_mod_cast hle)
      _ = (((P.filter (· ≤ L)).filter (· ≤ M)).card : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.primeCounting M : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) := by
        gcongr
        · exact Real.log_nonneg (by exact_mod_cast (by nlinarith : 1 ≤ n ^ 2 + 2 * n))
        · rw [← Nat.primesLE_card_eq_primeCounting]
          refine Finset.card_le_card fun p hp ↦ ?_
          have hpr := Nat.prime_of_mem_primeFactors
            (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, hpr⟩
  have hpart2 : ∑ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M), (v_hi n p : ℝ) * Real.log p ≤
      Chebyshev.theta L₁ + Chebyshev.theta L := by
    have hterm : ∀ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M),
        (v_hi n p : ℝ) * Real.log p ≤
          (if p ≤ L₁ then Real.log p else 0) + Real.log p := by
      intro p hp
      obtain ⟨hpL, hnotM⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hpL).1).1
      have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      by_cases hleL₁ : p ≤ L₁
      · have hp4 : n ^ 2 + 2 * n < p ^ 4 :=
          hM4.trans (Nat.pow_lt_pow_left (by omega : M < p) (by decide))
        have hlog4 : Nat.log p (n ^ 2 + 2 * n) < 4 :=
          Nat.log_lt_of_lt_pow (by positivity) hp4
        have hv2 : v_hi n p ≤ 2 := by
          rw [v_hi_eq_kummer hpr]
          calc
            _ ≤ (Ico 2 (Nat.log p (n ^ 2 + 2 * n) + 1)).card := card_filter_le _ _
            _ = Nat.log p (n ^ 2 + 2 * n) + 1 - 2 := Nat.card_Ico _ _
            _ ≤ 2 := by omega
        simp only [hleL₁, ↓reduceIte]
        have hv2R : (v_hi n p : ℝ) ≤ 2 := by exact_mod_cast hv2
        nlinarith
      · have hp3 : n ^ 2 + 2 * n < p ^ 3 :=
          hL₁3.trans (Nat.pow_lt_pow_left (by omega : L₁ < p) (by decide))
        have hv1 : v_hi n p ≤ 1 := (v_hi_le_one_and_square_multiple hn hpr hp3).1
        simp only [hleL₁, ↓reduceIte, zero_add]
        have hv1R : (v_hi n p : ℝ) ≤ 1 := by exact_mod_cast hv1
        nlinarith
    calc
      _ ≤ ∑ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M),
            ((if p ≤ L₁ then Real.log p else 0) + Real.log p) :=
        Finset.sum_le_sum hterm
      _ = (∑ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M) with p ≤ L₁, Real.log p) +
          (∑ p ∈ (P.filter (· ≤ L)).filter (fun p ↦ ¬ p ≤ M), Real.log p) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      _ ≤ (∑ p ∈ L₁.primesLE, Real.log p) + (∑ p ∈ L.primesLE, Real.log p) := by
        apply add_le_add
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
            (fun p _ _ ↦ Real.log_natCast_nonneg p)
          obtain ⟨hp', hpL₁⟩ := mem_filter.mp hp
          have hpr := Nat.prime_of_mem_primeFactors
            (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
          exact Nat.mem_primesLE.mpr ⟨hpL₁, hpr⟩
        · refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
            (fun p _ _ ↦ Real.log_natCast_nonneg p)
          obtain ⟨hpL, _⟩ := mem_filter.mp hp
          have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hpL).1).1
          exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hpL).2, hpr⟩
      _ = Chebyshev.theta L₁ + Chebyshev.theta L := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  have hpart3 : ∑ p ∈ P.filter (fun p ↦ ¬ p ≤ L), (v_hi n p : ℝ) * Real.log p ≤
      (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * Real.log n := by
    have hL3 : n ^ 2 + 2 * n < L ^ 3 :=
      hL₁3.trans_le (Nat.pow_le_pow_left hL₁L 3)
    have hLpos : 1 ≤ L := hL₁pos.trans hL₁L
    let T := ((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter (fun p ↦ v_hi n p = 1)
    have hP3 : P.filter (fun p ↦ ¬ p ≤ L) = (B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n) := by
      ext p
      simp only [P, mem_filter, not_le]
      tauto
    rw [hP3, ← Finset.sum_filter_add_sum_filter_not _ (fun p ↦ v_hi n p = 1)]
    have hzero : ∑ p ∈ ((B n).primeFactors.filter (fun p ↦ L < p ∧ p ≤ n)).filter
        (fun p ↦ ¬ v_hi n p = 1), (v_hi n p : ℝ) * Real.log p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hp', hne1⟩ := mem_filter.mp hp
      obtain ⟨hpf, hLp, _⟩ := mem_filter.mp hp'
      have hpr := Nat.prime_of_mem_primeFactors hpf
      have hv1 := (v_hi_le_one_and_square_multiple hn hpr
        (hL3.trans (Nat.pow_lt_pow_left hLp (by decide)))).1
      have hv0 : v_hi n p = 0 := by omega
      simp [hv0]
    rw [hzero, add_zero]
    calc
      ∑ p ∈ T, (v_hi n p : ℝ) * Real.log p ≤ ∑ _p ∈ T, Real.log n := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp', hv1⟩ := mem_filter.mp hp
        obtain ⟨hpf, _, hpn⟩ := mem_filter.mp hp'
        have hpr := Nat.prime_of_mem_primeFactors hpf
        rw [hv1, Nat.cast_one, one_mul]
        exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpn)
      _ = (T.card : ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * Real.log n := by
        gcongr
        exact card_large_v_hi_le hn hLpos hL3
  linarith

/-! ### Part 3: Cancellation of `θ(2n)`, Erdős primorial bound, and elementary bounds -/

private theorem log_B_eq_sum_factorization (n : ℕ) :
    Real.log (B n : ℝ) = ∑ p ∈ (B n).primeFactors, (padicValNat p (B n) : ℝ) * Real.log p := by
  have hprod : ∏ p ∈ (B n).primeFactors, p ^ padicValNat p (B n) = B n := by
    have h := Nat.prod_factorization_pow_eq_self (B_ne_zero n)
    rw [Finsupp.prod, Nat.support_factorization] at h
    refine (Finset.prod_congr rfl fun p hp ↦ ?_).trans h
    rw [padicValNat_eq_factorization (Nat.prime_of_mem_primeFactors hp)]
  conv_lhs => rw [← hprod]
  push_cast
  rw [Real.log_prod fun p hp ↦
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.log_pow]

theorem theta_nat_eq_sum_Icc (N : ℕ) :
    Chebyshev.theta N = ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_Icc_one]

/-- **Exact `θ(2n)`-Cancellation Inequality:** `log B_n ≤ θ(maxPrimeFactor (B n)) + E(n)`. -/
theorem theta_max_prime_lower_bound (n : ℕ) :
    Real.log (B n : ℝ) ≤ Chebyshev.theta (maxPrimeFactor (B n)) + E n := by
  rw [log_B_eq_sum_factorization]
  have hsplit : ∑ p ∈ (B n).primeFactors, (padicValNat p (B n) : ℝ) * Real.log p =
      (∑ p ∈ (B n).primeFactors, (c₁ n p : ℝ) * Real.log p) +
      (∑ p ∈ (B n).primeFactors, (v_hi n p : ℝ) * Real.log p) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [kummer_carry_split_identity hpr, Nat.cast_add, add_mul]
  rw [hsplit]
  apply add_le_add
  · calc
      ∑ p ∈ (B n).primeFactors, (c₁ n p : ℝ) * Real.log p ≤
          ∑ p ∈ (B n).primeFactors, Real.log p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hc : (c₁ n p : ℝ) ≤ 1 := by exact_mod_cast c₁_le_one n p
        have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
        nlinarith
      _ ≤ ∑ p ∈ (maxPrimeFactor (B n)).primesLE, Real.log p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
          (fun p _ _ ↦ Real.log_natCast_nonneg p)
        exact Nat.mem_primesLE.mpr
          ⟨Finset.le_sup (f := id) hp, Nat.prime_of_mem_primeFactors hp⟩
      _ = Chebyshev.theta (maxPrimeFactor (B n)) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
  · unfold E
    rw [← Finset.sum_filter_add_sum_filter_not (B n).primeFactors (· ≤ n)]
    have hzero : ∑ p ∈ (B n).primeFactors with ¬ p ≤ n, (v_hi n p : ℝ) * Real.log p = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨hpf, hgt⟩ := mem_filter.mp hp
      rw [v_hi_eq_zero_of_gt (Nat.prime_of_mem_primeFactors hpf) (by omega), Nat.cast_zero,
        zero_mul]
    rw [hzero, add_zero]

/-- **Erdős's 1932 elementary primorial bound:** `∏_{p ≤ N} p ≤ 4 ^ N`,
completely self-contained. -/
theorem erdos_primorial_le_four_pow (N : ℕ) :
    ∏ p ∈ (Icc 1 N).filter Nat.Prime, p ≤ 4 ^ N := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases (show N = 0 ∨ N = 1 ∨ N = 2 ∨ 3 ≤ N by omega) with rfl | rfl | rfl | h3
    · decide
    · decide
    · decide
    · rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hne : ¬ Nat.Prime (m + m) := by
          intro hpr
          have hd : 2 ∣ m + m := ⟨m, by omega⟩
          rcases hpr.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
        have heq : (Icc 1 (m + m)).filter Nat.Prime = (Icc 1 (m + m - 1)).filter Nat.Prime := by
          ext p
          simp only [mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra! hgt
            have : p = m + m := by omega
            exact hne (this ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        calc
          ∏ p ∈ (Icc 1 (m + m - 1)).filter Nat.Prime, p ≤ 4 ^ (m + m - 1) := ih _ (by omega)
          _ ≤ 4 ^ (m + m) := Nat.pow_le_pow_right (by decide) (by omega)
      · have hm : 1 ≤ m := by omega
        have hpart : (Icc 1 (2 * m + 1)).filter Nat.Prime =
            ((Icc 1 (m + 1)).filter Nat.Prime) ∪ ((Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
          ext p
          simp only [mem_union, mem_filter, mem_Icc]
          by_cases hp : p.Prime
          · simp [hp]; omega
          · simp [hp]
        have hdisj : Disjoint ((Icc 1 (m + 1)).filter Nat.Prime)
            ((Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          simp only [mem_filter, mem_Icc] at hp₁ hp₂
          omega
        rw [hpart, Finset.prod_union hdisj]
        have hleft : ∏ p ∈ (Icc 1 (m + 1)).filter Nat.Prime, p ≤ 4 ^ (m + 1) := ih _ (by omega)
        have hright_dvd : (∏ p ∈ (Icc (m + 2) (2 * m + 1)).filter Nat.Prime, p) ∣
            Nat.choose (2 * m + 1) m := by
          refine Finset.prod_primes_dvd _
            (fun p hp ↦ (mem_filter.mp hp).2.prime) fun p hp ↦ ?_
          obtain ⟨hIcc, hpr⟩ := mem_filter.mp hp
          obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
          have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
          have hsub : 2 * m + 1 - m = m + 1 := by omega
          rw [hsub] at hfac_eq
          have hdvd_top : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hhi
          rw [← hfac_eq] at hdvd_top
          have hcop₁ : Nat.Coprime p m.factorial :=
            (hpr.coprime_iff_not_dvd.mpr fun h ↦ by
              have hle : p ≤ m := hpr.dvd_factorial.mp h
              omega)
          have hcop₂ : Nat.Coprime p (m + 1).factorial :=
            (hpr.coprime_iff_not_dvd.mpr fun h ↦ by
              have hle : p ≤ m + 1 := hpr.dvd_factorial.mp h
              omega)
          exact (hcop₁.mul_right hcop₂).dvd_of_dvd_mul_right (by rwa [mul_assoc] at hdvd_top)
        have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
          have hsum := Nat.sum_range_choose (2 * m + 1)
          have hsymm : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
            have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            rw [show 2 * m + 1 - m = m + 1 by omega] at h
            exact h.symm
          have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 1 + 1) := by
            intro k hk
            simp only [mem_insert, mem_singleton, mem_range] at hk ⊢
            omega
          have h2 : 2 * Nat.choose (2 * m + 1) m ≤ 2 ^ (2 * m + 1) := by
            calc
              2 * Nat.choose (2 * m + 1) m =
                  Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by omega
              _ = ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k := by
                rw [Finset.sum_pair (by omega)]
              _ ≤ ∑ k ∈ Finset.range (2 * m + 1 + 1), Nat.choose (2 * m + 1) k :=
                Finset.sum_le_sum_of_subset hsub
              _ = 2 ^ (2 * m + 1) := hsum
          have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
            rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by decide, Nat.mul_comm]
          omega
        have hright : ∏ p ∈ (Icc (m + 2) (2 * m + 1)).filter Nat.Prime, p ≤ 4 ^ m :=
          (Nat.le_of_dvd (Nat.choose_pos (by omega)) hright_dvd).trans hchoose_le
        calc
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hleft hright
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

/-- Elementary Chebyshev upper bound `θ(N) ≤ (2 log 2) * N` from Erdős's primorial bound. -/
theorem theta_le_two_log_two_mul (N : ℕ) :
    Chebyshev.theta N ≤ (2 * Real.log 2) * (N : ℝ) := by
  rw [theta_nat_eq_sum_Icc]
  have hprod : Real.log ((∏ p ∈ (Icc 1 N).filter Nat.Prime, p : ℕ) : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p := by
    push_cast
    exact Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
  rw [← hprod]
  have hpos : (0 : ℝ) < ((∏ p ∈ (Icc 1 N).filter Nat.Prime, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp ↦ Nat.Prime.pos (mem_filter.mp hp).2
  calc
    Real.log ((∏ p ∈ (Icc 1 N).filter Nat.Prime, p : ℕ) : ℝ) ≤
        Real.log ((4 ^ N : ℕ) : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast erdos_primorial_le_four_pow N)
    _ = (N : ℝ) * Real.log (2 ^ 2 : ℝ) := by
      push_cast
      rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num]
    _ = (2 * Real.log 2) * (N : ℝ) := by
      rw [Real.log_pow]; push_cast; ring

/-- Elementary factorial upper bound `m! ≤ e * m * (m / e) ^ m`, proved by induction
using only `Real.add_one_le_exp`. -/
theorem factorial_le_elementary {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [div_eq_mul_inv]
  | succ k hk ih =>
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hexp : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) := by
      have h1 : 1 - (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-(1 / ((k : ℝ) + 1))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
      have hfrac : 1 - (1 : ℝ) / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
        field_simp; ring
      rw [hfrac, Real.exp_neg] at h1
      have h2 : Real.exp (1 / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) / (k : ℝ) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hk1pos (Real.exp_pos _)] at h1
        rw [le_div_iff₀ hkpos]
        linarith
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (k + 1)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by
        push_cast; field_simp
      rwa [hmul] at hpow
    have hstep : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k ≤
        (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
      have h1 : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * Real.exp 1 ≤
          (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      have heq1 : (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k * (((k : ℝ) + 1) / (k : ℝ)) ^ (k + 1) =
          (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) * Real.exp 1 := by
        rw [div_pow, div_pow, div_pow, pow_succ (Real.exp 1) k, pow_succ (k : ℝ) k]
        field_simp
      rw [heq1] at h1
      exact le_of_mul_le_mul_right h1 (Real.exp_pos 1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      ((k : ℝ) + 1) * (k.factorial : ℝ) ≤
          ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left ih hk1pos.le
      _ = Real.exp 1 * ((k : ℝ) + 1) * ((k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by ring
      _ ≤ Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Elementary lower bound on `log B_n`:
`2 n log n + (2 - 2 log 2) n - log (2n) - 1 ≤ log B_n`. -/
theorem binomial_log_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * Real.log n + (2 - 2 * Real.log 2) * (n : ℝ) - Real.log (2 * n) - 1 ≤
      Real.log (B n : ℝ) := by
  have hdesc : (2 * n).factorial * B n = (n ^ 2 + 2 * n).descFactorial (2 * n) :=
    (Nat.descFactorial_eq_factorial_mul_choose (n ^ 2 + 2 * n) (2 * n)).symm
  have hprod_ge : n ^ (4 * n) ≤ (n ^ 2 + 2 * n).descFactorial (2 * n) := by
    rw [Nat.descFactorial_eq_prod_range]
    calc
      n ^ (4 * n) = (n ^ 2) ^ (2 * n) := by rw [← pow_mul]; congr 1; ring
      _ = ∏ _i ∈ Finset.range (2 * n), n ^ 2 := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range (2 * n), (n ^ 2 + 2 * n - i) :=
        Finset.prod_le_prod fun i hi ↦ by
          have := mem_range.mp hi
          omega
  rw [← hdesc] at hprod_ge
  have hlog_ge : 4 * (n : ℝ) * Real.log n ≤
      Real.log ((2 * n).factorial : ℝ) + Real.log (B n : ℝ) := by
    have hpos : (0 : ℝ) < ((n ^ (4 * n) : ℕ) : ℝ) := by positivity
    have h1 := Real.log_le_log hpos (by exact_mod_cast hprod_ge :
      ((n ^ (4 * n) : ℕ) : ℝ) ≤ (((2 * n).factorial * B n : ℕ) : ℝ))
    push_cast at h1
    rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast B_ne_zero n)] at h1
    push_cast at h1
    linarith
  have hfac := factorial_le_elementary (m := 2 * n) (by omega)
  have hlog_fac : Real.log ((2 * n).factorial : ℝ) ≤
      2 * (n : ℝ) * Real.log n + (2 * Real.log 2 - 2) * (n : ℝ) + Real.log (2 * n) + 1 := by
    have hpos : (0 : ℝ) < ((2 * n).factorial : ℝ) := by positivity
    have h1 := Real.log_le_log hpos hfac
    have h2n_pos : (0 : ℝ) < (2 * (n : ℝ)) := by positivity
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [hcast] at h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_ne_zero 1) h2n_pos.ne',
      Real.log_exp, Real.log_pow, Real.log_div h2n_pos.ne' (Real.exp_ne_zero 1),
      Real.log_exp, Real.log_mul (by norm_num) (by positivity : (n : ℝ) ≠ 0)] at h1
    push_cast at h1
    rw [Real.log_mul (by norm_num) (by positivity : (n : ℝ) ≠ 0)]
    linarith
  linarith

/-- Elementary lower bound on the rough logarithmic mass `log R_n`. -/
theorem rough_log_mass_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log (B n : ℝ) - Chebyshev.theta (2 * n) - E n ≤ Real.log (R n : ℝ) := by
  rw [log_B_eq_sum_factorization]
  have hsplit : ∑ p ∈ (B n).primeFactors, (padicValNat p (B n) : ℝ) * Real.log p =
      (∑ p ∈ (B n).primeFactors with p ≤ 2 * n, (padicValNat p (B n) : ℝ) * Real.log p) +
      (∑ p ∈ (B n).primeFactors with ¬ p ≤ 2 * n, (padicValNat p (B n) : ℝ) * Real.log p) :=
    (Finset.sum_filter_add_sum_filter_not _ (· ≤ 2 * n) _).symm
  have hR : ∑ p ∈ (B n).primeFactors with ¬ p ≤ 2 * n, (padicValNat p (B n) : ℝ) * Real.log p =
      Real.log (R n : ℝ) := by
    have hflt : (B n).primeFactors.filter (fun p ↦ ¬ p ≤ 2 * n) =
        (B n).primeFactors.filter (2 * n < ·) := by
      ext p; simp only [mem_filter, not_le]
    rw [hflt, R]
    push_cast
    rw [Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).ne_zero]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hpf, h2n⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hne : padicValNat p (B n) ≠ 0 := by
      rw [padicValNat_eq_factorization hpr]
      exact Finsupp.mem_support_iff.mp (Nat.support_factorization (B n) ▸ hpf)
    have hv1 : padicValNat p (B n) = 1 :=
      (kummer_rough_regime hn hpr h2n).1.resolve_left hne
    rw [hv1, Nat.cast_one, one_mul]
  have hsmall : ∑ p ∈ (B n).primeFactors with p ≤ 2 * n, (padicValNat p (B n) : ℝ) * Real.log p ≤
      Chebyshev.theta (2 * n) + E n := by
    have hsp : ∑ p ∈ (B n).primeFactors with p ≤ 2 * n, (padicValNat p (B n) : ℝ) * Real.log p =
        (∑ p ∈ (B n).primeFactors with p ≤ 2 * n, (c₁ n p : ℝ) * Real.log p) +
        (∑ p ∈ (B n).primeFactors with p ≤ 2 * n, (v_hi n p : ℝ) * Real.log p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [kummer_carry_split_identity (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1),
        Nat.cast_add, add_mul]
    rw [hsp]
    apply add_le_add
    · calc
        _ ≤ ∑ p ∈ (B n).primeFactors with p ≤ 2 * n, Real.log p := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hc : (c₁ n p : ℝ) ≤ 1 := by exact_mod_cast c₁_le_one n p
          have hlogp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          nlinarith
        _ ≤ ∑ p ∈ (2 * n).primesLE, Real.log p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
            (fun p _ _ ↦ Real.log_natCast_nonneg p)
          obtain ⟨hpf, hle⟩ := mem_filter.mp hp
          exact Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hpf⟩
        _ = Chebyshev.theta (2 * n) := by
          have h := (Chebyshev.theta_eq_sum_primesLE_log (2 * n)).symm
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    · unfold E
      refine le_of_eq ?_
      rw [← Finset.sum_filter_add_sum_filter_not ((B n).primeFactors.filter (· ≤ 2 * n)) (· ≤ n)]
      have hflt : ((B n).primeFactors.filter (· ≤ 2 * n)).filter (· ≤ n) =
          (B n).primeFactors.filter (· ≤ n) := by
        ext p
        simp only [mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by omega⟩, h2⟩⟩
      have hzero : ∑ p ∈ ((B n).primeFactors.filter (· ≤ 2 * n)).filter (fun p ↦ ¬ p ≤ n),
          (v_hi n p : ℝ) * Real.log p = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        obtain ⟨hp', hgt⟩ := mem_filter.mp hp
        rw [v_hi_eq_zero_of_gt (Nat.prime_of_mem_primeFactors (mem_filter.mp hp').1) (by omega),
          Nat.cast_zero, zero_mul]
      rw [hflt, hzero, add_zero]
  rw [hsplit, hR]
  linarith

/-- Lower bound on the count `|S_n|` of non-`2n`-smooth integers in `I_n` (`P⁺(m) > 2n`). -/
theorem rough_count_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    Real.log (R n : ℝ) / Real.log (n ^ 2 + 2 * n : ℝ) ≤ ((S n).card : ℝ) := by
  have hlogN : 0 < Real.log (n ^ 2 + 2 * n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < n ^ 2 + 2 * n))
  rw [div_le_iff₀ hlogN]
  have hprod : R n ≤ (n ^ 2 + 2 * n) ^ (S n).card := by
    rw [← prod_maxPrimeFactor_S hn]
    calc
      ∏ m ∈ S n, maxPrimeFactor m ≤ ∏ _m ∈ S n, (n ^ 2 + 2 * n) := by
        refine Finset.prod_le_prod fun m hm ↦ ?_
        have hmI := (mem_S.mp hm).1
        have hhi := (mem_Ioc.mp hmI).2
        have hm0 : 0 < m := Nat.zero_lt_of_lt (mem_Ioc.mp hmI).1
        refine (Finset.sup_le fun p hp ↦ ?_).trans hhi
        exact Nat.le_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      _ = (n ^ 2 + 2 * n) ^ (S n).card := Finset.prod_const _
  have hlog := Real.log_le_log (by exact_mod_cast R_pos n)
    (by exact_mod_cast hprod : (R n : ℝ) ≤ (((n ^ 2 + 2 * n) ^ (S n).card : ℕ) : ℝ))
  push_cast at hlog
  rwa [Real.log_pow] at hlog

/-! ### Part 4: Analytic threshold `n ≥ 4096` and zero-epsilon `P^+(I_n)` bound -/

private theorem primeCounting_le_half_add_one (M : ℕ) :
    Nat.primeCounting M ≤ M / 2 + 1 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h1 : (M.primesLE.erase 2).card ≤ (Icc 1 (M / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p / 2) ?_ ?_
    · intro p hp
      obtain ⟨hne2, hpM⟩ := mem_erase.mp hp
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hpM
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      exact Finset.mem_coe.mpr (mem_Icc.mpr ⟨Nat.div_pos (by omega) (by decide),
        Nat.div_le_div_right hle⟩)
    · intro p hp q hq heq
      obtain ⟨hpne2, hpM⟩ := mem_erase.mp hp
      obtain ⟨hqne2, hqM⟩ := mem_erase.mp hq
      have hpodd := (Nat.mem_primesLE.mp hpM).2.odd_of_ne_two hpne2
      have hqodd := (Nat.mem_primesLE.mp hqM).2.odd_of_ne_two hqne2
      obtain ⟨a, ha⟩ := hpodd
      obtain ⟨b, hb⟩ := hqodd
      dsimp only at heq
      omega
  have h2 : M.primesLE.card ≤ (M.primesLE.erase 2).card + 1 := by
    by_cases hmem : 2 ∈ M.primesLE
    · rw [Finset.card_erase_of_mem hmem]
      have : 1 ≤ M.primesLE.card := Finset.card_pos.mpr ⟨2, hmem⟩
      omega
    · rw [Finset.erase_eq_of_notMem hmem]
      omega
  rw [Nat.card_Icc] at h1
  omega

/-- Key analytic engine: for every `n ≥ 4096`, `2 n log n < log B_n - E(n)`. -/
theorem log_B_sub_E_gt_two_mul_n_log_n {n : ℕ} (hn : 4096 ≤ n) :
    2 * (n : ℝ) * Real.log n < Real.log (B n : ℝ) - E n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set s : ℝ := (n : ℝ) ^ ((1 : ℝ) / 12)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hn_pos _
  have hs12 : s ^ 12 = (n : ℝ) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hs_ge2 : 2 ≤ s := by
    by_contra! hlt
    have hpow : s ^ 12 < 2 ^ 12 := pow_lt_pow_left₀ hlt hs_pos.le (by decide)
    rw [hs12] at hpow
    norm_num at hpow
    linarith
  have hlog2_lb : (693 / 1000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_ub : Real.log 2 < (694 / 1000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  have hlogn_ub : Real.log (n : ℝ) ≤ 6 * s - 36 / 10 := by
    have h1 : Real.log (n : ℝ) = 12 * Real.log s := by
      rw [← hs12, Real.log_pow]; push_cast; ring
    have h2 : Real.log s = Real.log 2 + Real.log (s / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h3 : Real.log (s / 2) ≤ s / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  have hlogN_ub : Real.log (n ^ 2 + 2 * n : ℝ) ≤ 2 * (6 * s - 36 / 10) + 1 / 1000 := by
    have hfac : (n : ℝ) ^ 2 + 2 * (n : ℝ) = (n : ℝ) ^ 2 * (1 + 2 / (n : ℝ)) := by
      field_simp
    have hlog1 : Real.log (n ^ 2 + 2 * n : ℝ) =
        2 * Real.log (n : ℝ) + Real.log (1 + 2 / (n : ℝ)) := by
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (1 + 2 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / (n : ℝ) by positivity)
    have h2n : 2 / (n : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    linarith
  have hlogN_nonneg : 0 ≤ Real.log (n ^ 2 + 2 * n : ℝ) :=
    Real.log_nonneg (by nlinarith)
  -- Choose M, L₁, L for the three-band bound
  let M : ℕ := Nat.sqrt (n + 2) + 1
  let L₁ : ℕ := ⌊(1001 / 1000 : ℝ) * s ^ 8⌋₊ + 1
  let L : ℕ := 2 * L₁
  have hM4 : n ^ 2 + 2 * n < M ^ 4 := by
    have h1 : n + 2 < M ^ 2 := by
      simpa [M, sq] using Nat.lt_succ_sqrt (n + 2)
    have h2 : (n + 2) ^ 2 < (M ^ 2) ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
    have h3 : (M ^ 2) ^ 2 = M ^ 4 := by ring
    nlinarith
  have hL₁_gt : (1001 / 1000 : ℝ) * s ^ 8 < (L₁ : ℝ) := by
    dsimp only [L₁]
    push_cast
    exact Nat.lt_floor_add_one _
  have hL₁_ub : (L₁ : ℝ) ≤ (1001 / 1000 : ℝ) * s ^ 8 + 1 := by
    dsimp only [L₁]
    push_cast
    have := Nat.floor_le (show (0 : ℝ) ≤ (1001 / 1000 : ℝ) * s ^ 8 by positivity)
    linarith
  have hL₁3 : n ^ 2 + 2 * n < L₁ ^ 3 := by
    have hcube : ((1001 / 1000 : ℝ) * s ^ 8) ^ 3 < (L₁ : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hL₁_gt (by positivity) (by decide)
    have hs24 : (s ^ 8) ^ 3 = (n : ℝ) ^ 2 := by
      rw [← hs12]; ring
    have hNle : ((n ^ 2 + 2 * n : ℕ) : ℝ) ≤ ((1001 / 1000 : ℝ) * s ^ 8) ^ 3 := by
      push_cast
      rw [mul_pow, hs24]
      nlinarith
    exact_mod_cast hNle.trans_lt hcube
  have hM_ub : (M : ℝ) ≤ s ^ 6 + 2 := by
    have hsq : (Nat.sqrt (n + 2) : ℝ) ≤ s ^ 6 + 1 := by
      have h1 : (Nat.sqrt (n + 2) : ℝ) ^ 2 ≤ (n : ℝ) + 2 := by
        have hnat : (Nat.sqrt (n + 2)) ^ 2 ≤ n + 2 := by
          simpa [sq] using Nat.sqrt_le (n + 2)
        exact_mod_cast hnat
      have hs6_ge : 1 ≤ s ^ 6 := one_le_pow₀ (by linarith)
      have h2 : (n : ℝ) + 2 ≤ (s ^ 6 + 1) ^ 2 := by
        rw [← hs12]
        have : (s ^ 6) ^ 2 = s ^ 12 := by ring
        nlinarith
      nlinarith [show (0 : ℝ) ≤ (Nat.sqrt (n + 2) : ℝ) by positivity]
    dsimp only [M]
    push_cast
    linarith
  have hpiM_ub : (Nat.primeCounting M : ℝ) ≤ (s ^ 6 + 2) / 2 + 1 := by
    have h1 : (Nat.primeCounting M : ℝ) ≤ (M / 2 : ℕ) + 1 := by
      exact_mod_cast primeCounting_le_half_add_one M
    have h2 : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
      have := Nat.div_mul_le_self M 2
      have : ((M / 2 : ℕ) : ℝ) * 2 ≤ (M : ℝ) := by exact_mod_cast this
      linarith
    linarith
  have hE3 := higher_carry_bound_three_split (n := n) (M := M) (L₁ := L₁) (L := L)
    (by omega) (by omega) (by omega) hM4 hL₁3
  have htheta : Chebyshev.theta L₁ + Chebyshev.theta L ≤ (4164 / 1000 : ℝ) * (L₁ : ℝ) := by
    have ht1 := theta_le_two_log_two_mul L₁
    have ht2 := theta_le_two_log_two_mul L
    have hLcast : (L : ℝ) = 2 * (L₁ : ℝ) := by dsimp only [L]; push_cast; ring
    have hL₁_nonneg : (0 : ℝ) ≤ (L₁ : ℝ) := by positivity
    nlinarith
  have hdiv_ub : (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) ≤ (L₁ : ℝ) / 4 := by
    have h1 : ((n ^ 2 + 2 * n) / L ^ 2 : ℕ) * L ^ 2 ≤ n ^ 2 + 2 * n :=
      Nat.div_mul_le_self _ _
    have h2 : (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * (4 * (L₁ : ℝ) ^ 2) ≤ (L₁ : ℝ) ^ 3 := by
      have hL2 : (L : ℝ) ^ 2 = 4 * (L₁ : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
      have h1R : (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 ≤
          ((n ^ 2 + 2 * n : ℕ) : ℝ) := by exact_mod_cast h1
      rw [hL2] at h1R
      have h3R : ((n ^ 2 + 2 * n : ℕ) : ℝ) ≤ (L₁ : ℝ) ^ 3 := by exact_mod_cast hL₁3.le
      linarith
    have hL₁_pos : (0 : ℝ) < (L₁ : ℝ) := by dsimp only [L₁]; positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    have hmul : (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * 4 * (L₁ : ℝ) ^ 2 ≤
        (L₁ : ℝ) * (L₁ : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul (pow_pos hL₁_pos 2)
  -- Combine into polynomial upper bound on E(n)
  have hE_ub : E n ≤
      ((s ^ 6 + 2) / 2 + 1) * (2 * (6 * s - 36 / 10) + 1 / 1000) +
      (4164 / 1000 : ℝ) * ((1001 / 1000 : ℝ) * s ^ 8 + 1) +
      (((1001 / 1000 : ℝ) * s ^ 8 + 1) / 4) * (6 * s - 36 / 10) := by
    have hterm1 : (Nat.primeCounting M : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) ≤
        ((s ^ 6 + 2) / 2 + 1) * (2 * (6 * s - 36 / 10) + 1 / 1000) := by
      calc
        _ ≤ ((s ^ 6 + 2) / 2 + 1) * Real.log (n ^ 2 + 2 * n : ℝ) :=
          mul_le_mul_of_nonneg_right hpiM_ub hlogN_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogN_ub (by positivity)
    have hterm2 : Chebyshev.theta L₁ + Chebyshev.theta L ≤
        (4164 / 1000 : ℝ) * ((1001 / 1000 : ℝ) * s ^ 8 + 1) :=
      htheta.trans (mul_le_mul_of_nonneg_left hL₁_ub (by norm_num))
    have hterm3 : (((n ^ 2 + 2 * n) / L ^ 2 : ℕ) : ℝ) * Real.log n ≤
        (((1001 / 1000 : ℝ) * s ^ 8 + 1) / 4) * (6 * s - 36 / 10) := by
      calc
        _ ≤ ((L₁ : ℝ) / 4) * Real.log n := mul_le_mul_of_nonneg_right hdiv_ub hlogn_nonneg
        _ ≤ (((1001 / 1000 : ℝ) * s ^ 8 + 1) / 4) * Real.log n :=
          mul_le_mul_of_nonneg_right (by linarith) hlogn_nonneg
        _ ≤ _ := mul_le_mul_of_nonneg_left hlogn_ub (by positivity)
    linarith
  -- Lower bound on log B_n - 2 n log n
  have hB_lb : (612 / 1000 : ℝ) * s ^ 12 - (6 * s - 36 / 10) - 17 / 10 ≤
      Real.log (B n : ℝ) - 2 * (n : ℝ) * Real.log n := by
    have hB := binomial_log_lower_bound (n := n) (by omega)
    have hlog2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
      Real.log_mul (by norm_num) hn_pos.ne'
    rw [hlog2n] at hB
    rw [hs12]
    nlinarith
  -- Check positivity of the degree-12 polynomial at s = 2 + u (u ≥ 0)
  set u : ℝ := s - 2
  have hu : 0 ≤ u := by linarith
  have hpoly : 0 <
      ((612 / 1000 : ℝ) * s ^ 12 - (6 * s - 36 / 10) - 17 / 10) -
      (((s ^ 6 + 2) / 2 + 1) * (2 * (6 * s - 36 / 10) + 1 / 1000) +
        (4164 / 1000 : ℝ) * ((1001 / 1000 : ℝ) * s ^ 8 + 1) +
        (((1001 / 1000 : ℝ) * s ^ 8 + 1) / 4) * (6 * s - 36 / 10)) := by
    have hid :
        ((612 / 1000 : ℝ) * s ^ 12 - (6 * s - 36 / 10) - 17 / 10) -
        (((s ^ 6 + 2) / 2 + 1) * (2 * (6 * s - 36 / 10) + 1 / 1000) +
          (4164 / 1000 : ℝ) * ((1001 / 1000 : ℝ) * s ^ 8 + 1) +
          (((1001 / 1000 : ℝ) * s ^ 8 + 1) / 4) * (6 * s - 36 / 10)) =
        (19622901 / 62500 : ℝ) + (193968177 / 31250) * u + (397178733 / 15625) * u ^ 2 +
          (816009358 / 15625) * u ^ 3 + (829690329 / 12500) * u ^ 4 +
          (3568159233 / 62500) * u ^ 5 + (8683972483 / 250000) * u ^ 6 +
          (238063059 / 15625) * u ^ 7 + (602093217 / 125000) * u ^ 8 +
          (2151237 / 2000) * u ^ 9 + (20196 / 125) * u ^ 10 +
          (1836 / 125) * u ^ 11 + (153 / 250) * u ^ 12 := by
      have hs_eq : s = u + 2 := by dsimp only [u]; ring
      rw [hs_eq]
      ring
    rw [hid]
    positivity
  linarith

/-- Explicit rough logarithmic mass lower bound for `n ≥ 4096`. -/
theorem rough_log_mass_lower_bound_of_ge_4096 {n : ℕ} (hn : 4096 ≤ n) :
    2 * (n : ℝ) * Real.log n - 4 * Real.log 2 * (n : ℝ) < Real.log (R n : ℝ) := by
  have h1 := rough_log_mass_lower_bound (n := n) (by omega)
  have h2 := log_B_sub_E_gt_two_mul_n_log_n hn
  have h3 := theta_le_two_log_two_mul (2 * n)
  push_cast at h3
  linarith

/-- Explicit non-`2n`-smooth count threshold: `|S_n| > n / 2` for all `n ≥ 4096`. -/
theorem rough_count_gt_half_of_ge_4096 {n : ℕ} (hn : 4096 ≤ n) :
    (n : ℝ) / 2 < ((S n).card : ℝ) := by
  have h1 := rough_count_lower_bound (n := n) (by omega)
  have h2 := rough_log_mass_lower_bound_of_ge_4096 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (n ^ 2 + 2 * n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < n ^ 2 + 2 * n))
  have hlogN_ub : Real.log (n ^ 2 + 2 * n : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 / (n : ℝ) := by
    have hfac : (n : ℝ) ^ 2 + 2 * (n : ℝ) = (n : ℝ) ^ 2 * (1 + 2 / (n : ℝ)) := by field_simp
    have hlog1 : Real.log (n ^ 2 + 2 * n : ℝ) =
        2 * Real.log (n : ℝ) + Real.log (1 + 2 / (n : ℝ)) := by
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (1 + 2 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / (n : ℝ) by positivity)
    linarith
  have hlogn_ge : 12 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h4096 : ((2 : ℝ) ^ 12) ≤ (n : ℝ) := by
      norm_num; exact_mod_cast hn
    have h := Real.log_le_log (by positivity) h4096
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  suffices hnum : ((n : ℝ) / 2) * Real.log (n ^ 2 + 2 * n : ℝ) < Real.log (R n : ℝ) by
    have hdiv : (n : ℝ) / 2 < Real.log (R n : ℝ) / Real.log (n ^ 2 + 2 * n : ℝ) :=
      (lt_div_iff₀ hlogN_pos).mpr hnum
    exact hdiv.trans_le h1
  have hmul : ((n : ℝ) / 2) * Real.log (n ^ 2 + 2 * n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) + 1 := by
    calc
      ((n : ℝ) / 2) * Real.log (n ^ 2 + 2 * n : ℝ) ≤
          ((n : ℝ) / 2) * (2 * Real.log (n : ℝ) + 2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogN_ub (by positivity)
      _ = (n : ℝ) * Real.log (n : ℝ) + 1 := by field_simp
  have hgap : (n : ℝ) * Real.log (n : ℝ) + 1 <
      2 * (n : ℝ) * Real.log (n : ℝ) - 4 * Real.log 2 * (n : ℝ) := by
    have hn_ge : (4096 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog2_lb : (693 / 1000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    nlinarith
  linarith

/-- Asymptotic non-`2n`-smooth count: for every `ε > 0`, eventually `|S_n| ≥ (1 - ε) n`. -/
theorem rough_count_eventually_ge {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (1 - ε) * (n : ℝ) ≤ ((S n).card : ℝ) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (4 * Real.log 2 + 2) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 4096,
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 2 * ε by linarith))] with n hn hsmall
  have h1 := rough_count_lower_bound (n := n) (by omega)
  have h2 := rough_log_mass_lower_bound_of_ge_4096 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogN_pos : 0 < Real.log (n ^ 2 + 2 * n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by nlinarith : 1 < n ^ 2 + 2 * n))
  have hlogN_ub : Real.log (n ^ 2 + 2 * n : ℝ) ≤ 2 * Real.log (n : ℝ) + 2 / (n : ℝ) := by
    have hfac : (n : ℝ) ^ 2 + 2 * (n : ℝ) = (n : ℝ) ^ 2 * (1 + 2 / (n : ℝ)) := by field_simp
    have hlog1 : Real.log (n ^ 2 + 2 * n : ℝ) =
        2 * Real.log (n : ℝ) + Real.log (1 + 2 / (n : ℝ)) := by
      rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2 : Real.log (1 + 2 / (n : ℝ)) ≤ 2 / (n : ℝ) := by
      simpa using Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / (n : ℝ) by positivity)
    linarith
  suffices hnum : (1 - ε) * (n : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) ≤ Real.log (R n : ℝ) by
    exact ((le_div_iff₀ hlogN_pos).mpr hnum).trans h1
  by_cases h1e : 1 - ε ≤ 0
  · have hR_ge : (0 : ℝ) ≤ Real.log (R n : ℝ) := Real.log_natCast_nonneg _
    have hneg : (1 - ε) * (n : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1e hn_pos.le) hlogN_pos.le
    linarith
  · have h1e' : 0 < 1 - ε := lt_of_not_ge h1e
    have hsmall' : 4 * Real.log 2 + 2 < 2 * ε * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlogn_pos).mp hsmall
    have hmul : (1 - ε) * (n : ℝ) * Real.log (n ^ 2 + 2 * n : ℝ) ≤
        (1 - ε) * (n : ℝ) * (2 * Real.log (n : ℝ) + 2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogN_ub (by positivity)
    have hexpand : (1 - ε) * (n : ℝ) * (2 * Real.log (n : ℝ) + 2 / (n : ℝ)) =
        2 * (n : ℝ) * Real.log (n : ℝ) - 2 * ε * (n : ℝ) * Real.log (n : ℝ) + 2 * (1 - ε) := by
      field_simp
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hcmp : 2 * (1 - ε) + 4 * Real.log 2 * (n : ℝ) ≤
        (4 * Real.log 2 + 2) * (n : ℝ) := by nlinarith
    have hgap : (4 * Real.log 2 + 2) * (n : ℝ) < 2 * ε * (n : ℝ) * Real.log (n : ℝ) := by
      nlinarith
    linarith

private theorem maxPrimeFactor_B_le_largestPrimeFactorInterval (n : ℕ) :
    maxPrimeFactor (B n) ≤ largestPrimeFactorInterval n := by
  refine Finset.sup_le fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ B n := Nat.dvd_of_mem_primeFactors hp
  have hdesc : (2 * n).factorial * B n = ∏ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), m := by
    unfold B
    rw [← Nat.descFactorial_eq_factorial_mul_choose (n ^ 2 + 2 * n) (2 * n),
      Nat.descFactorial_eq_prod_range]
    refine Finset.prod_bij (fun i _ ↦ n ^ 2 + 2 * n - i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      have := mem_range.mp hi
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have := mem_range.mp hi₁
      have := mem_range.mp hi₂
      omega
    · intro m hm
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
      exact ⟨n ^ 2 + 2 * n - m, mem_range.mpr (by omega), by omega⟩
  have hprod_dvd : p ∣ ∏ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n), m :=
    hdesc ▸ dvd_mul_of_dvd_right hdvd _
  obtain ⟨m, hmI, hpm⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hprod_dvd
  have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hmI).1).ne'
  have hpmf : p ≤ maxPrimeFactor m :=
    Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm0⟩)
  exact hpmf.trans (Finset.le_sup (f := maxPrimeFactor) hmI)

/-- For every `n ≥ 1`, the largest prime factor of `B_n` coincides with `P^+(I_n)`. -/
theorem maxPrimeFactor_B_eq_largestPrimeFactorInterval {n : ℕ} (hn : 1 ≤ n) :
    maxPrimeFactor (B n) = largestPrimeFactorInterval n := by
  apply le_antisymm (maxPrimeFactor_B_le_largestPrimeFactorInterval n)
  have hgt : 2 * n < maxPrimeFactor (B n) := by
    by_cases h1 : n = 1
    · subst h1
      have : maxPrimeFactor (B 1) = 3 := by
        have hB1 : B 1 = 3 := by decide
        rw [hB1, maxPrimeFactor, Nat.Prime.primeFactors (by decide)]
        simp
      omega
    · by_cases h4096 : n ≤ 4096
      · obtain ⟨q, ⟨hqlo, hqhi⟩, hqpr⟩ := legendreThrough_4096 n hn h4096
        have hqI : q ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) :=
          mem_Ioc.mpr ⟨hqlo, by nlinarith⟩
        have hn2 : 2 ≤ n := by omega
        have h2nq : 2 * n < q := by nlinarith
        have hqS : q ∈ S n := mem_S.mpr ⟨hqI, q, hqpr, h2nq, dvd_refl q⟩
        have hqB : q ∈ (B n).primeFactors.filter (2 * n < ·) := by
          have h := (rough_bijection hn).mapsTo (Finset.mem_coe.mpr hqS)
          rw [maxPrimeFactor_eq_of_gt_n hqI hqpr (by omega) (dvd_refl q)] at h
          exact Finset.mem_coe.mp h
        exact h2nq.trans_le (Finset.le_sup (f := id) (mem_filter.mp hqB).1)
      · have hR_pos := rough_log_mass_lower_bound_of_ge_4096 (by omega : 4096 ≤ n)
        have hlogn_ge : 12 * Real.log 2 ≤ Real.log (n : ℝ) := by
          have h4096' : ((2 : ℝ) ^ 12) ≤ (n : ℝ) := by
            norm_num; exact_mod_cast (by omega : 4096 ≤ n)
          have h := Real.log_le_log (by positivity) h4096'
          rw [Real.log_pow] at h
          push_cast at h
          exact h
        have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hlogR_pos : 0 < Real.log (R n : ℝ) := by nlinarith
        have hR_gt1 : 1 < R n := by
          by_contra! hle
          have hR1 : R n = 1 := by have := R_pos n; omega
          simp [hR1] at hlogR_pos
        have hne : ((B n).primeFactors.filter (2 * n < ·)).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          unfold R at hR_gt1
          rw [hempty, Finset.prod_empty] at hR_gt1
          omega
        obtain ⟨q, hq⟩ := hne
        obtain ⟨hqpf, h2nq⟩ := mem_filter.mp hq
        exact h2nq.trans_le (Finset.le_sup (f := id) hqpf)
  refine Finset.sup_le fun m hmI ↦ Finset.sup_le fun p hp ↦ ?_
  dsimp only [id]
  by_cases h2np : 2 * n < p
  · have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hmS : m ∈ S n := mem_S.mpr ⟨hmI, p, hpr, h2np, hdvd⟩
    have hpB := (rough_bijection hn).mapsTo (Finset.mem_coe.mpr hmS)
    rw [maxPrimeFactor_eq_of_gt_n hmI hpr (by omega) hdvd] at hpB
    exact Finset.le_sup (f := id) (mem_filter.mp (Finset.mem_coe.mp hpB)).1
  · omega

/-- Purely elementary analytic lower bound for `n ≥ 4096`:
`P^+(I_n) > (1 / log 2) * n * log n`. -/
theorem largest_prime_factor_ge_inv_log2_of_ge_4096 {n : ℕ} (hn : 4096 ≤ n) :
    (1 / Real.log 2) * (n : ℝ) * Real.log n < (largestPrimeFactorInterval n : ℝ) := by
  have h1 := log_B_sub_E_gt_two_mul_n_log_n hn
  have h2 := theta_max_prime_lower_bound n
  have h3 := theta_le_two_log_two_mul (maxPrimeFactor (B n))
  have h4 := maxPrimeFactor_B_eq_largestPrimeFactorInterval (n := n) (by omega)
  rw [h4] at h2 h3
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcomb : 2 * (n : ℝ) * Real.log n <
      (2 * Real.log 2) * (largestPrimeFactorInterval n : ℝ) := by
    linarith
  rw [one_div, inv_mul_eq_div, mul_comm, ← mul_div_assoc, div_lt_iff₀ hlog2_pos]
  linarith

/-- **Headline Zero-Epsilon Bound for ALL `n ≥ 1`:**
`(1 / log 2) * n * log n < P^+(I_n)`, combining the elementary analytic threshold `n ≥ 4096`
with the kernel-verified prefix `legendreThrough_4096`. -/
theorem largest_prime_factor_linear_log_bound {n : ℕ} (hn : 1 ≤ n) :
    (1 / Real.log 2) * (n : ℝ) * Real.log n < (largestPrimeFactorInterval n : ℝ) := by
  by_cases h4096 : 4096 ≤ n
  · exact largest_prime_factor_ge_inv_log2_of_ge_4096 h4096
  · obtain ⟨p, ⟨hplo, hphi⟩, hpr⟩ := legendreThrough_4096 n hn (by omega)
    have hpI : p ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) :=
      mem_Ioc.mpr ⟨hplo, by nlinarith⟩
    have hp_le : p ≤ largestPrimeFactorInterval n := by
      have hp_max : maxPrimeFactor p = p := by
        rw [maxPrimeFactor, hpr.primeFactors]
        simp
      exact hp_max ▸ Finset.le_sup (f := maxPrimeFactor) hpI
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hn_lt_2pow : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hlog_lt : Real.log (n : ℝ) < (n : ℝ) * Real.log 2 := by
      have h := Real.log_lt_log (by positivity) hn_lt_2pow
      rwa [Real.log_pow] at h
    have hn_sq_lt : (1 / Real.log 2) * (n : ℝ) * Real.log n < (n : ℝ) ^ 2 := by
      rw [one_div, inv_mul_eq_div, mul_comm, ← mul_div_assoc, div_lt_iff₀ hlog2_pos]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      nlinarith
    have hp_gt : (n : ℝ) ^ 2 < (largestPrimeFactorInterval n : ℝ) := by
      exact_mod_cast hplo.trans_le hp_le
    exact hn_sq_lt.trans hp_gt

end LegendreConjecture.KummerBinomialAnatomy
