module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# Truncated Möbius Self-Duality on Legendre Intervals

For a positive integer `n` and an integer `m`, define the truncated Möbius sum
`truncMobius n m = ∑ d ∈ m.divisors with d ≤ n, μ d` and the radical
`rad m = ∏ p ∈ m.primeFactors, p`.

On the Legendre interval `I_n = (n², n² + 2n] = (n², (n + 1)²)`:
1. Every divisor `d ∣ m` satisfies the exact complementarity law `d ≤ n ↔ n < m / d`.
2. For squarefree `m ∈ I_n`, `truncMobius n m = -(μ m) * truncMobius n m`, forcing
   complete annihilation `truncMobius n m = 0` for every even `ω(m) ∈ {2, 4, 6, ...}`
   and evenness `2 ∣ truncMobius n m` for every squarefree composite `m`.
3. Summing `truncMobius n m` over squarefree `m ∈ I_n` recovers the prime count
   modulo `2` identically.
4. Every composite `m ∈ I_n` divisible by a prime `q > n` satisfies `truncMobius n m = 0`.
5. Exact small-`ω` classifications (`ω = 1, 2, 3, 4`) and a self-dual Kruskal–Katona
   order-ideal bound on `2^[5]` (`truncMobius n m ∈ {-2, 0, 2, 4, 6}` for squarefree
   `ω(m) = 5`) yield conceptual proofs of the exact first positive-defect thresholds
   `n = 15` (`m = 240`, value `+1`) over all composites and `n = 48` (`m = 2310`,
   value `+2`) over squarefree composites, alongside the balanced central-binomial
   family `(-1)^k * C(2k, k)` and explicit extremal witnesses.
-/

@[expose] public section

namespace LegendreConjecture.TruncatedMobiusDuality

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The truncated Möbius sum of `m` cut off at `n`: `∑_{d ∣ m, d ≤ n} μ(d)`. -/
def truncMobius (n m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors with d ≤ n, μ d

/-- The squarefree radical of `m`: the product of its distinct prime factors. -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-! ### Radical and Prime-Subset Bridge -/

private theorem sum_powerset_insert {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a : α} {s : Finset α} (ha : a ∉ s) (f : Finset α → β) :
    ∑ t ∈ (insert a s).powerset, f t =
      (∑ t ∈ s.powerset, f t) + ∑ t ∈ s.powerset, f (insert a t) := by
  rw [powerset_insert, sum_union]
  · congr 1
    refine Finset.sum_image ?_
    intro t₁ ht₁ t₂ ht₂ heq
    have ha1 : a ∉ t₁ := fun h ↦ ha (mem_powerset.mp ht₁ h)
    have ha2 : a ∉ t₂ := fun h ↦ ha (mem_powerset.mp ht₂ h)
    have h := congrArg (fun u ↦ u.erase a) heq
    simpa [erase_insert ha1, erase_insert ha2] using h
  · rw [Finset.disjoint_left]
    intro t ht himg
    rcases mem_image.mp himg with ⟨u, _, rfl⟩
    exact ha (mem_powerset.mp ht (mem_insert_self a u))

private theorem sum_powerset_singleton {α β : Type*} [AddCommMonoid β]
    (a : α) (f : Finset α → β) :
    ∑ t ∈ ({a} : Finset α).powerset, f t = f ∅ + f {a} := by
  classical
  have h : ({a} : Finset α).powerset = {∅, {a}} := by
    ext t
    simp [subset_singleton_iff]
  rw [h, sum_pair (by simp)]

private theorem modEq_sum {ι : Type*} {s : Finset ι} {f g : ι → ℤ} {k : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD k]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD k] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [sum_insert has, sum_insert has]
    exact (h a (mem_insert_self a s)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

private theorem prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp ↦ (hS p hp).pos

private theorem prod_primes_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p) ≠ 0 :=
  (prod_primes_pos hS).ne'

private theorem prime_dvd_finset_prod {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hd : q ∣ ∏ p ∈ S, p) : ∃ p ∈ S, q ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty] at hd
    exact (hq.not_dvd_one hd).elim
  | insert a s has ih =>
    rw [prod_insert has] at hd
    rcases hq.dvd_mul.mp hd with hqa | hqs
    · exact ⟨a, mem_insert_self a s, hqa⟩
    · obtain ⟨p, hps, hqp⟩ := ih hqs
      exact ⟨p, mem_insert_of_mem hps, hqp⟩

/-- A finite product of distinct primes is squarefree. -/
theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hps]
    refine Nat.squarefree_mul_iff.mpr ⟨?_, hp.squarefree, ih hs⟩
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hq' := hs q hq
    exact (Nat.coprime_primes hp hq').mpr (fun h ↦ hps (h ▸ hq))

/-- The prime factors of a finite product of distinct primes are those exact primes. -/
theorem primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hpS, hqp⟩ := prime_dvd_finset_prod hq hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hqp]
  · intro hqS
    exact ⟨hS q hqS, Finset.dvd_prod_of_mem _ hqS, prod_primes_ne_zero hS⟩

/-- The radical `rad m` is always squarefree. -/
theorem squarefree_rad (m : ℕ) : Squarefree (rad m) :=
  squarefree_prod_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

/-- For every `m`, `rad m` divides `m`. -/
theorem rad_dvd (m : ℕ) : rad m ∣ m :=
  Nat.prod_primeFactors_dvd m

/-- For squarefree `m`, `rad m = m`. -/
theorem rad_eq_self_of_squarefree {m : ℕ} (hsf : Squarefree m) : rad m = m :=
  Nat.prod_primeFactors_of_squarefree hsf

private theorem dvd_rad_iff_squarefree_dvd {m d : ℕ} (hm : m ≠ 0) :
    d ∣ rad m ↔ Squarefree d ∧ d ∣ m := by
  constructor
  · intro hd
    exact ⟨(squarefree_rad m).squarefree_of_dvd hd, hd.trans (rad_dvd m)⟩
  · rintro ⟨hsf, hdm⟩
    have hsub : d.primeFactors ⊆ m.primeFactors := Nat.primeFactors_mono hdm hm
    rw [← rad_eq_self_of_squarefree hsf]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub

/-- The truncated Möbius sum depends only on the squarefree radical `rad m`. -/
theorem truncMobius_eq_rad (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    truncMobius n m = truncMobius n (rad m) := by
  unfold truncMobius
  have hsub : (rad m).divisors.filter (· ≤ n) ⊆ m.divisors.filter (· ≤ n) := by
    intro d hd
    obtain ⟨hd', hdn⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm⟩, hdn⟩
    exact (Nat.dvd_of_mem_divisors hd').trans (rad_dvd m)
  symm
  refine Finset.sum_subset hsub fun d hdm hdnot ↦ ?_
  by_contra hμ
  have hsf : Squarefree d := moebius_ne_zero_iff_squarefree.mp hμ
  obtain ⟨hdd, hdn⟩ := mem_filter.mp hdm
  have hdrad : d ∣ rad m := (dvd_rad_iff_squarefree_dvd hm).mpr ⟨hsf, Nat.dvd_of_mem_divisors hdd⟩
  have hrad0 : rad m ≠ 0 :=
    prod_primes_ne_zero fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  exact hdnot (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdrad, hrad0⟩, hdn⟩)

private theorem cardFactors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    cardFactors (∏ p ∈ S, p) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    rw [prod_insert hps, card_insert_of_notMem hps,
      cardFactors_mul hp.ne_zero (prod_primes_ne_zero hs),
      cardFactors_apply_prime hp, ih hs, add_comm]

/-- The Möbius value of a product of distinct primes is `(-1)^|S|`. -/
theorem moebius_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    μ (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  rw [moebius_apply_of_squarefree (squarefree_prod_primes hS), cardFactors_prod_primes hS]

private theorem prod_primes_injOn {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Set.InjOn (fun T : Finset ℕ ↦ ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
  intro T₁ hT₁ T₂ hT₂ heq
  have h1 : ∀ p ∈ T₁, p.Prime := fun p hp ↦ hS p (mem_powerset.mp hT₁ hp)
  have h2 : ∀ p ∈ T₂, p.Prime := fun p hp ↦ hS p (mem_powerset.mp hT₂ hp)
  have hp := congrArg Nat.primeFactors heq
  rwa [primeFactors_prod_primes h1, primeFactors_prod_primes h2] at hp

/-- The divisors of a product of distinct primes correspond bijectively to its prime subsets. -/
theorem truncMobius_prod_primes (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    truncMobius n (∏ p ∈ S, p) =
      ∑ T ∈ S.powerset with ∏ p ∈ T, p ≤ n, (-1 : ℤ) ^ T.card := by
  unfold truncMobius
  symm
  refine Finset.sum_nbij (fun T ↦ ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hTS, hTn⟩ := mem_filter.mp hT
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prod_primes_ne_zero hS⟩, hTn⟩
    exact Finset.prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hTS)
  · intro T₁ hT₁ T₂ hT₂ heq
    exact prod_primes_injOn hS (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 heq
  · intro d hd
    obtain ⟨hdd, hdn⟩ := mem_filter.mp hd
    have hdvd := Nat.dvd_of_mem_divisors hdd
    have hsf := (squarefree_prod_primes hS).squarefree_of_dvd hdvd
    refine ⟨d.primeFactors, ?_, rad_eq_self_of_squarefree hsf⟩
    have hsub : d.primeFactors ⊆ S := by
      rw [← primeFactors_prod_primes hS]
      exact Nat.primeFactors_mono hdvd (prod_primes_ne_zero hS)
    refine mem_filter.mpr ⟨mem_powerset.mpr hsub, ?_⟩
    change rad d ≤ n
    rwa [rad_eq_self_of_squarefree hsf]
  · intro T hT
    have hT' : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (mem_powerset.mp (mem_filter.mp hT).1 hp)
    exact (moebius_prod_primes hT').symm

/-- For every `m ≠ 0`, `truncMobius n m` is the alternating count of prime subsets with
product at most `n`. -/
theorem truncMobius_eq_sum_primeFactors (n : ℕ) {m : ℕ} (hm : m ≠ 0) :
    truncMobius n m =
      ∑ T ∈ m.primeFactors.powerset with ∏ p ∈ T, p ≤ n, (-1 : ℤ) ^ T.card := by
  rw [truncMobius_eq_rad n hm]
  exact truncMobius_prod_primes n fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

/-! ### 1. Fundamental Structural Identities -/

/-- No integer in `I_n = (n², n² + 2n]` can factor as two numbers both `≤ n` or both `> n`.
Hence divisor-cofactor pairing sends `{d ∣ m : d ≤ n}` bijectively onto `{d ∣ m : n < d}`. -/
theorem no_middle_divisor {n m d : ℕ} (_hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hd : d ∣ m) :
    (d ≤ n ↔ n < m / d) ∧ (d ≤ n ↔ d * n < m) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' hd
  have h1 : d ≤ n ↔ n < m / d := by
    constructor
    · intro hdn
      by_contra! hq
      have hmul := Nat.mul_le_mul hdn hq
      rw [hprod] at hmul
      nlinarith only [hmul, hlo]
    · intro hq
      by_contra! hdn
      have hmul := Nat.mul_le_mul (show n + 1 ≤ d by omega) (show n + 1 ≤ m / d by omega)
      rw [hprod] at hmul
      nlinarith only [hmul, hhi]
  have h2 : d ≤ n ↔ d * n < m := by
    constructor
    · intro hdn
      have hmul := Nat.mul_le_mul_right n hdn
      nlinarith only [hmul, hlo]
    · intro hdn
      have hd0 : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · simp at hprod; omega
        · exact hpos
      have hq : n < m / d := by
        rw [← hprod] at hdn
        exact (Nat.mul_lt_mul_left hd0).mp hdn
      exact h1.mpr hq
  exact ⟨h1, h2⟩

/-- **Truncated Möbius Self-Duality**: for every squarefree `m ∈ I_n`,
`truncMobius n m = -(μ m) * truncMobius n m`. -/
theorem truncMobius_squarefree_self_duality {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m) :
    truncMobius n m = -(μ m) * truncMobius n m := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hn, hlo]
  have hm1 : m ≠ 1 := by nlinarith only [hn, hlo]
  have hfull : ∑ d ∈ m.divisors, μ d = 0 := by
    rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply_ne hm1]
  have hsplit :
      (∑ d ∈ m.divisors with d ≤ n, μ d) + (∑ d ∈ m.divisors with ¬d ≤ n, μ d) =
        ∑ d ∈ m.divisors, μ d :=
    Finset.sum_filter_add_sum_filter_not m.divisors (· ≤ n) (fun d ↦ μ d)
  have hdual :
      (∑ d ∈ m.divisors with ¬d ≤ n, μ d) = μ m * truncMobius n m := by
    rw [truncMobius, Finset.mul_sum]
    symm
    refine Finset.sum_nbij (fun d ↦ m / d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdd, hdn⟩ := mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hdd
      have hq := (no_middle_divisor hn hm hdvd).1.mp hdn
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1
      have h2 := Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1
      have hq1 := Nat.div_pos (Nat.le_of_dvd hm0 h1) (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1)
      have hmul : d₁ * (m / d₁) = d₂ * (m / d₁) := by
        rw [Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
      exact Nat.eq_of_mul_eq_mul_right hq1 hmul
    · intro e he
      obtain ⟨hed, hen⟩ := mem_filter.mp he
      have hdvd := Nat.dvd_of_mem_divisors hed
      have hsmall : m / e ≤ n := by
        have h := (no_middle_divisor hn hm hdvd).1
        by_contra! hgt
        exact hen (h.mpr hgt)
      refine ⟨m / e, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩,
        hsmall⟩, Nat.div_div_self hdvd hm0.ne'⟩
    · intro d hd
      have hdvd := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
      have hprod : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have hmul := isMultiplicative_moebius.map_mul_of_coprime
        (Nat.coprime_of_squarefree_mul (by rwa [hprod] : Squarefree (d * (m / d))))
      have hμ' : μ d * μ (m / d) = μ m := hmul.symm.trans (by rw [hprod])
      have hμdsq : μ d * μ d = 1 := by
        have hdsf := hsf.squarefree_of_dvd hdvd
        rcases moebius_eq_or d with h | h | h
        · exact ((moebius_ne_zero_iff_squarefree.mpr hdsf) h).elim
        · simp [h]
        · simp [h]
      calc
        μ m * μ d = (μ d * μ (m / d)) * μ d := by rw [← hμ']
        _ = (μ d * μ d) * μ (m / d) := by ring
        _ = μ (m / d) := by rw [hμdsq, one_mul]
  rw [hfull, hdual] at hsplit
  change truncMobius n m + μ m * truncMobius n m = 0 at hsplit
  linarith

/-- **Even-`ω` Annihilation**: every squarefree `m ∈ I_n` with an even number of prime factors
(`ω(m) ∈ {2, 4, 6, ...}`) satisfies `truncMobius n m = 0` identically. -/
theorem truncMobius_squarefree_even_omega_eq_zero {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (heven : Even m.primeFactors.card) :
    truncMobius n m = 0 := by
  have hμ : μ m = 1 := by
    rw [← rad_eq_self_of_squarefree hsf, rad,
      moebius_prod_primes fun _ hp ↦ Nat.prime_of_mem_primeFactors hp]
    exact heven.neg_one_pow
  have hsd := truncMobius_squarefree_self_duality hn hm hsf
  rw [hμ] at hsd
  omega

/-- Every squarefree composite `m ∈ I_n` has an even truncated Möbius sum. -/
theorem truncMobius_squarefree_composite_even {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m) (hcomp : ¬m.Prime) :
    (2 : ℤ) ∣ truncMobius n m := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hn, hlo]
  have hm1 : 1 < m := by nlinarith only [hn, hlo]
  have hω2 : 2 ≤ m.primeFactors.card := by
    by_contra! hlt
    have hpos : 0 < m.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm1)
    have hcard1 : m.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; exact mem_singleton_self p)
    have hrad : rad m = p := by simp [rad, hp]
    rw [rad_eq_self_of_squarefree hsf] at hrad
    exact hcomp (hrad ▸ hp')
  have hmod : truncMobius n m ≡ ((m.divisors.filter (· ≤ n)).card : ℤ) [ZMOD 2] := by
    unfold truncMobius
    rw [show ((m.divisors.filter (· ≤ n)).card : ℤ) =
      ∑ _d ∈ m.divisors with _d ≤ n, (1 : ℤ) by simp]
    refine modEq_sum fun d hd ↦ ?_
    have hdsf := hsf.squarefree_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    rcases moebius_eq_or d with h | h | h
    · exact ((moebius_ne_zero_iff_squarefree.mpr hdsf) h).elim
    · rw [h]
    · rw [h]; decide
  have hcard_eq : (m.divisors.filter (· ≤ n)).card = (m.divisors.filter (¬· ≤ n)).card := by
    refine Finset.card_bij (fun d _ ↦ m / d) ?_ ?_ ?_
    · intro d hd
      obtain ⟨hdd, hdn⟩ := mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hdd
      have hq := (no_middle_divisor hn hm hdvd).1.mp hdn
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩, by omega⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.dvd_of_mem_divisors (mem_filter.mp hd₁).1
      have h2 := Nat.dvd_of_mem_divisors (mem_filter.mp hd₂).1
      have hq1 := Nat.div_pos (Nat.le_of_dvd hm0 h1) (Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1)
      have hmul : d₁ * (m / d₁) = d₂ * (m / d₁) := by
        rw [Nat.mul_div_cancel' h1, heq, Nat.mul_div_cancel' h2]
      exact Nat.eq_of_mul_eq_mul_right hq1 hmul
    · intro e he
      obtain ⟨hed, hen⟩ := mem_filter.mp he
      have hdvd := Nat.dvd_of_mem_divisors hed
      have hsmall : m / e ≤ n := by
        have h := (no_middle_divisor hn hm hdvd).1
        by_contra! hgt
        exact hen (h.mpr hgt)
      exact ⟨m / e, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0.ne'⟩,
        hsmall⟩, Nat.div_div_self hdvd hm0.ne'⟩
  have htot : (m.divisors.filter (· ≤ n)).card + (m.divisors.filter (¬· ≤ n)).card =
      m.divisors.card :=
    Finset.card_filter_add_card_filter_not (· ≤ n)
  have hdiv_card : m.divisors.card = 2 ^ m.primeFactors.card := by
    conv_lhs => rw [← rad_eq_self_of_squarefree hsf, rad]
    have hS : ∀ p ∈ m.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
    have hbij : (∏ p ∈ m.primeFactors, p).divisors.card = m.primeFactors.powerset.card := by
      symm
      refine Finset.card_bij (fun T _ ↦ ∏ p ∈ T, p) ?_ ?_ ?_
      · intro T hT
        exact Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hT), prod_primes_ne_zero hS⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        exact prod_primes_injOn hS hT₁ hT₂ heq
      · intro d hd
        have hdvd := Nat.dvd_of_mem_divisors hd
        have hdsf := (squarefree_prod_primes hS).squarefree_of_dvd hdvd
        refine ⟨d.primeFactors, mem_powerset.mpr ?_, rad_eq_self_of_squarefree hdsf⟩
        rw [← primeFactors_prod_primes hS]
        exact Nat.primeFactors_mono hdvd (prod_primes_ne_zero hS)
    rw [hbij, Finset.card_powerset]
  have h4dvd : 4 ∣ m.divisors.card := by
    rw [hdiv_card]
    have : 2 ^ 2 ∣ 2 ^ m.primeFactors.card := Nat.pow_dvd_pow 2 hω2
    simpa using this
  have heven_small : (2 : ℤ) ∣ ((m.divisors.filter (· ≤ n)).card : ℤ) := by
    have : 2 ∣ (m.divisors.filter (· ≤ n)).card := by omega
    exact_mod_cast this
  exact Int.modEq_zero_iff_dvd.mp (hmod.trans (Int.modEq_zero_iff_dvd.mpr heven_small))

/-- For every squarefree composite `m ∈ I_n` with odd `ω(m) ≥ 3`, `2 ∣ truncMobius n m`. -/
theorem truncMobius_squarefree_odd_composite_even {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (_hodd : Odd m.primeFactors.card) (hω : 3 ≤ m.primeFactors.card) :
    (2 : ℤ) ∣ truncMobius n m := by
  refine truncMobius_squarefree_composite_even hn hm hsf ?_
  intro hp
  rw [hp.primeFactors, card_singleton] at hω
  omega

/-- Every prime in `I_n` has truncated Möbius value identically equal to `1`. -/
theorem truncMobius_prime_eq_one {n p : ℕ} (hn : 1 ≤ n)
    (hp : p ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hprime : p.Prime) :
    truncMobius n p = 1 := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hp
  have hnp : n < p := by nlinarith only [hn, hlo]
  have hflt : p.divisors.filter (· ≤ n) = {1} := by
    ext d
    simp only [mem_filter, mem_singleton, hprime.divisors]
    rw [mem_insert, mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl), hdn⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, hn⟩
  rw [truncMobius, hflt, sum_singleton, moebius_apply_one]

/-- **Exact Mod-2 Prime-Count Parity Law**: for every `n ≥ 1`, the number of primes in `I_n`
is congruent modulo `2` to the sum of `truncMobius n m` over squarefree `m ∈ I_n`. -/
theorem prime_count_mod_two_eq_sum_truncMobius {n : ℕ} (hn : 1 ≤ n) :
    (((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card : ℤ) ≡
      (∑ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n) with Squarefree m, truncMobius n m) [ZMOD 2] := by
  let J := Ioc (n ^ 2) (n ^ 2 + 2 * n)
  have hcard : ((J.filter Nat.Prime).card : ℤ) =
      ∑ m ∈ J with Squarefree m, if m.Prime then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_filter]
    have hsub : J.filter (fun m ↦ Squarefree m ∧ m.Prime) = J.filter Nat.Prime := by
      ext m
      simp only [mem_filter]
      exact ⟨fun ⟨hm, _, hp⟩ ↦ ⟨hm, hp⟩, fun ⟨hm, hp⟩ ↦ ⟨hm, hp.squarefree, hp⟩⟩
    rw [hsub]
    simp
  change ((J.filter Nat.Prime).card : ℤ) ≡
    ∑ m ∈ J with Squarefree m, truncMobius n m [ZMOD 2]
  rw [hcard]
  refine modEq_sum fun m hm ↦ ?_
  obtain ⟨hmJ, hsf⟩ := mem_filter.mp hm
  by_cases hp : m.Prime
  · simp [hp, truncMobius_prime_eq_one hn hmJ hp]
  · simp only [hp, ↓reduceIte]
    exact (Int.modEq_zero_iff_dvd.mpr
      (truncMobius_squarefree_composite_even hn hmJ hsf hp)).symm

/-- **Universal Rough-Composite Annihilation**: every composite `m ∈ I_n` (squarefree or
non-squarefree) divisible by a prime `q > n` satisfies `truncMobius n m = 0`. -/
theorem truncMobius_rough_composite_eq_zero {n m q : ℕ} (_hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hcomp : ¬m.Prime)
    (hq : q.Prime) (hqm : q ∣ m) (hnq : n < q) :
    truncMobius n m = 0 := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hlo]
  let b := m / q
  have hprod : b * q = m := Nat.div_mul_cancel hqm
  have hb1 : 1 < b := by
    by_contra! hle
    have hb0 : 0 < b := Nat.div_pos (Nat.le_of_dvd hm0 hqm) hq.pos
    have hbeq : b = 1 := by omega
    rw [hbeq, one_mul] at hprod
    exact hcomp (hprod ▸ hq)
  have hbn : b ≤ n := by
    by_contra! hgt
    have hmul := Nat.mul_le_mul (show n + 1 ≤ b by omega) (show n + 1 ≤ q by omega)
    rw [hprod] at hmul
    nlinarith only [hmul, hhi]
  have hdiv : m.divisors.filter (· ≤ n) = b.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdm, _⟩, hdn⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm hm0
      have hcop : q.Coprime d :=
        hq.coprime_iff_not_dvd.mpr fun hqd ↦ (Nat.le_of_dvd hd0 hqd).not_gt (hdn.trans_lt hnq)
      rw [← hprod] at hdm
      exact ⟨hcop.symm.dvd_of_dvd_mul_right hdm, by omega⟩
    · rintro ⟨hdb, _⟩
      exact ⟨⟨hdb.trans (by rw [← hprod]; exact dvd_mul_right b q), hm0.ne'⟩,
        (Nat.le_of_dvd (by omega) hdb).trans hbn⟩
  rw [truncMobius, hdiv, ← coe_zeta_mul_apply, coe_zeta_mul_moebius, one_apply_ne (by omega)]

/-! ### 2. Exact Small-`ω` Classifications & Kruskal–Katona Order-Ideal Bounds -/

/-- Every proper prime power `p^k ∈ I_n` (`k ≥ 2`) has `truncMobius n (p^k) = 0`. -/
theorem truncMobius_prime_power_eq_zero {n p k : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hk : 2 ≤ k) (hm : p ^ k ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) :
    truncMobius n (p ^ k) = 0 := by
  obtain ⟨_, hhi⟩ := mem_Ioc.mp hm
  have hpn : p ≤ n := by
    by_contra! hgt
    have h1 : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    nlinarith only [h1, h2, hhi]
  have hrad : rad (p ^ k) = p := by
    simp [rad, Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors]
  rw [truncMobius_eq_rad n (pow_ne_zero k hp.ne_zero), hrad]
  have hflt : p.divisors.filter (· ≤ n) = {1, p} := by
    ext d
    simp only [mem_filter, hp.divisors, mem_insert, mem_singleton]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hn⟩
      · exact ⟨Or.inr rfl, hpn⟩
  rw [truncMobius, hflt, sum_pair hp.ne_one.symm, moebius_apply_one, moebius_apply_prime hp]
  ring

/-- Exact classification for `ω(m) = 2` (`m.primeFactors = {p, q}` with `p < q`):
squarefree semiprimes vanish identically; non-squarefree `m` equals `-1` iff
`q ≤ n < p * q`, and `0` otherwise. -/
theorem truncMobius_omega_two {n m p q : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hpq : p < q) (hpf : m.primeFactors = {p, q}) :
    (Squarefree m → truncMobius n m = 0) ∧
      (¬Squarefree m → truncMobius n m = if q ≤ n ∧ n < p * q then -1 else 0) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hm0 : m ≠ 0 := by nlinarith only [hn, hlo]
  have hrad : rad m = p * q := by
    rw [rad, hpf, prod_pair hpq.ne]
  have hpn : p ≤ n := by
    have hrad_le : p * q ≤ m := by
      rw [← hrad]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (rad_dvd m)
    by_contra! hgt
    have hmul := Nat.mul_le_mul (show n + 1 ≤ p by omega) (show n + 1 ≤ q by omega)
    nlinarith only [hmul, hrad_le, hhi]
  have hval : truncMobius n m = if q ≤ n ∧ n < p * q then -1 else 0 := by
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
    have hq_le_pq : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    rw [truncMobius_eq_sum_primeFactors n hm0, hpf, sum_filter]
    have hnot1 : p ∉ ({q} : Finset ℕ) := by simp [hpq.ne]
    rw [sum_powerset_insert hnot1, sum_powerset_singleton q, sum_powerset_singleton q]
    simp only [prod_empty, card_empty, pow_zero, prod_singleton, card_singleton, pow_one,
      insert_empty_eq, prod_insert hnot1, card_insert_of_notMem hnot1, hn, hpn, ↓reduceIte]
    by_cases hqn : q ≤ n <;> by_cases hpqn : n < p * q <;> simp_all <;> omega
  refine ⟨fun hsf ↦ ?_, fun _ ↦ hval⟩
  exact truncMobius_squarefree_even_omega_eq_zero hn hm hsf (by rw [hpf, card_pair hpq.ne]; decide)

private theorem truncMobius_omega_three_explicit {n m p₁ p₂ p₃ : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    (hpf : m.primeFactors = {p₁, p₂, p₃}) :
    truncMobius n m =
      (1 : ℤ)
      - (if p₁ ≤ n then 1 else 0)
      - (if p₂ ≤ n then 1 else 0)
      - (if p₃ ≤ n then 1 else 0)
      + (if p₁ * p₂ ≤ n then 1 else 0)
      + (if p₁ * p₃ ≤ n then 1 else 0)
      + (if p₂ * p₃ ≤ n then 1 else 0)
      - (if p₁ * p₂ * p₃ ≤ n then 1 else 0) := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hm
  have hm0 : m ≠ 0 := by nlinarith only [hn, hlo]
  have h13 : p₁ < p₃ := h12.trans h23
  rw [truncMobius_eq_sum_primeFactors n hm0, hpf, sum_filter]
  have hnot1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by simp [h12.ne, h13.ne]
  have hnot2 : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h23.ne]
  rw [sum_powerset_insert hnot1, sum_powerset_insert hnot2, sum_powerset_insert hnot2,
    sum_powerset_singleton p₃, sum_powerset_singleton p₃,
    sum_powerset_singleton p₃, sum_powerset_singleton p₃]
  simp [h12.ne, h13.ne, h23.ne, hn, mul_assoc]
  split_ifs <;> ring

/-- Exact classification for squarefree `m ∈ I_n` with `ω(m) = 3`:
`truncMobius n m = -2` if `p₃ ≤ n`, and `0` otherwise (always in `{-2, 0}`). -/
theorem truncMobius_omega_three_squarefree {n m p₁ p₂ p₃ : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hpf : m.primeFactors = {p₁, p₂, p₃}) :
    truncMobius n m = if p₃ ≤ n then -2 else 0 := by
  have h13 : p₁ < p₃ := h12.trans h23
  have hp1 : p₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp2 : p₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp3 : p₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hm_eq : m = p₁ * p₂ * p₃ := by
    have h := rad_eq_self_of_squarefree hsf
    rw [rad, hpf, prod_insert (by simp [h12.ne, h13.ne]), prod_pair h23.ne, ← mul_assoc] at h
    exact h.symm
  have hcomp : ¬m.Prime := by
    intro hp
    have hc := congrArg Finset.card hpf
    rw [hp.primeFactors, card_singleton, card_insert_of_notMem (by simp [h12.ne, h13.ne]),
      card_pair h23.ne] at hc
    omega
  by_cases h3 : p₃ ≤ n
  · rw [ite_eq_left h3, truncMobius_omega_three_explicit hn hm h12 h23 hpf]
    have h1n : p₁ ≤ n := h13.le.trans h3
    have h2n : p₂ ≤ n := h23.le.trans h3
    have hd1 : p₁ ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right p₁ p₂) p₃
    have hd2 : p₂ ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left p₂ p₁) p₃
    have hd3 : p₃ ∣ m := by rw [hm_eq]; exact dvd_mul_left p₃ (p₁ * p₂)
    have h23gt : n < p₂ * p₃ := by
      have hq := (no_middle_divisor hn hm hd1).1.mp h1n
      have heq : m / p₁ = p₂ * p₃ := by
        rw [hm_eq, mul_assoc, Nat.mul_div_cancel_left _ hp1.pos]
      rwa [heq] at hq
    have h13gt : n < p₁ * p₃ := by
      have hq := (no_middle_divisor hn hm hd2).1.mp h2n
      have heq : m / p₂ = p₁ * p₃ := by
        rw [hm_eq, mul_right_comm, mul_comm (p₁ * p₃) p₂, Nat.mul_div_cancel_left _ hp2.pos]
      rwa [heq] at hq
    have h12gt : n < p₁ * p₂ := by
      have hq := (no_middle_divisor hn hm hd3).1.mp h3
      have heq : m / p₃ = p₁ * p₂ := by
        rw [hm_eq, Nat.mul_div_cancel _ hp3.pos]
      rwa [heq] at hq
    have h123gt : n < p₁ * p₂ * p₃ := by
      rw [← hm_eq]
      have hlo := (mem_Ioc.mp hm).1
      nlinarith only [hn, hlo]
    simp [h1n, h2n, h3, h12gt.not_ge, h13gt.not_ge, h23gt.not_ge, h123gt.not_ge]
  · rw [ite_eq_right h3]
    have hd3 : p₃ ∣ m := by rw [hm_eq]; exact dvd_mul_left p₃ (p₁ * p₂)
    exact truncMobius_rough_composite_eq_zero hn hm hcomp hp3 hd3 (by omega)

/-- Exact classification for non-squarefree `m ∈ I_n` with `ω(m) = 3`:
`truncMobius n m ∈ {-1, 0, 1}` (never `-2`), and `truncMobius n m = 1` iff
`p₂ * p₃ ≤ n < p₁ * p₂ * p₃`. -/
theorem truncMobius_omega_three_nonsquarefree {n m p₁ p₂ p₃ : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hnsf : ¬Squarefree m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (hpf : m.primeFactors = {p₁, p₂, p₃}) :
    truncMobius n m ∈ ({-1, 0, 1} : Finset ℤ) ∧
      (truncMobius n m = 1 ↔ p₂ * p₃ ≤ n ∧ n < p₁ * p₂ * p₃) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hn, hlo]
  have h13 : p₁ < p₃ := h12.trans h23
  have hp1 : p₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp2 : p₂.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hp3 : p₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
  have hrad : rad m = p₁ * p₂ * p₃ := by
    rw [rad, hpf, prod_insert (by simp [h12.ne, h13.ne]), prod_pair h23.ne, ← mul_assoc]
  have hcomp : ¬m.Prime := fun hp ↦ hnsf hp.squarefree
  have hq_ge : p₁ ≤ m / rad m := by
    have hd := rad_dvd m
    have hq_ne1 : m / rad m ≠ 1 := by
      intro h1
      have heq : rad m = m := by simpa [h1] using Nat.mul_div_cancel' hd
      exact hnsf (heq ▸ squarefree_rad m)
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hrm : r ∣ m := hrdvd.trans (Nat.div_dvd_of_dvd hd)
    have hrpf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm0.ne'⟩
    rw [hpf] at hrpf
    have hrge : p₁ ≤ r := by
      simp only [mem_insert, mem_singleton] at hrpf
      omega
    have hrad_pos : 0 < rad m := by
      rw [hrad]
      exact Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos
    have hqpos : 0 < m / rad m := Nat.div_pos (Nat.le_of_dvd hm0 hd) hrad_pos
    exact hrge.trans (Nat.le_of_dvd hqpos hrdvd)
  have hm_ge : (p₁ * p₂) * (p₁ * p₃) ≤ m := by
    have hmul : p₁ * rad m ≤ m := by
      have h1 := Nat.mul_le_mul_right (rad m) hq_ge
      rwa [Nat.div_mul_cancel (rad_dvd m)] at h1
    rw [hrad] at hmul
    nlinarith only [hmul]
  have hp1p2_le : p₁ * p₂ ≤ n := by
    by_contra! hgt
    have h13gt : n + 1 ≤ p₁ * p₃ := by nlinarith only [hgt, h23, hp1.pos]
    have hmul := Nat.mul_le_mul (show n + 1 ≤ p₁ * p₂ by omega) h13gt
    nlinarith only [hmul, hm_ge, hhi]
  have h1n : p₁ ≤ n := (Nat.le_mul_of_pos_right p₁ hp2.pos).trans hp1p2_le
  have h2n : p₂ ≤ n := (Nat.le_mul_of_pos_left p₂ hp1.pos).trans hp1p2_le
  by_cases h3 : p₃ ≤ n
  · have hexp := truncMobius_omega_three_explicit hn hm h12 h23 hpf
    have h12_lt_13 : p₁ * p₂ < p₁ * p₃ := Nat.mul_lt_mul_of_pos_left h23 hp1.pos
    have h13_lt_23 : p₁ * p₃ < p₂ * p₃ := Nat.mul_lt_mul_of_pos_right h12 hp3.pos
    have h23_lt_123 : p₂ * p₃ < p₁ * p₂ * p₃ := by
      have hmul : 1 * (p₂ * p₃) < p₁ * (p₂ * p₃) :=
        Nat.mul_lt_mul_of_pos_right hp1.one_lt (Nat.mul_pos hp2.pos hp3.pos)
      linarith [mul_assoc p₁ p₂ p₃]
    rw [hexp]
    simp only [h1n, h2n, h3, hp1p2_le, ↓reduceIte]
    by_cases h13n : p₁ * p₃ ≤ n <;> by_cases h23n : p₂ * p₃ ≤ n <;>
      by_cases h123n : p₁ * p₂ * p₃ ≤ n <;> simp_all <;> omega
  · have hzero : truncMobius n m = 0 := by
      have hd3 : p₃ ∣ m :=
        (show p₃ ∣ rad m by rw [hrad]; exact dvd_mul_left p₃ (p₁ * p₂)).trans (rad_dvd m)
      exact truncMobius_rough_composite_eq_zero hn hm hcomp hp3 hd3 (by omega)
    rw [hzero]
    refine ⟨by decide, ?_⟩
    constructor
    · intro h; omega
    · rintro ⟨h23le, _⟩
      have : p₃ ≤ p₂ * p₃ := Nat.le_mul_of_pos_left p₃ hp2.pos
      omega

/-! #### Order-Ideal Shadow Lemmas on `2^[4]` and `2^[5]` -/

/-- Any two distinct 3-element sets contain at least 5 distinct 2-element subsets in their union. -/
private theorem card_union_two_powersetCard_two {α : Type*} [DecidableEq α]
    {T₁ T₂ : Finset α} (h1 : T₁.card = 3) (h2 : T₂.card = 3) (hne : T₁ ≠ T₂) :
    5 ≤ (T₁.powersetCard 2 ∪ T₂.powersetCard 2).card := by
  have hint_le : (T₁ ∩ T₂).card ≤ 2 := by
    by_contra! hgt
    have hle : (T₁ ∩ T₂).card ≤ T₁.card := card_le_card inter_subset_left
    have heq1 : T₁ ∩ T₂ = T₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hsub : T₁ ⊆ T₂ := by rw [← heq1]; exact inter_subset_right
    exact hne (eq_of_subset_of_card_le hsub (by omega))
  have hinter : T₁.powersetCard 2 ∩ T₂.powersetCard 2 = (T₁ ∩ T₂).powersetCard 2 := by
    ext e
    simp only [mem_inter, mem_powersetCard, subset_inter_iff]
    tauto
  have h1c : (T₁.powersetCard 2).card = 3 := by simp [card_powersetCard, h1]
  have h2c : (T₂.powersetCard 2).card = 3 := by simp [card_powersetCard, h2]
  have hic : ((T₁ ∩ T₂).powersetCard 2).card ≤ 1 := by
    rw [card_powersetCard]
    have : (T₁ ∩ T₂).card = 0 ∨ (T₁ ∩ T₂).card = 1 ∨ (T₁ ∩ T₂).card = 2 := by omega
    rcases this with h | h | h <;> simp [h]
  have hu := card_union_add_card_inter (T₁.powersetCard 2) (T₂.powersetCard 2)
  rw [hinter, h1c, h2c] at hu
  omega

/-- Any three pairwise distinct 3-element sets contain at least 6 distinct 2-element subsets
in their union. -/
private theorem card_union_three_powersetCard_two {α : Type*} [DecidableEq α]
    {T₁ T₂ T₃ : Finset α} (h1 : T₁.card = 3) (h2 : T₂.card = 3) (h3 : T₃.card = 3)
    (h12 : T₁ ≠ T₂) (h13 : T₁ ≠ T₃) (h23 : T₂ ≠ T₃) :
    6 ≤ (T₁.powersetCard 2 ∪ T₂.powersetCard 2 ∪ T₃.powersetCard 2).card := by
  have h5 := card_union_two_powersetCard_two h1 h2 h12
  have hnot1 : ¬T₃ ⊆ T₁ := fun hsub ↦ h13 (eq_of_subset_of_card_le hsub (by omega)).symm
  have hnot2 : ¬T₃ ⊆ T₂ := fun hsub ↦ h23 (eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨x, hx3, hx1⟩ := Finset.not_subset.mp hnot1
  obtain ⟨y, hy3, hy2⟩ := Finset.not_subset.mp hnot2
  have hex : ∃ e ∈ T₃.powersetCard 2, e ∉ T₁.powersetCard 2 ∪ T₂.powersetCard 2 := by
    by_cases hxy : x = y
    · subst hxy
      have hcard_erase : (T₃.erase x).card = 2 := by rw [card_erase_of_mem hx3, h3]
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (T₃.erase x).card)
      have hzx : z ≠ x := (mem_erase.mp hz).1
      have hz3 : z ∈ T₃ := (mem_erase.mp hz).2
      refine ⟨{x, z}, mem_powersetCard.mpr ⟨?_, card_pair hzx.symm⟩, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha'
        · exact hx3
        · exact (mem_singleton.mp ha') ▸ hz3
      · intro hmem
        rcases mem_union.mp hmem with hm1 | hm2
        · exact hx1 ((mem_powersetCard.mp hm1).1 (mem_insert_self x {z}))
        · exact hy2 ((mem_powersetCard.mp hm2).1 (mem_insert_self x {z}))
    · refine ⟨{x, y}, mem_powersetCard.mpr ⟨?_, card_pair hxy⟩, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha'
        · exact hx3
        · exact (mem_singleton.mp ha') ▸ hy3
      · intro hmem
        rcases mem_union.mp hmem with hm1 | hm2
        · exact hx1 ((mem_powersetCard.mp hm1).1 (mem_insert_self x {y}))
        · exact hy2 ((mem_powersetCard.mp hm2).1 (mem_insert_of_mem (mem_singleton_self y)))
  obtain ⟨e, he3, henot⟩ := hex
  have hss : T₁.powersetCard 2 ∪ T₂.powersetCard 2 ⊂
      T₁.powersetCard 2 ∪ T₂.powersetCard 2 ∪ T₃.powersetCard 2 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨subset_union_left, fun heq ↦ henot ?_⟩
    rw [heq]
    exact mem_union_right _ he3
  have hlt := Finset.card_lt_card hss
  omega

/-- **Kruskal–Katona Shadow Lemma on `2^[5]`**: if a downward-closed family
`F ⊆ Finset (Fin 5)` contains at least `5` subsets of size `3`, then it contains
at least `8` subsets of size `2`. -/
theorem shadow_fin5_card_ge_eight {F : Finset (Finset (Fin 5))}
    (hdown : ∀ ⦃S T : Finset (Fin 5)⦄, T ⊆ S → S ∈ F → T ∈ F)
    (ha3 : 5 ≤ (F.filter (fun S ↦ S.card = 3)).card) :
    8 ≤ (F.filter (fun S ↦ S.card = 2)).card := by
  by_contra! hlt
  set F₂ := F.filter (fun S ↦ S.card = 2)
  set F₃ := F.filter (fun S ↦ S.card = 3)
  let P₂ : Finset (Finset (Fin 5)) := univ.powersetCard 2
  let P₃ : Finset (Finset (Fin 5)) := univ.powersetCard 3
  have hP2 : P₂.card = 10 := by decide
  have hP3 : P₃.card = 10 := by decide
  have hF2sub : F₂ ⊆ P₂ := by
    intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ S, (mem_filter.mp hS).2⟩
  have hF3sub : F₃ ⊆ P₃ := by
    intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ S, (mem_filter.mp hS).2⟩
  have hmiss : 3 ≤ (P₂ \ F₂).card := by
    rw [card_sdiff_of_subset hF2sub, hP2]
    omega
  obtain ⟨e₁, he₁, e₂, he₂, e₃, he₃, h12, h13, h23⟩ :
      ∃ e₁ ∈ P₂ \ F₂, ∃ e₂ ∈ P₂ \ F₂, ∃ e₃ ∈ P₂ \ F₂,
        e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ := by
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < (P₂ \ F₂).card)
    have hc2 : 0 < ((P₂ \ F₂).erase e₁).card := by rw [card_erase_of_mem he₁]; omega
    obtain ⟨e₂, he₂'⟩ := Finset.card_pos.mp hc2
    have h21 : e₂ ≠ e₁ := (mem_erase.mp he₂').1
    have he₂ : e₂ ∈ P₂ \ F₂ := (mem_erase.mp he₂').2
    have hc3 : 0 < (((P₂ \ F₂).erase e₁).erase e₂).card := by
      rw [card_erase_of_mem he₂', card_erase_of_mem he₁]; omega
    obtain ⟨e₃, he₃'⟩ := Finset.card_pos.mp hc3
    have h32 : e₃ ≠ e₂ := (mem_erase.mp he₃').1
    have he₃'' := mem_erase.mp (mem_erase.mp he₃').2
    exact ⟨e₁, he₁, e₂, he₂, e₃, he₃''.2, h21.symm, he₃''.1.symm, h32.symm⟩
  let T₁ := e₁ᶜ
  let T₂ := e₂ᶜ
  let T₃ := e₃ᶜ
  have hcT1 : T₁.card = 3 := by
    have := (mem_powersetCard.mp (mem_sdiff.mp he₁).1).2
    simp [T₁, card_compl, this]
  have hcT2 : T₂.card = 3 := by
    have := (mem_powersetCard.mp (mem_sdiff.mp he₂).1).2
    simp [T₂, card_compl, this]
  have hcT3 : T₃.card = 3 := by
    have := (mem_powersetCard.mp (mem_sdiff.mp he₃).1).2
    simp [T₃, card_compl, this]
  have hT12 : T₁ ≠ T₂ := fun h ↦ h12 (compl_injective h)
  have hT13 : T₁ ≠ T₃ := fun h ↦ h13 (compl_injective h)
  have hT23 : T₂ ≠ T₃ := fun h ↦ h23 (compl_injective h)
  let U := T₁.powersetCard 2 ∪ T₂.powersetCard 2 ∪ T₃.powersetCard 2
  have hU6 : 6 ≤ U.card := card_union_three_powersetCard_two hcT1 hcT2 hcT3 hT12 hT13 hT23
  let Uc := U.image (fun S : Finset (Fin 5) ↦ Sᶜ)
  have hUc_card : Uc.card = U.card :=
    Finset.card_image_of_injective U compl_injective
  have hUc_sub : Uc ⊆ P₃ := by
    intro S hS
    rcases mem_image.mp hS with ⟨u, hu, rfl⟩
    have hu2 : u.card = 2 := by
      rcases mem_union.mp hu with hu12 | hu3
      · rcases mem_union.mp hu12 with hu1 | hu2
        · exact (mem_powersetCard.mp hu1).2
        · exact (mem_powersetCard.mp hu2).2
      · exact (mem_powersetCard.mp hu3).2
    exact mem_powersetCard.mpr ⟨subset_univ _, by simp [card_compl, hu2]⟩
  have hdisj : Disjoint F₃ Uc := by
    rw [Finset.disjoint_left]
    intro S hSF hSUc
    rcases mem_image.mp hSUc with ⟨u, hu, rfl⟩
    have hu_in : u ⊆ T₁ ∨ u ⊆ T₂ ∨ u ⊆ T₃ := by
      rcases mem_union.mp hu with hu12 | hu3
      · rcases mem_union.mp hu12 with hu1 | hu2
        · exact Or.inl (mem_powersetCard.mp hu1).1
        · exact Or.inr (Or.inl (mem_powersetCard.mp hu2).1)
      · exact Or.inr (Or.inr (mem_powersetCard.mp hu3).1)
    have hSF' : uᶜ ∈ F := (mem_filter.mp hSF).1
    rcases hu_in with hsub | hsub | hsub
    · have he1sub : e₁ ⊆ uᶜ := by
        simpa [T₁, compl_compl] using Finset.compl_subset_compl.mpr hsub
      exact (mem_sdiff.mp he₁).2 (mem_filter.mpr ⟨hdown he1sub hSF',
        (mem_powersetCard.mp (mem_sdiff.mp he₁).1).2⟩)
    · have he2sub : e₂ ⊆ uᶜ := by
        simpa [T₂, compl_compl] using Finset.compl_subset_compl.mpr hsub
      exact (mem_sdiff.mp he₂).2 (mem_filter.mpr ⟨hdown he2sub hSF',
        (mem_powersetCard.mp (mem_sdiff.mp he₂).1).2⟩)
    · have he3sub : e₃ ⊆ uᶜ := by
        simpa [T₃, compl_compl] using Finset.compl_subset_compl.mpr hsub
      exact (mem_sdiff.mp he₃).2 (mem_filter.mpr ⟨hdown he3sub hSF',
        (mem_powersetCard.mp (mem_sdiff.mp he₃).1).2⟩)
  have hle10 : (F₃ ∪ Uc).card ≤ P₃.card := card_le_card (union_subset hF3sub hUc_sub)
  rw [card_union_of_disjoint hdisj, hUc_card, hP3] at hle10
  omega

/-- Every self-dual order ideal `F ⊆ Finset (Fin 5)` has at most `4` subsets of size `3`. -/
theorem self_dual_order_ideal_fin5_a3_le_four {F : Finset (Finset (Fin 5))}
    (hdown : ∀ ⦃S T : Finset (Fin 5)⦄, T ⊆ S → S ∈ F → T ∈ F)
    (hdual : ∀ S : Finset (Fin 5), S ∈ F ↔ Sᶜ ∉ F) :
    (F.filter (fun S ↦ S.card = 3)).card ≤ 4 := by
  by_contra! ha3
  have ha2 := shadow_fin5_card_ge_eight hdown ha3
  let P₂ : Finset (Finset (Fin 5)) := univ.powersetCard 2
  have hP2 : P₂.card = 10 := by decide
  have hsum10 :
      (F.filter (fun S ↦ S.card = 2)).card + (F.filter (fun S ↦ S.card = 3)).card = 10 := by
    have hbij : (F.filter (fun S ↦ S.card = 3)).card = (P₂.filter (fun S ↦ S ∉ F)).card := by
      refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSF, hSc⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [card_compl, hSc]⟩,
          (hdual S).mp hSF⟩
      · intro S₁ _ S₂ _ h
        exact compl_injective h
      · intro T hT
        obtain ⟨hTP, hTnF⟩ := mem_filter.mp hT
        have hTc : T.card = 2 := (mem_powersetCard.mp hTP).2
        refine ⟨Tᶜ, mem_filter.mpr ⟨?_, by simp [card_compl, hTc]⟩, compl_compl T⟩
        exact (hdual Tᶜ).mpr (by simpa using hTnF)
    have hflt2 : F.filter (fun S ↦ S.card = 2) = P₂.filter (fun S ↦ S ∈ F) := by
      ext S
      simp only [P₂, mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    rw [hbij, hflt2, Finset.card_filter_add_card_filter_not, hP2]
  omega

/-- Transport `truncMobius n m` to an order ideal in `Finset (Fin k)`
when `m.primeFactors.card = k`. -/
private theorem truncMobius_eq_order_ideal_sum {n m k : ℕ} (hm : m ≠ 0)
    (e : Fin k ≃ m.primeFactors) :
    truncMobius n m =
      ∑ A ∈ univ.filter (fun A : Finset (Fin k) ↦ ∏ i ∈ A, (e i : ℕ) ≤ n),
        (-1 : ℤ) ^ A.card := by
  rw [truncMobius_eq_sum_primeFactors n hm]
  symm
  refine Finset.sum_nbij (fun A ↦ A.image (fun i ↦ (e i : ℕ))) ?_ ?_ ?_ ?_
  · intro A hA
    have hAn : ∏ i ∈ A, (e i : ℕ) ≤ n := (mem_filter.mp hA).2
    have hinj : Function.Injective (fun i : Fin k ↦ (e i : ℕ)) :=
      Subtype.val_injective.comp e.injective
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rcases mem_image.mp hp with ⟨i, _, rfl⟩
      exact (e i).2
    · rwa [Finset.prod_image (f := fun x : ℕ ↦ x) (fun x _ y _ h ↦ hinj h)]
  · intro A₁ _ A₂ _ heq
    have hinj : Function.Injective (fun i : Fin k ↦ (e i : ℕ)) :=
      Subtype.val_injective.comp e.injective
    exact Finset.image_injective hinj heq
  · intro T hT
    obtain ⟨hTp, hTn⟩ := mem_filter.mp hT
    have hsub : T ⊆ m.primeFactors := mem_powerset.mp hTp
    let A : Finset (Fin k) := univ.filter (fun i ↦ (e i : ℕ) ∈ T)
    have hAimg : A.image (fun i ↦ (e i : ℕ)) = T := by
      ext p
      simp only [A, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hp
        exact ⟨e.symm ⟨p, hsub hp⟩, by simpa using hp, by simp⟩
    have hinj : Function.Injective (fun i : Fin k ↦ (e i : ℕ)) :=
      Subtype.val_injective.comp e.injective
    refine ⟨A, mem_filter.mpr ⟨mem_univ A, ?_⟩, hAimg⟩
    have hpeq : ∏ i ∈ A, (e i : ℕ) = ∏ p ∈ T, p := by
      rw [← hAimg, Finset.prod_image (f := fun x : ℕ ↦ x) (fun x _ y _ h ↦ hinj h)]
    rwa [hpeq]
  · intro A _
    have hinj : Function.Injective (fun i : Fin k ↦ (e i : ℕ)) :=
      Subtype.val_injective.comp e.injective
    rw [Finset.card_image_of_injective A hinj]

/-- Layer decomposition of an alternating subset sum on `Finset (Fin k)`. -/
private theorem sum_neg_one_pow_card_eq_layers {k : ℕ} (F : Finset (Finset (Fin k))) :
    ∑ A ∈ F, (-1 : ℤ) ^ A.card =
      ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * ((F.filter (fun A ↦ A.card = j)).card : ℤ) := by
  have hpart :
      ∑ A ∈ F, (-1 : ℤ) ^ A.card =
        ∑ j ∈ range (k + 1), ∑ A ∈ F with A.card = j, (-1 : ℤ) ^ A.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))]
    intro A _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A))
  rw [hpart]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    ∑ A ∈ F with A.card = j, (-1 : ℤ) ^ A.card
        = ∑ _A ∈ F with _A.card = j, (-1 : ℤ) ^ j :=
      sum_congr rfl fun A hA ↦ by rw [(mem_filter.mp hA).2]
    _ = (-1 : ℤ) ^ j * ((F.filter (fun A ↦ A.card = j)).card : ℤ) := by
      simp [mul_comm]

/-- For non-squarefree `m ∈ I_n` with `ω(m) = 4`, `truncMobius n m ∈ {-1, 0, 1, 2, 3}`. -/
theorem truncMobius_omega_four_nonsquarefree {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hnsf : ¬Squarefree m)
    (hω : m.primeFactors.card = 4) :
    truncMobius n m ∈ ({-1, 0, 1, 2, 3} : Finset ℤ) := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hn, hlo]
  have hcomp : ¬m.Prime := fun hp ↦ hnsf hp.squarefree
  by_cases hrough : ∃ q ∈ m.primeFactors, n < q
  · obtain ⟨q, hqpf, hnq⟩ := hrough
    have hq := Nat.prime_of_mem_primeFactors hqpf
    have hqm := Nat.dvd_of_mem_primeFactors hqpf
    rw [truncMobius_rough_composite_eq_zero hn hm hcomp hq hqm hnq]
    decide
  · push Not at hrough
    have hcard_coe : Fintype.card m.primeFactors = 4 := by simp [hω]
    let e : Fin 4 ≃ m.primeFactors := (Fintype.equivFinOfCardEq hcard_coe).symm
    let F : Finset (Finset (Fin 4)) :=
      univ.filter (fun A : Finset (Fin 4) ↦ ∏ i ∈ A, (e i : ℕ) ≤ n)
    have hT : truncMobius n m = ∑ A ∈ F, (-1 : ℤ) ^ A.card :=
      truncMobius_eq_order_ideal_sum hm0.ne' e
    have hdown : ∀ ⦃S T : Finset (Fin 4)⦄, T ⊆ S → S ∈ F → T ∈ F := by
      intro S T hTS hSF
      refine mem_filter.mpr ⟨mem_univ T, ?_⟩
      have hpos : ∀ i ∈ S, 1 ≤ (e i : ℕ) := fun i _ ↦ (Nat.prime_of_mem_primeFactors (e i).2).one_le
      have hle : ∏ i ∈ T, (e i : ℕ) ≤ ∏ i ∈ S, (e i : ℕ) :=
        Finset.prod_le_prod_of_subset_of_one_le hTS (fun i hi _ ↦ hpos i hi)
      exact hle.trans (mem_filter.mp hSF).2
    by_cases hall : univ ∈ F
    · have hFu : F = univ := by
        ext A; simp only [mem_univ, iff_true]; exact hdown (subset_univ A) hall
      have hzero : ∑ A ∈ (univ : Finset (Finset (Fin 4))), (-1 : ℤ) ^ A.card = 0 := by decide
      rw [hT, hFu, hzero]
      decide
    · have hprod_rad : ∀ A : Finset (Fin 4),
          (∏ i ∈ A, (e i : ℕ)) * (∏ i ∈ Aᶜ, (e i : ℕ)) = rad m := by
        intro A
        have hinj : Function.Injective (fun i : Fin 4 ↦ (e i : ℕ)) :=
          Subtype.val_injective.comp e.injective
        have himg : univ.image (fun i : Fin 4 ↦ (e i : ℕ)) = m.primeFactors := by
          ext p
          simp only [mem_image, mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hp ↦ ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
        calc
          (∏ i ∈ A, (e i : ℕ)) * (∏ i ∈ Aᶜ, (e i : ℕ))
              = ∏ i : Fin 4, (e i : ℕ) := by
                rw [← Finset.prod_union disjoint_compl_right, union_compl]
          _ = ∏ p ∈ univ.image (fun i : Fin 4 ↦ (e i : ℕ)), p :=
                (Finset.prod_image (f := fun x : ℕ ↦ x) (fun x _ y _ h ↦ hinj h)).symm
          _ = rad m := by rw [himg, rad]
      have ha0 : (F.filter (fun A ↦ A.card = 0)).card = 1 := by
        have hflt : F.filter (fun A ↦ A.card = 0) = {∅} := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
          exact ⟨fun h ↦ h.2, fun h ↦ by subst h; simp [hn]⟩
        rw [hflt, card_singleton]
      have ha1 : (F.filter (fun A ↦ A.card = 1)).card = 4 := by
        have hflt : F.filter (fun A ↦ A.card = 1) = univ.powersetCard 1 := by
          ext A
          simp only [F, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
          refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
          simpa using hrough (e i : ℕ) (e i).2
        rw [hflt]
        decide
      have ha4 : (F.filter (fun A ↦ A.card = 4)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro A hAF hAc
        have hAu : A = univ := eq_univ_of_card A (by simpa using hAc)
        exact hall (hAu ▸ hAF)
      have ha2_ge3 : 3 ≤ (F.filter (fun A ↦ A.card = 2)).card := by
        let P₂ : Finset (Finset (Fin 4)) := univ.powersetCard 2
        have hP2 : P₂.card = 6 := by decide
        have hcover : P₂ ⊆ F.filter (fun A ↦ A.card = 2) ∪
            (F.filter (fun A ↦ A.card = 2)).image (fun A ↦ Aᶜ) := by
          intro A hAP
          have hAc : A.card = 2 := (mem_powersetCard.mp hAP).2
          by_cases hAF : A ∈ F
          · exact mem_union_left _ (mem_filter.mpr ⟨hAF, hAc⟩)
          · refine mem_union_right _ (mem_image.mpr ⟨Aᶜ, mem_filter.mpr ⟨?_, ?_⟩, compl_compl A⟩)
            · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
              have hAgt : n < ∏ i ∈ A, (e i : ℕ) := by
                have : ¬∏ i ∈ A, (e i : ℕ) ≤ n := fun h ↦ hAF (mem_filter.mpr ⟨mem_univ A, h⟩)
                omega
              have hrad_le : rad m ≤ m := Nat.le_of_dvd hm0 (rad_dvd m)
              by_contra! hgt
              have hmul := Nat.mul_le_mul (show n + 1 ≤ ∏ i ∈ A, (e i : ℕ) by omega)
                (show n + 1 ≤ ∏ i ∈ Aᶜ, (e i : ℕ) by omega)
              rw [hprod_rad A] at hmul
              nlinarith only [hmul, hrad_le, hhi]
            · simp [card_compl, hAc]
        have hle := card_le_card hcover
        have hu := card_union_le (F.filter (fun A ↦ A.card = 2))
          ((F.filter (fun A ↦ A.card = 2)).image (fun A ↦ Aᶜ))
        have himg := card_image_le (f := fun A : Finset (Fin 4) ↦ Aᶜ)
          (s := F.filter (fun A ↦ A.card = 2))
        omega
      have ha2_le6 : (F.filter (fun A ↦ A.card = 2)).card ≤ 6 := by
        have hsub : F.filter (fun A ↦ A.card = 2) ⊆ univ.powersetCard 2 := fun A hA ↦
          mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
        exact (card_le_card hsub).trans (by decide)
      have ha3_le4 : (F.filter (fun A ↦ A.card = 3)).card ≤ 4 := by
        have hsub : F.filter (fun A ↦ A.card = 3) ⊆ univ.powersetCard 3 := fun A hA ↦
          mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
        exact (card_le_card hsub).trans (by decide)
      have hsh2 : 2 ≤ (F.filter (fun A ↦ A.card = 3)).card →
          5 ≤ (F.filter (fun A ↦ A.card = 2)).card := by
        intro h2
        obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (F.filter (fun A ↦ A.card = 3)).card)
        have hsub : T₁.powersetCard 2 ∪ T₂.powersetCard 2 ⊆ F.filter (fun A ↦ A.card = 2) := by
          intro S hS
          rcases mem_union.mp hS with hS1 | hS2
          · obtain ⟨hsub1, hc⟩ := mem_powersetCard.mp hS1
            exact mem_filter.mpr ⟨hdown hsub1 (mem_filter.mp hT₁).1, hc⟩
          · obtain ⟨hsub2, hc⟩ := mem_powersetCard.mp hS2
            exact mem_filter.mpr ⟨hdown hsub2 (mem_filter.mp hT₂).1, hc⟩
        exact (card_union_two_powersetCard_two (mem_filter.mp hT₁).2
          (mem_filter.mp hT₂).2 hne).trans (card_le_card hsub)
      have hsh3 : 3 ≤ (F.filter (fun A ↦ A.card = 3)).card →
          6 ≤ (F.filter (fun A ↦ A.card = 2)).card := by
        intro h3
        set F₃ := F.filter (fun A ↦ A.card = 3)
        obtain ⟨T₁, hT₁⟩ := Finset.card_pos.mp (by omega : 0 < F₃.card)
        obtain ⟨T₂, hT₂'⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hT₁]; omega : 0 < (F₃.erase T₁).card)
        have h21 : T₂ ≠ T₁ := (mem_erase.mp hT₂').1
        have hT₂ : T₂ ∈ F₃ := (mem_erase.mp hT₂').2
        obtain ⟨T₃, hT₃'⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hT₂', card_erase_of_mem hT₁]; omega :
            0 < ((F₃.erase T₁).erase T₂).card)
        have h32 : T₃ ≠ T₂ := (mem_erase.mp hT₃').1
        have hT₃'' := mem_erase.mp (mem_erase.mp hT₃').2
        have hsub : T₁.powersetCard 2 ∪ T₂.powersetCard 2 ∪ T₃.powersetCard 2 ⊆
            F.filter (fun A ↦ A.card = 2) := by
          intro S hS
          rcases mem_union.mp hS with hS12 | hS3
          · rcases mem_union.mp hS12 with hS1 | hS2
            · exact mem_filter.mpr ⟨hdown (mem_powersetCard.mp hS1).1 (mem_filter.mp hT₁).1,
                (mem_powersetCard.mp hS1).2⟩
            · exact mem_filter.mpr ⟨hdown (mem_powersetCard.mp hS2).1 (mem_filter.mp hT₂).1,
                (mem_powersetCard.mp hS2).2⟩
          · exact mem_filter.mpr ⟨hdown (mem_powersetCard.mp hS3).1 (mem_filter.mp hT₃''.2).1,
              (mem_powersetCard.mp hS3).2⟩
        exact (card_union_three_powersetCard_two (mem_filter.mp hT₁).2 (mem_filter.mp hT₂).2
          (mem_filter.mp hT₃''.2).2 h21.symm hT₃''.1.symm h32.symm).trans (card_le_card hsub)
      rw [hT, sum_neg_one_pow_card_eq_layers]
      set a₂ := (F.filter (fun A ↦ A.card = 2)).card
      set a₃ := (F.filter (fun A ↦ A.card = 3)).card
      have heval :
          ∑ j ∈ range 5, (-1 : ℤ) ^ j * ((F.filter (fun A ↦ A.card = j)).card : ℤ) =
            (a₂ : ℤ) - (a₃ : ℤ) - 3 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha4]
        change 0 + (-1 : ℤ) ^ 0 * 1 + (-1 : ℤ) ^ 1 * 4 + (-1 : ℤ) ^ 2 * (a₂ : ℤ) +
          (-1 : ℤ) ^ 3 * (a₃ : ℤ) + (-1 : ℤ) ^ 4 * 0 = (a₂ : ℤ) - (a₃ : ℤ) - 3
        ring
      rw [heval]
      simp only [mem_insert, mem_singleton]
      by_cases h32 : 3 ≤ a₃
      · have := hsh3 h32; omega
      · by_cases h22 : 2 ≤ a₃
        · have := hsh2 h22; omega
        · omega

/-- **Kruskal–Katona Self-Dual Order-Ideal Theorem (`ω = 5`)**:
for every squarefree `m ∈ I_n` with `ω(m) = 5`, `truncMobius n m ∈ {-2, 0, 2, 4, 6}`. -/
theorem truncMobius_omega_five_squarefree {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hsf : Squarefree m)
    (hω : m.primeFactors.card = 5) :
    truncMobius n m ∈ ({-2, 0, 2, 4, 6} : Finset ℤ) := by
  obtain ⟨hlo, _⟩ := mem_Ioc.mp hm
  have hm0 : 0 < m := by nlinarith only [hn, hlo]
  have hcomp : ¬m.Prime := by
    intro hp
    rw [hp.primeFactors, card_singleton] at hω
    omega
  by_cases hrough : ∃ q ∈ m.primeFactors, n < q
  · obtain ⟨q, hqpf, hnq⟩ := hrough
    have hq := Nat.prime_of_mem_primeFactors hqpf
    have hqm := Nat.dvd_of_mem_primeFactors hqpf
    rw [truncMobius_rough_composite_eq_zero hn hm hcomp hq hqm hnq]
    decide
  · push Not at hrough
    have hcard_coe : Fintype.card m.primeFactors = 5 := by simp [hω]
    let e : Fin 5 ≃ m.primeFactors := (Fintype.equivFinOfCardEq hcard_coe).symm
    let F : Finset (Finset (Fin 5)) :=
      univ.filter (fun A : Finset (Fin 5) ↦ ∏ i ∈ A, (e i : ℕ) ≤ n)
    have hT : truncMobius n m = ∑ A ∈ F, (-1 : ℤ) ^ A.card :=
      truncMobius_eq_order_ideal_sum hm0.ne' e
    have hdown : ∀ ⦃S T : Finset (Fin 5)⦄, T ⊆ S → S ∈ F → T ∈ F := by
      intro S T hTS hSF
      refine mem_filter.mpr ⟨mem_univ T, ?_⟩
      have hpos : ∀ i ∈ S, 1 ≤ (e i : ℕ) := fun i _ ↦ (Nat.prime_of_mem_primeFactors (e i).2).one_le
      have hle : ∏ i ∈ T, (e i : ℕ) ≤ ∏ i ∈ S, (e i : ℕ) :=
        Finset.prod_le_prod_of_subset_of_one_le hTS (fun i hi _ ↦ hpos i hi)
      exact hle.trans (mem_filter.mp hSF).2
    have hprod_m : ∀ A : Finset (Fin 5),
        (∏ i ∈ A, (e i : ℕ)) * (∏ i ∈ Aᶜ, (e i : ℕ)) = m := by
      intro A
      have hinj : Function.Injective (fun i : Fin 5 ↦ (e i : ℕ)) :=
        Subtype.val_injective.comp e.injective
      have himg : univ.image (fun i : Fin 5 ↦ (e i : ℕ)) = m.primeFactors := by
        ext p
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hp ↦ ⟨e.symm ⟨p, hp⟩, by simp⟩⟩
      calc
        (∏ i ∈ A, (e i : ℕ)) * (∏ i ∈ Aᶜ, (e i : ℕ))
            = ∏ i : Fin 5, (e i : ℕ) := by
              rw [← Finset.prod_union disjoint_compl_right, union_compl]
        _ = ∏ p ∈ univ.image (fun i : Fin 5 ↦ (e i : ℕ)), p :=
              (Finset.prod_image (f := fun x : ℕ ↦ x) (fun x _ y _ h ↦ hinj h)).symm
        _ = rad m := by rw [himg, rad]
        _ = m := rad_eq_self_of_squarefree hsf
    have hdual : ∀ A : Finset (Fin 5), A ∈ F ↔ Aᶜ ∉ F := by
      intro A
      have hdvd : (∏ i ∈ A, (e i : ℕ)) ∣ m := ⟨∏ i ∈ Aᶜ, (e i : ℕ), (hprod_m A).symm⟩
      have hpos : 0 < ∏ i ∈ A, (e i : ℕ) :=
        Finset.prod_pos fun i _ ↦ (Nat.prime_of_mem_primeFactors (e i).2).pos
      have hdiv_eq : m / (∏ i ∈ A, (e i : ℕ)) = ∏ i ∈ Aᶜ, (e i : ℕ) := by
        exact Nat.div_eq_of_eq_mul_right hpos (hprod_m A).symm
      have hnm := (no_middle_divisor hn hm hdvd).1
      rw [hdiv_eq] at hnm
      simp only [F, mem_filter, mem_univ, true_and, hnm, not_le]
    have ha3_le4 : (F.filter (fun A ↦ A.card = 3)).card ≤ 4 :=
      self_dual_order_ideal_fin5_a3_le_four hdown hdual
    have ha0 : (F.filter (fun A ↦ A.card = 0)).card = 1 := by
      have hflt : F.filter (fun A ↦ A.card = 0) = {∅} := by
        ext A
        simp only [F, mem_filter, mem_univ, true_and, mem_singleton, card_eq_zero]
        exact ⟨fun h ↦ h.2, fun h ↦ by subst h; simp [hn]⟩
      rw [hflt, card_singleton]
    have ha5 : (F.filter (fun A ↦ A.card = 5)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro A hAF hAc
      have hAu : A = univ := eq_univ_of_card A (by simpa using hAc)
      subst hAu
      have h0 : (∅ : Finset (Fin 5)) ∈ F := by simp [F, hn]
      exact (hdual ∅).mp h0 (by simpa using hAF)
    have ha1 : (F.filter (fun A ↦ A.card = 1)).card = 5 := by
      have hflt : F.filter (fun A ↦ A.card = 1) = univ.powersetCard 1 := by
        ext A
        simp only [F, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
        refine ⟨fun h ↦ h.2, fun hc ↦ ⟨?_, hc⟩⟩
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
        simpa using hrough (e i : ℕ) (e i).2
      rw [hflt]
      decide
    have ha4 : (F.filter (fun A ↦ A.card = 4)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro A hAF hAc
      have hAc1 : Aᶜ.card = 1 := by simp [card_compl, hAc]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hAc1
      have hiF : Aᶜ ∈ F := by
        rw [hi]; simpa [F] using hrough (e i : ℕ) (e i).2
      exact (hdual A).mp hAF hiF
    have ha2_add_a3 :
        (F.filter (fun A ↦ A.card = 2)).card + (F.filter (fun A ↦ A.card = 3)).card = 10 := by
      let P₂ : Finset (Finset (Fin 5)) := univ.powersetCard 2
      have hP2 : P₂.card = 10 := by decide
      have hbij : (F.filter (fun S ↦ S.card = 3)).card = (P₂.filter (fun S ↦ S ∉ F)).card := by
        refine Finset.card_bij (fun S _ ↦ Sᶜ) ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSF, hSc⟩ := mem_filter.mp hS
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [card_compl, hSc]⟩,
            (hdual S).mp hSF⟩
        · intro S₁ _ S₂ _ h
          exact compl_injective h
        · intro T hT
          obtain ⟨hTP, hTnF⟩ := mem_filter.mp hT
          have hTc : T.card = 2 := (mem_powersetCard.mp hTP).2
          refine ⟨Tᶜ, mem_filter.mpr ⟨?_, by simp [card_compl, hTc]⟩, compl_compl T⟩
          exact (hdual Tᶜ).mpr (by simpa using hTnF)
      have hflt2 : F.filter (fun S ↦ S.card = 2) = P₂.filter (fun S ↦ S ∈ F) := by
        ext S
        simp only [P₂, mem_filter, mem_powersetCard, subset_univ, true_and]
        tauto
      rw [hbij, hflt2, Finset.card_filter_add_card_filter_not, hP2]
    rw [hT, sum_neg_one_pow_card_eq_layers]
    set a₂ := (F.filter (fun A ↦ A.card = 2)).card
    set a₃ := (F.filter (fun A ↦ A.card = 3)).card
    have heval :
        ∑ j ∈ range 6, (-1 : ℤ) ^ j * ((F.filter (fun A ↦ A.card = j)).card : ℤ) =
          6 - 2 * (a₃ : ℤ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1, ha4, ha5]
      change 0 + (-1 : ℤ) ^ 0 * 1 + (-1 : ℤ) ^ 1 * 5 + (-1 : ℤ) ^ 2 * (a₂ : ℤ) +
        (-1 : ℤ) ^ 3 * (a₃ : ℤ) + (-1 : ℤ) ^ 4 * 0 + (-1 : ℤ) ^ 5 * 0 = 6 - 2 * (a₃ : ℤ)
      have ha2z : (a₂ : ℤ) + (a₃ : ℤ) = 10 := by exact_mod_cast ha2_add_a3
      linarith
    rw [heval]
    simp only [mem_insert, mem_singleton]
    omega

/-! ### 3. Exact First Positive-Defect Thresholds & Balanced Central-Binomial Family -/

private theorem prime_ge_of_gt {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    (k = 1 → 2 ≤ p) ∧ (k = 2 → 3 ≤ p) ∧ (k = 3 → 5 ≤ p) ∧
    (k = 5 → 7 ≤ p) ∧ (k = 7 → 11 ≤ p) := by
  refine ⟨fun _ ↦ hp.two_le, fun h ↦ by omega, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hne4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
    omega
  · subst h
    have hne6 : p ≠ 6 := fun h6 ↦ by subst h6; exact absurd hp (by decide)
    omega
  · subst h
    have hne8 : p ≠ 8 := fun h8 ↦ by subst h8; exact absurd hp (by decide)
    have hne9 : p ≠ 9 := fun h9 ↦ by subst h9; exact absurd hp (by decide)
    have hne10 : p ≠ 10 := fun h10 ↦ by subst h10; exact absurd hp (by decide)
    omega

private theorem prod_eq_sort_prod (S : Finset ℕ) :
    ∏ p ∈ S, p = (S.sort (· ≤ ·)).prod := by
  let l := S.sort (· ≤ ·)
  have hto : l.toFinset = S := by
    ext x; simp [l]
  have hprod := List.prod_toFinset id (S.sort_nodup (· ≤ ·))
  simpa [hto, l] using hprod

/-- Any `4` distinct primes have product at least `2 * 3 * 5 * 7 = 210`. -/
private theorem prod_ge_210_of_card_ge_four {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hc : 4 ≤ S.card) :
    210 ≤ ∏ p ∈ S, p := by
  let l := S.sort (· ≤ ·)
  have hl_len : 4 ≤ l.length := by simpa [l] using hc
  have hl_nd : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hl_sorted.and hl_nd)
    intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
  have hl_mem : ∀ x ∈ l, x.Prime := fun x hx ↦ hS x ((S.mem_sort (· ≤ ·)).mp hx)
  rw [prod_eq_sort_prod]
  change 210 ≤ l.prod
  match hl : l with
  | p₁ :: p₂ :: p₃ :: p₄ :: rest =>
    have hp1 : p₁.Prime := hl_mem p₁ (by simp)
    have hp3 : p₃.Prime := hl_mem p₃ (by simp)
    have hp4 : p₄.Prime := hl_mem p₄ (by simp)
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hl_lt).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).1 p₃ (by simp)
    have h34 : p₃ < p₄ :=
      (List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).2).1 p₄ (by simp)
    have g1 : 2 ≤ p₁ := hp1.two_le
    have g2 : 3 ≤ p₂ := by omega
    have g3 : 5 ≤ p₃ := (prime_ge_of_gt hp3 (by omega : 3 < p₃)).2.2.1 rfl
    have g4 : 7 ≤ p₄ := (prime_ge_of_gt hp4 (by omega : 5 < p₄)).2.2.2.1 rfl
    have hrest : 1 ≤ rest.prod := by
      have hpos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ (hl_mem x (by simp [hx])).one_le
      exact List.one_le_prod hpos
    simp only [List.prod_cons]
    have h4r : 7 ≤ p₄ * rest.prod := by nlinarith [g4, hrest]
    have h34r : 35 ≤ p₃ * (p₄ * rest.prod) := Nat.mul_le_mul g3 h4r
    have h234r : 105 ≤ p₂ * (p₃ * (p₄ * rest.prod)) := Nat.mul_le_mul g2 h34r
    exact Nat.mul_le_mul g1 h234r
  | [] | [_] | [_, _] | [_, _, _] => simp at hl_len

/-- Any `5` distinct primes have product at least `2 * 3 * 5 * 7 * 11 = 2310`. -/
private theorem prod_ge_2310_of_card_ge_five {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hc : 5 ≤ S.card) :
    2310 ≤ ∏ p ∈ S, p := by
  let l := S.sort (· ≤ ·)
  have hl_len : 5 ≤ l.length := by simpa [l] using hc
  have hl_nd : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hl_sorted.and hl_nd)
    intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
  have hl_mem : ∀ x ∈ l, x.Prime := fun x hx ↦ hS x ((S.mem_sort (· ≤ ·)).mp hx)
  rw [prod_eq_sort_prod]
  change 2310 ≤ l.prod
  match hl : l with
  | p₁ :: p₂ :: p₃ :: p₄ :: p₅ :: rest =>
    have hp1 : p₁.Prime := hl_mem p₁ (by simp)
    have hp3 : p₃.Prime := hl_mem p₃ (by simp)
    have hp4 : p₄.Prime := hl_mem p₄ (by simp)
    have hp5 : p₅.Prime := hl_mem p₅ (by simp)
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hl_lt).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).1 p₃ (by simp)
    have h34 : p₃ < p₄ :=
      (List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).2).1 p₄ (by simp)
    have h45 : p₄ < p₅ :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).2).2).1 p₅ (by simp)
    have g1 : 2 ≤ p₁ := hp1.two_le
    have g2 : 3 ≤ p₂ := by omega
    have g3 : 5 ≤ p₃ := (prime_ge_of_gt hp3 (by omega : 3 < p₃)).2.2.1 rfl
    have g4 : 7 ≤ p₄ := (prime_ge_of_gt hp4 (by omega : 5 < p₄)).2.2.2.1 rfl
    have g5 : 11 ≤ p₅ := (prime_ge_of_gt hp5 (by omega : 7 < p₅)).2.2.2.2 rfl
    have hrest : 1 ≤ rest.prod := by
      have hpos : ∀ x ∈ rest, 1 ≤ x := fun x hx ↦ (hl_mem x (by simp [hx])).one_le
      exact List.one_le_prod hpos
    simp only [List.prod_cons]
    have h5r : 11 ≤ p₅ * rest.prod := by nlinarith [g5, hrest]
    have h45r : 77 ≤ p₄ * (p₅ * rest.prod) := Nat.mul_le_mul g4 h5r
    have h345r : 385 ≤ p₃ * (p₄ * (p₅ * rest.prod)) := Nat.mul_le_mul g3 h45r
    have h2345r : 1155 ≤ p₂ * (p₃ * (p₄ * (p₅ * rest.prod))) := Nat.mul_le_mul g2 h345r
    exact Nat.mul_le_mul g1 h2345r
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hl_len

private theorem exists_sorted_pair_of_card_two {S : Finset ℕ} (hc : S.card = 2) :
    ∃ p q : ℕ, p < q ∧ S = {p, q} := by
  let l := S.sort (· ≤ ·)
  have hl_len : l.length = 2 := by simpa [l] using hc
  have hl_nd : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hl_sorted.and hl_nd)
    intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
  match hl : l with
  | [p, q] =>
    have hpq : p < q := (List.pairwise_cons.mp hl_lt).1 q (by simp)
    refine ⟨p, q, hpq, ?_⟩
    ext x
    rw [← S.mem_sort (· ≤ ·)]
    change x ∈ l ↔ x ∈ ({p, q} : Finset ℕ)
    simp [hl]
  | [] | [_] | _ :: _ :: _ :: _ => simp at hl_len

private theorem exists_sorted_triple_of_card_three {S : Finset ℕ} (hc : S.card = 3) :
    ∃ p₁ p₂ p₃ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧ S = {p₁, p₂, p₃} := by
  let l := S.sort (· ≤ ·)
  have hl_len : l.length = 3 := by simpa [l] using hc
  have hl_nd : l.Nodup := S.sort_nodup (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hl_lt : l.Pairwise (· < ·) := by
    refine List.Pairwise.imp_of_mem ?_ (hl_sorted.and hl_nd)
    intro a b _ _ ⟨hle, hne⟩; exact lt_of_le_of_ne hle hne
  match hl : l with
  | [p₁, p₂, p₃] =>
    have h12 : p₁ < p₂ := (List.pairwise_cons.mp hl_lt).1 p₂ (by simp)
    have h23 : p₂ < p₃ := (List.pairwise_cons.mp (List.pairwise_cons.mp hl_lt).2).1 p₃ (by simp)
    refine ⟨p₁, p₂, p₃, h12, h23, ?_⟩
    ext x
    rw [← S.mem_sort (· ≤ ·)]
    change x ∈ l ↔ x ∈ ({p₁, p₂, p₃} : Finset ℕ)
    simp [hl]
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hl_len

/-- **Exact First Positive-Defect Threshold (Squarefree Composites)**:
every squarefree composite in `I_n` for `1 ≤ n ≤ 47` has `truncMobius n m ≤ 0`, while
at `n = 48`, `m = 2310 = 2·3·5·7·11 ∈ I_{48}` attains `truncMobius 48 2310 = 2`. -/
theorem first_positive_defect_squarefree :
    (∀ n ∈ Icc 1 47, ∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n),
      Squarefree m → ¬m.Prime → truncMobius n m ≤ 0) ∧
    (2310 ∈ Ioc (48 ^ 2) (48 ^ 2 + 2 * 48) ∧ Squarefree 2310 ∧ ¬Nat.Prime 2310 ∧
      truncMobius 48 2310 = 2) := by
  constructor
  · intro n hn m hm hsf hcomp
    obtain ⟨hn1, hn47⟩ := mem_Icc.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
    have hm1 : 1 < m := by nlinarith only [hn1, hlo]
    have hm_le : m ≤ 2303 := by nlinarith only [hn47, hhi]
    have hω_le4 : m.primeFactors.card ≤ 4 := by
      by_contra! hge5
      have hrad_ge := prod_ge_2310_of_card_ge_five
        (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) hge5
      have hrad_eq : rad m = m := rad_eq_self_of_squarefree hsf
      rw [rad] at hrad_eq
      omega
    have hω_ge2 : 2 ≤ m.primeFactors.card := by
      by_contra! hlt
      have hpos : 0 < m.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm1)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : m.primeFactors.card = 1)
      have hp' := Nat.prime_of_mem_primeFactors (by rw [hp]; exact mem_singleton_self p)
      have hrad : rad m = p := by simp [rad, hp]
      rw [rad_eq_self_of_squarefree hsf] at hrad
      exact hcomp (hrad ▸ hp')
    have hcases : m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 ∨ m.primeFactors.card = 4 := by
      omega
    rcases hcases with h2 | h3 | h4
    · rw [truncMobius_squarefree_even_omega_eq_zero hn1 hm hsf (by rw [h2]; decide)]
    · obtain ⟨p₁, p₂, p₃, h12, h23, hpf⟩ := exists_sorted_triple_of_card_three h3
      rw [truncMobius_omega_three_squarefree hn1 hm hsf h12 h23 hpf]
      split_ifs <;> omega
    · rw [truncMobius_squarefree_even_omega_eq_zero hn1 hm hsf (by rw [h4]; decide)]
  · have hS : ∀ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p.Prime := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hprod : ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p = 2310 := by decide
    refine ⟨by norm_num [mem_Ioc], hprod ▸ squarefree_prod_primes hS, by norm_num, ?_⟩
    rw [← hprod, truncMobius_prod_primes 48 hS]
    decide +kernel

/-- **Exact First Positive-Defect Threshold (All Composites)**:
every composite in `I_n` for `1 ≤ n ≤ 14` has `truncMobius n m ≤ 0`, while
at `n = 15`, `m = 240 = 2⁴·3·5 ∈ I_{15}` attains `truncMobius 15 240 = 1`. -/
theorem first_positive_defect_all :
    (∀ n ∈ Icc 1 14, ∀ m ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n),
      ¬m.Prime → truncMobius n m ≤ 0) ∧
    (240 ∈ Ioc (15 ^ 2) (15 ^ 2 + 2 * 15) ∧ ¬Nat.Prime 240 ∧
      truncMobius 15 240 = 1) := by
  constructor
  · intro n hn m hm hcomp
    obtain ⟨hn1, hn14⟩ := mem_Icc.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hm
    by_cases hsf : Squarefree m
    · exact first_positive_defect_squarefree.1 n (mem_Icc.mpr ⟨hn1, by omega⟩) m hm hsf hcomp
    · have hm0 : 0 < m := by nlinarith only [hn1, hlo]
      have hm1 : 1 < m := by nlinarith only [hn1, hlo]
      have hm_le : m ≤ 224 := by nlinarith only [hn14, hhi]
      have hω_le3 : m.primeFactors.card ≤ 3 := by
        by_contra! hge4
        have hrad_ge := prod_ge_210_of_card_ge_four
          (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) hge4
        have hd := rad_dvd m
        have hq_ne1 : m / rad m ≠ 1 := by
          intro h1
          have heq : rad m = m := by simpa [h1] using Nat.mul_div_cancel' hd
          exact hsf (heq ▸ squarefree_rad m)
        have hq_pos : 0 < m / rad m :=
          Nat.div_pos (Nat.le_of_dvd hm0 hd)
            (prod_primes_pos fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
        have hq_ge2 : 2 ≤ m / rad m := by omega
        have hmul := Nat.mul_le_mul_right (rad m) hq_ge2
        rw [Nat.div_mul_cancel hd, rad] at hmul
        omega
      have hω_pos : 0 < m.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm1)
      have hcases :
          m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 := by
        omega
      rcases hcases with h1 | h2 | h3
      · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; exact mem_singleton_self p)
        have hpow : m = p ^ (m.factorization p) := by
          have h := Nat.prod_factorization_pow_eq_self hm0.ne'
          rw [Finsupp.prod, Nat.support_factorization, hp, prod_singleton] at h
          exact h.symm
        have hk2 : 2 ≤ m.factorization p := by
          by_contra! hlt
          have hne0 : m.factorization p ≠ 0 := by
            rw [← Finsupp.mem_support_iff, Nat.support_factorization, hp]
            exact mem_singleton_self p
          have h1' : m.factorization p = 1 := by omega
          rw [h1', pow_one] at hpow
          exact hcomp (hpow ▸ hp')
        rw [hpow] at hm ⊢
        rw [truncMobius_prime_power_eq_zero hn1 hp' hk2 hm]
      · obtain ⟨p, q, hpq, hpf⟩ := exists_sorted_pair_of_card_two h2
        rw [(truncMobius_omega_two hn1 hm hpq hpf).2 hsf]
        split_ifs <;> omega
      · obtain ⟨p₁, p₂, p₃, h12, h23, hpf⟩ := exists_sorted_triple_of_card_three h3
        have hp1 : p₁.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
        have hp3 : p₃.Prime := Nat.prime_of_mem_primeFactors (by rw [hpf]; simp)
        have g1 : 2 ≤ p₁ := hp1.two_le
        have g2 : 3 ≤ p₂ := by omega
        have g3 : 5 ≤ p₃ := (prime_ge_of_gt hp3 (by omega : 3 < p₃)).2.2.1 rfl
        have hcl := truncMobius_omega_three_nonsquarefree hn1 hm hsf h12 h23 hpf
        have hne1 : truncMobius n m ≠ 1 := by
          intro h1'
          have h23le := (hcl.2.mp h1').1
          nlinarith only [g2, g3, h23le, hn14]
        have hmem := hcl.1
        simp only [mem_insert, mem_singleton] at hmem
        omega
  · refine ⟨by norm_num [mem_Ioc], by norm_num, ?_⟩
    have hpf240 : (240 : ℕ).primeFactors = {2, 3, 5} := by
      have h240 : (240 : ℕ) = 2 ^ 4 * (3 * 5) := by norm_num
      rw [h240, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow 2 (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      ext x; simp; tauto
    have hrad : rad 240 = ∏ p ∈ ({2, 3, 5} : Finset ℕ), p := by
      rw [rad, hpf240]
    have hS : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p.Prime := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    rw [truncMobius_eq_rad 15 (by decide : (240 : ℕ) ≠ 0), hrad, truncMobius_prod_primes 15 hS]
    decide +kernel

/-- Pascal's alternating binomial sum identity:
`∑_{j=0}^{k} (-1)^j C(N, j) = (-1)^k C(N - 1, k)` for `N ≥ 1`. -/
theorem alternating_choose_sum {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (Nat.choose N j : ℤ) =
      (-1 : ℤ) ^ k * (Nat.choose (N - 1) k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hN' : N = (N - 1) + 1 := by omega
    have hpascal : Nat.choose N (k + 1) = Nat.choose (N - 1) k + Nat.choose (N - 1) (k + 1) := by
      conv_lhs => rw [hN']
      rw [Nat.choose_succ_succ]
    rw [hpascal]
    push_cast
    ring

/-- **Balanced Central-Binomial Theorem**: for any odd `ω = 2k + 1` and squarefree product
`m = ∏_{p ∈ S} p` such that every product of `≤ k` primes is `≤ n` and every product of
`≥ k + 1` primes is `> n`, `truncMobius n m = (-1)^k * C(2k, k)`. -/
theorem truncMobius_balanced_central_binomial {n k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : S.card = 2 * k + 1)
    (hlo : ∀ T ⊆ S, T.card ≤ k → ∏ p ∈ T, p ≤ n)
    (hhi : ∀ T ⊆ S, k + 1 ≤ T.card → n < ∏ p ∈ T, p) :
    truncMobius n (∏ p ∈ S, p) = (-1 : ℤ) ^ k * (Nat.choose (2 * k) k : ℤ) := by
  rw [truncMobius_prod_primes n hS]
  have hflt : S.powerset.filter (fun T ↦ ∏ p ∈ T, p ≤ n) =
      S.powerset.filter (fun T ↦ T.card ≤ k) := by
    ext T
    simp only [mem_filter, mem_powerset]
    refine and_congr_right fun hTS ↦ ⟨fun hle ↦ ?_, fun hk ↦ hlo T hTS hk⟩
    by_contra! hgt
    exact (hhi T hTS hgt).not_ge hle
  rw [hflt]
  have hpart :
      ∑ T ∈ S.powerset with T.card ≤ k, (-1 : ℤ) ^ T.card =
        ∑ j ∈ range (k + 1), ∑ T ∈ S.powersetCard j, (-1 : ℤ) ^ T.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (k + 1))]
    · refine sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      refine sum_congr ?_ (fun _ _ ↦ rfl)
      ext T
      simp only [mem_filter, mem_powerset, mem_powersetCard]
      exact ⟨fun ⟨⟨hTS, _⟩, hTc⟩ ↦ ⟨hTS, hTc⟩, fun ⟨hTS, hTc⟩ ↦ ⟨⟨hTS, hTc ▸ hj'⟩, hTc⟩⟩
    · intro T hT
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2)
  rw [hpart]
  have heval :
      ∑ j ∈ range (k + 1), ∑ T ∈ S.powersetCard j, (-1 : ℤ) ^ T.card =
        ∑ j ∈ range (k + 1), (-1 : ℤ) ^ j * (Nat.choose (2 * k + 1) j : ℤ) := by
    refine sum_congr rfl fun j _ ↦ ?_
    calc
      ∑ T ∈ S.powersetCard j, (-1 : ℤ) ^ T.card
          = ∑ _T ∈ S.powersetCard j, (-1 : ℤ) ^ j :=
        sum_congr rfl fun T hT ↦ by rw [(mem_powersetCard.mp hT).2]
      _ = (-1 : ℤ) ^ j * ((S.powersetCard j).card : ℤ) := by simp [mul_comm]
      _ = (-1 : ℤ) ^ j * (Nat.choose (2 * k + 1) j : ℤ) := by
        rw [Finset.card_powersetCard, hcard]
  rw [heval]
  simpa using alternating_choose_sum (N := 2 * k + 1) (by omega) k

/-- Balanced `ω = 5` extremal witness: `51051 = 3·7·11·13·17 ∈ I_{225}` achieves
`truncMobius 225 51051 = +6 = C(4, 2)`. -/
theorem witness_balanced_omega5 :
    51051 ∈ Ioc (225 ^ 2) (225 ^ 2 + 2 * 225) ∧
    Squarefree 51051 ∧
    (51051 : ℕ).primeFactors = {3, 7, 11, 13, 17} ∧
    truncMobius 225 51051 = 6 := by
  let S : Finset ℕ := {3, 7, 11, 13, 17}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 51051 := by decide
  have hcard : S.card = 2 * 2 + 1 := by decide
  have hlo : ∀ T ∈ S.powerset, T.card ≤ 2 → ∏ p ∈ T, p ≤ 225 := by decide +kernel
  have hhi : ∀ T ∈ S.powerset, 3 ≤ T.card → 225 < ∏ p ∈ T, p := by decide +kernel
  refine ⟨by norm_num [mem_Ioc], hprod ▸ squarefree_prod_primes hS,
    hprod ▸ primeFactors_prod_primes hS, ?_⟩
  rw [← hprod, truncMobius_balanced_central_binomial hS hcard
    (fun T hTS hT ↦ hlo T (mem_powerset.mpr hTS) hT)
    (fun T hTS hT ↦ hhi T (mem_powerset.mpr hTS) hT)]
  decide

/-- Balanced `ω = 7` extremal witness: `215656441 = 7·11·13·17·19·23·29 ∈ I_{14685}` achieves
`truncMobius 14685 215656441 = -20 = -C(6, 3)`. -/
theorem witness_balanced_omega7 :
    215656441 ∈ Ioc (14685 ^ 2) (14685 ^ 2 + 2 * 14685) ∧
    Squarefree 215656441 ∧
    (215656441 : ℕ).primeFactors = {7, 11, 13, 17, 19, 23, 29} ∧
    truncMobius 14685 215656441 = -20 := by
  let S : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hprod : ∏ p ∈ S, p = 215656441 := by decide
  have hcard : S.card = 2 * 3 + 1 := by decide
  have hlo : ∀ T ∈ S.powerset, T.card ≤ 3 → ∏ p ∈ T, p ≤ 14685 := by decide +kernel
  have hhi : ∀ T ∈ S.powerset, 4 ≤ T.card → 14685 < ∏ p ∈ T, p := by decide +kernel
  refine ⟨by norm_num [mem_Ioc], hprod ▸ squarefree_prod_primes hS,
    hprod ▸ primeFactors_prod_primes hS, ?_⟩
  rw [← hprod, truncMobius_balanced_central_binomial hS hcard
    (fun T hTS hT ↦ hlo T (mem_powerset.mpr hTS) hT)
    (fun T hTS hT ↦ hhi T (mem_powerset.mpr hTS) hT)]
  decide

/-- Skewed positive `ω = 7` witness: `160479200167 = 11·13·17·19·23·29·5209 ∈ I_{400598}`
achieves `truncMobius 400598 160479200167 = +10` by constructive interference (`+5 + 5`)
of two subcube cuts induced by the heavy prime `5209`. -/
theorem witness_skewed_omega7 :
    160479200167 ∈ Ioc (400598 ^ 2) (400598 ^ 2 + 2 * 400598) ∧
    Squarefree 160479200167 ∧
    (160479200167 : ℕ).primeFactors = {11, 13, 17, 19, 23, 29, 5209} ∧
    truncMobius 400598 160479200167 = 10 := by
  let S' : Finset ℕ := {11, 13, 17, 19, 23, 29}
  let S : Finset ℕ := insert 5209 S'
  have hSeq : S = {11, 13, 17, 19, 23, 29, 5209} := by
    ext x; simp only [S, S', mem_insert, mem_singleton]; tauto
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    simp only [S, S', mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hnot : 5209 ∉ S' := by decide
  have hprodS' : ∏ p ∈ S', p = 30808063 := by decide
  have hprod : ∏ p ∈ S, p = 160479200167 := by
    rw [prod_insert hnot, hprodS']
    norm_num
  have hS'_card : S'.card = 6 := by decide
  have hS'_bounds : ∀ p ∈ S', 11 ≤ p ∧ p ≤ 29 := by
    intro p hp
    simp only [S', mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hsum_le : ∀ r : ℕ, r ≤ 6 →
      ∑ T ∈ S'.powerset with T.card ≤ r, (-1 : ℤ) ^ T.card =
        (-1 : ℤ) ^ r * (Nat.choose 5 r : ℤ) := by
    intro r hr
    have hpart :
        ∑ T ∈ S'.powerset with T.card ≤ r, (-1 : ℤ) ^ T.card =
          ∑ j ∈ range (r + 1), ∑ T ∈ S'.powersetCard j, (-1 : ℤ) ^ T.card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (r + 1))]
      · refine sum_congr rfl fun j hj ↦ ?_
        have hj' : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
        refine sum_congr ?_ (fun _ _ ↦ rfl)
        ext T
        simp only [mem_filter, mem_powerset, mem_powersetCard]
        exact ⟨fun ⟨⟨hTS, _⟩, hTc⟩ ↦ ⟨hTS, hTc⟩, fun ⟨hTS, hTc⟩ ↦ ⟨⟨hTS, hTc ▸ hj'⟩, hTc⟩⟩
      · intro T hT
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hT).2)
    rw [hpart]
    have heval :
        ∑ j ∈ range (r + 1), ∑ T ∈ S'.powersetCard j, (-1 : ℤ) ^ T.card =
          ∑ j ∈ range (r + 1), (-1 : ℤ) ^ j * (Nat.choose 6 j : ℤ) := by
      refine sum_congr rfl fun j _ ↦ ?_
      calc
        ∑ T ∈ S'.powersetCard j, (-1 : ℤ) ^ T.card
            = ∑ _T ∈ S'.powersetCard j, (-1 : ℤ) ^ j :=
          sum_congr rfl fun T hT ↦ by rw [(mem_powersetCard.mp hT).2]
        _ = (-1 : ℤ) ^ j * ((S'.powersetCard j).card : ℤ) := by simp [mul_comm]
        _ = (-1 : ℤ) ^ j * (Nat.choose 6 j : ℤ) := by
          rw [Finset.card_powersetCard, hS'_card]
    rw [heval]
    simpa using alternating_choose_sum (N := 6) (by omega) r
  have hcut1 : ∀ T ∈ S'.powerset, (∏ p ∈ T, p ≤ 400598 ↔ T.card ≤ 4) := by
    intro T hT
    have hTS : T ⊆ S' := mem_powerset.mp hT
    have hsplit : (∏ p ∈ T, p) * (∏ p ∈ S' \ T, p) = 30808063 := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hTS, hprodS']
    have hcard_compl : T.card + (S' \ T).card = 6 := by
      rw [card_sdiff_of_subset hTS, hS'_card]
      have := card_le_card hTS
      omega
    constructor
    · intro hle
      by_contra! hge5
      have hcle1 : (S' \ T).card ≤ 1 := by omega
      have hpc : ∏ p ∈ S' \ T, p ≤ 29 ^ (S' \ T).card := by
        calc
          ∏ p ∈ S' \ T, p ≤ ∏ _p ∈ S' \ T, 29 :=
            Finset.prod_le_prod fun p hp ↦ (hS'_bounds p (mem_sdiff.mp hp).1).2
          _ = 29 ^ (S' \ T).card := by simp
      have hpc29 : ∏ p ∈ S' \ T, p ≤ 29 :=
        hpc.trans (by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcle1 with h | h <;> simp [h])
      have hmul := Nat.mul_le_mul hle hpc29
      rw [hsplit] at hmul
      omega
    · intro hle4
      have hcge2 : 2 ≤ (S' \ T).card := by omega
      have hpc : 11 ^ (S' \ T).card ≤ ∏ p ∈ S' \ T, p := by
        calc
          11 ^ (S' \ T).card = ∏ _p ∈ S' \ T, 11 := by simp
          _ ≤ ∏ p ∈ S' \ T, p :=
            Finset.prod_le_prod fun p hp ↦ (hS'_bounds p (mem_sdiff.mp hp).1).1
      have hpc121 : 121 ≤ ∏ p ∈ S' \ T, p :=
        ((show 121 = 11 ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hcge2)).trans hpc
      have hmul : (∏ p ∈ T, p) * 121 ≤ 30808063 :=
        (Nat.mul_le_mul_left _ hpc121).trans hsplit.le
      omega
  have hcut2 : ∀ T ∈ S'.powerset, (5209 * ∏ p ∈ T, p ≤ 400598 ↔ T.card ≤ 1) := by
    intro T hT
    have hTS : T ⊆ S' := mem_powerset.mp hT
    constructor
    · intro hle
      by_contra! hge2
      have hpc : 11 ^ T.card ≤ ∏ p ∈ T, p := by
        calc
          11 ^ T.card = ∏ _p ∈ T, 11 := by simp
          _ ≤ ∏ p ∈ T, p :=
            Finset.prod_le_prod fun p hp ↦ (hS'_bounds p (hTS hp)).1
      have hpc121 : 121 ≤ ∏ p ∈ T, p :=
        ((show 121 = 11 ^ 2 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hge2)).trans hpc
      have hmul : 5209 * 121 ≤ 400598 := (Nat.mul_le_mul_left 5209 hpc121).trans hle
      omega
    · intro hle1
      have hpc : ∏ p ∈ T, p ≤ 29 ^ T.card := by
        calc
          ∏ p ∈ T, p ≤ ∏ _p ∈ T, 29 :=
            Finset.prod_le_prod fun p hp ↦ (hS'_bounds p (hTS hp)).2
          _ = 29 ^ T.card := by simp
      have hpc29 : ∏ p ∈ T, p ≤ 29 :=
        hpc.trans (by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h | h <;> simp [h])
      have hmul := Nat.mul_le_mul_left 5209 hpc29
      omega
  refine ⟨by norm_num [mem_Ioc], hprod ▸ squarefree_prod_primes hS,
    hSeq ▸ (hprod ▸ primeFactors_prod_primes hS), ?_⟩
  rw [← hprod, truncMobius_prod_primes 400598 hS, sum_filter, sum_powerset_insert hnot]
  have hpart1 :
      (∑ T ∈ S'.powerset, if ∏ p ∈ T, p ≤ 400598 then (-1 : ℤ) ^ T.card else 0) = 5 := by
    rw [← sum_filter]
    have hflt : S'.powerset.filter (fun T ↦ ∏ p ∈ T, p ≤ 400598) =
        S'.powerset.filter (fun T ↦ T.card ≤ 4) := by
      ext T
      simp only [mem_filter]
      exact and_congr_right fun hT ↦ hcut1 T hT
    rw [hflt, hsum_le 4 (by omega)]
    decide
  have hpart2 :
      (∑ T ∈ S'.powerset,
        if ∏ p ∈ insert 5209 T, p ≤ 400598 then (-1 : ℤ) ^ (insert 5209 T).card else 0) = 5 := by
    have hcongr :
        (∑ T ∈ S'.powerset,
          if ∏ p ∈ insert 5209 T, p ≤ 400598 then (-1 : ℤ) ^ (insert 5209 T).card else 0) =
        -(∑ T ∈ S'.powerset with T.card ≤ 1, (-1 : ℤ) ^ T.card) := by
      rw [sum_filter, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun T hT ↦ ?_
      have h5209 : 5209 ∉ T := fun h ↦ hnot (mem_powerset.mp hT h)
      rw [prod_insert h5209, card_insert_of_notMem h5209, pow_succ]
      by_cases hc : T.card ≤ 1
      · have hle := (hcut2 T hT).mpr hc
        simp [hc, hle]
      · have hgt : ¬5209 * ∏ p ∈ T, p ≤ 400598 := fun h ↦ hc ((hcut2 T hT).mp h)
        simp [hc, hgt]
    rw [hcongr, hsum_le 1 (by omega)]
    decide
  rw [hpart1, hpart2]
  norm_num

end LegendreConjecture.TruncatedMobiusDuality
