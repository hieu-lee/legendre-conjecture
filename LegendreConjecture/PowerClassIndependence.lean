module

public import LegendreConjecture.HyperbolaForest
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Power classes and valuation obstructions in open Legendre intervals -/

@[expose] public section

namespace LegendreConjecture.PowerClassIndependence

open Finset HyperbolaForest

/-- The integers strictly between consecutive squares. -/
def interval (n : ℕ) : Finset ℕ := Ioc (n ^ 2) (n ^ 2 + 2 * n)

private lemma mem_interval {n m : ℕ} : m ∈ interval n ↔ n ^ 2 < m ∧ m < (n + 1) ^ 2 := by
  rw [interval, Finset.mem_Ioc, show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
  omega

private lemma product_form {m₁ m₂ r : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr : r ≠ 0)
    (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ r = m₂ * u ^ r) :
    ∃ d a b : ℕ, 0 < d ∧ 0 < a ∧ 0 < b ∧ m₁ = d * a ^ r ∧ m₂ = d * b ^ r := by
  obtain ⟨u, v, hu, he⟩ := h
  have hv : 0 < v := by
    by_contra! h
    have hz : v = 0 := by omega
    rw [hz, zero_pow hr, mul_zero] at he
    exact (Nat.ne_of_gt (Nat.mul_pos hm₂ (pow_pos hu _))) he.symm
  let g := u.gcd v
  let a := u / g
  let b := v / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have ha : a * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u v)
  have hb : b * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right u v)
  have ha' : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at ha
    exact hu.ne' ha.symm
  have hb' : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul] at hb
    exact hv.ne' hb.symm
  rw [← ha, ← hb, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at he
  have he' := (mul_right_cancel₀ (pow_ne_zero r hg.ne') he)
  have hc : (a ^ r).Coprime (b ^ r) := (Nat.coprime_div_gcd_div_gcd hg).pow r r
  obtain ⟨d, hd⟩ := hc.dvd_of_dvd_mul_right
    (show a ^ r ∣ m₁ * b ^ r by rw [he']; exact dvd_mul_left _ _)
  have hd' : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this] at hd
    omega
  refine ⟨d, a, b, hd', ha', hb', by simpa [mul_comm] using hd, ?_⟩
  rw [hd, mul_comm (a ^ r) d, mul_assoc, mul_comm (a ^ r) (b ^ r), ← mul_assoc] at he'
  exact (mul_right_cancel₀ (pow_ne_zero r ha'.ne') he').symm

private lemma next_power_bound {a : ℕ} (ha : 0 < a) (k : ℕ) :
    a ^ (k + 2) + (k + 2) * a ^ (k + 1) + (k + 1) ≤ (a + 1) ^ (k + 2) := by
  induction k with
  | zero => simp only [zero_add, pow_one]; nlinarith
  | succ k ih =>
    change a ^ (k + 2 + 1) + (k + 2 + 1) * a ^ (k + 2) + (k + 2) ≤
      (a + 1) ^ (k + 2 + 1)
    rw [pow_succ (a + 1), pow_succ a (k + 2)]
    have h := Nat.mul_le_mul_right (a + 1) ih
    rw [pow_succ a (k + 1)] at h ⊢
    have ht : k + 2 ≤ (k + 1) * (a + 1) := by nlinarith
    nlinarith only [h, ht, Nat.zero_le ((k + 2) * a ^ (k + 1))]

private lemma ordered_product_form {m₁ m₂ r : ℕ} (hm₁ : 0 < m₁) (hlt : m₁ < m₂)
    (hr : 2 ≤ r) (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ r = m₂ * u ^ r) :
    ∃ d a b : ℕ, 0 < d ∧ 0 < a ∧ a < b ∧ m₁ = d * a ^ r ∧ m₂ = d * b ^ r := by
  obtain ⟨d, a, b, hd, ha, _, rfl, rfl⟩ :=
    product_form hm₁ (hm₁.trans hlt) (by omega) h
  refine ⟨d, a, b, hd, ha, lt_of_not_ge (fun hba => ?_), rfl, rfl⟩
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hba r))

private lemma span_bound {n Δ m₁ m₂ r : ℕ} (hr : 2 ≤ r)
    (h₁ : n ^ 2 < m₁) (h₂ : m₁ < m₂) (h₃ : m₂ ≤ n ^ 2 + Δ)
    (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ r = m₂ * u ^ r) :
    ∃ d a : ℕ, 0 < d ∧ 0 < a ∧ m₁ = d * a ^ r ∧
      1 + r * (d * a ^ (r - 1)) + d * (r - 1) ≤ Δ := by
  obtain ⟨d, a, b, hd, ha, hab, rfl, rfl⟩ :=
    ordered_product_form (by omega) h₂ hr h
  refine ⟨d, a, hd, ha, rfl, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hstep := (next_power_bound ha k).trans (Nat.pow_le_pow_left (show a + 1 ≤ b from hab) _)
  rw [show 2 + k = k + 2 by omega] at h₁ h₃ ⊢
  rw [show k + 2 - 1 = k + 1 by omega]
  have hmul := Nat.mul_le_mul_left d hstep
  simp only [Nat.mul_add] at hmul
  linarith only [h₁, h₃, hmul]

/-- Every positive rational power class of exponent at least two meets the interval at most once. -/
theorem legendre_power_class_injective {n r m₁ m₂ : ℕ} (hr : 2 ≤ r)
    (h₁ : m₁ ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (h₂ : m₂ ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ r = m₂ * u ^ r) : m₁ = m₂ := by
  have impossible : ∀ x ∈ interval n, ∀ y ∈ interval n, x < y →
      (∃ u v : ℕ, 0 < u ∧ x * v ^ r = y * u ^ r) → False := by
    intro x hx y hy hxy he
    have hx' := (Finset.mem_Ioc.mp hx).1
    obtain ⟨d, a, hd, ha, rfl, hg⟩ :=
      span_bound hr hx' hxy (Finset.mem_Ioc.mp hy).2 he
    have hpow := Nat.pow_le_pow_right ha (show r ≤ (r - 1) * 2 by omega)
    rw [pow_mul] at hpow
    have hd' : d ≤ d ^ 2 := by nlinarith
    have hs := Nat.mul_le_mul hd' hpow
    rw [← mul_pow] at hs
    have hlt : n < d * a ^ (r - 1) := by
      by_contra! hle
      exact (not_le_of_gt hx') (hs.trans (Nat.pow_le_pow_left hle 2))
    have := Nat.mul_le_mul_right (d * a ^ (r - 1)) hr
    omega
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · exact (impossible m₁ h₁ m₂ h₂ hlt h).elim
  · exact heq
  · obtain ⟨u, v, hu, he⟩ := h
    have hv : 0 < v := by
      by_contra! hc
      have : v = 0 := by omega
      rw [this, zero_pow (show r ≠ 0 by omega), mul_zero] at he
      have hm₂ := (Finset.mem_Ioc.mp h₂).1
      exact (Nat.ne_of_gt (Nat.mul_pos (by omega) (pow_pos hu _))) he.symm
    exact (impossible m₂ h₂ m₁ h₁ hgt ⟨v, u, hv, he.symm⟩).elim

/-- A squarefree core and its square cofactor. -/
noncomputable def squarefreeCore (m : ℕ) : ℕ := (exists_sq_mul_squarefree m).choose_spec.choose

private lemma core_spec (m : ℕ) :
    ∃ a : ℕ, a ^ 2 * squarefreeCore m = m ∧ Squarefree (squarefreeCore m) :=
  ⟨_, (exists_sq_mul_squarefree m).choose_spec.choose_spec⟩

/-- The squarefree core is injective, and distinct interval elements have nonsquare product. -/
theorem legendre_squarefree_part_injective (n : ℕ) :
    Set.InjOn squarefreeCore (↑(interval n) : Set ℕ) ∧
      ∀ a ∈ interval n, ∀ b ∈ interval n, a ≠ b → ¬ IsSquare (a * b) := by
  constructor
  · intro m hm m' hm' hc
    obtain ⟨a, ha, _⟩ := core_spec m
    obtain ⟨b, hb, _⟩ := core_spec m'
    have hm₀ := (mem_interval.mp hm).1
    have ha₀ : 0 < a := by
      by_contra! h
      have : a = 0 := by omega
      simp [this] at ha
      omega
    apply legendre_power_class_injective (by decide : 2 ≤ 2) hm hm'
    exact ⟨a, b, ha₀, by rw [← ha, ← hb, hc]; ring⟩
  · intro a ha b hb hne ⟨w, hw⟩
    have ha₀ := (mem_interval.mp ha).1
    apply hne (legendre_power_class_injective (by decide : 2 ≤ 2) ha hb ?_)
    exact ⟨a, w, by omega, by rw [pow_two w, ← hw]; ring⟩

/-- The exact universal square-class lower bound for a span above the lower square. -/
theorem span_transition_square_lower {n Δ m₁ m₂ : ℕ} (_hn : 1 ≤ n)
    (h₁ : n ^ 2 < m₁) (h₂ : m₁ < m₂) (h₃ : m₂ ≤ n ^ 2 + Δ)
    (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ 2 = m₂ * u ^ 2) :
    4 ≤ Δ ∧ 8 * n ^ 2 + 8 ≤ (Δ - 3) ^ 2 := by
  obtain ⟨d, a, b, hd, ha, hab, rfl, rfl⟩ :=
    ordered_product_form (by omega) h₂ (by decide : 2 ≤ 2) h
  have hb := Nat.pow_le_pow_left (show a + 1 ≤ b from hab) 2
  have hm := Nat.mul_le_mul_left d hb
  by_cases hd1 : d = 1
  · subst d
    simp only [one_mul] at h₁ h₃ hm
    have hna : n + 1 ≤ a := by
      by_contra! hn
      exact (not_le_of_gt h₁) (Nat.pow_le_pow_left (by omega) 2)
    have hnb := Nat.pow_le_pow_left (show n + 2 ≤ a + 1 by omega) 2
    have hg : 4 * n + 4 ≤ Δ := by nlinarith
    have hsq := Nat.pow_le_pow_left (show 4 * n + 1 ≤ Δ - 3 by omega) 2
    exact ⟨by omega, by nlinarith⟩
  · have hd2 : 2 ≤ d := by omega
    have hgap : 1 + 2 * (d * a) + d ≤ Δ := by
      have : d * (a + 1) ^ 2 = d * a ^ 2 + 2 * (d * a) + d := by ring
      omega
    have hsq := Nat.pow_le_pow_left (show 2 * (d * a) ≤ Δ - 3 by omega) 2
    have hmul := Nat.mul_le_mul_right (d * a ^ 2) hd2
    have hrewrite : (2 * (d * a)) ^ 2 = 4 * (d * (d * a ^ 2)) := by ring
    rw [hrewrite] at hsq
    exact ⟨by have := Nat.mul_pos hd ha; omega, by omega⟩

/-- The positive solutions produced by the Pell recurrence. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => let (n, u) := pellPair j; (3 * n + 4 * u, 2 * n + 3 * u)

private lemma pell_invariant (j : ℕ) :
    0 < (pellPair j).1 ∧ 0 < (pellPair j).2 ∧
      2 * (pellPair j).2 ^ 2 = (pellPair j).1 ^ 2 + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rcases hp : pellPair j with ⟨n, u⟩
    simp only [pellPair, hp] at ih ⊢
    exact ⟨by omega, by omega, by nlinarith only [ih.2.2]⟩

/-- The Pell recurrence attains the universal square-class lower bound. -/
theorem span_transition_square_pell_sharp (j : ℕ) :
    let (n, u) := pellPair j
    let m₁ := 2 * u ^ 2
    let m₂ := 2 * (u + 1) ^ 2
    let Δ := 4 * u + 3
    n ^ 2 < m₁ ∧ m₁ < m₂ ∧ m₂ = n ^ 2 + Δ ∧
      m₁ * (u + 1) ^ 2 = m₂ * u ^ 2 ∧ (Δ - 3) ^ 2 = 8 * n ^ 2 + 8 := by
  have h := pell_invariant j
  rcases hp : pellPair j with ⟨n, u⟩
  simp only [hp] at h
  dsimp
  rw [show 4 * u + 3 - 3 = 4 * u by omega]
  exact ⟨by omega, by nlinarith, by nlinarith only [h.2.2], by ring,
    by nlinarith only [h.2.2]⟩

/-- Higher power classes require the stated larger span. -/
theorem span_transition_rth_lower {n Δ m₁ m₂ r : ℕ} (_hn : 1 ≤ n) (hr : 3 ≤ r)
    (h₁ : n ^ 2 < m₁) (h₂ : m₁ < m₂) (h₃ : m₂ ≤ n ^ 2 + Δ)
    (h : ∃ u v : ℕ, 0 < u ∧ m₁ * v ^ r = m₂ * u ^ r) :
    r ^ r * (n ^ 2 + 1) ^ (r - 1) ≤ (Δ - 2) ^ r := by
  obtain ⟨d, a, hd, _, rfl, hg⟩ := span_bound (by omega) h₁ h₂ h₃ h
  have hmul : 2 ≤ d * (r - 1) := (by omega : 2 ≤ r - 1).trans (Nat.le_mul_of_pos_left _ hd)
  have hp := Nat.pow_le_pow_left (show r * (d * a ^ (r - 1)) ≤ Δ - 2 by omega) r
  rw [mul_pow, mul_pow, ← pow_mul, mul_comm (r - 1) r, pow_mul] at hp
  have hd' := Nat.pow_le_pow_right hd (show r - 1 ≤ r by omega)
  calc
    r ^ r * (n ^ 2 + 1) ^ (r - 1) ≤ r ^ r * (d * a ^ r) ^ (r - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁ _)
    _ ≤ (Δ - 2) ^ r := by
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd')).trans hp

/-- The two endpoints collide in the closed interval. -/
theorem closed_interval_square_collision {n : ℕ} (hn : 1 ≤ n) :
    (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) ∧
    ∃ u v : ℕ, 0 < u ∧ n ^ 2 * v ^ 2 = (n + 1) ^ 2 * u ^ 2 := by
  exact ⟨by ring, n, n + 1, hn, mul_comm _ _⟩

/-- Two distinct interval elements cannot multiply to an even power. -/
theorem two_term_even_power_impossible {n s a b : ℕ} (ha : a ∈ interval n)
    (hb : b ∈ interval n) (hne : a ≠ b) : ¬ ∃ w : ℕ, a * b = w ^ (2 * s) := by
  rintro ⟨w, hw⟩
  apply (legendre_squarefree_part_injective n).2 a ha b hb hne
  exact ⟨w ^ s, by rw [hw, mul_comm 2 s, pow_mul, pow_two]⟩

/-- Explicit cubic and quintic products of distinct interval elements. -/
theorem two_term_odd_power_witnesses :
    450 ∈ interval 21 ∧ 480 ∈ interval 21 ∧ 450 < (480 : ℕ) ∧ 450 * 480 = (60 : ℕ) ^ 3 ∧
    486 ∈ interval 22 ∧ 512 ∈ interval 22 ∧ 486 < (512 : ℕ) ∧ 486 * 512 = (12 : ℕ) ^ 5 := by
  decide

/-- A linear family of three distinct interval elements whose product is a square. -/
theorem three_term_square_linear_family (t : ℕ) :
    let n := 30 * t + 7
    let a := 25 * (4 * t + 1) * (9 * t + 2)
    let b := 4 * (9 * t + 2) * (25 * t + 7)
    let c := 9 * (25 * t + 7) * (4 * t + 1)
    n ^ 2 < a ∧ a < b ∧ b < c ∧ c < (n + 1) ^ 2 ∧
      a * b * c = (30 * (4 * t + 1) * (9 * t + 2) * (25 * t + 7)) ^ 2 := by
  dsimp
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by ring⟩

/-- The primes and semiprimes in the interval. -/
noncomputable def P2_set (n : ℕ) : Finset ℕ := by
  classical
  exact (interval n).filter (InP2 n)

/-- The interval elements with every prime divisor strictly above the two-thirds threshold. -/
noncomputable def roughTwoThirdsSet (n : ℕ) : Finset ℕ := by
  classical
  exact (interval n).filter (InRoughTwoThirds n)

/-- Independence for the matrix of prime valuations modulo an integer. -/
def ValuationIndependent (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ e : ℕ → ℤ, (∀ p : ℕ, p.Prime → (r : ℤ) ∣ ∑ m ∈ S, e m * (m.factorization p : ℤ)) →
    ∀ m ∈ S, (r : ℤ) ∣ e m

private lemma primeVal {p q : ℕ} (hp : p.Prime) (hne : q ≠ p) :
    p.factorization q = 0 := by
  rw [hp.factorization]
  simp [hne]

private lemma mulVal {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma powVal (a r p : ℕ) : (a ^ r).factorization p = r * a.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

private lemma pivot_dvd {r m p : ℕ} {S : Finset ℕ} {e : ℕ → ℤ} (hm : m ∈ S)
    (hs : (r : ℤ) ∣ ∑ x ∈ S, e x * (x.factorization p : ℤ))
    (hzero : ∀ x ∈ S, x ≠ m → x.factorization p = 0 ∨ (r : ℤ) ∣ e x) :
    (r : ℤ) ∣ e m * (m.factorization p : ℤ) := by
  have he : (r : ℤ) ∣ ∑ x ∈ S.erase m, e x * (x.factorization p : ℤ) := by
    apply Finset.dvd_sum
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hne, hx⟩
    rcases hzero x hx hne with h | h
    · simp [h]
    · exact dvd_mul_of_dvd_left h _
  have h := Int.dvd_sub hs he
  rw [← Finset.sum_erase_add S (fun x => e x * (x.factorization p : ℤ)) hm,
    add_sub_cancel_left] at h
  exact h

private lemma dvd_of_cube_pivot {r : ℕ} {c : ℤ} (hr : ¬ 3 ∣ r)
    (h : (r : ℤ) ∣ c * 3) : (r : ℤ) ∣ c := by
  have hc : r.Coprime 3 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hr |>.symm
  exact (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_right h

private def smallSet (n : ℕ) : Finset ℕ :=
  if n = 1 then {2, 3} else if n = 2 then {5, 6, 7, 8} else {10, 11, 13, 14, 15}

private def smallScore (m : ℕ) : ℕ := if m = 8 then 0 else m

private def smallPivot (m : ℕ) : ℕ :=
  match m with
  | 6 | 15 => 3
  | 8 => 2
  | 10 => 5
  | 14 => 7
  | _ => m

private lemma small_certificate :
    ∀ n : Fin 4, ∀ m : Fin 17, m.val ∈ smallSet n.val →
      (smallPivot m.val).Prime ∧
        let k := if m.val = 8 then 3 else 1
        (smallPivot m.val) ^ k ∣ m.val ∧ ¬ (smallPivot m.val) ^ (k + 1) ∣ m.val ∧
        ∀ x : Fin 17, x.val ∈ smallSet n.val → x.val ≠ m.val →
          smallScore x.val ≤ smallScore m.val → ¬ smallPivot m.val ∣ x.val := by
  decide

private lemma small_independent {n r : ℕ} {S : Finset ℕ} (hn : n < 4)
    (hS : S ⊆ smallSet n) (hbound : ∀ m ∈ S, m < 17)
    (h3 : ¬ 3 ∣ r ∨ 8 ∉ S) : ValuationIndependent r S := by
  classical
  intro e he m hm
  let T := S.filter fun x => ¬ (r : ℤ) ∣ e x
  by_contra hbad
  have hT : T.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hbad⟩⟩
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image T smallScore hT
  obtain ⟨hyS, hybad⟩ := Finset.mem_filter.mp hy
  obtain ⟨hp, hlo, hhi, hzero⟩ :=
    small_certificate ⟨n, hn⟩ ⟨y, hbound y hyS⟩ (hS hyS)
  change smallPivot y ^ (if y = 8 then 3 else 1) ∣ y at hlo
  change ¬ smallPivot y ^ ((if y = 8 then 3 else 1) + 1) ∣ y at hhi
  have hy₀ : y ≠ 0 := by
    intro hyz
    apply hhi
    rw [hyz]
    exact dvd_zero _
  have hv : y.factorization (smallPivot y) = (if y = 8 then 3 else 1) := by
    rw [hp.pow_dvd_iff_le_factorization hy₀] at hlo hhi
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hhi)) hlo
  have hdvd := pivot_dvd hyS (he _ hp) fun x hx hxy => by
    by_cases h : (r : ℤ) ∣ e x
    · exact Or.inr h
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd
        (hzero ⟨x, hbound x hx⟩ (hS hx) hxy (hmax x (Finset.mem_filter.mpr ⟨hx, h⟩))))
  rw [hv] at hdvd
  by_cases hy8 : y = 8
  · subst y
    exact hybad (dvd_of_cube_pivot (h3.resolve_right (by simpa using hyS)) hdvd)
  · exact hybad (by simpa [hy8] using hdvd)

private lemma not_p2_eight : ¬ (8 : ℕ).primeFactorsList.length ≤ 2 := by
  change ¬ ((2 : ℕ) ^ 3).primeFactorsList.length ≤ 2
  rw [Nat.prime_two.primeFactorsList_pow]
  decide

private lemma not_p2_twelve : ¬ (12 : ℕ).primeFactorsList.length ≤ 2 := by
  change ¬ ((2 : ℕ) ^ 2 * 3).primeFactorsList.length ≤ 2
  rw [(Nat.perm_primeFactorsList_mul (by decide) (by decide)).length_eq,
    Nat.prime_two.primeFactorsList_pow, Nat.primeFactorsList_prime Nat.prime_three]
  decide

private lemma small_p2 {n m : ℕ} (hn : 1 ≤ n) (hn' : n < 4) (hm : InP2 n m) :
    m ∈ smallSet n := by
  obtain ⟨hlo, hhi, hlen⟩ := hm
  interval_cases n
  · have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl <;> decide
  · have : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · have : m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | decide | exact absurd hlen not_p2_twelve)

private lemma small_rough {n m : ℕ} (hn : 1 ≤ n) (hn' : n < 4)
    (hm : InRoughTwoThirds n m) : m ∈ smallSet n := by
  obtain ⟨hlo, hhi, hr⟩ := hm
  interval_cases n
  · have : m = 2 ∨ m = 3 := by omega
    rcases this with rfl | rfl <;> decide
  · have : m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  · have : m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact False.elim (by have := hr 2 Nat.prime_two (by decide); omega)

private lemma large_independent {n r : ℕ} {S : Finset ℕ} (hn : 4 ≤ n)
    (hmem : ∀ m ∈ S, m ∈ interval n)
    (hshape : ∀ m ∈ S, m.Prime ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ m = p * q) ∨
      (∃ p, p.Prime ∧ p < n ∧ m = p ^ 3))
    (hcube : ∀ p : ℕ, p.Prime → p ^ 3 ∈ S → ¬ 3 ∣ r) : ValuationIndependent r S := by
  intro e he
  have hP (m : ℕ) (hm : m ∈ S) (hp : m.Prime) : (r : ℤ) ∣ e m := by
    have hm' := mem_interval.mp (hmem m hm)
    have h := pivot_dvd hm (he m hp) fun x hx hne => by
      have hx' := mem_interval.mp (hmem x hx)
      exact Or.inl (Nat.factorization_eq_zero_of_not_dvd
        (prime_in_legendre_no_other_dvd hm'.1 hm'.2 hx'.1 hx'.2 hne))
    simpa [hp.factorization_self] using h
  have hPQ (m : ℕ) (hm : m ∈ S) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
      (hpq : InHyperbola n p q) (heq : m = p * q) : (r : ℤ) ∣ e m := by
    have ⟨hpn, hnq⟩ := inHyperbola_bipartite hpq
    have h := pivot_dvd hm (he q hq) fun x hx hne => by
      rcases hshape x hx with hxP | ⟨a, b, ha, hb, hab, rfl⟩ | ⟨a, ha, han, rfl⟩
      · exact Or.inr (hP x hx hxP)
      · have ⟨han, hnb⟩ := inHyperbola_bipartite hab
        have hqb : q ≠ b := by
          intro hqb
          subst b
          have := semiprime_hyperbola_star_forest n p a q hn hp ha hpq hab
          exact hne (by simpa [← this] using heq.symm)
        exact Or.inl (by rw [mulVal ha.ne_zero hb.ne_zero, primeVal ha (by omega), primeVal hb hqb])
      · exact Or.inl (by rw [powVal, primeVal ha (by omega), mul_zero])
    rw [heq, mulVal hp.ne_zero hq.ne_zero, primeVal hp (by omega),
      hq.factorization_self] at h
    simpa [heq] using h
  intro m hm
  rcases hshape m hm with hp | ⟨p, q, hp, hq, hpq, heq⟩ | ⟨p, hp, _, rfl⟩
  · exact hP m hm hp
  · exact hPQ m hm hp hq hpq heq
  · have h := pivot_dvd hm (he p hp) fun x hx hne => by
      rcases hshape x hx with hxP | ⟨a, b, ha, hb, hab, heq⟩ | ⟨a, ha, _, rfl⟩
      · exact Or.inr (hP x hx hxP)
      · exact Or.inr (hPQ x hx ha hb hab heq)
      · have hpa : p ≠ a := fun e => hne (by rw [e])
        exact Or.inl (by rw [powVal, primeVal ha hpa, mul_zero])
    rw [powVal, hp.factorization_self, mul_one] at h
    exact dvd_of_cube_pivot (hcube p hp hm) h

/-- Primes and semiprimes are independent over every modulus. -/
theorem legendre_P2_zmod_independent {n r : ℕ} (hn : 1 ≤ n) (_hr : 2 ≤ r) :
    ValuationIndependent r (P2_set n) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ P2_set n) : m ∈ interval n ∧ InP2 n m :=
    Finset.mem_filter.mp hm
  by_cases hlarge : 4 ≤ n
  · apply large_independent hlarge (fun m hm => (hmem m hm).1)
    · intro m hm
      rcases inP2_prime_or_semiprime (hmem m hm).2 with hp | hpq
      · exact Or.inl hp
      · exact Or.inr (Or.inl hpq)
    · intro p hp hm
      have hlen := (hmem _ hm).2.2.2
      rw [hp.primeFactorsList_pow, List.length_replicate] at hlen
      omega
  · apply small_independent (by omega) (fun m hm => small_p2 hn (by omega) (hmem m hm).2)
    · intro m hm
      have := (mem_interval.mp (hmem m hm).1).2
      have := Nat.pow_le_pow_left (show n + 1 ≤ 4 by omega) 2
      omega
    · right
      intro hm
      exact not_p2_eight (hmem 8 hm).2.2.2

private lemma rough_cube_mem {n p : ℕ} (hp : p.Prime) (hm : p ^ 3 ∈ interval n) :
    p ^ 3 ∈ roughTwoThirdsSet n := by
  classical
  have ⟨hlo, hhi⟩ := mem_interval.mp hm
  refine Finset.mem_filter.mpr ⟨hm, hlo, hhi, fun q hq hd => ?_⟩
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  simpa [he] using hlo

/-- The sole finite-modulus obstruction for the rough set is a prime cube when three divides
the modulus. -/
theorem legendre_rough_two_thirds_zmod_independent_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    ValuationIndependent r (roughTwoThirdsSet n) ↔
      ¬ 3 ∣ r ∨ ¬ (∃ p : ℕ, p.Prime ∧ p ^ 3 ∈ interval n) := by
  classical
  have hmem (m : ℕ) (hm : m ∈ roughTwoThirdsSet n) : m ∈ interval n ∧ InRoughTwoThirds n m :=
    Finset.mem_filter.mp hm
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨⟨k, hk⟩, p, hp, hm⟩ := hbad
    have hkpos : 0 < k := by omega
    let e : ℕ → ℤ := fun m => if m = p ^ 3 then (k : ℤ) else 0
    have hm' := rough_cube_mem hp hm
    have he := h e (fun q _ => ?_) (p ^ 3) hm'
    · have hdiv : (r : ℤ) ∣ (k : ℤ) := by simpa [e] using he
      have hnDiv : r ∣ k := by exact_mod_cast hdiv
      have := Nat.le_of_dvd hkpos hnDiv
      omega
    · rw [Finset.sum_eq_single (p ^ 3)]
      · simp only [e, ite_eq_left rfl, powVal, Nat.cast_mul, Nat.cast_ofNat]
        refine ⟨((p.factorization q : ℕ) : ℤ), ?_⟩
        rw [hk]
        push_cast
        ring
      · intro x _ hx
        simp [e, hx]
      · exact fun hh => (hh hm').elim
  · intro h
    by_cases hlarge : 4 ≤ n
    · apply large_independent hlarge (fun m hm => (hmem m hm).1)
      · exact fun m hm => rough_two_thirds_classify (by omega) (hmem m hm).2
      · exact fun p hp hm => h.resolve_right fun hc => hc ⟨p, hp, (hmem _ hm).1⟩
    · apply small_independent (by omega) (fun m hm => small_rough hn (by omega) (hmem m hm).2)
      · intro m hm
        have := (mem_interval.mp (hmem m hm).1).2
        have := Nat.pow_le_pow_left (show n + 1 ≤ 4 by omega) 2
        omega
      · exact h.imp_right fun hc hm => hc ⟨2, Nat.prime_two, (hmem _ hm).1⟩

/-- The two-thirds rough set is independent modulo two. -/
theorem legendre_rough_two_thirds_f2_independent {n : ℕ} (hn : 1 ≤ n) :
    ValuationIndependent 2 (roughTwoThirdsSet n) :=
  (legendre_rough_two_thirds_zmod_independent_iff hn (by decide)).mpr (Or.inl (by decide))

private noncomputable def root (p : ℕ) : ℝ := Real.sqrt (p : ℝ)

private lemma root_sq (p : ℕ) : root p ^ 2 = (p : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg p)

private def quadraticStep (K : IntermediateField ℚ ℝ) (p : ℕ) : IntermediateField ℚ ℝ where
  carrier := {x | ∃ a ∈ K, ∃ b ∈ K, x = a + b * root p}
  zero_mem' := ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
  one_mem' := ⟨1, K.one_mem, 0, K.zero_mem, by ring⟩
  algebraMap_mem' q := ⟨_, K.algebraMap_mem q, 0, K.zero_mem, by ring⟩
  add_mem' := by
    rintro x y ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a + c, K.add_mem ha hc, b + d, K.add_mem hb hd, by ring⟩
  mul_mem' := by
    rintro x y ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    refine ⟨a * c + b * d * p, K.add_mem (K.mul_mem ha hc)
      (K.mul_mem (K.mul_mem hb hd) (K.natCast_mem p)), a * d + b * c,
      K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc), ?_⟩
    linear_combination b * d * root_sq p
  inv_mem' := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    let N := a ^ 2 - b ^ 2 * p
    have hN : N ∈ K := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) (K.natCast_mem p))
    have hnorm : (a + b * root p) * (a - b * root p) = N := by
      change _ = a ^ 2 - b ^ 2 * p
      linear_combination -(b ^ 2) * root_sq p
    by_cases hz : N = 0
    · rw [hz, mul_eq_zero] at hnorm
      rcases hnorm with hx | hconj
      · exact ⟨0, K.zero_mem, 0, K.zero_mem, by rw [hx]; ring⟩
      · have hx : a + b * root p = a + a := by linarith
        exact ⟨(a + a)⁻¹, K.inv_mem (K.add_mem ha ha), 0, K.zero_mem, by rw [hx]; ring⟩
    · refine ⟨a / N, K.div_mem ha hN, -b / N, K.div_mem (K.neg_mem hb) hN, ?_⟩
      have hx : a + b * root p ≠ 0 := by
        intro he
        exact hz (by simp [he] at hnorm; exact hnorm.symm)
      calc
        (a + b * root p)⁻¹ = (a - b * root p) / N := by
          apply (eq_div_iff hz).mpr
          rw [← hnorm, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
        _ = a / N + -b / N * root p := by ring

private lemma rational_root_even {x : ℝ} {m : ℕ} (hm : m ≠ 0)
    (hx : x ∈ (⊥ : IntermediateField ℚ ℝ)) (hsq : x ^ 2 = m) (q : ℕ) :
    2 ∣ m.factorization q := by
  obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hx
  change (z : ℝ) ^ 2 = (m : ℝ) at hsq
  rw [Rat.cast_def, div_pow] at hsq
  have hd : (z.den : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast z.den_nz)
  have he := (div_eq_iff hd).mp hsq
  have hz : z.num.natAbs ≠ 0 := by
    intro hz
    have hz' : z.num = 0 := Int.natAbs_eq_zero.mp hz
    rw [hz', Int.cast_zero, zero_pow (by decide : 2 ≠ 0)] at he
    exact (mul_ne_zero (by exact_mod_cast hm) hd) he.symm
  have he' : (z.num : ℤ) ^ 2 = (m : ℤ) * (z.den : ℤ) ^ 2 := by exact_mod_cast he
  have he'' : z.num.natAbs ^ 2 = m * z.den ^ 2 := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs he'
  have hv := congrArg (fun a : ℕ => a.factorization q) he''
  rw [mulVal hm (pow_ne_zero _ z.den_nz), powVal, powVal] at hv
  omega

private lemma quadratic_coordinates_zero {K : IntermediateField ℚ ℝ} {p : ℕ}
    (hp : root p ∉ K) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K)
    (h : a + b * root p = 0) : a = 0 ∧ b = 0 := by
  have hb₀ : b = 0 := by
    by_contra hb₀
    apply hp
    have he : root p = -a / b := (eq_div_iff hb₀).mpr (by linarith only [h])
    exact he ▸ K.div_mem (K.neg_mem ha) hb
  exact ⟨by simpa [hb₀] using h, hb₀⟩

private noncomputable def radical (S : Finset ℕ) : ℝ := ∏ p ∈ S, root p

private lemma radical_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) :
    radical (insert p S) = radical S * root p := by
  rw [radical, Finset.prod_insert hp, mul_comm, radical]

private lemma radical_prod (S : Finset ℕ) :
    radical S = Real.sqrt ((∏ p ∈ S, p : ℕ) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [radical]
  | insert p S hp ih =>
    rw [radical_insert hp, ih, Finset.prod_insert hp, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg p)]
    exact mul_comm _ _

private lemma radical_tower (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ K : IntermediateField ℚ ℝ,
      (∀ m : ℕ, m ≠ 0 → ∀ x : ℝ, x ∈ K → x ^ 2 = m →
        ∀ q : ℕ, q ∉ S → 2 ∣ m.factorization q) ∧
      (∀ A : Finset ℕ, A ⊆ S → radical A ∈ K) ∧
      ∀ T : Finset (Finset ℕ), (∀ A ∈ T, A ⊆ S) → ∀ e : Finset ℕ → ℚ,
        (∑ A ∈ T, e A • radical A) = 0 → ∀ A ∈ T, e A = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, fun m hm x hx hs q _ => rational_root_even hm hx hs q,
      fun A hA => ?_, fun T hT e he A hA => ?_⟩
    · have hA' := Finset.subset_empty.mp hA
      simp only [hA', radical, Finset.prod_empty]
      exact IntermediateField.one_mem _
    · have hA' := Finset.subset_empty.mp (hT A hA)
      have hsum : (∑ B ∈ T, e B • radical B) = e A • radical A := by
        apply Finset.sum_eq_single A
        · intro B hB hne
          exact (hne ((Finset.subset_empty.mp (hT B hB)).trans hA'.symm)).elim
        · exact fun h => (h hA).elim
      rw [hsum] at he
      simpa [hA', radical, Rat.smul_def] using he
  | insert p S hp ih =>
    have hprime := hS p (Finset.mem_insert_self _ _)
    obtain ⟨K, hsq, hmem, hind⟩ :=
      ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    have hpK : root p ∉ K := by
      intro hx
      have h := hsq p hprime.ne_zero (root p) hx (root_sq p) p hp
      rw [hprime.factorization_self] at h
      omega
    refine ⟨quadraticStep K p, ?_, ?_, ?_⟩
    · rintro m hm x ⟨a, ha, b, hb, rfl⟩ hx q hq
      have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
      have hqp : q ≠ p := fun h => hq (h ▸ Finset.mem_insert_self _ _)
      have hz : (a ^ 2 + b ^ 2 * p - m) + (2 * a * b) * root p = 0 := by
        linear_combination hx - b ^ 2 * root_sq p
      have hab := (quadratic_coordinates_zero hpK
        (K.sub_mem (K.add_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) (K.natCast_mem p)))
          (K.natCast_mem m))
        (K.mul_mem (K.mul_mem (K.natCast_mem 2 : (2 : ℝ) ∈ K) ha) hb) hz).2
      have hcases : a = 0 ∨ b = 0 := by
        rw [mul_eq_zero, mul_eq_zero, or_assoc] at hab
        exact hab.resolve_left two_ne_zero
      rcases hcases with rfl | rfl
      · have hx' : (b * (p : ℝ)) ^ 2 = ((m * p : ℕ) : ℝ) := by
          push_cast
          linear_combination (p : ℝ) * hx - (p : ℝ) * b ^ 2 * root_sq p
        have h := hsq (m * p) (mul_ne_zero hm hprime.ne_zero) _ (K.mul_mem hb (K.natCast_mem p))
          hx' q hqS
        rwa [mulVal hm hprime.ne_zero, primeVal hprime hqp, add_zero] at h
      · exact hsq m hm a ha (by simpa using hx) q hqS
    · intro A hA
      by_cases hpA : p ∈ A
      · have hsub : A.erase p ⊆ S := by
          intro a ha
          obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
          exact (Finset.mem_insert.mp (hA ha)).resolve_left hne
        refine ⟨0, K.zero_mem, radical (A.erase p), hmem _ hsub, ?_⟩
        rw [zero_add, ← radical_insert (Finset.notMem_erase p A), Finset.insert_erase hpA]
      · have hsub : A ⊆ S := fun a ha =>
          (Finset.mem_insert.mp (hA ha)).resolve_left (fun h => hpA (h ▸ ha))
        exact ⟨radical A, hmem _ hsub, 0, K.zero_mem, by ring⟩
    · intro T hT e he A hA
      let T₀ := T.filter (fun B => p ∉ B)
      let T₁ := T.filter (fun B => p ∈ B)
      let U := T₁.image (fun B => B.erase p)
      let f : Finset ℕ → ℚ := fun B => e (insert p B)
      have hT₀ (B : Finset ℕ) (hB : B ∈ T₀) : B ⊆ S := by
        obtain ⟨hB, hpB⟩ := Finset.mem_filter.mp hB
        exact fun q hq => (Finset.mem_insert.mp (hT B hB hq)).resolve_left (fun h => hpB (h ▸ hq))
      have hU (B : Finset ℕ) (hB : B ∈ U) : B ⊆ S := by
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
        exact fun q hq => (Finset.mem_insert.mp
          (hT C (Finset.mem_filter.mp hC).1 (Finset.mem_erase.mp hq).2)).resolve_left
          (Finset.mem_erase.mp hq).1
      let x : ℝ := ∑ B ∈ T₀, e B • radical B
      let y : ℝ := ∑ B ∈ U, f B • radical B
      have hxK : x ∈ K := K.sum_mem fun B hB => K.toSubalgebra.smul_mem (hmem _ (hT₀ B hB)) _
      have hyK : y ∈ K := K.sum_mem fun B hB => K.toSubalgebra.smul_mem (hmem _ (hU B hB)) _
      have hy : (∑ B ∈ T₁, e B • radical B) = y * root p := by
        rw [show y = ∑ B ∈ U, f B • radical B by rfl, Finset.sum_mul]
        dsimp only [U]
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro B hB
          have hpB := (Finset.mem_filter.mp hB).2
          have hr : radical B = radical (B.erase p) * root p := by
            rw [← radical_insert (Finset.notMem_erase p B), Finset.insert_erase hpB]
          rw [show f (B.erase p) = e B by simp [f, hpB], hr]
          simp [Rat.smul_def, mul_assoc]
        · intro B hB C hC h
          have heq := congrArg (insert p) h
          simpa [Finset.insert_erase (Finset.mem_filter.mp hB).2,
            Finset.insert_erase (Finset.mem_filter.mp hC).2] using heq
      have hsplit : x + y * root p = 0 := by
        rw [← hy]
        change (∑ B ∈ T₀, e B • radical B) + (∑ B ∈ T₁, e B • radical B) = 0
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not T (fun B => p ∈ B) _).trans he
      obtain ⟨hx, hy₀⟩ := quadratic_coordinates_zero hpK hxK hyK hsplit
      by_cases hpA : p ∈ A
      · have hAu : A.erase p ∈ U := Finset.mem_image.mpr
          ⟨A, Finset.mem_filter.mpr ⟨hA, hpA⟩, rfl⟩
        simpa [f, hpA] using hind U hU f hy₀ _ hAu
      · exact hind T₀ hT₀ e hx A (Finset.mem_filter.mpr ⟨hA, hpA⟩)

private lemma squarefree_sqrt_independent :
    LinearIndependent ℚ (fun m : {m : ℕ // Squarefree m} => Real.sqrt (m.val : ℝ)) := by
  classical
  apply linearIndependent_iff'.mpr
  intro T e he m hm
  let primes := T.biUnion fun a => a.val.primeFactors
  let U := T.image fun a => a.val.primeFactors
  let product (A : Finset ℕ) := ∏ p ∈ A, p
  let f (A : Finset ℕ) := if h : Squarefree (product A) then e ⟨product A, h⟩ else 0
  have hproduct (a : {m : ℕ // Squarefree m}) : product a.val.primeFactors = a.val :=
    Nat.prod_primeFactors_of_squarefree a.property
  have hf (a : {m : ℕ // Squarefree m}) : f a.val.primeFactors = e a := by
    simp [f, hproduct a, a.property]
  have hprimes (p : ℕ) (hp : p ∈ primes) : p.Prime := by
    obtain ⟨a, _, hp⟩ := Finset.mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors hp
  obtain ⟨_, _, _, hind⟩ := radical_tower primes hprimes
  have hU (B : Finset ℕ) (hB : B ∈ U) : B ⊆ primes := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hB
    exact fun p hp => Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
  have hsum : (∑ B ∈ U, f B • radical B) = 0 := by
    dsimp only [U]
    rw [Finset.sum_image]
    · have hrad (a : {m : ℕ // Squarefree m}) :
          radical a.val.primeFactors = Real.sqrt (a.val : ℝ) := by
        rw [radical_prod, Nat.prod_primeFactors_of_squarefree a.property]
      simpa only [hf, hrad] using he
    · intro a _ b _ hab
      apply Subtype.ext
      simpa only [hproduct] using congrArg product hab
  rw [← hf m]
  exact hind U hU f hsum _ (Finset.mem_image_of_mem _ hm)

/-- The square roots of all interval elements are linearly independent over the rationals. -/
theorem legendre_sqrt_linearIndependent (n : ℕ) :
    LinearIndependent ℚ (fun m : {m // m ∈ interval n} => Real.sqrt (m.val : ℝ)) := by
  classical
  let core (m : {m // m ∈ interval n}) : {m : ℕ // Squarefree m} :=
    ⟨squarefreeCore m.val, (core_spec m.val).choose_spec.2⟩
  have hcore : Function.Injective core := by
    intro a b hab
    exact Subtype.ext ((legendre_squarefree_part_injective n).1 a.property b.property
      (congrArg Subtype.val hab))
  let cofactor (m : {m // m ∈ interval n}) := (core_spec m.val).choose
  have hcofactor (m : {m // m ∈ interval n}) : cofactor m ^ 2 * squarefreeCore m.val = m.val :=
    (core_spec m.val).choose_spec.1
  have hpos (m : {m // m ∈ interval n}) : cofactor m ≠ 0 := by
    intro hz
    have hlo := (mem_interval.mp m.property).1
    have h := hcofactor m
    simp [hz] at h
    omega
  let w (m : {m // m ∈ interval n}) : ℚˣ :=
    Units.mk0 (cofactor m : ℚ) (by exact_mod_cast hpos m)
  have hli := (squarefree_sqrt_independent.comp core hcore).units_smul w
  convert hli using 1
  ext m
  have he : (m.val : ℝ) = (cofactor m : ℝ) ^ 2 * (squarefreeCore m.val : ℝ) := by
    exact_mod_cast (hcofactor m).symm
  change Real.sqrt (m.val : ℝ) = (cofactor m : ℚ) • Real.sqrt (squarefreeCore m.val : ℝ)
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), Rat.smul_def,
    Rat.cast_natCast]

/-- The primes dividing at least one member of the interval. -/
def primeSupport (n : ℕ) : Finset ℕ := (interval n).biUnion Nat.primeFactors

private lemma mem_primeSupport {n m p : ℕ} (hm : m ∈ interval n) (hp : p.Prime) (hd : p ∣ m) :
    p ∈ primeSupport n := by
  have hpos := (mem_interval.mp hm).1
  exact Finset.mem_biUnion.mpr ⟨m, hm, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩

/-- The prime valuation vector of an integer in the interval coordinates. -/
def valuationVector (K : Type) [Field K] (n m : ℕ) : ↥(primeSupport n) → K :=
  fun p => (m.factorization p.val : K)

/-- The dimension of the span of the interval's valuation vectors over a field. -/
noncomputable def valuationRank (K : Type) [Field K] (n : ℕ) : ℕ :=
  Module.finrank K (Submodule.span K (valuationVector K n '' (↑(interval n) : Set ℕ)))

private lemma valuation_rank_bound {K : Type} [Field K] {n : ℕ}
    (L : (↥(primeSupport n) → K) →ₗ[K] K) (hL : L ≠ 0)
    (h : ∀ m ∈ interval n, L (valuationVector K n m) = 0) :
    valuationRank K n ≤ (primeSupport n).card - 1 := by
  have hker : L.ker ≠ ⊤ := by
    intro he
    apply hL
    apply LinearMap.ext
    intro x
    have hx : x ∈ L.ker := by rw [he]; exact Submodule.mem_top
    exact LinearMap.mem_ker.mp hx
  have hspan : Submodule.span K (valuationVector K n '' (↑(interval n) : Set ℕ)) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, hm, rfl⟩
    exact LinearMap.mem_ker.mpr (h m hm)
  have hfin := Submodule.finrank_lt hker
  have hmono := Submodule.finrank_mono hspan
  rw [Module.finrank_pi, Fintype.card_coe] at hfin
  exact (show valuationRank K n ≤ Module.finrank K L.ker from hmono).trans (by omega)

/-- A supported parity lock gives a nonzero annihilating functional and a dimension obstruction. -/
theorem cunningham_type1_f2_lock {n p q : ℕ}
    (hp : p ∈ primeSupport n) (hq : q ∈ primeSupport n) (hpq : p ≠ q)
    (h : ∀ m ∈ interval n, 2 ∣ m.factorization p + m.factorization q) :
    (∀ m ∈ interval n, (m.factorization p : ZMod 2) + (m.factorization q : ZMod 2) = 0) ∧
      valuationRank (ZMod 2) n ≤ (primeSupport n).card - 1 := by
  classical
  have hv (m : ℕ) (hm : m ∈ interval n) :
      (m.factorization p : ZMod 2) + (m.factorization q : ZMod 2) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact h m hm
  let i : ↥(primeSupport n) := ⟨p, hp⟩
  let j : ↥(primeSupport n) := ⟨q, hq⟩
  have hij : i ≠ j := fun he => hpq (congrArg Subtype.val he)
  let L : (↥(primeSupport n) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj i : (↥(primeSupport n) → ZMod 2) →ₗ[ZMod 2] ZMod 2) + LinearMap.proj j
  refine ⟨hv, valuation_rank_bound L ?_ (fun m hm => hv m hm)⟩
  intro hL
  have he := DFunLike.congr_fun hL (Pi.single i (1 : ZMod 2))
  simp [L, hij.symm] at he

private lemma no_proper_multiple {n a b : ℕ} (ha : a ∈ interval n) (hb : b ∈ interval n)
    (h : a ∣ b) : a = b := by
  by_contra hne
  exact prime_in_legendre_no_other_dvd (mem_interval.mp ha).1 (mem_interval.mp ha).2
    (mem_interval.mp hb).1 (mem_interval.mp hb).2 (Ne.symm hne) h

/-- The companion prime has only its crossing multiple in a Type I incidence pattern. -/
theorem cunningham_type1_unique_crossing {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hrel : q = 2 * p + 1 ∨ q + 1 = 2 * p) (hA : 2 * p ^ 2 ∈ interval n) (hB : p * q ∈ interval n)
    (honly : ∀ m ∈ interval n, p ∣ m → m = 2 * p ^ 2 ∨ m = p * q) :
    ∀ m ∈ interval n, q ∣ m → m = p * q := by
  have hp0 := hp.two_le
  have hq0 := hq.two_le
  have hB' := mem_interval.mp hB
  have hA' := mem_interval.mp hA
  have hAeq : 2 * p ^ 2 = p * (2 * p) := by ring
  intro m hm hd
  obtain ⟨k, rfl⟩ := hd
  have hm' := mem_interval.mp hm
  have lower (c : ℕ) (h₁ : c < p * (2 * p)) (h₂ : c < p * q)
      (hd : p ∣ c) : c ≤ n ^ 2 := by
    by_contra! h
    have hhi : p * (2 * p) < (n + 1) ^ 2 := hAeq ▸ hA'.2
    rcases honly c (mem_interval.mpr ⟨h, h₁.trans hhi⟩) hd with he | he
    · omega
    · omega
  have upper (c : ℕ) (h₁ : p * (2 * p) < c) (h₂ : p * q < c)
      (hd : p ∣ c) : (n + 1) ^ 2 ≤ c := by
    by_contra! h
    rcases honly c (mem_interval.mpr ⟨hB'.1.trans h₂, h⟩) hd with he | he
    · omega
    · omega
  rcases lt_trichotomy k p with hk | rfl | hk
  · have hstep := Nat.mul_le_mul_left q (show k ≤ p - 1 by omega)
    rcases hrel with hplus | hminus
    · have hlo := lower (p * (2 * p - 1))
        (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
        (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) (dvd_mul_right _ _)
      have hle : q * (p - 1) ≤ p * (2 * p - 1) := by
        have ha := Nat.sub_add_cancel (show 1 ≤ p by omega)
        have hb := Nat.sub_add_cancel (show 1 ≤ 2 * p by omega)
        simp only [hplus]
        nlinarith only [ha, hb]
      omega
    · have hlo := lower (p * (2 * p - 2))
        (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
        (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos) (dvd_mul_right _ _)
      have hle : q * (p - 1) ≤ p * (2 * p - 2) := by
        have he : 2 * p - 2 = 2 * (p - 1) := by omega
        rw [he, ← mul_assoc, mul_comm p 2]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
  · exact mul_comm _ _
  · have hstep := Nat.mul_le_mul_left q (show p + 1 ≤ k by omega)
    rcases hrel with hplus | hminus
    · have hup := upper (p * (2 * p + 2)) (by nlinarith) (by nlinarith) (dvd_mul_right _ _)
      have hle : p * (2 * p + 2) ≤ q * (p + 1) := by rw [hplus]; nlinarith
      omega
    · have hup := upper (p * (2 * p + 1)) (by nlinarith) (by nlinarith) (dvd_mul_right _ _)
      have he : q * (p + 1) + 1 = p * (2 * p + 1) := by nlinarith
      have hsq : (n + 1) ^ 2 = p * (2 * p + 1) := by omega
      have hpd : p ∣ n + 1 := hp.dvd_of_dvd_pow (hsq.symm ▸ dvd_mul_right _ _)
      have hpps : p ^ 2 ∣ (n + 1) ^ 2 := pow_dvd_pow_of_dvd hpd 2
      rw [hp.pow_dvd_iff_le_factorization (by positivity), hsq,
        mulVal hp.ne_zero (by positivity), hp.factorization_self] at hpps
      have hnot : ¬ p ∣ 2 * p + 1 := by
        intro h
        have h₀ : p ∣ 2 * p := dvd_mul_left _ _
        have := Nat.dvd_sub h h₀
        rw [show 2 * p + 1 - 2 * p = 1 by omega] at this
        exact hp.ne_one (Nat.dvd_one.mp this)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot] at hpps
      omega

/-- For an odd base prime, the exact Type I incidences give a parity lock. -/
theorem cunningham_type1_exact_multiples {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₂ : p ≠ 2) (hrel : q = 2 * p + 1 ∨ q + 1 = 2 * p)
    (hA : 2 * p ^ 2 ∈ interval n) (hB : p * q ∈ interval n)
    (honly : ∀ m ∈ interval n, p ∣ m → m = 2 * p ^ 2 ∨ m = p * q) :
    (∀ m ∈ interval n, q ∣ m → m = p * q) ∧
      ∀ m ∈ interval n, 2 ∣ m.factorization p + m.factorization q := by
  have hp0 := hp.two_le
  have hq0 := hq.two_le
  have hpq : p ≠ q := by
    rcases hrel with h | h <;> omega
  have hq₂ : 2 ≠ q := by
    rcases hrel with h | h <;> omega
  have hqOnly := cunningham_type1_unique_crossing hp hq hrel hA hB honly
  refine ⟨hqOnly, fun m hm => ?_⟩
  by_cases hd : p ∣ m
  · rcases honly m hm hd with rfl | rfl
    · rw [mulVal Nat.prime_two.ne_zero (pow_ne_zero _ hp.ne_zero),
        mulVal Nat.prime_two.ne_zero (pow_ne_zero _ hp.ne_zero), powVal, powVal,
        primeVal Nat.prime_two hp₂, primeVal Nat.prime_two hq₂.symm,
        hp.factorization_self, primeVal hp hpq.symm]
    · rw [mulVal hp.ne_zero hq.ne_zero, mulVal hp.ne_zero hq.ne_zero, hp.factorization_self,
        hq.factorization_self, primeVal hp hpq.symm, primeVal hq hpq]
  · have hqd : ¬ q ∣ m := by
      intro hh
      exact hd ((hqOnly m hm hh).symm ▸ dvd_mul_right _ _)
    simp [Nat.factorization_eq_zero_of_not_dvd hd, Nat.factorization_eq_zero_of_not_dvd hqd]

private lemma typeOne_rank_of_crossing {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hneq : p ≠ q) (hm : p * q ∈ interval n)
    (hval : ∀ m ∈ interval n, 2 ∣ m.factorization p + m.factorization q) :
    valuationRank (ZMod 2) n ≤ (primeSupport n).card - 1 :=
  (cunningham_type1_f2_lock (mem_primeSupport hm hp (dvd_mul_right p q))
    (mem_primeSupport hm hq (dvd_mul_left q p)) hneq hval).2

/-- The Type I lock at 705, including the complete incidences of its two primes. -/
theorem cunningham_type1_witness_705 :
    (499 : ℕ).Prime ∧ (997 : ℕ).Prime ∧
    (∀ m ∈ interval 705, 499 ∣ m ↔ m = 2 * 499 ^ 2 ∨ m = 499 * 997) ∧
    (∀ m ∈ interval 705, 997 ∣ m ↔ m = 499 * 997) ∧
    (∀ m ∈ interval 705, 2 ∣ m.factorization 499 + m.factorization 997) ∧
    valuationRank (ZMod 2) 705 ≤ (primeSupport 705).card - 1 := by
  have hp : (499 : ℕ).Prime := by norm_num
  have hq : (997 : ℕ).Prime := by norm_num
  have hA : 2 * 499 ^ 2 ∈ interval 705 := by apply mem_interval.mpr; norm_num
  have hB : 499 * 997 ∈ interval 705 := by apply mem_interval.mpr; norm_num
  have hone (m : ℕ) (hm : m ∈ interval 705) (hd : 499 ∣ m) :
      m = 2 * 499 ^ 2 ∨ m = 499 * 997 := by
    obtain ⟨k, rfl⟩ := hd
    have h := mem_interval.mp hm
    norm_num at h ⊢
    omega
  obtain ⟨hqone, hval⟩ :=
    cunningham_type1_exact_multiples hp hq (by decide) (Or.inr (by decide)) hA hB hone
  refine ⟨hp, hq, ?_, ?_, hval, typeOne_rank_of_crossing hp hq (by decide) hB hval⟩
  · intro m hm
    refine ⟨hone m hm, ?_⟩
    rintro (h | h) <;> rw [h] <;> norm_num
  · intro m hm
    exact ⟨hqone m hm, by intro h; rw [h]; norm_num⟩

/-- The arithmetic incidences of a Type II pattern. -/
def TypeTwoPattern (n p₁ p₂ q₁ q₂ : ℕ) : Prop :=
  let center := 2 * p₁ * p₂
  let left := p₁ * q₂
  let right := p₂ * q₁
  center ∈ interval n ∧ left ∈ interval n ∧ right ∈ interval n ∧
    (¬ p₁ ^ 2 ∣ center) ∧ (¬ p₂ ^ 2 ∣ center) ∧
    ∀ m ∈ interval n, (p₁ ∣ m ∨ p₂ ∣ m ∨ q₁ ∣ m ∨ q₂ ∣ m) →
      m = center ∨ m = left ∨ m = right

private lemma typeTwo_rank {K : Type} [Field K] {n p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : p₁ ∈ primeSupport n) (hp₂ : p₂ ∈ primeSupport n)
    (hq₁ : q₁ ∈ primeSupport n) (hq₂ : q₂ ∈ primeSupport n)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ q₁) (h₁₄ : p₁ ≠ q₂)
    (hv : ∀ m ∈ interval n, (m.factorization p₁ : K) - (m.factorization p₂ : K) +
      (m.factorization q₁ : K) - (m.factorization q₂ : K) = 0) :
    valuationRank K n ≤ (primeSupport n).card - 1 := by
  classical
  let i : ↥(primeSupport n) := ⟨p₁, hp₁⟩
  let j : ↥(primeSupport n) := ⟨p₂, hp₂⟩
  let k : ↥(primeSupport n) := ⟨q₁, hq₁⟩
  let l : ↥(primeSupport n) := ⟨q₂, hq₂⟩
  have hji : j ≠ i := fun h => h₁₂ (congrArg Subtype.val h.symm)
  have hki : k ≠ i := fun h => h₁₃ (congrArg Subtype.val h.symm)
  have hli : l ≠ i := fun h => h₁₄ (congrArg Subtype.val h.symm)
  let L : (↥(primeSupport n) → K) →ₗ[K] K :=
    (LinearMap.proj i : (↥(primeSupport n) → K) →ₗ[K] K) -
      LinearMap.proj j + LinearMap.proj k - LinearMap.proj l
  refine valuation_rank_bound L ?_ (fun m hm => hv m hm)
  intro hL
  have he := DFunLike.congr_fun hL (Pi.single i (1 : K))
  simp [L, hji, hki, hli] at he

/-- A Type II pattern has an integral annihilating functional and a rank obstruction
over both the rationals and the field of two elements. -/
theorem cunningham_type2_q_lock {n p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ q₁) (h₁₄ : p₁ ≠ q₂)
    (h₂₃ : p₂ ≠ q₁) (h₂₄ : p₂ ≠ q₂) (h₃₄ : q₁ ≠ q₂)
    (hpat : TypeTwoPattern n p₁ p₂ q₁ q₂) :
    (∀ m ∈ interval n, (m.factorization p₁ : ℤ) - (m.factorization p₂ : ℤ) +
      (m.factorization q₁ : ℤ) - (m.factorization q₂ : ℤ) = 0) ∧
    valuationRank ℚ n ≤ (primeSupport n).card - 1 ∧
    valuationRank (ZMod 2) n ≤ (primeSupport n).card - 1 := by
  obtain ⟨hc, hl, hr, hps₁, hps₂, hpat⟩ := hpat
  have hp₁₂ : p₁ ≠ 2 := by
    intro h
    subst p₁
    exact hps₁ (by simp [pow_two])
  have hp₂₂ : p₂ ≠ 2 := by
    intro h
    subst p₂
    apply hps₂
    rw [show 2 * p₁ * 2 = 2 ^ 2 * p₁ by ring]
    exact dvd_mul_right _ _
  have hq₂ne (a b : ℕ) (ha : a.Prime) (hb : b.Prime)
      (hm : b * 2 ∈ interval n) (hn : 2 * a * b ∈ interval n) : False := by
    have he := no_proper_multiple hm hn (show b * 2 ∣ 2 * a * b from ⟨a, by ring⟩)
    have h := Nat.mul_le_mul_right (b * 2) ha.two_le
    have hb' := hb.two_le
    nlinarith
  have hq₁₂ : q₁ ≠ 2 := by
    intro h
    subst q₁
    exact hq₂ne p₁ p₂ hp₁ hp₂ hr hc
  have hq₂₂ : q₂ ≠ 2 := by
    intro h
    subst q₂
    apply hq₂ne p₂ p₁ hp₂ hp₁ hl
    rwa [show 2 * p₂ * p₁ = 2 * p₁ * p₂ by ring]
  have hval {K : Type} [Ring K] (m : ℕ) (hm : m ∈ interval n) :
      (m.factorization p₁ : K) - (m.factorization p₂ : K) +
        (m.factorization q₁ : K) - (m.factorization q₂ : K) = 0 := by
    by_cases h : p₁ ∣ m ∨ p₂ ∣ m ∨ q₁ ∣ m ∨ q₂ ∣ m
    · rcases hpat m hm h with rfl | rfl | rfl
      all_goals
        simp only [mulVal (mul_ne_zero Nat.prime_two.ne_zero hp₁.ne_zero) hp₂.ne_zero,
          mulVal Nat.prime_two.ne_zero hp₁.ne_zero, mulVal hp₁.ne_zero hq₂.ne_zero,
          mulVal hp₂.ne_zero hq₁.ne_zero, primeVal Nat.prime_two hp₁₂,
          primeVal Nat.prime_two hp₂₂, primeVal Nat.prime_two hq₁₂,
          primeVal Nat.prime_two hq₂₂, hp₁.factorization_self, hp₂.factorization_self,
          hq₁.factorization_self, hq₂.factorization_self, primeVal hp₁ h₁₂.symm,
          primeVal hp₁ h₁₃.symm, primeVal hp₁ h₁₄.symm, primeVal hp₂ h₁₂,
          primeVal hp₂ h₂₃.symm, primeVal hp₂ h₂₄.symm, primeVal hq₁ h₁₃,
          primeVal hq₁ h₂₃, primeVal hq₁ h₃₄.symm, primeVal hq₂ h₁₄,
          primeVal hq₂ h₂₄, primeVal hq₂ h₃₄, zero_add, add_zero, Nat.cast_zero,
          Nat.cast_one, sub_self, zero_sub, neg_add_cancel, sub_zero]
    · push Not at h
      simp [Nat.factorization_eq_zero_of_not_dvd, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hs₁ := mem_primeSupport hl hp₁ (dvd_mul_right p₁ q₂)
  have hs₂ := mem_primeSupport hr hp₂ (dvd_mul_right p₂ q₁)
  have hs₃ := mem_primeSupport hr hq₁ (dvd_mul_left q₁ p₂)
  have hs₄ := mem_primeSupport hl hq₂ (dvd_mul_left q₂ p₁)
  exact ⟨hval, typeTwo_rank hs₁ hs₂ hs₃ hs₄ h₁₂ h₁₃ h₁₄ hval,
    typeTwo_rank hs₁ hs₂ hs₃ hs₄ h₁₂ h₁₃ h₁₄ hval⟩

/-- The Type II lock at 2856, with a certificate of all incidences and both rank bounds. -/
theorem cunningham_type2_witness_2856 :
    (2011 : ℕ).Prime ∧ (2029 : ℕ).Prime ∧ (4021 : ℕ).Prime ∧ (4057 : ℕ).Prime ∧
    TypeTwoPattern 2856 2011 2029 4021 4057 ∧
    (∀ m ∈ interval 2856, (m.factorization 2011 : ℤ) - (m.factorization 2029 : ℤ) +
      (m.factorization 4021 : ℤ) - (m.factorization 4057 : ℤ) = 0) ∧
    valuationRank ℚ 2856 ≤ (primeSupport 2856).card - 1 ∧
    valuationRank (ZMod 2) 2856 ≤ (primeSupport 2856).card - 1 := by
  have hp₁ : (2011 : ℕ).Prime := by norm_num
  have hp₂ : (2029 : ℕ).Prime := by norm_num
  have hq₁ : (4021 : ℕ).Prime := by norm_num
  have hq₂ : (4057 : ℕ).Prime := by norm_num
  have hpat : TypeTwoPattern 2856 2011 2029 4021 4057 := by
    refine ⟨by apply mem_interval.mpr; norm_num, by apply mem_interval.mpr; norm_num,
      by apply mem_interval.mpr; norm_num, by norm_num, by norm_num, ?_⟩
    intro m hm hd
    have hi := mem_interval.mp hm
    rcases hd with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      norm_num at hi ⊢ <;> omega
  exact ⟨hp₁, hp₂, hq₁, hq₂, hpat,
    cunningham_type2_q_lock hp₁ hp₂ hq₁ hq₂ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hpat⟩

end LegendreConjecture.PowerClassIndependence
