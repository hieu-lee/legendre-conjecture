module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-!
# Pronic Mirror Duality, Lorentzian Hyperbolic Layers, and Quadratic Jacobsthal Obstruction

This file formalizes the three structural pillars of Breakthrough 09 on open Legendre
intervals `I_n = (n², (n + 1)²)`:

1. **Pronic Mirror Involution & Exact Sharp GCD Law**:
   The involution `mirror n m = 2n² + 2n + 1 - m = C(n) - m` preserves `I_n`, satisfies
   `m * mirror n m = P(n)² + k(2n + 1 - k)` where `P(n) = n(n + 1)`, and obeys the exact
   GCD identity `gcd(m, mirror n m) = gcd(C(n), |2k - (2n + 1)|)`. Every prime dividing
   `gcd(m, mirror n m)` is `≡ 1 (mod 4)`, each divisor `d ∣ C(n)` divides exactly
   `((2n - 1) / d + 1) / 2` unordered mirror pairs, and `D = gcd(m, mirror n m)` satisfies
   the sharp bound `2n ≤ (2n - D + 1)(2n - D + 2)` with equality characterized by the
   infinite even-index triangular (second hexagonal) family `n = (c + 1)(c + 2) / 2`,
   `D = (c + 1)² + 1` for odd `c ≥ 1`.
   Moreover, every prime `p ∣ n² + k` with `p ∤ n(n + 1)` splits biquadratically
   (`legendreSym p (-k) = 1` and `legendreSym p (2n + 1 - k) = 1`), and the Fermat mirror
   slice `mirror n (n² + t²) = (n + 1 - t)(n + 1 + t)` is composite for `1 ≤ t < n`.

2. **Lorentzian Hyperbolic Layer Bijection & Exact `√2 - 1` Phase Transition**:
   Nontrivial factor pairs `FactorPairs n` biject with Lorentzian lattice points
   `LorentzShell n` via `(a, b) ↦ (a + b - 2n, b - a)`. Every layer `r ≥ 1` has at most
   `⌊√(2n)⌋` lattice points; layer `r = 2` achieves this bound for `n ≥ 3` with products
   equal to the Fermat mirror slice; the `n` unordered mirror products of `I_n` equal
   precisely the products of layer `r = 1` of the next-level interval `I_{P(n)}`; each
   `m ∈ I_n` appears in exactly `d(m) / 2 - 1` distinct layers; and the row intervals
   exhibit a sharp phase transition at `b₀ = min {a ≥ 2 : a(a + 2n + 1) ≥ n²} ~ (√2 - 1)n`,
   yielding the exact closed occupied-layer count formula `L(n)`.

3. **Quadratic Jacobsthal Function `J_□(P)` & Exact Separation at `P₅ = 2310`**:
   `IsQuadCovered P L` implies `IsClassicalCovered P L`, `IsQuadCovered P 1` holds iff
   `2 ∣ P` or `P` has a prime factor `≡ 1 (mod 4)` (giving arbitrarily large gaps
   `j(P) - 1 - J_□(P)` on products of primes `≡ 3 (mod 4)`), every primorial `P_k` satisfies
   `IsQuadCovered P_k (p_{k+1} - 2)`, and at `P₅ = 2310` we obtain the first strict
   primorial separation `J_□(2310) = 12 < 13 = j(2310) - 1`.
-/

@[expose] public section

namespace LegendreConjecture.MirrorLorentzianLayers

open Finset

/-! ### Part 1: Pronic Mirror Involution & Exact Sharp GCD Law -/

/-- The `n`-th pronic number `P(n) = n(n + 1)`. -/
def P (n : ℕ) : ℕ := n * (n + 1)

/-- The mirror center sum `C(n) = 2 P(n) + 1 = n² + (n + 1)²`. -/
def C (n : ℕ) : ℕ := 2 * P n + 1

/-- The pronic mirror involution on `I_n = (n², (n + 1)²)`. -/
def mirror (n m : ℕ) : ℕ := 2 * n ^ 2 + 2 * n + 1 - m

lemma C_eq (n : ℕ) : C n = 2 * n ^ 2 + 2 * n + 1 := by
  unfold C P
  ring

lemma C_eq_sq_add_sq (n : ℕ) : C n = n ^ 2 + (n + 1) ^ 2 := by
  rw [C_eq]
  ring

lemma C_odd (n : ℕ) : Odd (C n) := ⟨P n, rfl⟩

lemma C_pos (n : ℕ) : 0 < C n := by
  unfold C
  omega

lemma mirror_eq_C_sub (n m : ℕ) : mirror n m = C n - m := by
  rw [mirror, C_eq]

/-- For `m ≤ C(n)`, `m` and its mirror sum to `C(n)`. -/
theorem mirror_add_self {n m : ℕ} (hm : m ≤ C n) : m + mirror n m = C n := by
  rw [mirror_eq_C_sub]
  omega

/-- The pronic mirror map is an involution on `[0, C(n)]`. -/
theorem mirror_involution {n m : ℕ} (hm : m ≤ C n) : mirror n (mirror n m) = m := by
  rw [mirror_eq_C_sub, mirror_eq_C_sub]
  omega

/-- The pronic mirror preserves the open Legendre interval `I_n = (n², (n + 1)²)`. -/
theorem mirror_mem_legendre (n m : ℕ) :
    m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) ↔ mirror n m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := by
  rw [mirror_eq_C_sub, C_eq_sq_add_sq]
  simp only [Set.mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega

/-- Every element of `I_n` satisfies `m + mirror n m = C(n)`. -/
theorem mirror_add_eq_C_of_mem {n m : ℕ} (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    m + mirror n m = C n := by
  apply mirror_add_self
  rw [C_eq_sq_add_sq]
  have := hm.2
  omega

/-- Exact pronic product identity for mirror pairs in `I_n`. -/
theorem mirror_product_identity {n k : ℕ} (hk : k ≤ 2 * n) :
    (n ^ 2 + k) * mirror n (n ^ 2 + k) = (P n) ^ 2 + k * (2 * n + 1 - k) := by
  have hm : mirror n (n ^ 2 + k) = n ^ 2 + (2 * n + 1 - k) := by
    rw [mirror_eq_C_sub, C_eq]
    omega
  rw [hm, P]
  zify [show k ≤ 2 * n + 1 by omega]
  ring

private lemma gcd_add_eq_right {a b : ℕ} : Nat.gcd a (a + b) = Nat.gcd a b := by
  rw [add_comm, Nat.gcd_add_self_right]

private lemma gcd_sub_eq {a b : ℕ} (h : b ≤ a) : Nat.gcd b (a - b) = Nat.gcd a b := by
  conv_rhs => rw [← Nat.sub_add_cancel h]
  rw [Nat.gcd_add_self_left, Nat.gcd_comm]

private lemma gcd_self_sub_right {a b : ℕ} (h : b ≤ a) : Nat.gcd a (a - b) = Nat.gcd a b := by
  calc Nat.gcd a (a - b) = Nat.gcd (a - b + b) (a - b) := by rw [Nat.sub_add_cancel h]
    _ = Nat.gcd b (a - b) := by rw [add_comm, Nat.gcd_add_self_left]
    _ = Nat.gcd a b := gcd_sub_eq h

private lemma odd_of_dvd_odd {a b : ℕ} (ha : a % 2 = 1) (hdvd : b ∣ a) : b % 2 = 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_mod] at ha
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb with h | h
  · rw [h] at ha; simp at ha
  · exact h

private lemma four_mul_le_add_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

/-- Exact mirror GCD identity: `gcd(n² + k, mirror n (n² + k)) = gcd(C(n), |2k - (2n + 1)|)`. -/
theorem mirror_gcd_eq {n k : ℕ} (hk : k ≤ 2 * n) :
    Nat.gcd (n ^ 2 + k) (mirror n (n ^ 2 + k)) =
      Nat.gcd (C n) (Int.natAbs ((2 * k : ℤ) - (2 * n + 1))) := by
  have hle : n ^ 2 + k ≤ C n := by rw [C_eq]; omega
  rw [mirror_eq_C_sub, gcd_sub_eq hle]
  have hcop : Nat.Coprime (C n) 2 := by
    rw [Nat.coprime_two_right]
    exact C_odd n
  have hmul : Nat.gcd (C n) (n ^ 2 + k) = Nat.gcd (C n) (2 * (n ^ 2 + k)) :=
    (hcop.symm.gcd_mul_left_cancel_right (n ^ 2 + k)).symm
  rw [hmul]
  by_cases hcmp : 2 * n + 1 ≤ 2 * k
  · have habs : Int.natAbs ((2 * k : ℤ) - (2 * n + 1)) = 2 * k - (2 * n + 1) := by omega
    have hsplit : 2 * (n ^ 2 + k) = C n + (2 * k - (2 * n + 1)) := by rw [C_eq]; omega
    rw [habs, hsplit, gcd_add_eq_right]
  · have habs : Int.natAbs ((2 * k : ℤ) - (2 * n + 1)) = 2 * n + 1 - 2 * k := by omega
    have hle2 : 2 * (n ^ 2 + k) ≤ C n := by rw [C_eq]; omega
    have hdiff : C n - 2 * (n ^ 2 + k) = 2 * n + 1 - 2 * k := by rw [C_eq]; omega
    rw [habs, ← hdiff, gcd_self_sub_right hle2]

/-- Every prime dividing `C(n) = n² + (n + 1)²` satisfies `p % 4 = 1`. -/
lemma prime_mod_four_eq_one_of_dvd_C {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ C n) :
    p % 4 = 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hodd := C_odd n
    rw [Nat.odd_iff] at hodd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((n : ZMod p) ^ 2 + ((n + 1 : ℕ) : ZMod p) ^ 2) = 0 := by
    have h0 : ((C n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (C n) p).2 hdvd
    rw [C_eq_sq_add_sq] at h0
    push_cast at h0
    simpa [Nat.cast_add] using h0
  have hn0 : (n : ZMod p) ≠ 0 := by
    intro hzn
    have hpn : p ∣ n := (ZMod.natCast_eq_zero_iff n p).1 hzn
    have hpn1 : p ∣ (n + 1) ^ 2 := by
      have : p ∣ n ^ 2 + (n + 1) ^ 2 := by rwa [← C_eq_sq_add_sq]
      exact (Nat.dvd_add_right (hpn.pow (by decide))).1 this
    have hp1 : p ∣ n + 1 := hp.dvd_of_dvd_pow hpn1
    have : p ∣ 1 := (Nat.dvd_add_right hpn).1 hp1
    exact hp.not_dvd_one this
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨((n + 1 : ℕ) : ZMod p) * (n : ZMod p)⁻¹, ?_⟩
    have hmul : (((n + 1 : ℕ) : ZMod p) * (n : ZMod p)⁻¹) *
        (((n + 1 : ℕ) : ZMod p) * (n : ZMod p)⁻¹) =
        ((n + 1 : ℕ) : ZMod p) ^ 2 * ((n : ZMod p) ^ 2)⁻¹ := by ring
    rw [hmul]
    have hneg : ((n + 1 : ℕ) : ZMod p) ^ 2 = -((n : ZMod p) ^ 2) :=
      eq_neg_of_add_eq_zero_right hcast
    rw [hneg, neg_mul, mul_inv_cancel₀ (pow_ne_zero 2 hn0)]
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 hsq
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  omega

/-- Every prime factor of `gcd(m, mirror n m)` for `m ∈ I_n` satisfies `p % 4 = 1`. -/
theorem mirror_gcd_prime_one_mod_four {n m p : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) (hp : p.Prime)
    (hdvd : p ∣ Nat.gcd m (mirror n m)) : p % 4 = 1 := by
  have h1 : p ∣ m := hdvd.trans (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ mirror n m := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hC : p ∣ C n := by
    rw [← mirror_add_eq_C_of_mem hm]
    exact dvd_add h1 h2
  exact prime_mod_four_eq_one_of_dvd_C hp hC

/-- For every divisor `d ∣ C(n)`, the number of unordered mirror pairs `{n² + k, mirror n (n² + k)}`
with `1 ≤ k ≤ n` and `d ∣ gcd(n² + k, mirror n (n² + k))` equals `((2n - 1) / d + 1) / 2`. -/
theorem mirror_gcd_pair_count {n d : ℕ} (hd : d ∣ C n) :
    ((Finset.Icc 1 n).filter
      fun k ↦ d ∣ Nat.gcd (n ^ 2 + k) (mirror n (n ^ 2 + k))).card =
      ((2 * n - 1) / d + 1) / 2 := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (C_pos n)
  have hdodd : d % 2 = 1 := odd_of_dvd_odd (Nat.odd_iff.1 (C_odd n)) hd
  set M := ((2 * n - 1) / d + 1) / 2 with hM_def
  rw [← Finset.card_range M]
  -- Biject `j ∈ range M` with `k = n - (2 * j + 1) * d / 2` (so `2n + 1 - 2k = (2j + 1) * d`).
  refine Finset.card_bij'
    (fun k _ ↦ ((2 * n + 1 - 2 * k) / d) / 2)
    (fun j _ ↦ (2 * n + 1 - (2 * j + 1) * d) / 2)
    ?hi ?hj ?left ?right
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hdk⟩
    rw [mirror_gcd_eq (by omega)] at hdk
    have habs : Int.natAbs ((2 * k : ℤ) - (2 * n + 1)) = 2 * n + 1 - 2 * k := by omega
    rw [habs, Nat.dvd_gcd_iff] at hdk
    have hdu : d ∣ 2 * n + 1 - 2 * k := hdk.2
    obtain ⟨q, hq⟩ := hdu
    have hqodd : q % 2 = 1 :=
      odd_of_dvd_odd (a := 2 * n + 1 - 2 * k) (by omega) ⟨d, by rw [hq, mul_comm]⟩
    have hqle : q ≤ (2 * n - 1) / d := by
      rw [Nat.le_div_iff_mul_le hdpos]
      have : 2 * n + 1 - 2 * k ≤ 2 * n - 1 := by omega
      nlinarith
    simp only [Finset.mem_range, hM_def]
    have hdiv : (2 * n + 1 - 2 * k) / d = q := by rw [hq, Nat.mul_div_cancel_left q hdpos]
    rw [hdiv]
    omega
  · intro j hj
    simp only [Finset.mem_range, hM_def] at hj
    have hjle : 2 * j + 1 ≤ (2 * n - 1) / d := by omega
    have hmul : (2 * j + 1) * d ≤ 2 * n - 1 := (Nat.le_div_iff_mul_le hdpos).1 hjle
    have hprod_odd : ((2 * j + 1) * d) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd]
      omega
    set k := (2 * n + 1 - (2 * j + 1) * d) / 2
    have h1 : 1 ≤ k := by
      have : 2 ≤ 2 * n + 1 - (2 * j + 1) * d := by omega
      omega
    have h2 : k ≤ n := by
      have : 1 ≤ (2 * j + 1) * d := by nlinarith
      omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mirror_gcd_eq (by omega)]
    have htwice : 2 * k = 2 * n + 1 - (2 * j + 1) * d := by omega
    have habs : Int.natAbs ((2 * (k : ℤ)) - (2 * n + 1)) = (2 * j + 1) * d := by omega
    rw [habs, Nat.dvd_gcd_iff]
    exact ⟨hd, dvd_mul_left d (2 * j + 1)⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨hk1, hkn⟩, hdk⟩
    rw [mirror_gcd_eq (by omega)] at hdk
    have habs : Int.natAbs ((2 * k : ℤ) - (2 * n + 1)) = 2 * n + 1 - 2 * k := by omega
    rw [habs, Nat.dvd_gcd_iff] at hdk
    obtain ⟨q, hq⟩ := hdk.2
    have hqodd : q % 2 = 1 :=
      odd_of_dvd_odd (a := 2 * n + 1 - 2 * k) (by omega) ⟨d, by rw [hq, mul_comm]⟩
    have hdiv : (2 * n + 1 - 2 * k) / d = q := by rw [hq, Nat.mul_div_cancel_left q hdpos]
    rw [hdiv]
    have : 2 * (q / 2) + 1 = q := by omega
    rw [this, mul_comm q d, ← hq]
    omega
  · intro j hj
    simp only [Finset.mem_range, hM_def] at hj
    have hjle : 2 * j + 1 ≤ (2 * n - 1) / d := by omega
    have hmul : (2 * j + 1) * d ≤ 2 * n - 1 := (Nat.le_div_iff_mul_le hdpos).1 hjle
    have hprod_odd : ((2 * j + 1) * d) % 2 = 1 := by
      rw [Nat.mul_mod, hdodd]
      omega
    have htwice : 2 * ((2 * n + 1 - (2 * j + 1) * d) / 2) = 2 * n + 1 - (2 * j + 1) * d := by
      omega
    have hsub : 2 * n + 1 - 2 * ((2 * n + 1 - (2 * j + 1) * d) / 2) = (2 * j + 1) * d := by
      omega
    rw [hsub, Nat.mul_div_cancel _ hdpos]
    omega

/-- **Sharp Mirror GCD Bound**: for every `n ≥ 1` and `m ∈ I_n`, letting `D = gcd(m, mirror n m)`
and `c = 2n - D`, we have `D ≤ 2n - 1` and `2n ≤ (c + 1)(c + 2)`. -/
theorem mirror_max_gcd_bound {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    let D := Nat.gcd m (mirror n m)
    let c := 2 * n - D
    D ≤ 2 * n - 1 ∧ 2 * n ≤ (c + 1) * (c + 2) := by
  intro D c
  set k := m - n ^ 2 with hk_def
  have hk1 : 1 ≤ k := by have := hm.1; omega
  have hk2 : k ≤ 2 * n := by
    have h1 := hm.1
    have h2 := hm.2
    have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hm_eq : m = n ^ 2 + k := by have := hm.1; omega
  have hD_eq : D = Nat.gcd (C n) (Int.natAbs ((2 * k : ℤ) - (2 * n + 1))) := by
    dsimp only [D]
    rw [hm_eq, mirror_gcd_eq hk2]
  set u := Int.natAbs ((2 * k : ℤ) - (2 * n + 1)) with hu_def
  have hu_pos : 0 < u := by omega
  have hu_le : u ≤ 2 * n - 1 := by omega
  have hD_dvd_u : D ∣ u := hD_eq ▸ Nat.gcd_dvd_right _ _
  have hD_le : D ≤ 2 * n - 1 := (Nat.le_of_dvd hu_pos hD_dvd_u).trans hu_le
  have hD_dvd_C : D ∣ C n := hD_eq ▸ Nat.gcd_dvd_left _ _
  have hDc : D + c = 2 * n := by dsimp only [c]; omega
  have h2C : 2 * C n = D * (D + 2 * c + 2) + ((c + 1) ^ 2 + 1) := by
    rw [C_eq]
    nlinarith [hDc]
  have hD_dvd_2C : D ∣ 2 * C n := dvd_mul_of_dvd_right hD_dvd_C 2
  have hD_dvd_quad : D ∣ (c + 1) ^ 2 + 1 := by
    rw [h2C] at hD_dvd_2C
    exact (Nat.dvd_add_right (dvd_mul_right D _)).1 hD_dvd_2C
  have hD_le_quad : D ≤ (c + 1) ^ 2 + 1 := Nat.le_of_dvd (by positivity) hD_dvd_quad
  refine ⟨hD_le, ?_⟩
  nlinarith [hDc, hD_le_quad]

/-- **Exact Equality Family**: for every odd `c`, setting `n = (c + 1)(c + 2) / 2` and
`D = (c + 1)² + 1` gives `2n = (c + 1)(c + 2)`, `D = 2n - c`, `D ∣ C(n)`, and a witness
`m ∈ I_n` with `gcd(m, mirror n m) = D`. -/
theorem mirror_max_gcd_equality_family {c : ℕ} (hc : Odd c) :
    let n := (c + 1) * (c + 2) / 2
    let D := (c + 1) ^ 2 + 1
    2 * n = (c + 1) * (c + 2) ∧ D = 2 * n - c ∧ D ∣ C n ∧
      ∃ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.gcd m (mirror n m) = D := by
  intro n D
  obtain ⟨j, rfl⟩ := hc
  have h2n : 2 * n = (2 * j + 1 + 1) * (2 * j + 1 + 2) := by
    dsimp only [n]
    have : (2 * j + 1 + 1) * (2 * j + 1 + 2) = 2 * ((j + 1) * (2 * j + 3)) := by ring
    omega
  have hD_add : D + (2 * j + 1) = 2 * n := by
    dsimp only [D]
    have : (2 * j + 1 + 1) * (2 * j + 1 + 2) = (2 * j + 1 + 1) ^ 2 + 1 + (2 * j + 1) := by ring
    omega
  have hD_eq : D = 2 * n - (2 * j + 1) := by omega
  have hD_odd : D % 2 = 1 := by
    dsimp only [D]
    have : (2 * j + 1 + 1) ^ 2 + 1 = 2 * (2 * (j + 1) ^ 2) + 1 := by ring
    omega
  have h2C : 2 * C n = D * (D + 2 * (2 * j + 1) + 3) := by
    rw [C_eq]
    dsimp only [D]
    nlinarith [h2n]
  have hD_dvd_2C : D ∣ 2 * C n := ⟨D + 2 * (2 * j + 1) + 3, h2C⟩
  have hD_cop2 : Nat.Coprime D 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    exact hD_odd
  have hD_dvd_C : D ∣ C n := (Nat.Coprime.dvd_mul_left hD_cop2).1 hD_dvd_2C
  refine ⟨h2n, hD_eq, hD_dvd_C, n ^ 2 + (j + 1), ?_, ?_⟩
  · simp only [Set.mem_Ioo]
    constructor
    · omega
    · nlinarith [h2n]
  · have hk2 : j + 1 ≤ 2 * n := by nlinarith [h2n]
    rw [mirror_gcd_eq hk2]
    have habs : Int.natAbs ((2 * ((j + 1 : ℕ) : ℤ)) - (2 * n + 1)) = D := by
      push_cast
      omega
    rw [habs, Nat.gcd_eq_right hD_dvd_C]

/-- **Exact Equality Characterization**: for `n ≥ 1` and `D : ℕ`, the sharp mirror GCD bound
`2n = (2n - D + 1)(2n - D + 2)` is attained by some `m ∈ I_n` with `gcd(m, mirror n m) = D`
if and only if `n = (c + 1)(c + 2) / 2` and `D = (c + 1)² + 1` for some odd `c`. -/
theorem mirror_max_gcd_equality_iff {n D : ℕ} (hn : 1 ≤ n) :
    ((∃ m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.gcd m (mirror n m) = D) ∧
      2 * n = (2 * n - D + 1) * (2 * n - D + 2)) ↔
    ∃ c : ℕ, Odd c ∧ n = (c + 1) * (c + 2) / 2 ∧ D = (c + 1) ^ 2 + 1 := by
  constructor
  · rintro ⟨⟨m, hm, hD⟩, heq⟩
    have hbd := mirror_max_gcd_bound hn hm
    rw [hD] at hbd
    set c := 2 * n - D with hc_def
    have hDc : D + c = 2 * n := by omega
    have hD_dvd_C : D ∣ C n := by
      rw [← hD, ← mirror_add_eq_C_of_mem hm]
      exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hD_odd : D % 2 = 1 := odd_of_dvd_odd (Nat.odd_iff.1 (C_odd n)) hD_dvd_C
    have hc_odd : Odd c := by rw [Nat.odd_iff]; omega
    refine ⟨c, hc_odd, ?_, ?_⟩
    · omega
    · nlinarith [heq, hDc]
  · rintro ⟨c, hc, rfl, rfl⟩
    obtain ⟨h2n, hD_eq, _, hm⟩ := mirror_max_gcd_equality_family hc
    refine ⟨hm, ?_⟩
    have hsub : 2 * ((c + 1) * (c + 2) / 2) - ((c + 1) ^ 2 + 1) = c := by omega
    rw [hsub]
    exact h2n

/-- **Biquadratic Splitting Law**: for `m = n² + k ∈ I_n` and every prime `p ∣ m` not dividing
`n(n + 1)` (automatically an odd prime), both `-k` and `2n + 1 - k` are nonzero squares
modulo `p`, so their Legendre symbols are both `+1`. -/
theorem mirror_biquadratic_splitting {n k p : ℕ} [hp : Fact p.Prime]
    (hk : k ≤ 2 * n) (hpm : p ∣ n ^ 2 + k) (hpn : ¬ p ∣ n * (n + 1)) :
    legendreSym p (-(k : ℤ)) = 1 ∧ legendreSym p ((2 * n + 1 - k : ℕ) : ℤ) = 1 := by
  have hnot_n : ¬ p ∣ n := fun h ↦ hpn (dvd_mul_of_dvd_left h _)
  have hnot_n1 : ¬ p ∣ n + 1 := fun h ↦ hpn (dvd_mul_of_dvd_right h _)
  have hn0 : (n : ZMod p) ≠ 0 := fun h ↦ hnot_n ((ZMod.natCast_eq_zero_iff n p).1 h)
  have hn10 : ((n + 1 : ℕ) : ZMod p) ≠ 0 :=
    fun h ↦ hnot_n1 ((ZMod.natCast_eq_zero_iff (n + 1) p).1 h)
  have hm0 : ((n ^ 2 + k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hpm
  have hnegk : ((-(k : ℤ) : ℤ) : ZMod p) = (n : ZMod p) ^ 2 := by
    push_cast at hm0 ⊢
    linear_combination -hm0
  have hmir : (((2 * n + 1 - k : ℕ) : ℤ) : ZMod p) = ((n + 1 : ℕ) : ZMod p) ^ 2 := by
    have hnat : (n ^ 2 + k) + (2 * n + 1 - k) = (n + 1) ^ 2 := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      omega
    have hcast := congrArg (fun x : ℕ ↦ (x : ZMod p)) hnat
    push_cast at hcast ⊢
    rw [show ((n : ZMod p) ^ 2 + (k : ZMod p)) = 0 by simpa using hm0, zero_add] at hcast
    exact hcast
  constructor
  · rw [legendreSym.eq_one_iff p (by rw [hnegk]; exact pow_ne_zero 2 hn0), hnegk]
    exact ⟨(n : ZMod p), by ring⟩
  · rw [legendreSym.eq_one_iff p (by rw [hmir]; exact pow_ne_zero 2 hn10), hmir]
    exact ⟨((n + 1 : ℕ) : ZMod p), by ring⟩

/-- **Fermat Mirror Slice Compositeness**: for `n ≥ 2` and `1 ≤ t ≤ ⌊√(2n)⌋` with `t < n`,
`mirror n (n² + t²) = (n + 1 - t)(n + 1 + t)` is composite. -/
theorem mirror_fermat_slice_composite {n t : ℕ} (hn : 2 ≤ n) (ht1 : 1 ≤ t)
    (ht2 : t ≤ Nat.sqrt (2 * n)) (htn : t < n) :
    mirror n (n ^ 2 + t ^ 2) = (n + 1 - t) * (n + 1 + t) ∧
      ¬ (mirror n (n ^ 2 + t ^ 2)).Prime ∧ 2 ≤ mirror n (n ^ 2 + t ^ 2) := by
  have htsq : t ^ 2 ≤ 2 * n := by
    have := Nat.mul_le_mul ht2 ht2
    calc t ^ 2 = t * t := sq t
      _ ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := this
      _ ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hfac : mirror n (n ^ 2 + t ^ 2) = (n + 1 - t) * (n + 1 + t) := by
    rw [mirror_eq_C_sub, C_eq]
    zify [show n ^ 2 + t ^ 2 ≤ 2 * n ^ 2 + 2 * n + 1 by omega, show t ≤ n + 1 by omega]
    ring
  have ha : 2 ≤ n + 1 - t := by omega
  have hb : 2 ≤ n + 1 + t := by omega
  refine ⟨hfac, ?_, ?_⟩
  · rw [hfac]
    exact Nat.not_prime_mul (by omega) (by omega)
  · rw [hfac]
    nlinarith

/-! ### Part 2: Lorentzian Hyperbolic Layer Bijection & Exact `√2 - 1` Phase Transition -/

/-- Nontrivial ordered factor pairs of integers in `I_n = (n², n² + 2n]`. -/
def FactorPairs (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 2 ≤ p.1 ∧ p.1 ≤ p.2 ∧ n ^ 2 < p.1 * p.2 ∧ p.1 * p.2 ≤ n ^ 2 + 2 * n}

/-- Lorentzian hyperbolic lattice points `(r, d)` representing `4ab = (2n + r)² - d²`. -/
def LorentzShell (n : ℕ) : Set (ℕ × ℕ) :=
  {q | 1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 + 4 ≤ 2 * n + q.1 ∧ (q.1 + q.2) % 2 = 0 ∧
    4 * n ^ 2 < (2 * n + q.1) ^ 2 - q.2 ^ 2 ∧
    (2 * n + q.1) ^ 2 - q.2 ^ 2 ≤ 4 * (n ^ 2 + 2 * n)}

instance (n : ℕ) (q : ℕ × ℕ) : Decidable (q ∈ LorentzShell n) := by
  unfold LorentzShell
  change Decidable (1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 + 4 ≤ 2 * n + q.1 ∧ (q.1 + q.2) % 2 = 0 ∧
    4 * n ^ 2 < (2 * n + q.1) ^ 2 - q.2 ^ 2 ∧
    (2 * n + q.1) ^ 2 - q.2 ^ 2 ≤ 4 * (n ^ 2 + 2 * n))
  infer_instance

/-- Map a factor pair `(a, b)` to its Lorentzian coordinates `(r, d) = (a + b - 2n, b - a)`. -/
def toLorentz (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + p.2 - 2 * n, p.2 - p.1)

/-- Map Lorentzian coordinates `(r, d)` back to `(a, b) = ((2n + r - d) / 2, (2n + r + d) / 2)`. -/
def fromLorentz (n : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  ((2 * n + q.1 - q.2) / 2, (2 * n + q.1 + q.2) / 2)

/-- The integer `ab = ((2n + r)² - d²) / 4` associated to a Lorentzian lattice point `(r, d)`. -/
def lorentzProduct (n r d : ℕ) : ℕ :=
  ((2 * n + r) ^ 2 - d ^ 2) / 4

/-- The finite set of `d`-coordinates in Lorentzian layer `r` of `I_n`. -/
def lorentzLayer (n r : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * n + r)).filter fun d ↦ (r, d) ∈ LorentzShell n

lemma mem_lorentzLayer_iff {n r d : ℕ} :
    d ∈ lorentzLayer n r ↔ (r, d) ∈ LorentzShell n := by
  simp only [lorentzLayer, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  exact ⟨h.2.1, by have := h.2.2.1; omega⟩

lemma factorPairs_bounds {n a b : ℕ} (h : (a, b) ∈ FactorPairs n) :
    a ≤ n ∧ n < b ∧ 2 * n < a + b := by
  dsimp [FactorPairs] at h
  rcases h with ⟨ha2, hab, hlo, hhi⟩
  have han : a ≤ n := by
    by_contra! hgt
    have : (n + 1) ^ 2 ≤ a * b := by nlinarith
    nlinarith
  have hbn : n < b := by
    by_contra! hle
    have : a * b ≤ n ^ 2 := by nlinarith
    omega
  have hsum : 2 * n < a + b := by
    have h4 := four_mul_le_add_sq a b
    have : (2 * n) ^ 2 < (a + b) ^ 2 := by nlinarith
    nlinarith
  exact ⟨han, hbn, hsum⟩

lemma toLorentz_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ FactorPairs n) :
    toLorentz n p ∈ LorentzShell n := by
  rcases p with ⟨a, b⟩
  have ⟨han, hbn, hsum⟩ := factorPairs_bounds hp
  dsimp [FactorPairs] at hp
  rcases hp with ⟨ha2, hab, hlo, hhi⟩
  have hsq : (a + b) ^ 2 - (b - a) ^ 2 = 4 * (a * b) := by
    have hle : (b - a) ^ 2 ≤ (a + b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    zify [hab, hle]
    ring
  have h1 : 2 * n + (a + b - 2 * n) = a + b := by omega
  dsimp [LorentzShell, toLorentz]
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [h1, hsq]; omega
  · rw [h1, hsq]; omega

lemma fromLorentz_mem {n : ℕ} {q : ℕ × ℕ} (hq : q ∈ LorentzShell n) :
    fromLorentz n q ∈ FactorPairs n := by
  rcases q with ⟨r, d⟩
  dsimp [LorentzShell] at hq
  rcases hq with ⟨hr1, hd1, hgap, hpar, hlo, hhi⟩
  have h2a : 2 * ((2 * n + r - d) / 2) = 2 * n + r - d := by omega
  have h2b : 2 * ((2 * n + r + d) / 2) = 2 * n + r + d := by omega
  have hprod : 4 * (((2 * n + r - d) / 2) * ((2 * n + r + d) / 2)) = (2 * n + r) ^ 2 - d ^ 2 := by
    have hmul : (2 * ((2 * n + r - d) / 2)) * (2 * ((2 * n + r + d) / 2)) =
        (2 * n + r - d) * (2 * n + r + d) := by rw [h2a, h2b]
    have hsq : d ^ 2 ≤ (2 * n + r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiff : (2 * n + r - d) * (2 * n + r + d) = (2 * n + r) ^ 2 - d ^ 2 := by
      zify [show d ≤ 2 * n + r by omega, hsq]
      ring
    linarith
  dsimp [FactorPairs, fromLorentz]
  refine ⟨by omega, by omega, by omega, by omega⟩

lemma fromLorentz_product {n r d : ℕ} (hq : (r, d) ∈ LorentzShell n) :
    (fromLorentz n (r, d)).1 * (fromLorentz n (r, d)).2 = lorentzProduct n r d := by
  dsimp [LorentzShell] at hq
  rcases hq with ⟨_, _, hgap, hpar, _, _⟩
  have h2a : 2 * ((2 * n + r - d) / 2) = 2 * n + r - d := by omega
  have h2b : 2 * ((2 * n + r + d) / 2) = 2 * n + r + d := by omega
  have hprod : 4 * (((2 * n + r - d) / 2) * ((2 * n + r + d) / 2)) = (2 * n + r) ^ 2 - d ^ 2 := by
    have hmul : (2 * ((2 * n + r - d) / 2)) * (2 * ((2 * n + r + d) / 2)) =
        (2 * n + r - d) * (2 * n + r + d) := by rw [h2a, h2b]
    have hsq : d ^ 2 ≤ (2 * n + r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hdiff : (2 * n + r - d) * (2 * n + r + d) = (2 * n + r) ^ 2 - d ^ 2 := by
      zify [show d ≤ 2 * n + r by omega, hsq]
      ring
    linarith
  dsimp [fromLorentz, lorentzProduct]
  omega

/-- **Lorentzian Hyperbolic Layer Bijection**: `toLorentz n` and `fromLorentz n` are
mutually inverse bijections between `FactorPairs n` and `LorentzShell n`. -/
def lorentz_layer_bijection (n : ℕ) : FactorPairs n ≃ LorentzShell n where
  toFun p := ⟨toLorentz n p.1, toLorentz_mem p.2⟩
  invFun q := ⟨fromLorentz n q.1, fromLorentz_mem q.2⟩
  left_inv := by
    rintro ⟨⟨a, b⟩, hp⟩
    have ⟨_, _, hsum⟩ := factorPairs_bounds hp
    rcases hp with ⟨_, hab, _, _⟩
    apply Subtype.ext
    dsimp [toLorentz, fromLorentz]
    ext <;> omega
  right_inv := by
    rintro ⟨⟨r, d⟩, hq⟩
    rcases hq with ⟨_, _, hgap, hpar, _, _⟩
    apply Subtype.ext
    dsimp [toLorentz, fromLorentz]
    ext <;> omega

/-- Every Lorentzian layer `r ≥ 1` of `I_n` (`n ≥ 1`) contains at most `⌊√(2n)⌋` lattice points. -/
theorem lorentz_layer_size_le_sqrt {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    (lorentzLayer n r).card ≤ Nat.sqrt (2 * n) := by
  set S := lorentzLayer n r with hS_def
  set s := Nat.sqrt (2 * n) with hs_def
  by_cases hne : S.Nonempty
  · by_contra! hgt
    have hs1 : 1 ≤ s := by
      rw [hs_def, Nat.le_sqrt]
      omega
    have h2n_le : 2 * n ≤ s ^ 2 + 2 * s := by
      have := Nat.lt_succ_sqrt (2 * n)
      nlinarith
    set dmin := S.min' hne
    set dmax := S.max' hne
    have hmin_mem : (r, dmin) ∈ LorentzShell n := mem_lorentzLayer_iff.1 (Finset.min'_mem S hne)
    have hmax_mem : (r, dmax) ∈ LorentzShell n := mem_lorentzLayer_iff.1 (Finset.max'_mem S hne)
    dsimp [LorentzShell] at hmin_mem hmax_mem
    -- Every `d ∈ S` has the same parity as `dmin` and lies in `[dmin, dmax]`,
    -- so `d ↦ (d - dmin) / 2` injects `S` into `range ((dmax - dmin) / 2 + 1)`.
    have hcard_le : S.card ≤ (dmax - dmin) / 2 + 1 := by
      have hinj : Set.InjOn (fun d ↦ (d - dmin) / 2) S := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := mem_lorentzLayer_iff.1 hx
        have hy' := mem_lorentzLayer_iff.1 hy
        dsimp [LorentzShell] at hx' hy'
        have hxmin : dmin ≤ x := Finset.min'_le S x hx
        have hymin : dmin ≤ y := Finset.min'_le S y hy
        have hpx : (r + x) % 2 = 0 := hx'.2.2.2.1
        have hpy : (r + y) % 2 = 0 := hy'.2.2.2.1
        have hpmin : (r + dmin) % 2 = 0 := hmin_mem.2.2.2.1
        omega
      have hsub : S.image (fun d ↦ (d - dmin) / 2) ⊆ Finset.range ((dmax - dmin) / 2 + 1) := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨d, hd, rfl⟩
        have hdmax : d ≤ dmax := Finset.le_max' S d hd
        rw [Finset.mem_range]
        omega
      calc S.card = (S.image (fun d ↦ (d - dmin) / 2)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range ((dmax - dmin) / 2 + 1)).card := Finset.card_le_card hsub
        _ = (dmax - dmin) / 2 + 1 := Finset.card_range _
    have hd_gap : dmin + 2 * s ≤ dmax := by
      have : s + 1 ≤ (dmax - dmin) / 2 + 1 := by omega
      have hmin_le : dmin ≤ dmax := Finset.min'_le S dmax (Finset.max'_mem S hne)
      omega
    have hmax_sq : dmax ^ 2 < 4 * n * r + r ^ 2 := by
      have hlo := hmax_mem.2.2.2.2.1
      have hle : dmax ≤ 2 * n + r := by have := hmax_mem.2.2.1; omega
      have hsq : dmax ^ 2 ≤ (2 * n + r) ^ 2 := Nat.pow_le_pow_left hle 2
      have hexp : (2 * n + r) ^ 2 = 4 * n ^ 2 + 4 * n * r + r ^ 2 := by ring
      omega
    rcases lt_or_ge r 2 with hr1 | hr2
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      have hdmin1 : 1 ≤ dmin := hmin_mem.2.1
      have hsq_gap : (1 + 2 * s) ^ 2 ≤ dmax ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith only [h2n_le, hsq_gap, hmax_sq, hs1]
    · have hmin_lb : 4 * n * (r - 2) + r ^ 2 ≤ dmin ^ 2 := by
        have hhi := hmin_mem.2.2.2.2.2
        have hle : dmin ≤ 2 * n + r := by have := hmin_mem.2.2.1; omega
        have hsq : dmin ^ 2 ≤ (2 * n + r) ^ 2 := Nat.pow_le_pow_left hle 2
        have hexp : (2 * n + r) ^ 2 = 4 * n ^ 2 + 4 * n * r + r ^ 2 := by ring
        have hsub : 4 * n * r = 4 * n * (r - 2) + 8 * n := by
          have : r = (r - 2) + 2 := by omega
          nlinarith only [this]
        omega
      have hdmin2 : 2 ≤ dmin := by
        rcases eq_or_lt_of_le hr2 with rfl | hr3
        · have hd1 : 1 ≤ dmin := hmin_mem.2.1
          have hpar : (2 + dmin) % 2 = 0 := hmin_mem.2.2.2.1
          omega
        · have h13 : 4 ≤ dmin ^ 2 := by
            have hrm : 1 ≤ r - 2 := by omega
            nlinarith only [hmin_lb, hrm, hn]
          nlinarith only [h13]
      have hdiff : dmax ^ 2 < dmin ^ 2 + 8 * n := by
        have hsub : 4 * n * r = 4 * n * (r - 2) + 8 * n := by
          have : r = (r - 2) + 2 := by omega
          nlinarith only [this]
        omega
      have hsq_gap : (dmin + 2 * s) ^ 2 ≤ dmax ^ 2 := Nat.pow_le_pow_left hd_gap 2
      nlinarith only [h2n_le, hdmin2, hdiff, hsq_gap, hs1]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **Layer `r = 2` Exact Characterization**: for `n ≥ 3`, Lorentzian layer `r = 2` has exact
size `⌊√(2n)⌋`, and its products equal precisely the Fermat mirror slice
`{mirror n (n² + t²) : 1 ≤ t ≤ ⌊√(2n)⌋}`. -/
theorem lorentz_layer_two_eq_fermat_mirrors {n : ℕ} (hn : 3 ≤ n) :
    (lorentzLayer n 2).card = Nat.sqrt (2 * n) ∧
      (lorentzLayer n 2).image (fun d ↦ lorentzProduct n 2 d) =
        (Finset.Icc 1 (Nat.sqrt (2 * n))).image (fun t ↦ mirror n (n ^ 2 + t ^ 2)) := by
  have hsqrt_lt : Nat.sqrt (2 * n) < n := by
    rw [Nat.sqrt_lt']
    nlinarith
  have hlayer_eq : lorentzLayer n 2 = (Finset.Icc 1 (Nat.sqrt (2 * n))).image (fun t ↦ 2 * t) := by
    ext d
    rw [mem_lorentzLayer_iff, Finset.mem_image]
    constructor
    · intro hd
      dsimp [LorentzShell] at hd
      rcases hd with ⟨_, hd1, hgap, hpar, hlo, _⟩
      refine ⟨d / 2, ?_, by omega⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      rw [Nat.le_sqrt]
      have hd_even : d = 2 * (d / 2) := by omega
      have hle : d ≤ 2 * n + 2 := by omega
      have hsq : d ^ 2 ≤ (2 * n + 2) ^ 2 := Nat.pow_le_pow_left hle 2
      have hexp : (2 * n + 2) ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by ring
      have hd_sq : d ^ 2 < 8 * n + 4 := by omega
      nlinarith
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_Icc] at ht
      have htsq : t ^ 2 ≤ 2 * n := by
        have := Nat.mul_le_mul ht.2 ht.2
        calc t ^ 2 = t * t := sq t
          _ ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := this
          _ ≤ 2 * n := Nat.sqrt_le (2 * n)
      have htle : 2 * t ≤ 2 * n + 2 := by omega
      have hsq : (2 * t) ^ 2 ≤ (2 * n + 2) ^ 2 := Nat.pow_le_pow_left htle 2
      have hsub : (2 * n + 2) ^ 2 - (2 * t) ^ 2 = 4 * n ^ 2 + 8 * n + 4 - 4 * t ^ 2 := by
        have h1 : (2 * n + 2) ^ 2 = 4 * n ^ 2 + 8 * n + 4 := by ring
        have h2 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
        rw [h1, h2]
      dsimp [LorentzShell]
      refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
      · rw [hsub]; omega
      · rw [hsub]; have : 1 ≤ t ^ 2 := by nlinarith
        omega
  constructor
  · rw [hlayer_eq, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
    simp
  · rw [hlayer_eq, Finset.image_image]
    refine Finset.image_congr fun t ht ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc] at ht
    have htsq : t ^ 2 ≤ 2 * n := by
      have := Nat.mul_le_mul ht.2 ht.2
      calc t ^ 2 = t * t := sq t
        _ ≤ Nat.sqrt (2 * n) * Nat.sqrt (2 * n) := this
        _ ≤ 2 * n := Nat.sqrt_le (2 * n)
    dsimp only [Function.comp_apply, lorentzProduct]
    rw [mirror_eq_C_sub, C_eq]
    have hsq : (2 * t) ^ 2 ≤ (2 * n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hnum : (2 * n + 2) ^ 2 - (2 * t) ^ 2 = 4 * (2 * n ^ 2 + 2 * n + 1 - (n ^ 2 + t ^ 2)) := by
      zify [hsq, show n ^ 2 + t ^ 2 ≤ 2 * n ^ 2 + 2 * n + 1 by omega]
      ring
    omega

/-- **Next-Level Pronic Layer Identity**: for every `n ≥ 2`, the `n` unordered mirror products
of `I_n` are identically the products of Lorentzian layer `r = 1` of `I_{P(n)}`. -/
theorem mirror_products_eq_pronic_layer_one {n : ℕ} (hn : 2 ≤ n) :
    (Finset.Icc (n ^ 2 + 1) (n ^ 2 + n)).image (fun m ↦ m * mirror n m) =
      (lorentzLayer (P n) 1).image (fun d ↦ lorentzProduct (P n) 1 d) := by
  have hPn_ge : 2 * n ≤ 2 * P n := by unfold P; nlinarith
  have hlayer : lorentzLayer (P n) 1 =
      (Finset.Icc 1 n).image (fun k ↦ 2 * n + 1 - 2 * k) := by
    ext d
    rw [mem_lorentzLayer_iff, Finset.mem_image]
    constructor
    · intro hd
      dsimp [LorentzShell] at hd
      rcases hd with ⟨_, hd1, hgap, hpar, hlo, _⟩
      have hd_le : d ≤ 2 * P n + 1 := by omega
      have hsq : d ^ 2 ≤ (2 * P n + 1) ^ 2 := Nat.pow_le_pow_left hd_le 2
      have hexp : (2 * P n + 1) ^ 2 = 4 * P n ^ 2 + 4 * P n + 1 := by ring
      have hd_sq : d ^ 2 < 4 * P n + 1 := by omega
      have hd_lt : d < 2 * n + 1 := by
        have h4P : 4 * P n + 1 = (2 * n + 1) ^ 2 := by unfold P; ring
        rw [h4P] at hd_sq
        nlinarith
      refine ⟨(2 * n + 1 - d) / 2, ?_, by omega⟩
      rw [Finset.mem_Icc]
      omega
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hd_le : 2 * n + 1 - 2 * k ≤ 2 * P n + 1 := by omega
      have h4P : 4 * P n + 1 = (2 * n + 1) ^ 2 := by unfold P; ring
      have hd_sq : (2 * n + 1 - 2 * k) ^ 2 < 4 * P n + 1 := by
        rw [h4P]
        have : 2 * n + 1 - 2 * k < 2 * n + 1 := by omega
        nlinarith
      have hsq : (2 * n + 1 - 2 * k) ^ 2 ≤ (2 * P n + 1) ^ 2 := Nat.pow_le_pow_left hd_le 2
      have hexp : (2 * P n + 1) ^ 2 = 4 * P n ^ 2 + 4 * P n + 1 := by ring
      have hgap_bd : 2 * n + 1 - 2 * k + 4 ≤ 2 * P n + 1 := by
        have : 2 * n + 4 ≤ 2 * P n + 2 := by unfold P; nlinarith
        omega
      dsimp [LorentzShell]
      refine ⟨by omega, by omega, hgap_bd, by omega, ?_, ?_⟩
      · omega
      · have h1 : 1 ≤ (2 * n + 1 - 2 * k) ^ 2 := by
          have : 1 ≤ 2 * n + 1 - 2 * k := by omega
          nlinarith
        omega
  have hnum_id : ∀ k, 1 ≤ k → k ≤ n →
      (2 * P n + 1) ^ 2 - (2 * n + 1 - 2 * k) ^ 2 =
        4 * ((P n) ^ 2 + k * (2 * n + 1 - k)) := by
    intro k hk1 hkn
    have hsq : (2 * n + 1 - 2 * k) ^ 2 ≤ (2 * P n + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    zify [hsq, show 2 * k ≤ 2 * n + 1 by omega, show k ≤ 2 * n + 1 by omega]
    unfold P
    push_cast
    ring
  rw [hlayer, Finset.image_image]
  ext x
  simp only [Finset.mem_image, Finset.mem_Icc, Function.comp_apply]
  constructor
  · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
    refine ⟨m - n ^ 2, ⟨by omega, by omega⟩, ?_⟩
    set k := m - n ^ 2
    have hm_eq : m = n ^ 2 + k := by omega
    rw [hm_eq, mirror_product_identity (by omega)]
    dsimp only [lorentzProduct]
    rw [hnum_id k (by omega) (by omega)]
    omega
  · rintro ⟨k, ⟨hk1, hkn⟩, rfl⟩
    refine ⟨n ^ 2 + k, ⟨by omega, by omega⟩, ?_⟩
    rw [mirror_product_identity (by omega)]
    dsimp only [lorentzProduct]
    rw [hnum_id k hk1 hkn]
    omega

/-- The set of Lorentzian layers containing a factorization of `m ∈ I_n`. -/
def factorLayers (n m : ℕ) : Finset ℕ :=
  ((Finset.Icc 2 n).filter fun a ↦ a ∣ m).image fun a ↦ a + m / a - 2 * n

/-- `factorLayers n m` consists of precisely those layers `r` containing a Lorentzian
lattice point `(r, d)` with product `m`. -/
lemma mem_factorLayers_iff {n m r : ℕ} (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    r ∈ factorLayers n m ↔ ∃ d, (r, d) ∈ LorentzShell n ∧ lorentzProduct n r d = m := by
  simp only [factorLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨⟨ha2, han⟩, ham⟩, rfl⟩
    set b := m / a
    have hab_eq : a * b = m := Nat.mul_div_cancel' ham
    have hbn : n < b := by
      by_contra! hle
      have : a * b ≤ n ^ 2 := by nlinarith
      have := hm.1
      omega
    have hfp : (a, b) ∈ FactorPairs n :=
      ⟨ha2, by omega, by rw [hab_eq]; exact hm.1, by rw [hab_eq]; have := hm.2; nlinarith⟩
    have hlor := toLorentz_mem hfp
    refine ⟨b - a, hlor, ?_⟩
    have hback := (lorentz_layer_bijection n).left_inv ⟨(a, b), hfp⟩
    have hfb : fromLorentz n (toLorentz n (a, b)) = (a, b) := congrArg Subtype.val hback
    have hpr := fromLorentz_product hlor
    dsimp [toLorentz] at hfb hpr
    rw [hfb] at hpr
    rw [← hpr, hab_eq]
  · rintro ⟨d, hlor, hprod⟩
    set p := fromLorentz n (r, d)
    have hfp : p ∈ FactorPairs n := fromLorentz_mem hlor
    have hp_mul : p.1 * p.2 = m := by
      have hpr : p.1 * p.2 = lorentzProduct n r d := fromLorentz_product hlor
      omega
    have ⟨han, _, _⟩ := factorPairs_bounds hfp
    have hback := (lorentz_layer_bijection n).right_inv ⟨(r, d), hlor⟩
    have hto : toLorentz n p = (r, d) := congrArg Subtype.val hback
    have hdiv : p.1 ∣ m := ⟨p.2, hp_mul.symm⟩
    have hp2_eq : m / p.1 = p.2 := by
      rw [← hp_mul, Nat.mul_div_cancel_left p.2 (by have := hfp.1; omega)]
    refine ⟨p.1, ⟨⟨hfp.1, han⟩, hdiv⟩, ?_⟩
    rw [hp2_eq]
    exact congrArg Prod.fst hto

/-- **Lorentzian Multiplicity Equals Divisor Count**: every `m ∈ I_n` appears in exactly
`d(m) / 2 - 1` distinct Lorentzian layers. -/
theorem lorentz_multiplicity_eq_divisors {n m : ℕ}
    (hm : m ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    (factorLayers n m).card = m.divisors.card / 2 - 1 := by
  have hm0 : m ≠ 0 := by have := hm.1; omega
  have hn1 : 1 ≤ n := by
    by_contra! h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h1 := hm.1
    have h2 := hm.2
    omega
  -- `a ↦ a + m / a - 2n` is strictly decreasing (hence injective) on divisors `a ∈ [2, n]`.
  have hinj : Set.InjOn (fun a ↦ a + m / a - 2 * n) ((Finset.Icc 2 n).filter fun a ↦ a ∣ m) := by
    intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha₁ ha₂
    by_contra hne
    have hstep : ∀ x y : ℕ, 2 ≤ x → x < y → y ≤ n → x ∣ m → y ∣ m →
        y + m / y - 2 * n < x + m / x - 2 * n := by
      intro x y hx hxy hyn hxm hym
      have hxb : x * (m / x) = m := Nat.mul_div_cancel' hxm
      have hyb : y * (m / y) = m := Nat.mul_div_cancel' hym
      have hxy_lt : x * y < m := by
        have : x * y ≤ n ^ 2 := by nlinarith
        exact this.trans_lt hm.1
      have hsum_gt : 2 * n < y + m / y := by
        have h4 := four_mul_le_add_sq y (m / y)
        have hlo : n ^ 2 < y * (m / y) := by rw [hyb]; exact hm.1
        have hsq : (2 * n) ^ 2 < (y + m / y) ^ 2 := by nlinarith
        nlinarith
      have hdiff_pos : y + m / y < x + m / x := by
        have hmul : x * y * (y + m / y) < x * y * (x + m / x) := by
          have h1 : x * y * (x + m / x) = x * y * x + y * m := by
            calc x * y * (x + m / x) = x * y * x + y * (x * (m / x)) := by ring
              _ = x * y * x + y * m := by rw [hxb]
          have h2 : x * y * (y + m / y) = x * y * y + x * m := by
            calc x * y * (y + m / y) = x * y * y + x * (y * (m / y)) := by ring
              _ = x * y * y + x * m := by rw [hyb]
          rw [h1, h2]
          nlinarith
        exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd heq (ne_of_gt (hstep a₁ a₂ ha₁.1.1 hlt ha₂.1.2 ha₁.2 ha₂.2))
    · exact absurd heq (ne_of_lt (hstep a₂ a₁ ha₂.1.1 hgt ha₁.1.2 ha₂.2 ha₁.2))
  rw [factorLayers, Finset.card_image_of_injOn hinj]
  -- Split `m.divisors` into `low = {a ∣ m : a ≤ n}` and `high = {a ∣ m : n < a}`.
  set low := m.divisors.filter (· ≤ n)
  set high := m.divisors.filter (n < ·)
  have hdisj : Disjoint low high := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2
    omega
  have hunion : low ∪ high = m.divisors := by
    ext a
    simp only [low, high, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases le_or_gt a n with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_eq : low.card = high.card := by
    refine Finset.card_bij' (fun a _ ↦ m / a) (fun b _ ↦ m / b) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [low, high, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      have ha_mul : a * (m / a) = m := Nat.mul_div_cancel' ha.1.1
      refine ⟨⟨Nat.div_dvd_of_dvd ha.1.1, hm0⟩, ?_⟩
      by_contra! hle
      have : a * (m / a) ≤ n ^ 2 := by nlinarith [ha.2]
      have := hm.1
      omega
    · intro b hb
      simp only [low, high, Finset.mem_filter, Nat.mem_divisors] at hb ⊢
      have hb_mul : b * (m / b) = m := Nat.mul_div_cancel' hb.1.1
      refine ⟨⟨Nat.div_dvd_of_dvd hb.1.1, hm0⟩, ?_⟩
      by_contra! hgt
      have : (n + 1) ^ 2 ≤ b * (m / b) := by nlinarith [hb.2]
      have := hm.2
      omega
    · intro a ha
      simp only [low, Finset.mem_filter, Nat.mem_divisors] at ha
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (Nat.pos_of_ne_zero hm0)
      exact Nat.div_div_self ha.1.1 hm0
    · intro b hb
      simp only [high, Finset.mem_filter, Nat.mem_divisors] at hb
      exact Nat.div_div_self hb.1.1 hm0
  have hlow_card : low.card = m.divisors.card / 2 := by
    have hsum : m.divisors.card = low.card + high.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    omega
  have h1_mem : 1 ∈ low := by
    simp only [low, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd m, hm0⟩, hn1⟩
  have herase : ((Finset.Icc 2 n).filter fun a ↦ a ∣ m) = low.erase 1 := by
    ext a
    simp only [low, Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ha2, han⟩, ham⟩
      exact ⟨by omega, ⟨ham, hm0⟩, han⟩
    · rintro ⟨ha1, ⟨ham, _⟩, han⟩
      have hapos : 0 < a := Nat.pos_of_dvd_of_pos ham (Nat.pos_of_ne_zero hm0)
      exact ⟨⟨by omega, han⟩, ham⟩
  rw [herase, Finset.card_erase_of_mem h1_mem, hlow_card]

/-! #### Exact `√2 - 1` Phase Transition and Closed Formula `L(n)` -/

/-- Lower endpoint of the Lorentzian layer interval generated by factor row `a`. -/
def rowLo (n a : ℕ) : ℕ := a + n ^ 2 / a + 1 - 2 * n

/-- Upper endpoint of the Lorentzian layer interval generated by factor row `a`. -/
def rowHi (n a : ℕ) : ℕ := a + (n ^ 2 + 2 * n) / a - 2 * n

/-- The exact `√2 - 1` phase-transition threshold
`b₀(n) = min {a ≥ 2 : a(a + 2n + 1) ≥ n²}`. -/
def phaseThreshold (n : ℕ) : ℕ :=
  Nat.find (show ∃ a, 2 ≤ a ∧ n ^ 2 ≤ a * (a + 2 * n + 1) from ⟨n + 2, by omega, by nlinarith⟩)

/-- The finite set of all occupied Lorentzian layers of `I_n`. -/
def occupiedLayers (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n ^ 2 + 1)).filter fun r ↦ (lorentzLayer n r).Nonempty

lemma phaseThreshold_spec (n : ℕ) :
    2 ≤ phaseThreshold n ∧ n ^ 2 ≤ phaseThreshold n * (phaseThreshold n + 2 * n + 1) :=
  Nat.find_spec (show ∃ a, 2 ≤ a ∧ n ^ 2 ≤ a * (a + 2 * n + 1) from
    ⟨n + 2, by omega, by nlinarith⟩)

lemma phaseThreshold_min {n a : ℕ} (ha2 : 2 ≤ a) (ha : a < phaseThreshold n) :
    a * (a + 2 * n + 1) < n ^ 2 := by
  have h := Nat.find_min
    (show ∃ a, 2 ≤ a ∧ n ^ 2 ≤ a * (a + 2 * n + 1) from ⟨n + 2, by omega, by nlinarith⟩) ha
  push Not at h
  exact h ha2

lemma phaseThreshold_le_n {n : ℕ} (hn : 2 ≤ n) : phaseThreshold n ≤ n :=
  Nat.find_min' _ ⟨hn, by nlinarith⟩

lemma rowLo_pos {n a : ℕ} (ha : 1 ≤ a) : 2 * n < a + n ^ 2 / a + 1 := by
  have hmul : n ^ 2 < a * (n ^ 2 / a + 1) := Nat.lt_mul_div_succ (n ^ 2) (by omega)
  have h4 := four_mul_le_add_sq a (n ^ 2 / a + 1)
  have hassoc : a + (n ^ 2 / a + 1) = a + n ^ 2 / a + 1 := by omega
  have hsq : (2 * n) ^ 2 < (a + n ^ 2 / a + 1) ^ 2 := by rw [← hassoc]; nlinarith only [hmul, h4]
  by_contra! hle
  have := Nat.pow_le_pow_left hle 2
  omega

lemma rowLo_le_rowHi {n a : ℕ} (ha : 1 ≤ a) (han : a ≤ n) : rowLo n a ≤ rowHi n a := by
  unfold rowLo rowHi
  have hdiv : n ^ 2 / a + 1 ≤ (n ^ 2 + 2 * n) / a := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : a * (n ^ 2 / a) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) a
    nlinarith
  have hgt := rowLo_pos (n := n) ha
  omega

lemma rowHi_anti {n a : ℕ} (ha : 1 ≤ a) (han : a < n) : rowHi n (a + 1) ≤ rowHi n a := by
  unfold rowHi
  set q := (n ^ 2 + 2 * n) / (a + 1)
  have hq : (a + 1) * q ≤ n ^ 2 + 2 * n := Nat.mul_div_le _ _
  have hstep : a * (q + 1) ≤ n ^ 2 + 2 * n := by
    have hmul : (a + 1) * (a * (q + 1)) ≤ (a + 1) * (n ^ 2 + 2 * n) := by
      have ha2 : a * (a + 1) ≤ n ^ 2 + 2 * n := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left hmul (by omega)
  have hq1 : q + 1 ≤ (n ^ 2 + 2 * n) / a :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hlo := rowLo_pos (n := n) ha
  have hlo1 := rowLo_pos (n := n) (a := a + 1) (by omega)
  have hdiv : n ^ 2 / (a + 1) + 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_div_le (n ^ 2) (a + 1)
    nlinarith
  omega

/-- **Row Layer Interval Characterization**: for each fixed `2 ≤ a ≤ n`, the layers `r` arising
from factor pairs `(a, b) ∈ FactorPairs n` form the exact contiguous integer interval
`[rowLo n a, rowHi n a]`. -/
theorem lorentz_row_layer_interval {n a : ℕ} (ha2 : 2 ≤ a) (han : a ≤ n) (r : ℕ) :
    (∃ b, (a, b) ∈ FactorPairs n ∧ (toLorentz n (a, b)).1 = r) ↔
      r ∈ Finset.Icc (rowLo n a) (rowHi n a) := by
  have ha_pos : 0 < a := by omega
  have hlo_gt : 2 * n < a + n ^ 2 / a + 1 := rowLo_pos (n := n) (by omega)
  rw [Finset.mem_Icc]
  constructor
  · rintro ⟨b, hfp, rfl⟩
    rcases hfp with ⟨_, _, hlo, hhi⟩
    have hb_lo : n ^ 2 / a + 1 ≤ b := by
      have : n ^ 2 / a < b := (Nat.div_lt_iff_lt_mul ha_pos).2 (by linarith)
      omega
    have hb_hi : b ≤ (n ^ 2 + 2 * n) / a := (Nat.le_div_iff_mul_le ha_pos).2 (by linarith)
    dsimp [toLorentz, rowLo, rowHi]
    omega
  · intro ⟨hr1, hr2⟩
    refine ⟨r + 2 * n - a, ?_, ?_⟩
    · have hb_lo : n ^ 2 / a + 1 ≤ r + 2 * n - a := by dsimp [rowLo] at hr1; omega
      have hb_hi : r + 2 * n - a ≤ (n ^ 2 + 2 * n) / a := by dsimp [rowHi] at hr2; omega
      have hmul_lo : n ^ 2 < a * (r + 2 * n - a) := by
        have h1 : n ^ 2 < a * (n ^ 2 / a + 1) := Nat.lt_mul_div_succ (n ^ 2) ha_pos
        exact h1.trans_le (Nat.mul_le_mul_left a hb_lo)
      have hmul_hi : a * (r + 2 * n - a) ≤ n ^ 2 + 2 * n :=
        (Nat.mul_le_mul_left a hb_hi).trans (Nat.mul_div_le _ _)
      have hab : a ≤ r + 2 * n - a := by
        by_contra! hlt
        have : a * (r + 2 * n - a) ≤ n ^ 2 := by nlinarith
        omega
      exact ⟨ha2, hab, hmul_lo, hmul_hi⟩
    · dsimp [toLorentz, rowLo] at hr1 ⊢
      omega

lemma mem_occupiedLayers_iff {n r : ℕ} :
    r ∈ occupiedLayers n ↔ ∃ d, (r, d) ∈ LorentzShell n := by
  unfold occupiedLayers
  rw [Finset.mem_filter, Finset.mem_Icc]
  simp only [Finset.Nonempty, mem_lorentzLayer_iff, and_iff_right_iff_imp]
  rintro ⟨d, hlor⟩
  have hfp := fromLorentz_mem hlor
  have hback := (lorentz_layer_bijection n).right_inv ⟨(r, d), hlor⟩
  have hr_eq : (fromLorentz n (r, d)).1 + (fromLorentz n (r, d)).2 - 2 * n = r :=
    congrArg (fun x : LorentzShell n ↦ x.1.1) hback
  have ⟨ha2, _, _, hhi⟩ := hfp
  have ⟨han, _, _⟩ := factorPairs_bounds hfp
  set a := (fromLorentz n (r, d)).1
  set b := (fromLorentz n (r, d)).2
  have hb_le : 2 * b ≤ n ^ 2 + 2 * n := by nlinarith
  refine ⟨hlor.1, ?_⟩
  omega

/-- **Exact `√2 - 1` Phase Transition**: for `n ≥ 2` and `b₀ = phaseThreshold n`:
1. For every `b₀ ≤ a < n`, row `a` touches or overlaps row `a + 1`
   (`rowLo n a ≤ rowHi n (a + 1) + 1`).
2. Rows `a ∈ [b₀, n]` merge contiguously into `[1, rowHi n b₀]`.
3. For every `2 ≤ a < b₀`, row `a` lies strictly above row `a + 1` (`rowHi n (a + 1) < rowLo n a`),
   making all rows `2 ≤ a < b₀` strictly pairwise disjoint and strictly above `rowHi n b₀`. -/
theorem lorentz_phase_transition_merge {n : ℕ} (hn : 2 ≤ n) :
    let b₀ := phaseThreshold n
    (∀ a, b₀ ≤ a → a < n → rowLo n a ≤ rowHi n (a + 1) + 1) ∧
    ((Finset.Icc b₀ n).biUnion (fun a ↦ Finset.Icc (rowLo n a) (rowHi n a)) =
      Finset.Icc 1 (rowHi n b₀)) ∧
    (∀ a, 2 ≤ a → a < b₀ → rowHi n (a + 1) < rowLo n a) := by
  intro b₀
  have hb0_ge2 : 2 ≤ b₀ := (phaseThreshold_spec n).1
  have hb0_quad : n ^ 2 ≤ b₀ * (b₀ + 2 * n + 1) := (phaseThreshold_spec n).2
  have hb0_le_n : b₀ ≤ n := phaseThreshold_le_n hn
  have hmerge : ∀ a, b₀ ≤ a → a < n → rowLo n a ≤ rowHi n (a + 1) + 1 := by
    intro a ha han
    have hquad : n ^ 2 ≤ a * (a + 2 * n + 1) := by nlinarith
    set q₁ := n ^ 2 / a
    have hq1_pos : 1 ≤ q₁ := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have hq1_mul : a * q₁ ≤ n ^ 2 := Nat.mul_div_le _ _
    have hstep : (a + 1) * (q₁ - 1) ≤ n ^ 2 + 2 * n := by
      have hmul : a * ((a + 1) * (q₁ - 1)) ≤ a * (n ^ 2 + 2 * n) := by
        have h1 : a * ((a + 1) * (q₁ - 1)) + a * (a + 1) = (a + 1) * (a * q₁) := by
          zify [hq1_pos]; ring
        nlinarith
      exact le_of_mul_le_mul_left hmul (by omega)
    have hq_le : q₁ - 1 ≤ (n ^ 2 + 2 * n) / (a + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have hlo_gt := rowLo_pos (n := n) (a := a) (by omega)
    have hlo1_gt := rowLo_pos (n := n) (a := a + 1) (by omega)
    have hhi1_ge : n ^ 2 / (a + 1) + 1 ≤ (n ^ 2 + 2 * n) / (a + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have := Nat.mul_div_le (n ^ 2) (a + 1)
      nlinarith
    unfold rowLo rowHi
    omega
  have hcontig : ∀ k, k ≤ n - b₀ →
      (Finset.Icc (n - k) n).biUnion (fun a ↦ Finset.Icc (rowLo n a) (rowHi n a)) =
        Finset.Icc 1 (rowHi n (n - k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_self, Finset.singleton_biUnion]
      have hlo_n : rowLo n n = 1 := by
        unfold rowLo
        have hdiv : n ^ 2 / n = n := by rw [sq, Nat.mul_div_cancel n (by omega)]
        rw [hdiv]
        omega
      rw [hlo_n]
    | succ k ih =>
      intro hk
      set a := n - (k + 1)
      have ha_eq : a + 1 = n - k := by omega
      have ha_ge : b₀ ≤ a := by omega
      have ha_lt : a < n := by omega
      have hsplit : Finset.Icc a n = insert a (Finset.Icc (a + 1) n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.biUnion_insert, ha_eq, ih (by omega), ← ha_eq]
      have hm := hmerge a ha_ge ha_lt
      have hanti := rowHi_anti (n := n) (a := a) (by omega) ha_lt
      have hlo_pos : 1 ≤ rowLo n a := by
        have := rowLo_pos (n := n) (a := a) (by omega)
        unfold rowLo
        omega
      have hlo_le := rowLo_le_rowHi (n := n) (a := a) (by omega) (by omega)
      ext r
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
  have hdisj : ∀ a, 2 ≤ a → a < b₀ → rowHi n (a + 1) < rowLo n a := by
    intro a ha2 hab0
    have hlt : a * (a + 2 * n + 1) < n ^ 2 := phaseThreshold_min ha2 hab0
    set q₂ := (n ^ 2 + 2 * n) / (a + 1)
    have hq2_mul : (a + 1) * q₂ ≤ n ^ 2 + 2 * n := Nat.mul_div_le _ _
    have hstep : a * (q₂ + 1) < n ^ 2 := by
      have hmul : (a + 1) * (a * (q₂ + 1)) < (a + 1) * n ^ 2 := by nlinarith
      exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
    have hq_le : q₂ + 1 ≤ n ^ 2 / a :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
    have hlo_gt := rowLo_pos (n := n) (a := a) (by omega)
    unfold rowLo rowHi
    omega
  refine ⟨hmerge, ?_, hdisj⟩
  have := hcontig (n - b₀) (le_refl _)
  rwa [Nat.sub_sub_self hb0_le_n] at this

/-- **Exact Closed Occupied-Layer Count Formula `L(n)`**: for every `n ≥ 2` with
`b₀ = phaseThreshold n`, the exact number of occupied Lorentzian layers in `I_n` is
`(b₀ + (n² + 2n) / b₀ - 2n) + ∑ a ∈ [2, b₀), ((n² + 2n) / a - n² / a)`. -/
theorem lorentz_occupied_layers_exact {n : ℕ} (hn : 2 ≤ n) :
    let b₀ := phaseThreshold n
    (occupiedLayers n).card =
      (b₀ + (n ^ 2 + 2 * n) / b₀ - 2 * n) +
        ∑ a ∈ Finset.Ico 2 b₀, ((n ^ 2 + 2 * n) / a - n ^ 2 / a) := by
  intro b₀
  have hb0_ge2 : 2 ≤ b₀ := (phaseThreshold_spec n).1
  have hb0_le_n : b₀ ≤ n := phaseThreshold_le_n hn
  obtain ⟨_, hblock, hgap⟩ := lorentz_phase_transition_merge hn
  have hocc_eq : occupiedLayers n =
      (Finset.Icc 2 n).biUnion (fun a ↦ Finset.Icc (rowLo n a) (rowHi n a)) := by
    ext r
    rw [mem_occupiedLayers_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨d, hlor⟩
      set p := fromLorentz n (r, d)
      have hfp := fromLorentz_mem hlor
      have ⟨han, _, _⟩ := factorPairs_bounds hfp
      have hback := (lorentz_layer_bijection n).right_inv ⟨(r, d), hlor⟩
      have hr_eq : (toLorentz n p).1 = r := congrArg (fun x : LorentzShell n ↦ x.1.1) hback
      refine ⟨p.1, Finset.mem_Icc.2 ⟨hfp.1, han⟩, ?_⟩
      exact (lorentz_row_layer_interval hfp.1 han r).1 ⟨p.2, hfp, hr_eq⟩
    · rintro ⟨a, ha, hr⟩
      rw [Finset.mem_Icc] at ha
      obtain ⟨b, hfp, hto⟩ := (lorentz_row_layer_interval ha.1 ha.2 r).2 hr
      have hlor := toLorentz_mem hfp
      refine ⟨(toLorentz n (a, b)).2, ?_⟩
      rw [← hto]
      exact hlor
  have hsplit : Finset.Icc 2 n = Finset.Ico 2 b₀ ∪ Finset.Icc b₀ n := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  -- Strict chain: for `2 ≤ a₁ < a₂ ≤ b₀`, `rowHi n a₂ < rowLo n a₁`.
  have hchain : ∀ a₁ a₂, 2 ≤ a₁ → a₁ < a₂ → a₂ ≤ b₀ → rowHi n a₂ < rowLo n a₁ := by
    intro a₁ a₂ ha₁ hlt ha₂
    induction a₂, hlt using Nat.le_induction with
    | base => exact hgap a₁ ha₁ (by omega)
    | succ k hlk ih =>
      have h1 : rowHi n (k + 1) < rowLo n k := hgap k (by omega) (by omega)
      have h2 : rowLo n k ≤ rowHi n k := rowLo_le_rowHi (by omega) (by omega)
      have h3 : rowHi n k < rowLo n a₁ := ih (by omega)
      omega
  rw [hocc_eq, hsplit, Finset.union_biUnion, hblock, Finset.union_comm]
  have hdisj_main : Disjoint (Finset.Icc 1 (rowHi n b₀))
      ((Finset.Ico 2 b₀).biUnion (fun a ↦ Finset.Icc (rowLo n a) (rowHi n a))) := by
    rw [Finset.disjoint_right]
    intro r hr hr1
    rcases Finset.mem_biUnion.1 hr with ⟨a, ha, hra⟩
    rw [Finset.mem_Ico] at ha
    rw [Finset.mem_Icc] at hra hr1
    have hlt := hchain a b₀ ha.1 ha.2 (le_refl _)
    omega
  have hdisj_islands : ((Finset.Ico 2 b₀) : Set ℕ).PairwiseDisjoint
      (fun a ↦ Finset.Icc (rowLo n a) (rowHi n a)) := by
    intro a₁ ha₁ a₂ ha₂ hne
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha₁ ha₂
    change Disjoint (Finset.Icc (rowLo n a₁) (rowHi n a₁)) (Finset.Icc (rowLo n a₂) (rowHi n a₂))
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    rw [Finset.mem_Icc] at hr₁ hr₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hchain a₁ a₂ ha₁.1 hlt (by omega)
      omega
    · have := hchain a₂ a₁ ha₂.1 hgt (by omega)
      omega
  rw [Finset.card_union_of_disjoint hdisj_main, Finset.card_biUnion hdisj_islands]
  congr 1
  · simp only [Nat.card_Icc, rowHi]
    omega
  · refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_Ico] at ha
    have hlo_gt := rowLo_pos (n := n) (a := a) (by omega)
    have hle := rowLo_le_rowHi (n := n) (a := a) (by omega) (by omega)
    simp only [Nat.card_Icc, rowLo, rowHi] at hle ⊢
    omega

/-! ### Part 3: Quadratic Jacobsthal Function `J_□(P)` & Exact Separation at `P₅ = 2310` -/

/-- Quadratic Jacobsthal covering predicate: there exists a square shift `a²` such that all
`L` integers `a² + 1, ..., a² + L` share a nontrivial factor with `P`. -/
def IsQuadCovered (P L : ℕ) : Prop :=
  ∃ a : ℕ, ∀ k ∈ Finset.Icc 1 L, ¬ Nat.Coprime (a ^ 2 + k) P

/-- Classical Jacobsthal covering predicate: there exists an integer shift `x` such that all
`L` integers `x + 1, ..., x + L` share a nontrivial factor with `P`. -/
def IsClassicalCovered (P L : ℕ) : Prop :=
  ∃ x : ℕ, ∀ k ∈ Finset.Icc 1 L, ¬ Nat.Coprime (x + k) P

/-- The `k`-th primorial `P_k = ∏_{i < k} p_i` (product of the first `k` primes). -/
noncomputable def primorialK (k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

/-- Every quadratic covering is in particular a classical covering (`J_□(P) ≤ j(P) - 1`). -/
theorem quadCovered_imp_classicalCovered {P L : ℕ} (h : IsQuadCovered P L) :
    IsClassicalCovered P L := by
  rcases h with ⟨a, ha⟩
  exact ⟨a ^ 2, ha⟩

/-- **Exact Vanishing Characterization**: for `P ≥ 1`, `IsQuadCovered P 1` holds if and only if
`2 ∣ P` or `P` has a prime factor `p ≡ 1 (mod 4)`. Consequently `J_□(P) = 0` whenever every
prime factor of `P` satisfies `p ≡ 3 (mod 4)`. -/
theorem quadCovered_one_iff {P : ℕ} (hP : 1 ≤ P) :
    IsQuadCovered P 1 ↔ (2 ∣ P ∨ ∃ p, p.Prime ∧ p ∣ P ∧ p % 4 = 1) := by
  constructor
  · rintro ⟨a, ha⟩
    have hnc : ¬ Nat.Coprime (a ^ 2 + 1) P := ha 1 (by simp)
    set g := Nat.gcd (a ^ 2 + 1) P
    have hg1 : g ≠ 1 := hnc
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    set p := g.minFac
    have hp : p.Prime := Nat.minFac_prime hg1
    have hpg : p ∣ g := Nat.minFac_dvd g
    have hp_a : p ∣ a ^ 2 + 1 := hpg.trans (Nat.gcd_dvd_left _ _)
    have hp_P : p ∣ P := hpg.trans (Nat.gcd_dvd_right _ _)
    rcases hp.eq_two_or_odd with hp2 | hodd
    · exact Or.inl (hp2 ▸ hp_P)
    · refine Or.inr ⟨p, hp, hp_P, ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      have h0 : ((a ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).2 hp_a
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(a : ZMod p), ?_⟩
        push_cast at h0
        linear_combination -h0
      have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.1 hsq
      omega
  · rintro (h2 | ⟨p, hp, hpP, hp4⟩)
    · refine ⟨1, fun k hk ↦ ?_⟩
      have hk1 : k = 1 := by simp only [Finset.mem_Icc] at hk; omega
      subst hk1
      intro hcop
      have : 2 ∣ Nat.gcd (1 ^ 2 + 1) P := Nat.dvd_gcd (by decide) h2
      rw [hcop.gcd_eq_one] at this
      omega
    · have : Fact p.Prime := ⟨hp⟩
      have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
      rcases hsq with ⟨u, hu⟩
      refine ⟨u.val, fun k hk ↦ ?_⟩
      have hk1 : k = 1 := by simp only [Finset.mem_Icc] at hk; omega
      subst hk1
      have hpa : p ∣ u.val ^ 2 + 1 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, sq, ← hu]
        ring
      intro hcop
      have : p ∣ Nat.gcd (u.val ^ 2 + 1) P := Nat.dvd_gcd hpa hpP
      rw [hcop.gcd_eq_one] at this
      exact hp.not_dvd_one this

/-- **Arbitrarily Large Separation on Primes `≡ 3 (mod 4)`**: for any finite set `S` of primes
all congruent to `3 (mod 4)`, their product `P = ∏ p ∈ S, p` satisfies `¬ IsQuadCovered P 1`
(so `J_□(P) = 0`) while `IsClassicalCovered P S.card` (so `j(P) - 1 ≥ |S|`). -/
theorem quadCovered_arbitrarily_large_gap {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p % 4 = 3) :
    let P := ∏ p ∈ S, p
    ¬ IsQuadCovered P 1 ∧ IsClassicalCovered P S.card := by
  intro P
  have hPpos : 1 ≤ P := by
    dsimp only [P]
    exact Finset.one_le_prod fun p hp ↦ (hS p hp).1.one_le
  constructor
  · rw [quadCovered_one_iff hPpos]
    rintro (h2 | ⟨p, hp, hpP, hp4⟩)
    · obtain ⟨q, hqS, h2q⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2
      have hq := hS q hqS
      have : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.1).1 h2q
      omega
    · obtain ⟨q, hqS, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hpP
      have hq := hS q hqS
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1).1 hpq
      omega
  · -- Construct `x` by CRT so that the `i`-th prime in `S` divides `x + (i + 1)`.
    have hcrt : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → ∀ (f : ℕ → ℕ),
        ∃ x : ℕ, ∀ p ∈ T, x ≡ f p [MOD p] := by
      intro T
      induction T using Finset.cons_induction with
      | empty => intro _ _; exact ⟨0, by simp⟩
      | cons q T hqT ih =>
        intro hT f
        obtain ⟨x₀, hx₀⟩ := ih (fun p hp ↦ hT p (Finset.mem_cons_of_mem hp)) f
        have hqprime : q.Prime := hT q (Finset.mem_cons_self q T)
        have hcop : q.Coprime (∏ p ∈ T, p) := by
          refine Nat.Coprime.prod_right fun p hp ↦ ?_
          have hpprime : p.Prime := hT p (Finset.mem_cons_of_mem hp)
          have hne : q ≠ p := fun h ↦ hqT (h ▸ hp)
          exact (Nat.coprime_primes hqprime hpprime).2 hne
        obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop (f q) x₀
        refine ⟨x, fun p hp ↦ ?_⟩
        rcases Finset.mem_cons.1 hp with rfl | hpT
        · exact hx1
        · exact (hx2.of_dvd (Finset.dvd_prod_of_mem _ hpT)).trans (hx₀ p hpT)
    -- Index `S` via `S.equivFin`.
    let e := S.equivFin
    let idx : ℕ → ℕ := fun p ↦ if h : p ∈ S then (e ⟨p, h⟩).val + 1 else 0
    obtain ⟨x, hx⟩ := hcrt S (fun p hp ↦ (hS p hp).1) (fun p ↦ p - idx p % p)
    refine ⟨x, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    set p := (e.symm ⟨k - 1, by omega⟩).1
    have hpS : p ∈ S := (e.symm ⟨k - 1, by omega⟩).2
    have hidx : idx p = k := by
      dsimp only [idx, p]
      rw [dite_eq_left hpS]
      have : e ⟨(e.symm ⟨k - 1, by omega⟩).1, hpS⟩ = ⟨k - 1, by omega⟩ := e.apply_symm_apply _
      rw [this]
      change (k - 1) + 1 = k
      omega
    have hmod : x ≡ p - k % p [MOD p] := by
      have := hx p hpS
      rwa [hidx] at this
    have hp_prime : p.Prime := (hS p hpS).1
    have hpk : p ∣ x + k := by
      have h1 : x + k ≡ (p - k % p) + k [MOD p] := hmod.add_right k
      have h2 : (p - k % p) + k ≡ 0 [MOD p] := by
        rw [Nat.ModEq]
        have hlt : k % p < p := Nat.mod_lt k hp_prime.pos
        have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
        have hmul_add : p * (k / p + 1) = p * (k / p) + p := by ring
        have hsum : p - k % p + k = p * (k / p + 1) := by omega
        rw [hsum, Nat.mul_mod_right, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero (h1.trans h2)
    have hpP : p ∣ P := Finset.dvd_prod_of_mem _ hpS
    intro hcop
    have : p ∣ Nat.gcd (x + k) P := Nat.dvd_gcd hpk hpP
    rw [hcop.gcd_eq_one] at this
    exact hp_prime.not_dvd_one this

/-- **Primorial Lower Bound**: every primorial `P_k` satisfies `IsQuadCovered P_k (p_{k+1} - 2)`,
witnessed by `a = 1`. -/
theorem quadCovered_primorial_lower (k : ℕ) :
    IsQuadCovered (primorialK k) (Nat.nth Nat.Prime k - 2) := by
  refine ⟨1, fun j hj ↦ ?_⟩
  rw [Finset.mem_Icc] at hj
  set m := 1 ^ 2 + j
  have hm2 : 2 ≤ m := by dsimp only [m]; omega
  have hm_lt : m < Nat.nth Nat.Prime k := by
    have hp2 : 2 ≤ Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).two_le
    dsimp only [m]
    omega
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hq_lt : q < Nat.nth Nat.Prime k := (Nat.minFac_le (by omega)).trans_lt hm_lt
  set i := Nat.count Nat.Prime q
  have hqi : Nat.nth Nat.Prime i = q := Nat.nth_count hq
  have hik : i < k := by
    rw [← Nat.nth_strictMono Nat.infinite_setOfPred_prime |>.lt_iff_lt, hqi]
    exact hq_lt
  have hqP : q ∣ primorialK k := by
    rw [← hqi]
    exact Finset.dvd_prod_of_mem (fun t ↦ Nat.nth Nat.Prime t) (Finset.mem_range.2 hik)
  intro hcop
  have : q ∣ Nat.gcd m (primorialK k) := Nat.dvd_gcd hqm hqP
  rw [hcop.gcd_eq_one] at this
  exact hq.not_dvd_one this

/-- Exact classification of all classical length-13 coverings modulo `P₅ = 2310`:
only `x ≡ 113` and `x ≡ 2183 (mod 2310)` cover 13 consecutive integers. -/
private lemma classical_2310_13_unique :
    ∀ x : Fin 2310, (∀ k : Fin 13, ¬ Nat.Coprime (x.val + k.val + 1) 2310) →
      x.val = 113 ∨ x.val = 2183 := by
  decide +kernel

/-- **Exact Primorial Separation at `P₅ = 2310`**:
1. `IsQuadCovered 2310 12` (witnessed by `a = 1872`),
2. `¬ IsQuadCovered 2310 13` (every length-13 classical shift mod 2310 is `≡ 2 (mod 3)`,
   hence a quadratic nonresidue),
3. `IsClassicalCovered 2310 13` (witnessed by `x = 113`),
4. `¬ IsClassicalCovered 2310 14`,
establishing `J_□(2310) = 12 < 13 = j(2310) - 1`. (Equality `J_□(P_k) = j(P_k) - 1` for
`k ∈ {1, 2, 3, 4}`, confirming `P₅ = 2310` is minimal, is checked by the Python replay.) -/
theorem quad_jacobsthal_strict_separation_2310 :
    IsQuadCovered 2310 12 ∧ ¬ IsQuadCovered 2310 13 ∧
      IsClassicalCovered 2310 13 ∧ ¬ IsClassicalCovered 2310 14 := by
  have hquad12 : IsQuadCovered 2310 12 := by
    refine ⟨1872, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    have hcert : ∀ j : Fin 12, ¬ Nat.Coprime (1872 ^ 2 + (j.val + 1)) 2310 := by decide +kernel
    have h := hcert ⟨k - 1, by omega⟩
    have hk_eq : k - 1 + 1 = k := by omega
    simpa [hk_eq] using h
  have hclass13 : IsClassicalCovered 2310 13 := by
    refine ⟨113, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    have hcert : ∀ j : Fin 13, ¬ Nat.Coprime (113 + (j.val + 1)) 2310 := by decide +kernel
    have h := hcert ⟨k - 1, by omega⟩
    have hk_eq : k - 1 + 1 = k := by omega
    simpa [hk_eq] using h
  have hclass_mod : ∀ x : ℕ, (∀ k ∈ Finset.Icc 1 13, ¬ Nat.Coprime (x + k) 2310) →
      x % 2310 = 113 ∨ x % 2310 = 2183 := by
    intro x hx
    refine classical_2310_13_unique ⟨x % 2310, Nat.mod_lt x (by decide)⟩ fun k ↦ ?_
    have h := hx (k.val + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    intro hcop
    apply h
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcop ⊢
    have hmod : (x + (k.val + 1)) % 2310 = (x % 2310 + k.val + 1) % 2310 := by omega
    rwa [hmod]
  have hnot_quad13 : ¬ IsQuadCovered 2310 13 := by
    rintro ⟨a, ha⟩
    have hmod := hclass_mod (a ^ 2) ha
    have h3 : (a ^ 2 % 2310) % 3 = a ^ 2 % 3 := by omega
    have hsq3 : a ^ 2 % 3 ≠ 2 := by
      have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [sq, Nat.mul_mod, h] <;> decide
    rcases hmod with h | h <;> omega
  have hnot_class14 : ¬ IsClassicalCovered 2310 14 := by
    rintro ⟨x, hx⟩
    have h13 : ∀ k ∈ Finset.Icc 1 13, ¬ Nat.Coprime (x + k) 2310 :=
      fun k hk ↦ hx k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by
        have := (Finset.mem_Icc.1 hk).2; omega⟩)
    have hmod := hclass_mod x h13
    have h14 := hx 14 (by simp)
    apply h14
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    rcases hmod with h | h
    · have : (x + 14) % 2310 = 127 := by omega
      rw [this]; decide
    · have : (x + 14) % 2310 = 2197 := by omega
      rw [this]; decide
  exact ⟨hquad12, hnot_quad13, hclass13, hnot_class14⟩

end LegendreConjecture.MirrorLorentzianLayers
