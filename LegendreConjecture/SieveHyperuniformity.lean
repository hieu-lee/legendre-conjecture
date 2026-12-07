module

public import LegendreConjecture.IntervalSieve
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-!
# Exact Class-Number Variance, Lag-1 Covariance, and Class-I Hyperuniformity of the Legendre Sieve

For each modulus `d ≥ 1` and index `n : ℕ`, let
* `fracSq d n = (n ^ 2 % d) / d` be the fractional part `{n² / d}`, and
* `disc d n = fracSq d n - fracSq d (n + 1)` be the exact discrepancy in the count
  `M_d(n) = #{m ∈ (n², (n + 1)²] : d ∣ m} = (2n + 1) / d + disc d n`.

This module formalizes:
1. Exact telescoping of block discrepancies, the `O(1/K)` fixed-weight sieve collapse,
   the sharp Abel variation bound, and Chinese Remainder Theorem orthogonality across
   coprime moduli.
2. Universal summation-by-parts identities expressing `6 * d³ * V(d)` linearly in
   `∑ n < d, (n² % d)` and the midpoint square residue, for all odd and all even moduli.
3. Exact class-number formulas for `∑ n < d, (n² % d)` and the variance `V(d)` on all odd
   squarefree moduli `d ≥ 3`, odd primes `p`, and odd prime squares `p²`, in terms of the
   Jacobi-moment invariant `H(e) = -(1 / e) ∑_{x=1}^{e-1} x * J(x | e)`.
4. Exact lag-1 covariance `C₁(p)` for primes `p ≥ 11` (and more generally odd squarefree
   `d ≥ 5`), together with exact cancellation of `H(p)` in `V(p) - C₁(p)`.
5. Exact discrete Fourier transform `‖r̂_d(ξ)‖² = 4 sin²(π ξ / d) ‖f̂_d(ξ)‖²` with
   `r̂_d(0) = 0`, Parseval's identity, total negative covariance `∑_{k=1}^{d-1} C_k(d) = -V(d)`,
   and bounded `O(1)` block-discrepancy variance (Class-I hyperuniformity).
-/

@[expose] public section

namespace LegendreConjecture.SieveHyperuniformity

open Finset
open scoped NumberTheorySymbols

/-! ### Core definitions -/

/-- The fractional part `{n² / d} = (n² mod d) / d`. -/
noncomputable def fracSq (d n : ℕ) : ℝ :=
  ((n ^ 2 % d : ℕ) : ℝ) / d

/-- The exact sieve discrepancy `r_d(n) = {n² / d} - {(n + 1)² / d}`. -/
noncomputable def disc (d n : ℕ) : ℝ :=
  fracSq d n - fracSq d (n + 1)

/-- The count `M_d(n) = #{m ∈ (n², (n + 1)²] : d ∣ m}` of multiples of `d` in the
half-open Legendre interval `(n², (n + 1)²]`. -/
def multiplesInInterval (d n : ℕ) : ℕ :=
  #{m ∈ Ioc (n ^ 2) ((n + 1) ^ 2) | d ∣ m}

/-- The fixed-weight sieve sum `W_m = ∑_{d=1}^{D} λ_d M_d(m)`. -/
def sieveWeight (lambda : ℕ → ℝ) (D m : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 D, lambda d * (multiplesInInterval d m : ℝ)

/-- The rescaled integer variance sum
`S(d) = d³ V(d) = ∑_{n=0}^{d-1} ((n² mod d) - ((n + 1)² mod d))²`. -/
def discSqSum (d : ℕ) : ℤ :=
  ∑ n ∈ range d, (((n ^ 2 % d : ℕ) : ℤ) - (((n + 1) ^ 2 % d : ℕ) : ℤ)) ^ 2

/-- The exact periodic variance `V(d) = (1 / d) ∑_{n=0}^{d-1} r_d(n)²`. -/
noncomputable def sieveVar (d : ℕ) : ℝ :=
  (∑ n ∈ range d, disc d n ^ 2) / d

/-- The exact periodic lag-`k` autocovariance `C_k(d) = (1 / d) ∑_{n=0}^{d-1} r_d(n) r_d(n + k)`. -/
noncomputable def sieveCov (d k : ℕ) : ℝ :=
  (∑ n ∈ range d, disc d n * disc d (n + k)) / d

/-- The elementary Jacobi-moment invariant `H(e) = -(1 / e) ∑_{x=1}^{e-1} x * J(x | e)`,
which equals Dirichlet's class number `h(-e)` for squarefree `e > 3`, `e ≡ 3 (mod 4)`,
and `1 / 3` for `e = 3`. -/
noncomputable def jacobiMoment (e : ℕ) : ℝ :=
  -(∑ x ∈ Ico 1 e, (x : ℝ) * (jacobiSym (x : ℤ) e : ℝ)) / e

/-- The discrete Fourier transform of `f_d(n)` at integer frequency `ξ`. -/
noncomputable def dftFracSq (d : ℕ) (ξ : ℤ) : ℂ :=
  ∑ n ∈ range d, (fracSq d n : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (n : ℂ) / (d : ℂ))

/-- The discrete Fourier transform of the discrepancy `r_d(n)` at integer frequency `ξ`. -/
noncomputable def dftDisc (d : ℕ) (ξ : ℤ) : ℂ :=
  ∑ n ∈ range d, (disc d n : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (n : ℂ) / (d : ℂ))

/-! ### Basic periodicity and bounds -/

private lemma fracSq_mod (d n : ℕ) : fracSq d (n % d) = fracSq d n := by
  simp [fracSq, Nat.pow_mod]

private lemma fracSq_add_modulus (d n : ℕ) : fracSq d (n + d) = fracSq d n := by
  rw [← fracSq_mod, Nat.add_mod_right, fracSq_mod]

private lemma disc_mod (d n : ℕ) : disc d (n % d) = disc d n := by
  unfold disc
  rw [fracSq_mod]
  congr 1
  rw [← fracSq_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, fracSq_mod]

private lemma disc_add_modulus (d n : ℕ) : disc d (n + d) = disc d n := by
  rw [← disc_mod, Nat.add_mod_right, disc_mod]

private lemma fracSq_nonneg (d n : ℕ) : 0 ≤ fracSq d n := by
  unfold fracSq
  positivity

private lemma fracSq_le_sub_one_div {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    fracSq d n ≤ ((d : ℝ) - 1) / d := by
  unfold fracSq
  have hd0 : (0 : ℝ) < d := by positivity
  rw [div_le_div_iff_of_pos_right hd0]
  have hlt : n ^ 2 % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hd)
  have hcast : ((n ^ 2 % d : ℕ) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
  rwa [Nat.cast_sub hd, Nat.cast_one] at hcast

private lemma sum_disc_period (d n : ℕ) :
    ∑ j ∈ range d, disc d (n + j) = 0 := by
  have htel : ∑ j ∈ range d, disc d (n + j) = fracSq d n - fracSq d (n + d) := by
    simpa [disc, add_assoc] using
      (Finset.sum_range_sub' (fun j ↦ fracSq d (n + j)) d)
  rw [htel, fracSq_add_modulus, sub_self]

/-! ### Section 1: Telescoping, weighted sieves, and CRT orthogonality -/

/-- Exact discrepancy decomposition of the multiple count `M_d(n)` in `(n², (n + 1)²]`. -/
theorem multiplesInInterval_eq_main_add_disc {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (multiplesInInterval d n : ℝ) = (2 * (n : ℝ) + 1) / d + disc d n := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hle : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hmult : ((multiplesInInterval d n : ℤ) : ℝ) =
      ((((n + 1) ^ 2 / d : ℕ) : ℤ) - ((n ^ 2 / d : ℕ) : ℤ) : ℤ) := by
    exact_mod_cast multiples_in_interval hle d
  have hdiv (x : ℕ) : ((x / d : ℕ) : ℝ) = ((x : ℝ) - ((x % d : ℕ) : ℝ)) / d := by
    rw [eq_div_iff hd0]
    have hm := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div x d)
    push_cast at hm
    linarith
  have hmult' : (multiplesInInterval d n : ℝ) =
      (((n + 1) ^ 2 / d : ℕ) : ℝ) - ((n ^ 2 / d : ℕ) : ℝ) := by
    push_cast at hmult
    exact hmult
  rw [hmult', hdiv ((n + 1) ^ 2), hdiv (n ^ 2)]
  unfold disc fracSq
  field_simp [hd0]
  push_cast
  ring

/-- The open Legendre interval excludes the right endpoint from the multiple count. -/
theorem open_interval_count_eq_main_add_disc {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (#{m ∈ Ioo (n ^ 2) ((n + 1) ^ 2) | d ∣ m} : ℝ) =
      (2 * (n : ℝ) + 1) / d + disc d n - if d ∣ (n + 1) ^ 2 then 1 else 0 := by
  have hn : n ^ 2 < (n + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have he := multiplesInInterval_eq_main_add_disc hd n
  unfold multiplesInInterval at he
  rw [← he, ← insert_right_Ioo hn]
  split_ifs with h
  · rw [filter_insert, ite_eq_left h, card_insert_of_notMem]
    · push_cast
      ring
    · exact fun hm ↦ (mem_Ioo.mp (mem_filter.mp hm).1).2.false
  · rw [filter_insert, ite_eq_right h, sub_zero]

/-- Exact telescoping of consecutive sieve discrepancies and uniform sub-unit bound:
for every `d ≥ 1`, `K ≥ 1`, and `n`, the block sum collapses to two endpoint fractional
parts and has absolute value at most `(d - 1) / d < 1`. -/
theorem telescoping_discrepancy {d K : ℕ} (hd : 1 ≤ d) (_hK : 1 ≤ K) (n : ℕ) :
    (∑ j ∈ range K, disc d (n + j) = fracSq d n - fracSq d (n + K)) ∧
    |∑ j ∈ range K, disc d (n + j)| ≤ ((d : ℝ) - 1) / d ∧
    ((d : ℝ) - 1) / d < 1 := by
  have htel : ∑ j ∈ range K, disc d (n + j) = fracSq d n - fracSq d (n + K) := by
    simpa [disc, add_assoc] using
      (Finset.sum_range_sub' (fun j ↦ fracSq d (n + j)) K)
  have h0n := fracSq_nonneg d n
  have h0K := fracSq_nonneg d (n + K)
  have h1n := fracSq_le_sub_one_div hd n
  have h1K := fracSq_le_sub_one_div hd (n + K)
  have hd0 : (0 : ℝ) < d := by positivity
  refine ⟨htel, ?_, ?_⟩
  · rw [htel, abs_le]
    constructor <;> linarith
  · rw [div_lt_one hd0]
    linarith

/-- Fixed-weight sieve collapse: averaging any fixed-weight sieve `W_m = ∑_{d≤D} λ_d M_d(m)`
over `K` consecutive Legendre intervals collapses the total error to `O(1 / K)` with
explicit constant `∑_{d≤D} |λ_d|`. -/
theorem fixed_weight_sieve_block_error (lambda : ℕ → ℝ) (D n : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    |(1 / (K : ℝ)) * ∑ j ∈ range K,
        (sieveWeight lambda D (n + j) -
          (2 * ((n + j : ℕ) : ℝ) + 1) * ∑ d ∈ Icc 1 D, lambda d / d)| ≤
      (1 / (K : ℝ)) * ∑ d ∈ Icc 1 D, |lambda d| := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hterm : ∀ j ∈ range K,
      sieveWeight lambda D (n + j) -
          (2 * ((n + j : ℕ) : ℝ) + 1) * ∑ d ∈ Icc 1 D, lambda d / d =
        ∑ d ∈ Icc 1 D, lambda d * disc d (n + j) := by
    intro j _
    unfold sieveWeight
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    rw [multiplesInInterval_eq_main_add_disc hd1 (n + j)]
    ring
  rw [sum_congr rfl hterm, sum_comm]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hKpos)]
  gcongr
  calc
    |∑ d ∈ Icc 1 D, ∑ j ∈ range K, lambda d * disc d (n + j)|
        ≤ ∑ d ∈ Icc 1 D, |∑ j ∈ range K, lambda d * disc d (n + j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 D, |lambda d| := by
      apply sum_le_sum
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      rw [← mul_sum, abs_mul]
      have htel := telescoping_discrepancy hd1 hK n
      have hle : |∑ j ∈ range K, disc d (n + j)| ≤ 1 := htel.2.1.trans htel.2.2.le
      calc
        |lambda d| * |∑ j ∈ range K, disc d (n + j)| ≤ |lambda d| * 1 := by gcongr
        _ = |lambda d| := mul_one _

/-- Sharp Abel summation-by-parts bound for weighted discrepancy sums: centering `f_d` at `1/2`
yields a factor of `1/2` times the total boundary-plus-variation norm of the weights. -/
theorem abel_variation_discrepancy_bound (w : ℕ → ℝ) {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (n : ℕ) :
    |∑ j ∈ range K, w j * disc d (n + j)| ≤
      (1 / 2 : ℝ) * (|w 0| + |w (K - 1)| + ∑ j ∈ Ico 1 K, |w j - w (j - 1)|) := by
  let g (j : ℕ) : ℝ := fracSq d (n + j) - 1 / 2
  have hg_diff (j : ℕ) : disc d (n + j) = g j - g (j + 1) := by
    simp only [g, disc, Nat.add_assoc]
    ring
  have hg_abs (j : ℕ) : |g j| ≤ 1 / 2 := by
    dsimp [g]
    have h0 := fracSq_nonneg d (n + j)
    have h1 := (fracSq_le_sub_one_div hd (n + j)).trans
      ((div_lt_one (by positivity : (0 : ℝ) < d)).mpr (by linarith)).le
    rw [abs_le]
    constructor <;> linarith
  have hparts : ∑ j ∈ range K, w j * (g j - g (j + 1)) =
      w 0 * g 0 - w (K - 1) * g K + ∑ j ∈ Ico 1 K, (w j - w (j - 1)) * g j := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    clear hK
    induction m with
    | zero => simp [mul_sub]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hico : ∑ j ∈ Ico 1 (m + 2), (w j - w (j - 1)) * g j =
          (∑ j ∈ Ico 1 (m + 1), (w j - w (j - 1)) * g j) + (w (m + 1) - w m) * g (m + 1) := by
        rw [Finset.sum_Ico_succ_top (by omega)]
        simp
      rw [hico]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
  have hrew : ∑ j ∈ range K, w j * disc d (n + j) =
      w 0 * g 0 - w (K - 1) * g K + ∑ j ∈ Ico 1 K, (w j - w (j - 1)) * g j := by
    simp_rw [hg_diff]
    exact hparts
  rw [hrew]
  calc
    |w 0 * g 0 - w (K - 1) * g K + ∑ j ∈ Ico 1 K, (w j - w (j - 1)) * g j|
        ≤ |w 0 * g 0 - w (K - 1) * g K| + |∑ j ∈ Ico 1 K, (w j - w (j - 1)) * g j| :=
          abs_add_le _ _
    _ ≤ (|w 0 * g 0| + |w (K - 1) * g K|) + ∑ j ∈ Ico 1 K, |(w j - w (j - 1)) * g j| := by
          gcongr
          · exact abs_sub _ _
          · exact abs_sum_le_sum_abs _ _
    _ ≤ (|w 0| * (1 / 2) + |w (K - 1)| * (1 / 2)) +
          ∑ j ∈ Ico 1 K, |w j - w (j - 1)| * (1 / 2) := by
          gcongr
          · rw [abs_mul]; gcongr; exact hg_abs 0
          · rw [abs_mul]; gcongr; exact hg_abs K
          · rw [abs_mul]; gcongr; exact hg_abs _
    _ = (1 / 2 : ℝ) * (|w 0| + |w (K - 1)| + ∑ j ∈ Ico 1 K, |w j - w (j - 1)|) := by
          rw [← sum_mul]
          ring

private lemma sum_range_eq_sum_zmod {d : ℕ} [NeZero d] {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) :
    ∑ n ∈ range d, f n = ∑ x : ZMod d, f x.val := by
  have h1 : ∑ x : ZMod d, f x.val = ∑ x : Fin d, f x.val := by
    cases d with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m => rfl
  rw [h1, Fin.sum_univ_eq_sum_range]

private lemma crt_vals {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (h : m.Coprime n) (x : ZMod (m * n)) :
    ((ZMod.chineseRemainder h x).1.val = x.val % m) ∧
      ((ZMod.chineseRemainder h x).2.val = x.val % n) := by
  have hx := ZMod.natCast_zmod_val x
  constructor
  · conv_lhs => rw [← hx, map_natCast]
    exact ZMod.val_natCast _ _
  · conv_lhs => rw [← hx, map_natCast]
    exact ZMod.val_natCast _ _

/-- CRT orthogonality across coprime moduli at any lag `k`. -/
theorem crt_discrepancy_orthogonality_lag {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hcop : d₁.Coprime d₂) (k : ℕ) :
    ∑ n ∈ range (d₁ * d₂), disc d₁ n * disc d₂ (n + k) = 0 := by
  have : NeZero d₁ := ⟨by omega⟩
  have : NeZero d₂ := ⟨by omega⟩
  have : NeZero (d₁ * d₂) := ⟨by positivity⟩
  let e : ZMod (d₁ * d₂) ≃+* ZMod d₁ × ZMod d₂ := ZMod.chineseRemainder hcop
  have hfactor : ∑ n ∈ range (d₁ * d₂), disc d₁ n * disc d₂ (n + k) =
      (∑ a ∈ range d₁, disc d₁ a) * (∑ b ∈ range d₂, disc d₂ (b + k)) := by
    rw [sum_range_eq_sum_zmod, sum_range_eq_sum_zmod, sum_range_eq_sum_zmod]
    have hcomp : ∑ x : ZMod (d₁ * d₂), disc d₁ x.val * disc d₂ (x.val + k) =
        ∑ p : ZMod d₁ × ZMod d₂, disc d₁ p.1.val * disc d₂ (p.2.val + k) := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
      change _ = disc d₁ (e x).1.val * disc d₂ ((e x).2.val + k)
      obtain ⟨h1, h2⟩ := crt_vals hcop x
      change (e x).1.val = _ at h1
      change (e x).2.val = _ at h2
      rw [h1, h2, disc_mod]
      have hmod : (x.val % d₂ + k) % d₂ = (x.val + k) % d₂ := by
        rw [Nat.add_mod (x.val % d₂), Nat.mod_mod, ← Nat.add_mod]
      rw [← disc_mod d₂ (x.val % d₂ + k), hmod, disc_mod]
    rw [hcomp, Fintype.sum_prod_type, sum_mul_sum]
  rw [hfactor]
  have hzero : ∑ a ∈ range d₁, disc d₁ a = 0 := by
    simpa using sum_disc_period d₁ 0
  rw [hzero, zero_mul]

/-- Chinese Remainder Theorem orthogonality: for coprime `d₁, d₂ ≥ 1`, the discrepancies
`r_{d₁}` and `r_{d₂}` are exactly orthogonal over a full joint period `d₁ d₂`. -/
theorem crt_discrepancy_orthogonality {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hcop : d₁.Coprime d₂) :
    ∑ n ∈ range (d₁ * d₂), disc d₁ n * disc d₂ n = 0 := by
  simpa using crt_discrepancy_orthogonality_lag hd₁ hd₂ hcop 0

/-! ### Section 2: Universal summation-by-parts identities for `S(d) = d³ V(d)` -/

/-- The integer sum `discSqSum d` equals `d³ * sieveVar d`. -/
theorem discSqSum_eq_cube_mul_sieveVar {d : ℕ} (hd : 1 ≤ d) :
    (discSqSum d : ℝ) = (d : ℝ) ^ 3 * sieveVar d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold discSqSum sieveVar disc fracSq
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_natCast]
  rw [mul_comm ((d : ℝ) ^ 3), div_mul_eq_mul_div, mul_div_assoc]
  rw [sum_mul]
  apply sum_congr rfl
  intro n _
  field_simp [hd0]

/-- Elementary single-step quadratic identity eliminating the wrap indicator `{0, 1}` when
adding a step `r < d` modulo `d`. -/
private lemma mod_add_sub_sq {d a r : ℕ} (ha : a < d) (hr : r < d) :
    ((((a + r) % d : ℕ) : ℤ) - (a : ℤ)) ^ 2 =
      (r : ℤ) * ((d : ℤ) - (r : ℤ)) +
      ((a : ℤ) - (((a + r) % d : ℕ) : ℤ)) * ((d : ℤ) - 2 * (r : ℤ)) := by
  by_cases h : a + r < d
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hge : d ≤ a + r := Nat.le_of_not_lt h
    have hlt2 : a + r - d < d := by omega
    have hmod : (a + r) % d = a + r - d := by
      have := Nat.mod_eq_sub_mod hge
      rw [this, Nat.mod_eq_of_lt hlt2]
    rw [hmod, Int.natCast_sub hge]
    push_cast
    ring

private lemma sq_mod_symm {d k : ℕ} (hk : k ≤ d) : (d - k) ^ 2 % d = k ^ 2 % d := by
  have hcong : ((d - k : ℕ) : ℤ) ^ 2 ≡ (k : ℤ) ^ 2 [ZMOD (d : ℤ)] := by
    rw [Int.natCast_sub hk]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨2 * (k : ℤ) - (d : ℤ), ?_⟩
    ring
  have hmod : (((d - k) ^ 2 % d : ℕ) : ℤ) = ((k ^ 2 % d : ℕ) : ℤ) := by
    simpa [Int.ModEq, ← Int.natCast_emod] using hcong
  exact_mod_cast hmod

private lemma sum_step_odd_poly (m d : ℕ) :
    6 * ∑ n ∈ range m, ((2 * n + 1 : ℤ) * ((d : ℤ) - (2 * n + 1 : ℤ))) =
      6 * (d : ℤ) * (m : ℤ) ^ 2 - 2 * (m : ℤ) * (4 * (m : ℤ) ^ 2 - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_by_parts_linear (a : ℕ → ℤ) (h0 : a 0 = 0) (d m : ℕ) :
    ∑ n ∈ range m, (a n - a (n + 1)) * ((d : ℤ) - 2 * (2 * (n : ℤ) + 1)) =
      -4 * (∑ n ∈ Ico 1 m, a n) - ((d : ℤ) - 4 * (m : ℤ) + 2) * a m := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero =>
      simp [h0]
      ring
    | succ m =>
      rw [Finset.sum_Ico_succ_top (show 1 ≤ m + 1 by omega)]
      push_cast
      ring

private lemma sum_half_sq_mod_odd {m : ℕ} :
    ∑ n ∈ range (2 * m + 1), ((n ^ 2 % (2 * m + 1) : ℕ) : ℤ) =
      2 * ∑ n ∈ Ico 1 (m + 1), ((n ^ 2 % (2 * m + 1) : ℕ) : ℤ) := by
  let d := 2 * m + 1
  let a (k : ℕ) : ℤ := ((k ^ 2 % d : ℕ) : ℤ)
  change ∑ n ∈ range d, a n = 2 * ∑ n ∈ Ico 1 (m + 1), a n
  have hsplit : ∑ n ∈ range d, a n =
      (∑ n ∈ range (m + 1), a n) + ∑ n ∈ Ico (m + 1) d, a n := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ d)]
  have hleft : ∑ n ∈ range (m + 1), a n = ∑ n ∈ Ico 1 (m + 1), a n := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ m + 1)]
    simp [a]
  have hright : ∑ n ∈ Ico (m + 1) d, a n = ∑ n ∈ Ico 1 (m + 1), a n := by
    refine Finset.sum_bij (fun n _ ↦ d - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Ico] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [mem_Ico] at hn₁ hn₂
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      exact ⟨d - k, by simp only [mem_Ico]; omega, by omega⟩
    · intro n hn
      simp only [mem_Ico] at hn
      exact congrArg (Int.ofNat) (sq_mod_symm (by omega : n ≤ d)).symm
  rw [hsplit, hleft, hright, two_mul]

private lemma sum_half_sq_mod_even {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ range (2 * m), ((n ^ 2 % (2 * m) : ℕ) : ℤ) =
      2 * (∑ n ∈ Ico 1 m, ((n ^ 2 % (2 * m) : ℕ) : ℤ)) + ((m ^ 2 % (2 * m) : ℕ) : ℤ) := by
  let d := 2 * m
  let a (k : ℕ) : ℤ := ((k ^ 2 % d : ℕ) : ℤ)
  change ∑ n ∈ range d, a n = 2 * (∑ n ∈ Ico 1 m, a n) + a m
  have hsplit : ∑ n ∈ range d, a n =
      (∑ n ∈ range m, a n) + (a m + ∑ n ∈ Ico (m + 1) d, a n) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ d),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : m < d)]
  have hleft : ∑ n ∈ range m, a n = ∑ n ∈ Ico 1 m, a n := by
    rw [← Finset.sum_range_add_sum_Ico _ hm]
    simp [a]
  have hright : ∑ n ∈ Ico (m + 1) d, a n = ∑ n ∈ Ico 1 m, a n := by
    refine Finset.sum_bij (fun n _ ↦ d - n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Ico] at hn ⊢
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [mem_Ico] at hn₁ hn₂
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      exact ⟨d - k, by simp only [mem_Ico]; omega, by omega⟩
    · intro n hn
      simp only [mem_Ico] at hn
      exact congrArg (Int.ofNat) (sq_mod_symm (by omega : n ≤ d)).symm
  rw [hsplit, hleft, hright]
  ring

/-- Universal summation-by-parts identity for odd moduli `d ≥ 1`:
`6 S(d) = d (d² - 1) - 24 ∑_{n=0}^{d-1} (n² mod d) + 12 d (((d - 1) / 2)² mod d)`. -/
theorem variance_sum_odd {d : ℕ} (_hd : 1 ≤ d) (hodd : Odd d) :
    6 * discSqSum d =
      (d : ℤ) * ((d : ℤ) ^ 2 - 1) -
      24 * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) +
      12 * (d : ℤ) * ((((d - 1) / 2) ^ 2 % d : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := hodd
  let d := 2 * m + 1
  let a (k : ℕ) : ℤ := ((k ^ 2 % d : ℕ) : ℤ)
  have hdiv : (d - 1) / 2 = m := by omega
  rw [show (2 * m + 1 - 1) / 2 = m from hdiv]
  change 6 * discSqSum d =
    (d : ℤ) * ((d : ℤ) ^ 2 - 1) - 24 * (∑ n ∈ range d, a n) + 12 * (d : ℤ) * a m
  have hsymm : discSqSum d = 2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 := by
    unfold discSqSum
    have hsplit1 : ∑ n ∈ range d, (a n - a (n + 1)) ^ 2 =
        (∑ n ∈ range m, (a n - a (n + 1)) ^ 2) +
        (a m - a (m + 1)) ^ 2 +
        ∑ n ∈ Ico (m + 1) d, (a n - a (n + 1)) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ d),
          Finset.sum_eq_sum_Ico_succ_bot (by omega : m < d)]
      ring
    have hmid : a (m + 1) = a m := by
      dsimp only [a]
      have : m + 1 = d - m := by omega
      rw [this, sq_mod_symm (by omega)]
    have hright : ∑ n ∈ Ico (m + 1) d, (a n - a (n + 1)) ^ 2 =
        ∑ n ∈ range m, (a n - a (n + 1)) ^ 2 := by
      refine Finset.sum_bij (fun n _ ↦ d - 1 - n) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_Ico, mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_Ico] at hn₁ hn₂
        omega
      · intro k hk
        simp only [mem_range] at hk
        exact ⟨d - 1 - k, by simp only [mem_Ico]; omega, by omega⟩
      · intro n hn
        simp only [mem_Ico] at hn
        have h1 : a n = a (d - 1 - n + 1) := by
          dsimp only [a]
          have : d - 1 - n + 1 = d - n := by omega
          rw [this, sq_mod_symm (by omega)]
        have h2 : a (n + 1) = a (d - 1 - n) := by
          dsimp only [a]
          have : d - 1 - n = d - (n + 1) := by omega
          rw [this, sq_mod_symm (by omega)]
        rw [h1, h2]
        ring
    have heq_sq : ∑ n ∈ range m, (a n - a (n + 1)) ^ 2 =
        ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 :=
      sum_congr rfl fun n _ ↦ by ring
    change ∑ n ∈ range d, (a n - a (n + 1)) ^ 2 = _
    rw [hsplit1, hmid, sub_self, zero_pow two_ne_zero, add_zero, hright, ← two_mul, heq_sq]
  have hstep : ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 =
      (∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) +
      ∑ n ∈ range m, (a n - a (n + 1)) * ((d : ℤ) - 2 * (2 * (n : ℤ) + 1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hnm : n < m := mem_range.mp hn
    have hstep_mod : (n + 1) ^ 2 % d = (n ^ 2 % d + (2 * n + 1)) % d := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < d)]
    have hkey := mod_add_sub_sq (d := d) (a := n ^ 2 % d) (r := 2 * n + 1)
      (Nat.mod_lt _ (by omega)) (by omega)
    dsimp only [a]
    rw [hstep_mod]
    push_cast at hkey ⊢
    exact hkey
  have ha0 : a 0 = 0 := by simp [a]
  have hparts := sum_by_parts_linear a ha0 d m
  have hpoly := sum_step_odd_poly m d
  have hsum_half := sum_half_sq_mod_odd (m := m)
  change ∑ n ∈ range d, a n = 2 * ∑ n ∈ Ico 1 (m + 1), a n at hsum_half
  have hIco : ∑ n ∈ Ico 1 (m + 1), a n = (∑ n ∈ Ico 1 m, a n) + a m := by
    cases m with
    | zero => simp [a]
    | succ m => rw [Finset.sum_Ico_succ_top (by omega)]
  have hd_eq : (d : ℤ) = 2 * (m : ℤ) + 1 := by push_cast [d]; ring
  rw [hsymm, hstep, mul_add, mul_add]
  have h12poly : 6 * (2 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) =
      (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
    have : 6 * (2 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) =
        2 * (6 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) := by ring
    rw [this, hpoly, hd_eq]
    ring
  rw [h12poly, hparts]
  rw [hsum_half, hIco, hd_eq]
  ring

/-- Universal summation-by-parts identity for even moduli `d ≥ 2`:
`6 S(d) = d (d² + 2) - 24 ∑_{n=0}^{d-1} (n² mod d) + 12 d ((d / 2)² mod d)`. -/
theorem variance_sum_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    6 * discSqSum d =
      (d : ℤ) * ((d : ℤ) ^ 2 + 2) -
      24 * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ)) +
      12 * (d : ℤ) * (((d / 2) ^ 2 % d : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  let d := 2 * m
  have hd_eq_add : m + m = d := by omega
  rw [hd_eq_add]
  let a (k : ℕ) : ℤ := ((k ^ 2 % d : ℕ) : ℤ)
  have hdiv : d / 2 = m := by omega
  rw [hdiv]
  change 6 * discSqSum d =
    (d : ℤ) * ((d : ℤ) ^ 2 + 2) - 24 * (∑ n ∈ range d, a n) + 12 * (d : ℤ) * a m
  have hsymm : discSqSum d = 2 * ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 := by
    unfold discSqSum
    have hsplit : ∑ n ∈ range d, (a n - a (n + 1)) ^ 2 =
        (∑ n ∈ range m, (a n - a (n + 1)) ^ 2) +
        ∑ n ∈ Ico m d, (a n - a (n + 1)) ^ 2 := by
      rw [Finset.sum_range_add_sum_Ico _ (by omega : m ≤ d)]
    have hright : ∑ n ∈ Ico m d, (a n - a (n + 1)) ^ 2 =
        ∑ n ∈ range m, (a n - a (n + 1)) ^ 2 := by
      refine Finset.sum_bij (fun n _ ↦ d - 1 - n) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_Ico, mem_range] at hn ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_Ico] at hn₁ hn₂
        omega
      · intro k hk
        simp only [mem_range] at hk
        exact ⟨d - 1 - k, by simp only [mem_Ico]; omega, by omega⟩
      · intro n hn
        simp only [mem_Ico] at hn
        have h1 : a n = a (d - 1 - n + 1) := by
          dsimp only [a]
          have : d - 1 - n + 1 = d - n := by omega
          rw [this, sq_mod_symm (by omega)]
        have h2 : a (n + 1) = a (d - 1 - n) := by
          dsimp only [a]
          have : d - 1 - n = d - (n + 1) := by omega
          rw [this, sq_mod_symm (by omega)]
        rw [h1, h2]
        ring
    have heq_sq : ∑ n ∈ range m, (a n - a (n + 1)) ^ 2 =
        ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 :=
      sum_congr rfl fun n _ ↦ by ring
    change ∑ n ∈ range d, (a n - a (n + 1)) ^ 2 = _
    rw [hsplit, hright, ← two_mul, heq_sq]
  have hstep : ∑ n ∈ range m, (a (n + 1) - a n) ^ 2 =
      (∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) +
      ∑ n ∈ range m, (a n - a (n + 1)) * ((d : ℤ) - 2 * (2 * (n : ℤ) + 1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have hnm : n < m := mem_range.mp hn
    have hstep_mod : (n + 1) ^ 2 % d = (n ^ 2 % d + (2 * n + 1)) % d := by
      have hsq : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      rw [hsq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * n + 1 < d)]
    have hkey := mod_add_sub_sq (d := d) (a := n ^ 2 % d) (r := 2 * n + 1)
      (Nat.mod_lt _ (by omega)) (by omega)
    dsimp only [a]
    rw [hstep_mod]
    push_cast at hkey ⊢
    exact hkey
  have ha0 : a 0 = 0 := by simp [a]
  have hparts := sum_by_parts_linear a ha0 d m
  have hpoly := sum_step_odd_poly m d
  have hsum_half := sum_half_sq_mod_even hm
  change ∑ n ∈ range d, a n = 2 * (∑ n ∈ Ico 1 m, a n) + a m at hsum_half
  have hd_eq : (d : ℤ) = 2 * (m : ℤ) := by push_cast [d]; ring
  rw [hsymm, hstep, mul_add, mul_add]
  have h12poly : 6 * (2 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) =
      (d : ℤ) * ((d : ℤ) ^ 2 + 2) := by
    have : 6 * (2 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) =
        2 * (6 * ∑ n ∈ range m, (2 * (n : ℤ) + 1) * ((d : ℤ) - (2 * (n : ℤ) + 1))) := by ring
    rw [this, hpoly, hd_eq]
    ring
  rw [h12poly, hparts]
  rw [hsum_half, hd_eq]
  ring

/-! ### Section 3: Exact class-number law for `V(d)` on odd squarefree `d`, primes, and `p²` -/

private lemma card_sqrts_zmod_prime {p : ℕ} [NeZero p] (hp : p.Prime) (hodd : Odd p) (x : ℕ) :
    (#{n : ZMod p | n ^ 2 = (x : ZMod p)} : ℤ) = 1 + jacobiSym (x : ℤ) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  have h := legendreSym.card_sqrts p hp2 (x : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym] at h
  have hset : #{n : ZMod p | n ^ 2 = (x : ZMod p)} =
      {n : ZMod p | n ^ 2 = ((x : ℤ) : ZMod p)}.toFinset.card := by
    congr 1
    ext n
    simp
  rw [hset, h]
  ring

private lemma card_sqrts_zmod_mul_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hcop : a.Coprime b) (x : ℕ) :
    #{n : ZMod (a * b) | n ^ 2 = (x : ZMod (a * b))} =
      #{u : ZMod a | u ^ 2 = (x : ZMod a)} * #{v : ZMod b | v ^ 2 = (x : ZMod b)} := by
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun n _ ↦ e n) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_univ, true_and, mem_product] at hn ⊢
    have heq := congrArg e hn
    rw [map_pow, map_natCast] at heq
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · intro n₁ _ n₂ _ h
    exact e.injective h
  · intro ⟨u, v⟩ huv
    simp only [mem_product, mem_filter, mem_univ, true_and] at huv
    refine ⟨e.symm (u, v), ?_, e.apply_symm_apply (u, v)⟩
    simp only [mem_filter, mem_univ, true_and]
    apply e.injective
    rw [map_pow, map_natCast, e.apply_symm_apply]
    exact Prod.ext huv.1 huv.2

private lemma card_sqrts_odd_squarefree :
    ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ x : ℕ,
      (#{n : ZMod d | n ^ 2 = (x : ZMod d)} : ℤ) = ∑ e ∈ d.divisors, jacobiSym (x : ℤ) e := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro inst hodd hsf x
    by_cases hd1 : d = 1
    · subst hd1
      have hx (n : ZMod 1) : n ^ 2 = (x : ZMod 1) := Subsingleton.elim _ _
      simp [hx]
    · have hd0 : d ≠ 0 := hodd.pos.ne'
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d', rfl⟩ := hpd
      have hodd_p : Odd p := hodd.of_dvd_nat (dvd_mul_right p d')
      have hodd_d' : Odd d' := hodd.of_dvd_nat (dvd_mul_left d' p)
      have hsf_d' : Squarefree d' := hsf.squarefree_of_dvd (dvd_mul_left d' p)
      have hnotdvd : ¬ p ∣ d' := by
        intro h
        have hp2 : p * p ∣ p * d' := mul_dvd_mul_left p h
        exact hp.not_isUnit (hsf p hp2)
      have hcop : p.Coprime d' := hp.coprime_iff_not_dvd.mpr hnotdvd
      have hd'_pos : 0 < d' := hodd_d'.pos
      have hd'_lt : d' < p * d' := lt_mul_of_one_lt_left hd'_pos hp.one_lt
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero d' := ⟨hd'_pos.ne'⟩
      have hmul := card_sqrts_zmod_mul_coprime hcop x
      rw [hmul, Nat.cast_mul, card_sqrts_zmod_prime hp hodd_p x,
        @ih d' hd'_lt inferInstance hodd_d' hsf_d' x]
      have hdiv_union : (p * d').divisors = d'.divisors ∪ d'.divisors.image (p * ·) := by
        ext e
        simp only [Nat.mem_divisors, mem_union, mem_image, ne_eq, mul_eq_zero, not_or]
        constructor
        · rintro ⟨he, hp0, hd'0⟩
          by_cases hpe : p ∣ e
          · right
            obtain ⟨k, rfl⟩ := hpe
            exact ⟨k, ⟨(mul_dvd_mul_iff_left hp.ne_zero).mp he, hd'0⟩, rfl⟩
          · left
            have hcop_pe : p.Coprime e := hp.coprime_iff_not_dvd.mpr hpe
            exact ⟨hcop_pe.symm.dvd_of_dvd_mul_left he, hd'0⟩
        · rintro (⟨he, hd'0⟩ | ⟨k, ⟨hk, hd'0⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right he p, hp.ne_zero, hd'0⟩
          · exact ⟨mul_dvd_mul_left p hk, hp.ne_zero, hd'0⟩
      have hdisj : Disjoint d'.divisors (d'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro e he him
        obtain ⟨k, _, rfl⟩ := mem_image.mp him
        exact hnotdvd (dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors he))
      rw [hdiv_union, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h ↦ mul_left_cancel₀ hp.ne_zero h)]
      rw [add_mul, one_mul, mul_sum]
      congr 1
      apply sum_congr rfl
      intro e' he'
      have he'0 : e' ≠ 0 := (Nat.pos_of_mem_divisors he').ne'
      rw [jacobiSym.mul_right' (x : ℤ) hp.ne_zero he'0]

private lemma sum_jacobiSym_prime_eq_zero {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∑ r ∈ range p, jacobiSym (r : ℤ) p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : p ≠ 2 := by
    intro h; subst h; exact absurd hodd (by decide)
  rw [sum_range_eq_sum_zmod]
  have hcast : ∀ x : ZMod p, jacobiSym (x.val : ℤ) p = quadraticChar (ZMod p) x := by
    intro x
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    simp
  simp_rw [hcast]
  exact quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp2)

private lemma sum_jacobiSym_odd_squarefree_eq_zero {e : ℕ} (he : 1 < e) (hodd : Odd e)
    (hsf : Squarefree e) :
    ∑ r ∈ range e, jacobiSym (r : ℤ) e = 0 := by
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  obtain ⟨e', rfl⟩ := hpe
  have hodd_p : Odd p := hodd.of_dvd_nat (dvd_mul_right p e')
  have hodd_e' : Odd e' := hodd.of_dvd_nat (dvd_mul_left e' p)
  have hnotdvd : ¬ p ∣ e' := by
    intro h
    exact hp.not_isUnit (hsf p (mul_dvd_mul_left p h))
  have hcop : p.Coprime e' := hp.coprime_iff_not_dvd.mpr hnotdvd
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero e' := ⟨hodd_e'.pos.ne'⟩
  have : NeZero (p * e') := ⟨hodd.pos.ne'⟩
  let eqv := ZMod.chineseRemainder hcop
  rw [sum_range_eq_sum_zmod]
  have hcomp : ∑ x : ZMod (p * e'), jacobiSym (x.val : ℤ) (p * e') =
      ∑ ab : ZMod p × ZMod e', jacobiSym (ab.1.val : ℤ) p * jacobiSym (ab.2.val : ℤ) e' := by
    refine Fintype.sum_equiv eqv.toEquiv _ _ fun x ↦ ?_
    rw [jacobiSym.mul_right' (x.val : ℤ) hp.ne_zero hodd_e'.pos.ne']
    change _ = jacobiSym ((eqv x).1.val : ℤ) p * jacobiSym ((eqv x).2.val : ℤ) e'
    obtain ⟨h1, h2⟩ := crt_vals hcop x
    change (eqv x).1.val = _ at h1
    change (eqv x).2.val = _ at h2
    rw [h1, h2]
    congr 1
    · rw [jacobiSym.mod_left (x.val : ℤ) p]; norm_cast
    · rw [jacobiSym.mod_left (x.val : ℤ) e']; norm_cast
  rw [hcomp, Fintype.sum_prod_type]
  change (∑ u : ZMod p, ∑ v : ZMod e', jacobiSym (u.val : ℤ) p *
    jacobiSym (v.val : ℤ) e') = 0
  rw [← sum_mul_sum, ← sum_range_eq_sum_zmod (fun n ↦ jacobiSym (n : ℤ) p),
    sum_jacobiSym_prime_eq_zero hp hodd_p, zero_mul]

private lemma sum_mul_jacobiSym_one_mod_four {e : ℕ} (he : 1 < e) (hodd : Odd e)
    (hsf : Squarefree e) (hmod : e % 4 = 1) :
    ∑ r ∈ range e, (r : ℤ) * jacobiSym (r : ℤ) e = 0 := by
  have hsplit : ∑ r ∈ range e, (r : ℤ) * jacobiSym (r : ℤ) e =
      ∑ r ∈ Ico 1 e, (r : ℤ) * jacobiSym (r : ℤ) e := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ e)]
    simp
  have hsum0 : ∑ r ∈ Ico 1 e, jacobiSym (r : ℤ) e = 0 := by
    have h := sum_jacobiSym_odd_squarefree_eq_zero he hodd hsf
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ e)] at h
    simpa [jacobiSym.zero_left he] using h
  have hrefl : ∑ r ∈ Ico 1 e, (r : ℤ) * jacobiSym (r : ℤ) e =
      ∑ r ∈ Ico 1 e, ((e - r : ℕ) : ℤ) * jacobiSym ((e - r : ℕ) : ℤ) e := by
    refine Finset.sum_bij (fun r _ ↦ e - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [mem_Ico] at hr₁ hr₂; omega
    · intro k hk; simp only [mem_Ico] at hk; exact ⟨e - k, by simp only [mem_Ico]; omega, by omega⟩
    · intro r hr
      rw [show e - (e - r) = r by have := (mem_Ico.mp hr).2; omega]
  have hneg : ∑ r ∈ Ico 1 e, ((e - r : ℕ) : ℤ) * jacobiSym ((e - r : ℕ) : ℤ) e =
      -(∑ r ∈ Ico 1 e, (r : ℤ) * jacobiSym (r : ℤ) e) := by
    have hterm : ∀ r ∈ Ico 1 e,
        ((e - r : ℕ) : ℤ) * jacobiSym ((e - r : ℕ) : ℤ) e =
          (e : ℤ) * jacobiSym (r : ℤ) e - (r : ℤ) * jacobiSym (r : ℤ) e := by
      intro r hr
      have hrlt : r ≤ e := (mem_Ico.mp hr).2.le
      rw [Int.natCast_sub hrlt]
      have hj : jacobiSym ((e : ℤ) - (r : ℤ)) e = jacobiSym (r : ℤ) e := by
        have hmod_eq : ((e : ℤ) - (r : ℤ)) % (e : ℤ) = (-(r : ℤ)) % (e : ℤ) := by
          rw [show (e : ℤ) - (r : ℤ) = -(r : ℤ) + (e : ℤ) by ring, Int.add_emod_right]
        rw [jacobiSym.mod_left' hmod_eq, jacobiSym.neg (r : ℤ) hodd,
            ZMod.χ₄_nat_one_mod_four hmod, one_mul]
      rw [hj]
      ring
    rw [sum_congr rfl hterm, Finset.sum_sub_distrib, ← mul_sum, hsum0, mul_zero, zero_sub]
  rw [hsplit]
  linarith [hrefl, hneg]

private lemma sum_mul_jacobiSym_div {d e : ℕ} (hed : e ∣ d) (he1 : 1 < e) (hodd : Odd e)
    (hsf : Squarefree e) :
    ∑ x ∈ range d, (x : ℤ) * jacobiSym (x : ℤ) e =
      ((d / e : ℕ) : ℤ) * ∑ r ∈ range e, (r : ℤ) * jacobiSym (r : ℤ) e := by
  let q := d / e
  have hdq : d = q * e := (Nat.div_mul_cancel hed).symm
  have hsum0 := sum_jacobiSym_odd_squarefree_eq_zero he1 hodd hsf
  have hbij : ∑ x ∈ range d, (x : ℤ) * jacobiSym (x : ℤ) e =
      ∑ kr ∈ range q ×ˢ range e,
        ((kr.1 * e + kr.2 : ℕ) : ℤ) * jacobiSym ((kr.1 * e + kr.2 : ℕ) : ℤ) e := by
    refine (Finset.sum_bij (fun kr _ ↦ kr.1 * e + kr.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨k, r⟩ hkr
      simp only [mem_product, mem_range] at hkr ⊢
      have : k * e + r < q * e := by nlinarith
      omega
    · intro ⟨k₁, r₁⟩ h₁ ⟨k₂, r₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      have hk : k₁ = k₂ := by
        have hdiv1 : (k₁ * e + r₁) / e = k₁ := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h₁.2, zero_add]
        have hdiv2 : (k₂ * e + r₂) / e = k₂ := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h₂.2, zero_add]
        rw [← hdiv1, heq, hdiv2]
      subst hk
      change k₁ * e + r₁ = k₁ * e + r₂ at heq
      exact Prod.ext rfl (Nat.add_left_cancel heq)
    · intro x hx
      simp only [mem_range] at hx
      refine ⟨(x / e, x % e), ?_, ?_⟩
      · simp only [mem_product, mem_range]
        exact ⟨by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega, Nat.mod_lt x (by omega)⟩
      · rw [mul_comm, Nat.div_add_mod]
    · intro ⟨k, r⟩ _; rfl
  rw [hbij, Finset.sum_product]
  have hinner : ∀ k ∈ range q,
      ∑ r ∈ range e, ((k * e + r : ℕ) : ℤ) * jacobiSym ((k * e + r : ℕ) : ℤ) e =
        ∑ r ∈ range e, (r : ℤ) * jacobiSym (r : ℤ) e := by
    intro k _
    have hterm : ∀ r ∈ range e,
        ((k * e + r : ℕ) : ℤ) * jacobiSym ((k * e + r : ℕ) : ℤ) e =
          (k : ℤ) * (e : ℤ) * jacobiSym (r : ℤ) e + (r : ℤ) * jacobiSym (r : ℤ) e := by
      intro r _
      have hj : jacobiSym ((k * e + r : ℕ) : ℤ) e = jacobiSym (r : ℤ) e := by
        apply jacobiSym.mod_left'
        push_cast
        rw [Int.mul_add_emod_self_right]
      rw [hj]
      push_cast
      ring
    rw [sum_congr rfl hterm, Finset.sum_add_distrib, ← mul_sum, hsum0, mul_zero, zero_add]
  rw [sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The denominator three has Jacobi moment one third. -/
theorem jacobiMoment_three : jacobiMoment 3 = 1 / 3 := by
  have hset : Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  have htwo : jacobiSym 2 3 = -1 := by
    rw [jacobiSym.at_two (by decide : Odd (3 : ℕ)), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  rw [jacobiMoment, hset, sum_insert (by decide), sum_singleton]
  norm_num [jacobiSym.one_left, htwo]

/-- Exact class-number formula for `∑_{n=0}^{d-1} (n² mod d)` on all odd squarefree `d ≥ 3`. -/
theorem sum_sq_mod_odd_squarefree {d : ℕ} (_hd : 3 ≤ d) (hodd : Odd d) (hsf : Squarefree d) :
    (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℝ)) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 -
      (d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hdpos : 0 < d := hodd.pos
  have : NeZero d := ⟨hdpos.ne'⟩
  have hstep1 : ∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ) =
      ∑ x ∈ range d, (x : ℤ) * (#{n : ZMod d | n ^ 2 = (x : ZMod d)} : ℤ) := by
    rw [sum_range_eq_sum_zmod]
    have hval : ∀ n : ZMod d, ((n.val ^ 2 % d : ℕ) : ℤ) = ((n ^ 2 : ZMod d).val : ℤ) := by
      intro n
      have : (n ^ 2 : ZMod d).val = n.val ^ 2 % d := by
        rw [← ZMod.val_natCast (n := d) (n.val ^ 2), Nat.cast_pow, ZMod.natCast_zmod_val]
      rw [this]
    simp_rw [hval]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun n : ZMod d ↦ n ^ 2)
      (t := (Finset.univ : Finset (ZMod d))) (fun _ _ ↦ mem_univ _)]
    rw [sum_range_eq_sum_zmod]
    apply sum_congr rfl
    intro x _
    have hconst : ∑ n ∈ univ with n ^ 2 = x, ((n ^ 2 : ZMod d).val : ℤ) =
        ∑ _n ∈ univ with _n ^ 2 = x, (x.val : ℤ) :=
      sum_congr rfl fun n hn ↦ by rw [(mem_filter.mp hn).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [ZMod.natCast_zmod_val]
  have hstep2 : ∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℤ) =
      ∑ e ∈ d.divisors, ∑ x ∈ range d, (x : ℤ) * jacobiSym (x : ℤ) e := by
    rw [hstep1]
    simp_rw [card_sqrts_odd_squarefree d hodd hsf]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
  have hstep2R : (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℝ)) =
      ∑ e ∈ d.divisors, ∑ x ∈ range d, (x : ℝ) * (jacobiSym (x : ℤ) e : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hstep2
    push_cast at this
    exact this
  rw [hstep2R]
  have h1mem : 1 ∈ d.divisors := Nat.one_mem_divisors.mpr hdpos.ne'
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hmain : ∑ x ∈ range d, (x : ℝ) * (jacobiSym (x : ℤ) 1 : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    simp only [jacobiSym.one_right, Int.cast_one, mul_one]
    have hnat : 2 * ∑ x ∈ range d, x = d * (d - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    have hreal : 2 * ∑ x ∈ range d, (x : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast [Nat.cast_sub hdpos] at this
      exact this
    linarith
  rw [hmain]
  have herase : ∑ e ∈ d.divisors.erase 1, ∑ x ∈ range d, (x : ℝ) * (jacobiSym (x : ℤ) e : ℝ) =
      -(d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
    rw [mul_sum]
    have hfilt : (d.divisors.erase 1).filter (fun e ↦ e % 4 = 3) =
        d.divisors.filter (fun e ↦ e % 4 = 3) := by
      ext e
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨⟨_, hd⟩, hm⟩; exact ⟨hd, hm⟩
      · rintro ⟨hd, hm⟩; exact ⟨⟨by omega, hd⟩, hm⟩
    rw [← Finset.sum_filter_add_sum_filter_not (d.divisors.erase 1) (fun e ↦ e % 4 = 3)]
    have hzero : ∑ e ∈ (d.divisors.erase 1).filter (fun e ↦ ¬ e % 4 = 3),
        ∑ x ∈ range d, (x : ℝ) * (jacobiSym (x : ℤ) e : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      simp only [mem_filter, mem_erase] at he
      have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he.1.2
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he.1.2
      have he1 : 1 < e := by omega
      have hodd_e : Odd e := hodd.of_dvd_nat he_dvd
      have hsf_e : Squarefree e := hsf.squarefree_of_dvd he_dvd
      have hmod1 : e % 4 = 1 := by
        obtain ⟨k, hk⟩ := hodd_e
        omega
      have hz := sum_mul_jacobiSym_div he_dvd he1 hodd_e hsf_e
      rw [sum_mul_jacobiSym_one_mod_four he1 hodd_e hsf_e hmod1, mul_zero] at hz
      have := congrArg (Int.cast (R := ℝ)) hz
      push_cast at this
      exact this
    rw [hzero, add_zero, hfilt]
    apply sum_congr rfl
    intro e he
    simp only [mem_filter] at he
    have he_dvd : e ∣ d := Nat.dvd_of_mem_divisors he.1
    have he1 : 1 < e := by omega
    have hodd_e : Odd e := hodd.of_dvd_nat he_dvd
    have hsf_e : Squarefree e := hsf.squarefree_of_dvd he_dvd
    have hdiv := sum_mul_jacobiSym_div he_dvd he1 hodd_e hsf_e
    have hdivR : ∑ x ∈ range d, (x : ℝ) * (jacobiSym (x : ℤ) e : ℝ) =
        ((d / e : ℕ) : ℝ) * ∑ r ∈ range e, (r : ℝ) * (jacobiSym (r : ℤ) e : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hdiv
      push_cast at this
      exact this
    have hrange_Ico : ∑ r ∈ range e, (r : ℝ) * (jacobiSym (r : ℤ) e : ℝ) =
        ∑ r ∈ Ico 1 e, (r : ℝ) * (jacobiSym (r : ℤ) e : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ e)]
      simp
    have hcast_div : ((d / e : ℕ) : ℝ) = (d : ℝ) / (e : ℝ) := by
      rw [Nat.cast_div he_dvd (by positivity)]
    rw [hdivR, hrange_Ico, hcast_div]
    unfold jacobiMoment
    ring
  rw [herase]
  ring

/-- The midpoint residue for odd moduli at least three. -/
private lemma midpoint_sq_mod_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    4 * ((((d - 1) / 2) ^ 2 % d : ℕ) : ℤ) =
      if d % 4 = 1 then 3 * (d : ℤ) + 1 else (d : ℤ) + 1 := by
  split_ifs with h1
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * k + 5 := ⟨d / 4 - 1, by omega⟩
    rw [show (4 * k + 5 - 1) / 2 = 2 * k + 2 by omega,
      show (2 * k + 2) ^ 2 = k * (4 * k + 5) + (3 * k + 4) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 * k + 4 < 4 * k + 5)]
    push_cast
    ring
  · have h3 : d % 4 = 3 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * k + 3 := ⟨d / 4, by omega⟩
    rw [show (4 * k + 3 - 1) / 2 = 2 * k + 1 by omega,
      show (2 * k + 1) ^ 2 = k * (4 * k + 3) + (k + 1) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : k + 1 < 4 * k + 3)]
    push_cast
    ring

/-- Exact class-number variance law for all odd squarefree moduli `d ≥ 3`. -/
theorem variance_odd_squarefree_class_number {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) :
    sieveVar d =
      (if d % 4 = 1 then ((d : ℝ) ^ 2 - 3 * d + 14) / (6 * (d : ℝ) ^ 2)
       else (((d : ℝ) - 2) * ((d : ℝ) - 7)) / (6 * (d : ℝ) ^ 2)) +
      (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hS := variance_sum_odd (by omega) hodd
  have hSR : 6 * (discSqSum d : ℝ) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) -
      24 * (∑ n ∈ range d, ((n ^ 2 % d : ℕ) : ℝ)) +
      12 * (d : ℝ) * ((((d - 1) / 2) ^ 2 % d : ℕ) : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hS
    push_cast at this
    exact this
  rw [discSqSum_eq_cube_mul_sieveVar (by omega), sum_sq_mod_odd_squarefree hd hodd hsf] at hSR
  have hmid := congrArg (Int.cast (R := ℝ)) (midpoint_sq_mod_odd hd hodd)
  split_ifs at hmid ⊢ with h1
  · simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hmid
    have h6 : 6 * (d : ℝ) ^ 3 * sieveVar d =
        (d : ℝ) * ((d : ℝ) ^ 2 - 3 * d + 14) +
        24 * (d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
      linear_combination hSR + 3 * (d : ℝ) * hmid
    field_simp [hd0]
    linear_combination (norm := (field_simp [hd0]; ring)) h6 / (d : ℝ)
  · simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hmid
    have h6 : 6 * (d : ℝ) ^ 3 * sieveVar d =
        (d : ℝ) * (((d : ℝ) - 2) * ((d : ℝ) - 7)) +
        24 * (d : ℝ) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
      linear_combination hSR + 3 * (d : ℝ) * hmid
    field_simp [hd0]
    linear_combination (norm := (field_simp [hd0]; ring)) h6 / (d : ℝ)

/-- For every prime `p ≡ 1 (mod 4)`, the variance `V(p)` is purely rational with no
class-number contribution: `V(p) = (p² - 3p + 14) / (6 p²)`. -/
theorem variance_prime_one_mod_four {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    sieveVar p = ((p : ℝ) ^ 2 - 3 * p + 14) / (6 * (p : ℝ) ^ 2) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hsf : Squarefree p := hp.squarefree
  have hV := variance_odd_squarefree_class_number hp3 hodd hsf
  have hempty : (p.divisors.filter fun e ↦ e % 4 = 3) = ∅ := by
    rw [hp.divisors]
    ext e
    simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) <;> omega
  rw [hV, ite_eq_left hmod, hempty, sum_empty, mul_zero, add_zero]

/-- For every prime `p ≡ 3 (mod 4)`, the variance `V(p)` contains the exact class-number
term `4 H(p) / p²`: `V(p) = (p - 2)(p - 7) / (6 p²) + 4 H(p) / p²`. -/
theorem variance_prime_three_mod_four {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    sieveVar p = (((p : ℝ) - 2) * ((p : ℝ) - 7)) / (6 * (p : ℝ) ^ 2) +
      4 * jacobiMoment p / (p : ℝ) ^ 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hsf : Squarefree p := hp.squarefree
  have hV := variance_odd_squarefree_class_number hp3 hodd hsf
  have hsing : (p.divisors.filter fun e ↦ e % 4 = 3) = {p} := by
    rw [hp.divisors]
    ext e
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · omega
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hmod⟩
  rw [hV, ite_eq_right (by omega), hsing, sum_singleton]
  ring

private lemma sum_sq_mod_odd_prime_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    2 * ∑ n ∈ range (p ^ 2), ((n ^ 2 % p ^ 2 : ℕ) : ℤ) =
      (p : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 + 2 * (p : ℤ) * ∑ a ∈ range p, ((a ^ 2 % p : ℕ) : ℤ) := by
  have hp_pos : 0 < p := hp.pos
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbij : ∑ n ∈ range (p ^ 2), ((n ^ 2 % p ^ 2 : ℕ) : ℤ) =
      ∑ ab ∈ range p ×ˢ range p, (((ab.1 + ab.2 * p) ^ 2 % p ^ 2 : ℕ) : ℤ) := by
    refine (Finset.sum_bij (fun ab _ ↦ ab.1 + ab.2 * p) ?_ ?_ ?_ ?_).symm
    · intro ⟨a, b⟩ hab
      simp only [mem_product, mem_range] at hab ⊢
      nlinarith
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [mem_product, mem_range] at h₁ h₂
      have hb : b₁ = b₂ := by
        have hd1 : (a₁ + b₁ * p) / p = b₁ := by
          rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt h₁.1, zero_add]
        have hd2 : (a₂ + b₂ * p) / p = b₂ := by
          rw [Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_of_lt h₂.1, zero_add]
        rw [← hd1, heq, hd2]
      subst hb
      change a₁ + b₁ * p = a₂ + b₁ * p at heq
      exact Prod.ext (Nat.add_right_cancel heq) rfl
    · intro n hn
      simp only [mem_range] at hn
      refine ⟨(n % p, n / p), ?_, ?_⟩
      · simp only [mem_product, mem_range]
        exact ⟨Nat.mod_lt n hp_pos, by rw [Nat.div_lt_iff_lt_mul hp_pos]; nlinarith⟩
      · rw [mul_comm, Nat.mod_add_div]
    · intro ⟨a, b⟩ _; rfl
  rw [hbij, Finset.sum_product]
  have h0 : ∑ b ∈ range p, (((0 + b * p) ^ 2 % p ^ 2 : ℕ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    simp [zero_add, mul_pow]
  have hsplit : ∑ a ∈ range p, ∑ b ∈ range p, (((a + b * p) ^ 2 % p ^ 2 : ℕ) : ℤ) =
      ∑ a ∈ Ico 1 p, ∑ b ∈ range p, (((a + b * p) ^ 2 % p ^ 2 : ℕ) : ℤ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hp_pos, Finset.sum_range_one, h0, zero_add]
  have hinner : ∀ a ∈ Ico 1 p,
      2 * ∑ b ∈ range p, (((a + b * p) ^ 2 % p ^ 2 : ℕ) : ℤ) =
        (p : ℤ) ^ 2 * ((p : ℤ) - 1) + 2 * (p : ℤ) * ((a ^ 2 % p : ℕ) : ℤ) := by
    intro a ha
    simp only [mem_Ico] at ha
    have hdecomp : ∀ b : ℕ,
        (a + b * p) ^ 2 % p ^ 2 = ((2 * a * b + a ^ 2 / p) % p) * p + a ^ 2 % p := by
      intro b
      set q := a ^ 2 / p
      set r := a ^ 2 % p
      have hqr : p * q + r = a ^ 2 := Nat.div_add_mod (a ^ 2) p
      have hr : r < p := Nat.mod_lt _ hp_pos
      set s := (2 * a * b + q) % p
      set t := (2 * a * b + q) / p
      have hst : p * t + s = 2 * a * b + q := Nat.div_add_mod (2 * a * b + q) p
      have hs : s < p := Nat.mod_lt _ hp_pos
      have heq : (a + b * p) ^ 2 = (b ^ 2 + t) * p ^ 2 + (s * p + r) := by
        nlinarith [hqr, hst]
      have hlt : s * p + r < p ^ 2 := by nlinarith
      rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    simp_rw [hdecomp]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul]
    have hperm : ∑ b ∈ range p, (((2 * a * b + a ^ 2 / p) % p : ℕ) : ℤ) =
        ∑ s ∈ range p, (s : ℤ) := by
      rw [sum_range_eq_sum_zmod, sum_range_eq_sum_zmod]
      have h2a_ne : (2 * a : ZMod p) ≠ 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h
          have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
          have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2dvd |>.resolve_left hp.ne_one
          subst hp2
          exact absurd hodd (by decide)
        have hane : (a : ZMod p) ≠ 0 := by
          intro h
          have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h
          exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
        exact mul_ne_zero h2ne hane
      let aff : ZMod p ≃ ZMod p :=
        (Equiv.mulLeft₀ (2 * a : ZMod p) h2a_ne).trans (Equiv.addRight ((a ^ 2 / p : ℕ) : ZMod p))
      refine Fintype.sum_equiv aff _ _ fun b ↦ ?_
      have hval : (aff b).val = (2 * a * b.val + a ^ 2 / p) % p := by
        change (((2 * a : ZMod p) * b + ((a ^ 2 / p : ℕ) : ZMod p)).val) = _
        have : (2 * a : ZMod p) * b + ((a ^ 2 / p : ℕ) : ZMod p) =
            ((2 * a * b.val + a ^ 2 / p : ℕ) : ZMod p) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast]
      rw [hval]
    rw [hperm]
    have hsum_id : 2 * ∑ s ∈ range p, (s : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
      have hnat : 2 * ∑ s ∈ range p, s = p * (p - 1) := by
        rw [mul_comm, Finset.sum_range_id_mul_two]
      have := congrArg (Nat.cast (R := ℤ)) hnat
      push_cast [Int.natCast_sub hp_pos] at this
      exact this
    have : 2 * ((∑ s ∈ range p, (s : ℤ)) * (p : ℤ) + (p : ℤ) * ((a ^ 2 % p : ℕ) : ℤ)) =
        (2 * ∑ s ∈ range p, (s : ℤ)) * (p : ℤ) + 2 * (p : ℤ) * ((a ^ 2 % p : ℕ) : ℤ) := by ring
    rw [this, hsum_id]
    ring
  rw [hsplit, Finset.mul_sum, sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_a : ∑ a ∈ Ico 1 p, ((a ^ 2 % p : ℕ) : ℤ) = ∑ a ∈ range p, ((a ^ 2 % p : ℕ) : ℤ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hp_pos]
    simp
  rw [hsum_a, Int.natCast_sub hp_pos, Nat.cast_one]
  ring

/-- Exact variance on odd prime squares `p²`:
`V(p²) = (p⁴ - 3p² + 12p + 2) / (6 p⁴) + (if p ≡ 3 (mod 4) then 4 H(p) / p⁴ else 0)`. -/
theorem variance_odd_prime_sq {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    sieveVar (p ^ 2) =
      ((p : ℝ) ^ 4 - 3 * (p : ℝ) ^ 2 + 12 * p + 2) / (6 * (p : ℝ) ^ 4) +
      if p % 4 = 3 then 4 * jacobiMoment p / (p : ℝ) ^ 4 else 0 := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hodd2 : Odd (p ^ 2) := hodd.pow
  have hmod1 : p ^ 2 % 4 = 1 := by
    obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega
  have hS := variance_sum_odd (d := p ^ 2) (by nlinarith) hodd2
  have hSR : 6 * (discSqSum (p ^ 2) : ℝ) =
      ((p : ℝ) ^ 2) * (((p : ℝ) ^ 2) ^ 2 - 1) -
      24 * (∑ n ∈ range (p ^ 2), ((n ^ 2 % p ^ 2 : ℕ) : ℝ)) +
      12 * ((p : ℝ) ^ 2) * ((((p ^ 2 - 1) / 2) ^ 2 % p ^ 2 : ℕ) : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hS
    push_cast at this
    exact this
  rw [discSqSum_eq_cube_mul_sieveVar (by nlinarith)] at hSR
  have hmid := congrArg (Int.cast (R := ℝ)) (midpoint_sq_mod_odd (by nlinarith : 3 ≤ p ^ 2) hodd2)
  rw [ite_eq_left hmod1] at hmid
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
    Nat.cast_pow] at hmid
  rw [show (((p : ℤ) ^ 2 : ℤ) : ℝ) = (p : ℝ) ^ 2 by push_cast; ring] at hmid
  simp only [Nat.cast_pow] at hSR
  have hsq2 := congrArg (Int.cast (R := ℝ)) (sum_sq_mod_odd_prime_sq hp hodd)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat,
    Int.cast_one, Int.cast_sum, Int.cast_natCast] at hsq2
  have hsqp := sum_sq_mod_odd_squarefree hp3 hodd hp.squarefree
  have hdivp : ∑ e ∈ p.divisors with e % 4 = 3, jacobiMoment e =
      if p % 4 = 3 then jacobiMoment p else 0 := by
    rw [hp.divisors]
    split_ifs with h3
    · have : ({1, p} : Finset ℕ).filter (fun e ↦ e % 4 = 3) = {p} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hm⟩
          · omega
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, h3⟩
      rw [this, sum_singleton]
    · have : ({1, p} : Finset ℕ).filter (fun e ↦ e % 4 = 3) = ∅ := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> omega
      rw [this, sum_empty]
  rw [hdivp] at hsqp
  have h6 : 6 * ((p : ℝ) ^ 2) ^ 3 * sieveVar (p ^ 2) =
      (p : ℝ) ^ 2 * ((p : ℝ) ^ 4 - 3 * (p : ℝ) ^ 2 + 12 * p + 2) +
      24 * (p : ℝ) ^ 2 * (if p % 4 = 3 then jacobiMoment p else 0) := by
    linear_combination hSR + 3 * (p : ℝ) ^ 2 * hmid - 12 * hsq2 - 24 * (p : ℝ) * hsqp
  split_ifs at h6 ⊢ <;> field_simp [hp0] <;>
    linear_combination (norm := (field_simp [hp0]; ring)) h6 / (p : ℝ) ^ 2

/-! ### Lag-one covariance -/

private lemma odd_symmetric_sum {d : ℕ} (hodd : Odd d) (g : ℕ → ℤ) (h0 : g 0 = 0)
    (hs : ∀ k < d, g (d - k) = g k) :
    ∑ k ∈ range d, g k = 2 * ∑ k ∈ Ico 1 ((d - 1) / 2 + 1), g k := by
  obtain ⟨m, rfl⟩ := hodd
  let d := 2 * m + 1
  change ∑ k ∈ range d, g k = _
  rw [show (d - 1) / 2 = m by omega, ← sum_range_add_sum_Ico _ (by omega : m + 1 ≤ d),
    ← sum_range_add_sum_Ico _ (by omega : 1 ≤ m + 1), sum_range_one, h0, zero_add]
  have hright : ∑ k ∈ Ico (m + 1) d, g k = ∑ k ∈ Ico 1 (m + 1), g k := by
    refine sum_bij (fun k _ ↦ d - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_Ico] at hk ⊢
      omega
    · intro k hk l hl h
      simp only [mem_Ico] at hk hl
      omega
    · intro k hk
      simp only [mem_Ico] at hk
      exact ⟨d - k, by simp only [mem_Ico]; omega, by omega⟩
    · intro k hk
      exact (hs k (mem_Ico.mp hk).2).symm
  rw [hright, two_mul]

private lemma residue_product_sum {d : ℕ} (hodd : Odd d) :
    12 * (∑ k ∈ Ico 1 ((d - 1) / 2 + 1),
      (↑(4 * k % d) : ℤ) * ((d : ℤ) - ↑(4 * k % d))) = (d : ℤ) * ((d : ℤ) ^ 2 - 1) := by
  have : NeZero d := ⟨hodd.pos.ne'⟩
  let g (k : ℕ) : ℤ := ↑(4 * k % d) * ((d : ℤ) - ↑(4 * k % d))
  have hsymm : ∀ k < d, g (d - k) = g k := by
    intro k hk
    have hsum : (4 * (d - k) + 4 * k) % d = 0 := by
      rw [show 4 * (d - k) + 4 * k = 4 * d by omega, Nat.mul_mod_left]
    have h1 := Nat.mod_lt (4 * (d - k)) hodd.pos
    have h2 := Nat.mod_lt (4 * k) hodd.pos
    have hz : (4 * (d - k) % d + 4 * k % d) % d = 0 := by
      rw [← Nat.add_mod, hsum]
    have hcases : 4 * (d - k) % d + 4 * k % d = 0 ∨
        4 * (d - k) % d + 4 * k % d = d := by
      by_cases hlt : 4 * (d - k) % d + 4 * k % d < d
      · exact Or.inl ((Nat.mod_eq_of_lt hlt).symm.trans hz)
      · have he := Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)
        have hbound : 4 * (d - k) % d + 4 * k % d - d < d := by omega
        rw [Nat.mod_eq_of_lt hbound, hz] at he
        omega
    rcases hcases with h | h
    · have hleft : 4 * (d - k) % d = 0 := by omega
      have hright : 4 * k % d = 0 := by omega
      dsimp only [g]
      rw [hleft, hright]
    · have he : (↑(4 * (d - k) % d) : ℤ) + ↑(4 * k % d) = d := by exact_mod_cast h
      dsimp only [g]
      linear_combination
        (↑(4 * k % d) - ↑(4 * (d - k) % d)) * he
  have hhalf := odd_symmetric_sum hodd g (by simp [g] : g 0 = 0) hsymm
  have hperm : ∑ k ∈ range d, g k = ∑ r ∈ range d, (r : ℤ) * ((d : ℤ) - (r : ℤ)) := by
    rw [sum_range_eq_sum_zmod, sum_range_eq_sum_zmod]
    have h2 : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
    have h4 : Nat.Coprime 4 d := by simpa using h2.mul_left h2
    let u := ZMod.unitOfCoprime 4 h4
    refine Fintype.sum_equiv u.mulLeft _ _ fun k ↦ ?_
    have hval : (u.mulLeft k).val = 4 * k.val % d := by
      change ((u : ZMod d) * k).val = _
      rw [show (u : ZMod d) = (4 : ZMod d) from ZMod.coe_unitOfCoprime 4 h4]
      conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Nat.cast_ofNat, ← Nat.cast_mul,
        ZMod.val_natCast]
    rw [hval]
  have hquad (n : ℕ) :
      6 * ∑ r ∈ range n, (r : ℤ) * ((d : ℤ) - (r : ℤ)) =
        3 * (d : ℤ) * n * ((n : ℤ) - 1) - (n : ℤ) * ((n : ℤ) - 1) * (2 * (n : ℤ) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  change 12 * (∑ k ∈ Ico 1 ((d - 1) / 2 + 1), g k) = _
  rw [show (12 : ℤ) = 6 * 2 by norm_num, mul_assoc, ← hhalf, hperm, hquad]
  ring

private lemma sum_two_step_by_parts (a : ℕ → ℤ) (h0 : a 0 = 0) {d : ℕ} (hodd : Odd d)
    (hmid : a ((d - 1) / 2 + 1) = a ((d - 1) / 2)) :
    let m := (d - 1) / 2
    let q := (d - 1) / 4
    (∑ k ∈ Ico 1 (q + 1), (a (k - 1) - a (k + 1)) * ((d : ℤ) - 8 * (k : ℤ))) +
    (∑ k ∈ Ico (q + 1) (m + 1), (a (k - 1) - a (k + 1)) * (3 * (d : ℤ) - 8 * (k : ℤ))) =
      -16 * (∑ j ∈ Ico 1 (m + 1), a j) +
      (d : ℤ) * a 1 + 2 * (d : ℤ) * (a q + a (q + 1)) + 2 * (d : ℤ) * a m := by
  intro m q
  let b (k : ℕ) := a (k - 1) - a (k + 1)
  have hc (N : ℕ) : ∑ k ∈ Ico 1 (N + 1), b k = a 1 - a N - a (N + 1) := by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [sum_Ico_succ_top (show 1 ≤ N + 1 by omega), ih]
      simp only [b, Nat.add_sub_cancel]
      ring
  have hw (N : ℕ) : ∑ k ∈ Ico 1 (N + 1), b k * (k : ℤ) =
      2 * (∑ k ∈ Ico 1 (N + 1), a k) - ((N : ℤ) + 1) * a N - (N : ℤ) * a (N + 1) := by
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [sum_Ico_succ_top (show 1 ≤ N + 1 by omega), ih,
        sum_Ico_succ_top (show 1 ≤ N + 1 by omega)]
      simp only [b, Nat.add_sub_cancel, Nat.cast_succ]
      ring
  have hrewrite (i j : ℕ) (c : ℤ) :
      ∑ k ∈ Ico i j, b k * (c - 8 * (k : ℤ)) =
        c * (∑ k ∈ Ico i j, b k) - 8 * ∑ k ∈ Ico i j, b k * (k : ℤ) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have hqm : q + 1 ≤ m + 1 := by omega
  have hc2 : ∑ k ∈ Ico (q + 1) (m + 1), b k =
      (∑ k ∈ Ico 1 (m + 1), b k) - ∑ k ∈ Ico 1 (q + 1), b k := by
    rw [← sum_Ico_consecutive b (by omega : 1 ≤ q + 1) hqm]
    abel
  have hw2 : ∑ k ∈ Ico (q + 1) (m + 1), b k * (k : ℤ) =
      (∑ k ∈ Ico 1 (m + 1), b k * (k : ℤ)) - ∑ k ∈ Ico 1 (q + 1), b k * (k : ℤ) := by
    rw [← sum_Ico_consecutive _ (by omega : 1 ≤ q + 1) hqm]
    abel
  have hd : (d : ℤ) = 2 * (m : ℤ) + 1 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  change (∑ k ∈ Ico 1 (q + 1), b k * ((d : ℤ) - 8 * (k : ℤ))) +
    (∑ k ∈ Ico (q + 1) (m + 1), b k * (3 * (d : ℤ) - 8 * (k : ℤ))) = _
  change a (m + 1) = a m at hmid
  rw [hrewrite, hrewrite, hc2, hw2, hc, hc, hw q, hw m, hmid, hd]
  ring


private lemma sum_succ_eq_of_endpoint {G : Type*} [AddCommGroup G] {d : ℕ} (f : ℕ → G)
    (h : f d = f 0) : ∑ n ∈ range d, f (n + 1) = ∑ n ∈ range d, f n := by
  have he := Finset.sum_range_sub' f d
  rw [sum_sub_distrib, h, sub_self] at he
  exact (sub_eq_zero.mp he).symm

private lemma two_step_energy {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    let a (n : ℕ) : ℤ := ↑(n ^ 2 % d)
    let m := (d - 1) / 2
    let q := (d - 1) / 4
    6 * (∑ n ∈ range d, (a (n + 2) - a n) ^ 2) =
      (d : ℤ) * ((d : ℤ) ^ 2 - 1) - 96 * (∑ n ∈ range d, a n) +
      12 * (d : ℤ) * a 1 + 24 * (d : ℤ) * (a q + a (q + 1)) + 24 * (d : ℤ) * a m := by
  intro a m q
  have hd_eq : d = 2 * m + 1 := by obtain ⟨j, hj⟩ := hodd; omega
  have ha0 : a 0 = 0 := by simp [a]
  have harefl (n : ℕ) (hn : n ≤ d) : a (d - n) = a n :=
    congrArg Int.ofNat (sq_mod_symm hn)
  have hamp : a (m + 1) = a m := by
    rw [show m + 1 = d - m by omega, harefl _ (by omega)]
  let g (k : ℕ) : ℤ := if k = 0 then 0 else (a (k + 1) - a (k - 1)) ^ 2
  have hg (k : ℕ) (hk : k ≠ 0) : g k = (a (k + 1) - a (k - 1)) ^ 2 := by simp [g, hk]
  have hgs (k : ℕ) (hk : k < d) : g (d - k) = g k := by
    by_cases h : k = 0
    · subst k
      have hperiod : a (d + 1) = a 1 := by
        dsimp only [a]
        have he : (d + 1) % d = 1 % d := by rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
        have heq : d + 1 ≡ 1 [MOD d] := he
        exact congrArg Int.ofNat (heq.pow 2)
      rw [Nat.sub_zero, hg _ (by omega), hperiod, harefl 1 (by omega)]
      simp [g]
    · rw [hg _ (by omega), hg _ h,
        show d - k + 1 = d - (k - 1) by omega, show d - k - 1 = d - (k + 1) by omega,
        harefl _ (by omega), harefl _ (by omega)]
      ring
  have hsymm : ∑ n ∈ range d, (a (n + 2) - a n) ^ 2 =
      2 * ∑ k ∈ Ico 1 (m + 1), g k := by
    calc
      _ = ∑ n ∈ range d, g (n + 1) := by
        apply sum_congr rfl
        intro n _
        rw [hg _ (by omega), Nat.add_sub_cancel]
      _ = ∑ k ∈ range d, g k := sum_succ_eq_of_endpoint g (by simpa using hgs 0 (by omega))
      _ = _ := odd_symmetric_sum hodd g (by simp [g]) hgs
  let r (k : ℕ) := 4 * k % d
  let F (k : ℕ) : ℤ := ↑(r k) * ((d : ℤ) - ↑(r k))
  let B (k : ℕ) : ℤ := (a (k - 1) - a (k + 1)) * ((d : ℤ) - 2 * (r k : ℤ))
  have hterm (k : ℕ) (hk : k ∈ Ico 1 (m + 1)) : g k = F k + B k := by
    have hk1 := (mem_Ico.mp hk).1
    have hstep : (k + 1) ^ 2 = (k - 1) ^ 2 + 4 * k := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [show 1 + j - 1 = j by omega]
      ring
    have hmod : (k + 1) ^ 2 % d = (((k - 1) ^ 2 % d) + r k) % d := by
      rw [hstep, Nat.add_mod]
    have hkey := mod_add_sub_sq (Nat.mod_lt ((k - 1) ^ 2) (by omega : 0 < d))
      (Nat.mod_lt (4 * k) (by omega : 0 < d))
    rw [hg _ (by omega)]
    dsimp only [a, F, B]
    rw [hmod]
    exact hkey
  have hB₁ (k : ℕ) (hk : k ∈ Ico 1 (q + 1)) :
      B k = (a (k - 1) - a (k + 1)) * ((d : ℤ) - 8 * (k : ℤ)) := by
    have hlt : 4 * k < d := by have := (mem_Ico.mp hk).2; omega
    dsimp only [B, r]
    rw [Nat.mod_eq_of_lt hlt]
    push_cast
    ring
  have hB₂ (k : ℕ) (hk : k ∈ Ico (q + 1) (m + 1)) :
      B k = (a (k - 1) - a (k + 1)) * (3 * (d : ℤ) - 8 * (k : ℤ)) := by
    obtain ⟨hl, hh⟩ := mem_Ico.mp hk
    have hge : d ≤ 4 * k := by omega
    have hlt : 4 * k - d < d := by omega
    dsimp only [B, r]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt, Int.natCast_sub hge]
    push_cast
    ring
  have hB := sum_two_step_by_parts a ha0 hodd hamp
  have hsplit : ∑ k ∈ Ico 1 (m + 1), B k = _ := (
    sum_Ico_consecutive B (by omega : 1 ≤ q + 1) (by omega : q + 1 ≤ m + 1)).symm
  have hF := residue_product_sum hodd
  change 12 * (∑ k ∈ Ico 1 (m + 1), F k) = _ at hF
  have ha := odd_symmetric_sum hodd a ha0 fun k hk ↦ harefl k hk.le
  rw [hsymm, sum_congr rfl hterm, sum_add_distrib, hsplit,
    sum_congr rfl hB₁, sum_congr rfl hB₂, hB, ha]
  linear_combination hF

private lemma quarter_residue_sum {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d) (h9 : d ≠ 9) :
    let q := (d - 1) / 4
    8 * ((q ^ 2 % d) + ((q + 1) ^ 2 % d)) = (12 - d % 8) * d + 5 := by
  dsimp only
  have ho := Nat.odd_iff.mp hodd
  by_cases hs : d < 17
  · interval_cases d <;> omega
  have hr : d % 16 = 1 ∨ d % 16 = 3 ∨ d % 16 = 5 ∨ d % 16 = 7 ∨
      d % 16 = 9 ∨ d % 16 = 11 ∨ d % 16 = 13 ∨ d % 16 = 15 := by omega
  rcases hr with h | h | h | h | h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 17) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 17) - 1) / 4 = 4 * t + 4 by omega,
      show (4 * t + 4) ^ 2 = t * (16 * t + 17) + (15 * t + 16) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 15 * t + 16 < (16 * t + 17)),
      show (4 * t + 4 + 1) ^ 2 = (t + 1) * (16 * t + 17) + (7 * t + 8) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 7 * t + 8 < (16 * t + 17))]
    rw [show (16 * t + 17) % 8 = 1 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 19) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 19) - 1) / 4 = 4 * t + 4 by omega,
      show (4 * t + 4) ^ 2 = t * (16 * t + 19) + (13 * t + 16) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 13 * t + 16 < (16 * t + 19)),
      show (4 * t + 4 + 1) ^ 2 = (t + 1) * (16 * t + 19) + (5 * t + 6) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 5 * t + 6 < (16 * t + 19))]
    rw [show (16 * t + 19) % 8 = 3 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 21) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 21) - 1) / 4 = 4 * t + 5 by omega,
      show (4 * t + 5) ^ 2 = (t + 1) * (16 * t + 21) + (3 * t + 4) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 * t + 4 < (16 * t + 21)),
      show (4 * t + 5 + 1) ^ 2 = (t + 1) * (16 * t + 21) + (11 * t + 15) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 11 * t + 15 < (16 * t + 21))]
    rw [show (16 * t + 21) % 8 = 5 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 23) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 23) - 1) / 4 = 4 * t + 5 by omega,
      show (4 * t + 5) ^ 2 = (t + 1) * (16 * t + 23) + (1 * t + 2) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 * t + 2 < (16 * t + 23)),
      show (4 * t + 5 + 1) ^ 2 = (t + 1) * (16 * t + 23) + (9 * t + 13) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 9 * t + 13 < (16 * t + 23))]
    rw [show (16 * t + 23) % 8 = 7 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 25) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 25) - 1) / 4 = 4 * t + 6 by omega,
      show (4 * t + 6) ^ 2 = (t + 1) * (16 * t + 25) + (7 * t + 11) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 7 * t + 11 < (16 * t + 25)),
      show (4 * t + 6 + 1) ^ 2 = (t + 1) * (16 * t + 25) + (15 * t + 24) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 15 * t + 24 < (16 * t + 25))]
    rw [show (16 * t + 25) % 8 = 1 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 27) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 27) - 1) / 4 = 4 * t + 6 by omega,
      show (4 * t + 6) ^ 2 = (t + 1) * (16 * t + 27) + (5 * t + 9) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 5 * t + 9 < (16 * t + 27)),
      show (4 * t + 6 + 1) ^ 2 = (t + 1) * (16 * t + 27) + (13 * t + 22) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 13 * t + 22 < (16 * t + 27))]
    rw [show (16 * t + 27) % 8 = 3 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 29) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 29) - 1) / 4 = 4 * t + 7 by omega,
      show (4 * t + 7) ^ 2 = (t + 1) * (16 * t + 29) + (11 * t + 20) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 11 * t + 20 < (16 * t + 29)),
      show (4 * t + 7 + 1) ^ 2 = (t + 2) * (16 * t + 29) + (3 * t + 6) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 3 * t + 6 < (16 * t + 29))]
    rw [show (16 * t + 29) % 8 = 5 by omega]
    ring
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, d = (16 * t + 31) := ⟨d / 16 - 1, by omega⟩
    rw [show ((16 * t + 31) - 1) / 4 = 4 * t + 7 by omega,
      show (4 * t + 7) ^ 2 = (t + 1) * (16 * t + 31) + (9 * t + 18) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 9 * t + 18 < (16 * t + 31)),
      show (4 * t + 7 + 1) ^ 2 = (t + 2) * (16 * t + 31) + (1 * t + 2) by ring,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 1 * t + 2 < (16 * t + 31))]
    rw [show (16 * t + 31) % 8 = 7 by omega]
    ring

/-- Exact lag-one covariance on odd squarefree moduli at least five. -/
theorem covariance_lag_one_odd_squarefree {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d)
    (hsf : Squarefree d) :
    sieveCov d 1 = -1 / 12 + (4 - ((d % 8 : ℕ) : ℝ)) / (4 * (d : ℝ)) +
      13 / (3 * (d : ℝ) ^ 2) +
      (4 / (d : ℝ) ^ 2) * ∑ e ∈ d.divisors with e % 4 = 3, jacobiMoment e := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  let a (n : ℕ) : ℝ := ↑(n ^ 2 % d)
  let m := (d - 1) / 2
  let q := (d - 1) / 4
  have ha (n : ℕ) : a (n + 1) - a n = -(d : ℝ) * disc d n := by
    dsimp [a, disc, fracSq]
    field_simp [hd0]
    ring
  have hS : 6 * ((d : ℝ) ^ 3 * sieveVar d) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) - 24 * (∑ n ∈ range d, a n) + 12 * (d : ℝ) * a m := by
    have h := congrArg (Int.cast (R := ℝ)) (variance_sum_odd (by omega) hodd)
    have he := discSqSum_eq_cube_mul_sieveVar (d := d) (by omega)
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, he,
      a, m] using h
  have hE : 6 * (∑ n ∈ range d, (a (n + 2) - a n) ^ 2) =
      (d : ℝ) * ((d : ℝ) ^ 2 - 1) - 96 * (∑ n ∈ range d, a n) +
      12 * (d : ℝ) * a 1 + 24 * (d : ℝ) * (a q + a (q + 1)) + 24 * (d : ℝ) * a m := by
    have h := congrArg (Int.cast (R := ℝ)) (two_step_energy (by omega) hodd)
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, a, m, q] using h
  have hA := sum_sq_mod_odd_squarefree (by omega) hodd hsf
  change (∑ n ∈ range d, a n) = _ at hA
  have h9 : d ≠ 9 := by
    rintro rfl
    exact (by decide : ¬ IsUnit (3 : ℕ)) (hsf 3 (by decide))
  have hQ : 8 * (a q + a (q + 1)) = (12 - ((d % 8 : ℕ) : ℝ)) * (d : ℝ) + 5 := by
    have h := congrArg (Nat.cast (R := ℝ)) (quarter_residue_sum hd hodd h9)
    have hle : d % 8 ≤ 12 := by omega
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_sub hle, a, q] using h
  have ha1 : a 1 = 1 := by simp [a, Nat.mod_eq_of_lt (show 1 < d by omega)]
  have hs : ∑ n ∈ range d, disc d (n + 1) ^ 2 = ∑ n ∈ range d, disc d n ^ 2 :=
    sum_succ_eq_of_endpoint (fun n ↦ disc d n ^ 2) (by
      simpa using congrArg (fun x : ℝ ↦ x ^ 2) (disc_add_modulus d 0))
  have hLink : ∑ n ∈ range d, (a (n + 2) - a n) ^ 2 =
      2 * (d : ℝ) ^ 3 * (sieveVar d + sieveCov d 1) := by
    calc
      _ = (d : ℝ) ^ 2 * ∑ n ∈ range d,
          (disc d n ^ 2 + disc d (n + 1) ^ 2 + 2 * (disc d n * disc d (n + 1))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        have hh := ha (n + 1)
        linear_combination (norm := ring) (a (n + 2) - a n - (d : ℝ) *
          (disc d n + disc d (n + 1))) * (ha n + hh)
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs]
        unfold sieveVar sieveCov
        field_simp [hd0]
        ring
  rw [hLink, ha1] at hE
  linear_combination (norm := (field_simp [hd0]; ring))
    (hE - 2 * hS - 48 * hA + 3 * (d : ℝ) * hQ) / (12 * (d : ℝ) ^ 3)

/-- The prime lag-one law with its explicit mod-eight term. -/
theorem covariance_lag_one_prime {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    sieveCov p 1 = -1 / 12 + (4 - ((p % 8 : ℕ) : ℝ)) / (4 * (p : ℝ)) +
      13 / (3 * (p : ℝ) ^ 2) +
      if p % 4 = 3 then 4 * jacobiMoment p / (p : ℝ) ^ 2 else 0 := by
  have hodd := hp.odd_of_ne_two (by omega)
  rw [covariance_lag_one_odd_squarefree (by omega) hodd hp.squarefree, hp.divisors]
  split_ifs with h
  · have hf : ({1, p} : Finset ℕ).filter (fun e ↦ e % 4 = 3) = {p} := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, he⟩
        · omega
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, h⟩
    rw [hf, sum_singleton]
    ring
  · have hf : ({1, p} : Finset ℕ).filter (fun e ↦ e % 4 = 3) = ∅ := by
      ext e
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> omega
    rw [hf, sum_empty, mul_zero]

/-- Subtracting lag one from the variance cancels the Jacobi moment. -/
theorem variance_sub_covariance_lag_one_prime {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    sieveVar p - sieveCov p 1 = 1 / 4 +
      (((p % 8 : ℕ) : ℝ) - (if p % 4 = 1 then 6 else 10)) / (4 * (p : ℝ)) -
      2 / (p : ℝ) ^ 2 := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  rw [covariance_lag_one_prime hp hp11]
  by_cases h : p % 4 = 1
  · rw [variance_prime_one_mod_four hp h, ite_eq_left h, ite_eq_right (by omega : p % 4 ≠ 3)]
    field_simp [hp0]
    ring
  · have h3 : p % 4 = 3 := by omega
    rw [variance_prime_three_mod_four hp h3, ite_eq_right h, ite_eq_left h3]
    field_simp [hp0]
    ring

/-! ### Fourier transform and bounded-window variance -/

private lemma dft_range_eq_zmod {d : ℕ} [NeZero d] (f : ℕ → ℂ) (ξ : ℤ) :
    (∑ n ∈ range d, f n *
      Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (n : ℂ) / (d : ℂ))) =
      ZMod.dft (fun x : ZMod d ↦ f x.val) (ξ : ZMod d) := by
  rw [sum_range_eq_sum_zmod, ZMod.dft_apply]
  apply sum_congr rfl
  intro x _
  have hx : -(x * (ξ : ZMod d)) = ((-((x.val : ℤ) * ξ) : ℤ) : ZMod d) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hx, ZMod.stdAddChar_coe, smul_eq_mul, mul_comm (f x.val)]
  congr 2
  push_cast
  ring

private lemma fracSq_zmod_succ {d : ℕ} [NeZero d] (x : ZMod d) :
    fracSq d (x + 1).val = fracSq d (x.val + 1) := by
  have hx : x + 1 = ((x.val + 1 : ℕ) : ZMod d) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hx, ZMod.val_natCast, fracSq_mod]

/-- The forward difference multiplies each Fourier coefficient by
`1 - exp (2πiξ/d)`. -/
theorem dft_disc_multiplier {d : ℕ} (hd : 1 ≤ d) (ξ : ℤ) :
    dftDisc d ξ = (1 - Complex.exp (2 * Real.pi * Complex.I * ξ / d)) * dftFracSq d ξ := by
  have : NeZero d := ⟨by omega⟩
  let f (x : ZMod d) : ℂ := fracSq d x.val
  let k : ZMod d := ξ
  let χ : AddChar (ZMod d) ℂ := ZMod.stdAddChar
  unfold dftDisc dftFracSq
  rw [dft_range_eq_zmod, dft_range_eq_zmod]
  have hsub (x : ZMod d) : (disc d x.val : ℂ) = f x - f (x + 1) := by
    rw [disc, Complex.ofReal_sub]
    simp only [f, fracSq_zmod_succ]
  simp_rw [hsub]
  have hshift : ZMod.dft (fun x ↦ f (x + 1)) k = χ k * ZMod.dft f k := by
    simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod d)) _ _ fun x ↦ ?_
    change χ (-(x * k)) * f (x + 1) = χ k * (χ (-((x + 1) * k)) * f (x + 1))
    rw [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  change ZMod.dft ((fun x ↦ f x) - fun x ↦ f (x + 1)) k = _
  rw [map_sub, Pi.sub_apply, hshift, sub_mul, one_mul]
  have hk : χ k = Complex.exp (2 * Real.pi * Complex.I * ξ / d) := ZMod.stdAddChar_coe ξ
  rw [hk]

/-- The discrepancy has no zero-frequency component. -/
theorem dft_disc_zero (d : ℕ) : dftDisc d 0 = 0 := by
  unfold dftDisc
  simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
  rw [← Complex.ofReal_sum]
  exact_mod_cast (show ∑ n ∈ range d, disc d n = 0 by simpa using sum_disc_period d 0)

/-- The discrepancy power spectrum has the exact first-difference multiplier. -/
theorem dft_disc_norm_sq {d : ℕ} (hd : 1 ≤ d) (ξ : ℤ) :
    ‖dftDisc d ξ‖ ^ 2 = 4 * Real.sin (Real.pi * ξ / d) ^ 2 * ‖dftFracSq d ξ‖ ^ 2 := by
  let t : ℝ := Real.pi * ξ / d
  have ht : 2 * Real.pi * Complex.I * (ξ : ℂ) / d = Complex.I * ((2 * t : ℝ) : ℂ) := by
    push_cast [t]
    ring
  rw [dft_disc_multiplier hd, ht, Complex.norm_mul, mul_pow, norm_sub_rev,
    Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * t / 2 = t by ring, Real.norm_eq_abs, sq_abs]
  ring

private lemma parseval_zmod_real {d : ℕ} [NeZero d] (f : ZMod d → ℝ) :
    (∑ k : ZMod d, ‖ZMod.dft (fun j ↦ (f j : ℂ)) k‖ ^ 2) =
      (d : ℝ) * ∑ j : ZMod d, f j ^ 2 := by
  let χ : AddChar (ZMod d) ℂ := ZMod.stdAddChar
  have hconj (x : ZMod d) : starRingEnd ℂ (χ x) = χ (-x) := by
    rw [AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm
  have hsum (t : ZMod d) : ∑ k : ZMod d, χ (t * k) = if t = 0 then (d : ℂ) else 0 := by
    split_ifs with h
    · simp [h, χ, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar d h)
  have hpow (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, hpow,
    Complex.ofReal_pow, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal]
  change (∑ k : ZMod d, (∑ j : ZMod d, χ (-(j * k)) * (f j : ℂ)) *
    (∑ l : ZMod d, starRingEnd ℂ (χ (-(l * k))) * (f l : ℂ))) = _
  simp_rw [hconj, neg_neg, sum_mul_sum]
  rw [sum_comm]
  apply Eq.trans (sum_congr rfl fun j _ ↦ sum_comm)
  simp_rw [show ∀ j l k : ZMod d, χ (-(j * k)) * (f j : ℂ) * (χ (l * k) * (f l : ℂ)) =
    ((f j : ℂ) * (f l : ℂ)) * χ ((l - j) * k) by
      intro j l k
      rw [sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring,
    ← mul_sum, hsum, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- Parseval for the unnormalised DFT, with `V(d)` the mean square. -/
theorem dft_disc_parseval {d : ℕ} (hd : 1 ≤ d) :
    ∑ ξ ∈ range d, ‖dftDisc d (ξ : ℤ)‖ ^ 2 = (d : ℝ) ^ 2 * sieveVar d := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  unfold dftDisc
  simp_rw [dft_range_eq_zmod]
  rw [sum_range_eq_sum_zmod]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [parseval_zmod_real, ← sum_range_eq_sum_zmod (fun n ↦ disc d n ^ 2)]
  unfold sieveVar
  field_simp [hd0]

/-- Autocovariances over a full period sum to zero. -/
theorem sum_sieveCov_period (d : ℕ) : ∑ k ∈ range d, sieveCov d k = 0 := by
  unfold sieveCov
  rw [← sum_div, sum_comm]
  simp_rw [← mul_sum, sum_disc_period, mul_zero]
  simp

/-- The nonzero lags have total covariance `-V(d)`. -/
theorem sum_sieveCov_nonzero {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Ico 1 d, sieveCov d k = -sieveVar d := by
  have h := sum_sieveCov_period d
  rw [← sum_range_add_sum_Ico _ hd, sum_range_one] at h
  have h0 : sieveCov d 0 = sieveVar d := by simp [sieveCov, sieveVar, pow_two]
  rw [h0] at h
  linarith

/-- Uniformly random phase gives mean zero and uniformly bounded block variance. -/
theorem block_discrepancy_variance_bound {d K : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) :
    (∑ n ∈ range d, ∑ j ∈ range K, disc d (n + j)) = 0 ∧
      (∑ n ∈ range d, (∑ j ∈ range K, disc d (n + j)) ^ 2) / (d : ℝ) ≤
        (((d : ℝ) - 1) / d) ^ 2 := by
  constructor
  · rw [sum_comm]
    simp_rw [add_comm _ _, sum_disc_period, sum_const_zero]
  · have hd0 : (0 : ℝ) < d := by positivity
    rw [div_le_iff₀ hd0]
    have hsum : (∑ _n ∈ range d, (((d : ℝ) - 1) / d) ^ 2) =
        (((d : ℝ) - 1) / d) ^ 2 * (d : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    rw [← hsum]
    apply sum_le_sum
    intro n _
    have h := (telescoping_discrepancy hd hK n).2.1
    rw [← sq_abs (∑ j ∈ range K, disc d (n + j))]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

end LegendreConjecture.SieveHyperuniformity
