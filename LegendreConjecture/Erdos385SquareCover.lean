module

public import LegendreConjecture.Erdos385Bridge
public import LegendreConjecture.Erdos385Bounds
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covers between consecutive squares after deleting prime factors

For all but a polylogarithmic number of t in [T, 2T), every endpoint
between the squares of t and t+1 admits many semiprime witnesses at
margin floor(t/2). At each endpoint the prime pairs form a matching.
Deleting a prime from either side destroys at most one witness.
-/

@[expose] public section

namespace LegendreConjecture.Erdos385

open Filter Finset

def squarePairs (t n H : ℕ) : Finset ℕ :=
  t.primesLE.filter fun p => (n / p).Prime ∧ p ≤ n / p ∧ p * (n / p) < n ∧
    n + H < p * (n / p) + p

/-- Dividing by either prime recovers the partner. -/
theorem squarePairs_recover {p t n H : ℕ} (hp : p ∈ squarePairs t n H) :
    n / (n / p) = p := by
  obtain ⟨_, _, hpq, hlo, hhi⟩ := mem_filter.mp hp
  exact Nat.div_eq_of_lt_le hlo.le (by rw [Nat.add_mul, one_mul]; omega)

/-- Even if the deleted primes are allowed to occur on either side of a pair,
each deletion affects at most one candidate. -/
theorem squarePairs_avoid {t n H : ℕ} (S : Finset ℕ) (h : S.card < (squarePairs t n H).card) :
    ∃ p ∈ squarePairs t n H, p ∉ S ∧ n / p ∉ S := by
  let f (b : ℕ) := min b (n / b)
  have hsub : ¬squarePairs t n H ⊆ S.image f := fun hs =>
    h.not_ge ((card_le_card hs).trans card_image_le)
  obtain ⟨p, hp, hn⟩ := not_subset.mp hsub
  have hpq := (mem_filter.mp hp).2.2.1
  exact ⟨p, hp, fun hmem => hn (mem_image.mpr ⟨p, hmem, min_eq_left hpq⟩),
    fun hmem => hn (mem_image.mpr ⟨n / p, hmem, by
      rw [show f (n / p) = min (n / p) (n / (n / p)) from rfl,
        squarePairs_recover hp, min_eq_right hpq]⟩)⟩

/-- A uniform lower bound on the size of the matching at *each* endpoint. -/
def SquareSupply (t H : ℕ) (κ : ℝ) : Prop :=
  ∀ n ∈ Ico (t ^ 2) ((t + 1) ^ 2),
    κ * t < ((squarePairs t n H).card : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2

theorem SquareSupply.avoid {t H : ℕ} {κ : ℝ} (ht : SquareSupply t H κ)
    (S : Finset ℕ)
    (hs : (S.card : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t)
    {n : ℕ} (hn : n ∈ Ico (t ^ 2) ((t + 1) ^ 2)) :
    ∃ p q : ℕ, p ∉ S ∧ q ∉ S ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
      p * q < n ∧ n + H < p * q + p := by
  have hlt : S.card < (squarePairs t n H).card := by
    by_contra! h
    exact (ht n hn).not_ge ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr h) (sq_nonneg _)).trans hs)
  obtain ⟨p, hp, hpS, hqS⟩ := squarePairs_avoid S hlt
  obtain ⟨hp, hq, hpq, hlo, hhi⟩ := mem_filter.mp hp
  exact ⟨p, n / p, hpS, hqS, (Nat.mem_primesLE.mp hp).2, hq, hpq, hlo, hhi⟩

theorem SquareSupply.gain {t n H : ℕ} {κ : ℝ} (ht : SquareSupply t H κ)
    (hk : 0 ≤ κ) (hn : n ∈ Ico (t ^ 2) ((t + 1) ^ 2)) : n + H < F n := by
  obtain ⟨p, q, _, _, hp, hq, hpq, hl, hu⟩ := ht.avoid ∅ (by
    rw [card_empty, Nat.cast_zero, zero_mul]
    positivity) hn
  exact gain_of_semiprime hp hq hpq hl hu

/-- A determinant equal to one survives on the complete square cell. -/
theorem SquareSupply.unit_minor {t H : ℕ} {κ : ℝ} (ht : SquareSupply t H κ)
    (S : Finset ℕ)
    (hs : (S.card : ℝ) * (Real.log (4 * (t : ℝ))) ^ 2 ≤ κ * t) :
    ∃ ρ, cellMinors (t ^ 2) (2 * t + 1) H (t.primesLE \ S) ρ = 1 := by
  rw [← bridge_iff_unit_minor, show t ^ 2 + (2 * t + 1) = (t + 1) ^ 2 by ring]
  apply bridge_of_hits
  intro n hn
  obtain ⟨p, q, hpS, _, hp, hq, hpq, hl, hu⟩ := ht.avoid S hs hn
  have hsq := (Nat.mul_le_mul_left p hpq).trans_lt (hl.trans (mem_Ico.mp hn).2)
  have hpt : p ≤ t := by
    by_contra! h
    exact hsq.not_ge (by simpa only [pow_two] using Nat.pow_le_pow_left h 2)
  exact ⟨p, mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpt, hp⟩, hpS⟩,
    primeHit_iff_product.mpr ⟨q, hp, hpq, by rwa [hq.minFac_eq], hl, hu⟩⟩

abbrev RichSquare (t : ℕ) := SquareSupply t (t / 2) (1 / 66000)

open Classical in
noncomputable def sparseSquareIndices (ok : ℕ → Prop) (T : ℕ) : Finset ℕ :=
  (Ico T (2 * T)).filter fun t => ¬ok t

noncomputable abbrev sparseSquares := sparseSquareIndices RichSquare

open Classical in
noncomputable def thinRoots (bad : ℕ → ℕ → Prop) (X : ℕ) : Finset ℕ :=
  ((Icc X (2 * X)).filter (bad X)).image Nat.sqrt

/-- The short intervals of the separated cover meet at most two square cells. -/
private theorem thinRoots_bound {bad : ℕ → ℕ → Prop} (hc : SeparatedBudget 3 bad) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((thinRoots bad X).card : ℝ) ≤ C * (1 + Real.log X)^3 := by
  classical
  obtain ⟨C, hC, hb⟩ := hc
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [hb] with X hX
  let A := (Icc X (2 * X)).filter (bad X)
  obtain ⟨B, hB, hsep, hcov⟩ := separated_cover A (show 0 < X.sqrt / 100 + 1 by omega)
  have hcard := hX B (fun _ hn => (mem_filter.mp (hB hn)).1)
    (fun _ hn => (mem_filter.mp (hB hn)).2) hsep
  have hs : thinRoots bad X ⊆ B.biUnion (fun m => Ico m.sqrt (m.sqrt + 2)) := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    obtain ⟨m, hm, hmn, hu⟩ := hcov n hn
    refine mem_biUnion.mpr ⟨m, hm, mem_Ico.mpr ⟨Nat.sqrt_le_sqrt hmn, ?_⟩⟩
    have hX' := Nat.sqrt_le_sqrt (mem_Icc.mp (mem_filter.mp (hB hm)).1).1
    have hs : m < (m.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' m
    by_contra! h
    have hlow := (Nat.pow_le_pow_left h 2).trans (Nat.sqrt_le' n)
    have he : (m.sqrt + 2) ^ 2 = (m.sqrt + 1) ^ 2 + 2 * m.sqrt + 3 := by ring
    omega
  have ht : (thinRoots bad X).card ≤ B.card * 2 := by
    refine ((card_le_card hs).trans card_biUnion_le).trans_eq ?_
    simp
  calc
    _ ≤ (B.card : ℝ) * 2 := by exact_mod_cast ht
    _ ≤ _ := by linarith only [hcard]

private theorem thinRoot_of_sparse {N t : ℕ} (hN : 0 < N) (hl : N ≤ t)
    (hu : 10 * (t + 1) ≤ 11 * N) (ht : ¬RichSquare t) : t ∈ thinRoots thinAnchor (N ^ 2) := by
  classical
  unfold RichSquare SquareSupply at ht
  push Not at ht
  obtain ⟨n, hn, hthin⟩ := ht
  obtain ⟨hn₁, hn₂⟩ := mem_Ico.mp hn
  have hs : n.sqrt = t := (Nat.eq_sqrt'.mpr ⟨hn₁, hn₂⟩).symm
  have hhi : n ≤ 2 * N ^ 2 := by
    have h₁ := Nat.pow_le_pow_left hu 2
    rw [mul_pow, mul_pow] at h₁
    omega
  refine mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr
    ⟨(Nat.pow_le_pow_left hl 2).trans hn₁, hhi⟩, ?_⟩, hs⟩
  have hroot : (N ^ 2).sqrt = N := Nat.sqrt_eq' N
  have hsub : nearPrimes (N ^ 2) n ⊆ squarePairs t n (t / 2) := by
    intro p hp
    obtain ⟨hp, hq, hpq, hlo, hpu, hm, hd⟩ := mem_nearPrimes.mp hp
    rw [hroot] at hlo hpu hd
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hq, hpq, hm, by omega⟩
  have hnlog : 0 ≤ Real.log (4 * (N : ℝ)) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ 4 * N by omega))
  have hlog : Real.log (4 * (N : ℝ)) ≤ Real.log (4 * (t : ℝ)) :=
    Real.log_le_log (by positivity) (by gcongr)
  rw [thinAnchor, hroot]
  refine le_trans ?_ (hthin.trans ?_)
  · gcongr
  · have hnt : 10 * (t : ℝ) ≤ 11 * (N : ℝ) := by
      exact_mod_cast (show 10 * t ≤ 11 * N by omega)
    linarith

/-- Transfer a separated-anchor estimate to whole square cells. Scales
N = j floor(T/k) with k ≤ j ≤ 2k handle the requested relative width. -/
theorem sparseSquareIndices_bound {ok : ℕ → Prop} {bad : ℕ → ℕ → Prop}
    (hc : SeparatedBudget 3 bad) {k : ℕ} (hk : 1 ≤ k)
    (hmiss : ∀ {N t : ℕ}, 0 < N → N ≤ t → k * (t + 1) ≤ (k + 1) * N →
      ¬ok t → t ∈ thinRoots bad (N ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquareIndices ok T).card : ℝ) ≤ C * (1 + Real.log T)^3 := by
  classical
  obtain ⟨C, hC, hb⟩ := thinRoots_bound hc
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hb
  refine ⟨((Icc k (2 * k)).card : ℝ) * C * 6^3, ?_, ?_⟩
  · have hpos : 0 < (Icc k (2 * k)).card := card_pos.mpr ⟨k, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    positivity
  filter_upwards [eventually_ge_atTop (max (2 * k * k) X₀)] with T hT
  let d := T / k
  let X (j : ℕ) := (j * d) ^ 2
  have hd : 2 * k ≤ d := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have heT : k * d + T % k = T := Nat.div_add_mod _ _
  have hrT := Nat.mod_lt T hk
  have hsub : sparseSquareIndices ok T ⊆ (Icc k (2 * k)).biUnion fun j => thinRoots bad (X j) := by
    intro t ht
    obtain ⟨ht, hfail⟩ := mem_filter.mp ht
    rw [mem_Ico] at ht
    let j := t / d
    have he : d * j + t % d = t := Nat.div_add_mod _ _
    have hr := Nat.mod_lt t (by omega : 0 < d)
    have hj : k ≤ j := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by omega)
    have hj' : j ≤ 2 * k := by
      by_contra! h
      have hlow := Nat.mul_le_mul_right d h
      rw [Nat.succ_mul, mul_assoc] at hlow
      rw [mul_comm d j] at he
      omega
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj, hj'⟩, ?_⟩
    have hlow := Nat.mul_le_mul_right d hj
    rw [mul_comm d j] at he
    have hpos : 0 < k * d := Nat.mul_pos hk (by omega)
    apply hmiss (N := j * d) (by omega) (by omega) _ hfail
    have hdiff := Nat.mul_le_mul_left k (show t + 1 ≤ j * d + d by omega)
    rw [Nat.mul_add k (j * d) d] at hdiff
    rw [Nat.add_mul, one_mul]
    omega
  have hpos : 0 < k * d := Nat.mul_pos hk (by omega)
  have htp : 0 < T := by omega
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  have hbound (j : ℕ) (hj : j ∈ Icc k (2 * k)) :
      ((thinRoots bad (X j)).card : ℝ) ≤ C * 6^3 * (1 + Real.log T)^3 := by
    obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
    have hlo : T ≤ X j := by
      have hlow := Nat.pow_le_pow_left (Nat.mul_le_mul_right d hj₁) 2
      have hh : T ≤ (k * d) ^ 2 := by
        have hdk := Nat.mul_le_mul_left k (by omega : 2 ≤ d)
        nlinarith [show 2 ≤ k * d by omega]
      exact hh.trans hlow
    have hhi : X j ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right d hj₂).trans (by rw [mul_assoc]; omega)) 2
    have h₁ : 1 + Real.log (X j) ≤ 6 * (1 + Real.log T) := by
      have hpos : 0 < (X j : ℝ) := by exact_mod_cast (show 0 < X j by omega)
      have hle := Real.log_le_log hpos (show (X j : ℝ) ≤ (2 * (T : ℝ)) ^ 2 by exact_mod_cast hhi)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at hle
      norm_num at hle
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hz := Real.log_nonneg (show 1 ≤ (X j : ℝ) by exact_mod_cast (show 1 ≤ X j by omega))
    refine (hX₀ (X j) (by omega)).trans ?_
    rw [mul_assoc C, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3) hC.le
  calc
    _ ≤ ∑ j ∈ Icc k (2 * k), ((thinRoots bad (X j)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _j ∈ Icc k (2 * k), C * 6^3 * (1 + Real.log T)^3 := sum_le_sum hbound
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The entire square interval has many independent witnesses, apart from
polylogarithmically many indices. -/
theorem sparseSquares_bound_of_budget (hc : ThinAnchorBudget) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquares T).card : ℝ) ≤ C * (1 + Real.log T)^3 :=
  sparseSquareIndices_bound (ok := RichSquare) hc (by decide : 1 ≤ 10) thinRoot_of_sparse

theorem sparseSquares_bound_of_rh (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ((sparseSquares T).card : ℝ) ≤ C * (1 + Real.log T)^3 :=
  sparseSquares_bound_of_budget
    (thinAnchorBudget_of_primeProductEnergy (gridProfile.energy_of_rh rh))

end LegendreConjecture.Erdos385
