module

public import LegendreConjecture.SquareIntervalUpper
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local transport of the primes in a run of square intervals

Take more than q disjoint runs. Reserve a run with maximal population in each
residue class. All the primes of any unreserved run can then be matched to
distinct primes outside it, preserving their residues. A double counting argument
supplies the runs in a bounded number of consecutive cells arbitrarily far out.
-/

@[expose] public section

noncomputable section
namespace LegendreConjecture.Critical

open Finset Filter

/-- Disjoint sets of primes are not needed for the counting step.
For each colour, one of the other sets contains enough points. -/
theorem reserve {q : ℕ} (hq : 0 < q) (B : Finset ℕ) (S : ℕ → Finset ℕ) (h : q < B.card) :
    ∃ b ∈ B, ∃ f : ℕ → ℕ, Set.InjOn f (S b) ∧
      ∀ p ∈ S b, f p % q = p % q ∧ ∃ j ∈ B, j ≠ b ∧ f p ∈ S j := by
  classical
  let F (j r : ℕ) := (S j).filter fun p ↦ p % q = r
  have hB : B.Nonempty := card_pos.mp (hq.trans h)
  have choice (r : ℕ) : ∃ j ∈ B, ∀ i ∈ B, (F i r).card ≤ (F j r).card :=
    exists_max_image B (fun j ↦ (F j r).card) hB
  choose winner hw hmax using choice
  obtain ⟨b, hb, hfree⟩ := exists_mem_notMem_of_card_lt_card
    (show ((range q).image winner).card < B.card by
      exact card_image_le.trans_lt ((card_range q).trans_lt h))
  have em (r : ℕ) : Nonempty (↥(F b r) ↪ ↥(F (winner r) r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hmax r b hb)
  let g (r : ℕ) := (em r).some
  have mem (p : ℕ) (hp : p ∈ S b) : p ∈ F b (p % q) := mem_filter.mpr ⟨hp, rfl⟩
  let f (p : ℕ) := if hp : p ∈ S b then (g (p % q) ⟨p, mem p hp⟩).val else 0
  have hf (p : ℕ) (hp : p ∈ S b) : f p ∈ F (winner (p % q)) (p % q) := by
    simpa only [f, dite_eq_left hp] using (g (p % q) ⟨p, mem p hp⟩).property
  refine ⟨b, hb, f, ?_, fun p hp ↦ ⟨(mem_filter.mp (hf p hp)).2, winner (p % q),
    hw _, ?_, (mem_filter.mp (hf p hp)).1⟩⟩
  · intro p hp r hr he
    have ep := (mem_filter.mp (hf p hp)).2
    have er := (mem_filter.mp (hf r hr)).2
    have ee : p % q = r % q := ep.symm.trans ((congrArg (· % q) he).trans er)
    change p ∈ S b at hp
    change r ∈ S b at hr
    simp only [f, dite_eq_left hp, dite_eq_left hr] at he
    have hi (i j : ℕ) (a : p ∈ F b i) (c : r ∈ F b j) (e : i = j)
        (eq : (g i ⟨p, a⟩).val = (g j ⟨r, c⟩).val) : p = r := by
      subst j
      exact congrArg Subtype.val ((g i).injective (Subtype.ext eq))
    exact hi _ _ _ _ ee he
  · intro he
    exact hfree (mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt p hq), he⟩)

/-- The root coordinate is used to avoid endpoint conventions for adjacent runs. -/
def roots (L b : ℕ) := Ico (b * L) ((b + 1) * L)

def sites (L b : ℕ) := (roots L b).biUnion primesBetweenSquares

theorem mem_sites {p b L : ℕ} :
    p ∈ sites L b ↔ p.Prime ∧ b * L ≤ p.sqrt ∧ p.sqrt < (b + 1) * L := by
  constructor
  · intro h
    obtain ⟨n, hn, hp⟩ := mem_biUnion.mp h
    obtain ⟨⟨hl, hu⟩, hp⟩ := mem_primesBetweenSquares.mp hp
    have he : n = p.sqrt := le_antisymm (Nat.le_sqrt'.mpr hl.le)
      (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hu))
    exact ⟨hp, he ▸ mem_Ico.mp hn⟩
  · rintro ⟨hp, hl, hu⟩
    refine mem_biUnion.mpr ⟨p.sqrt, mem_Ico.mpr ⟨hl, hu⟩, mem_primesBetweenSquares.mpr
      ⟨⟨lt_of_le_of_ne (Nat.sqrt_le' _) ?_, Nat.sqrt_lt'.mp (Nat.lt_succ_self _)⟩, hp⟩⟩
    intro he
    exact Nat.Prime.not_prime_pow (by decide : 1 < 2) (he.symm ▸ hp)

def fertile (N n : ℕ) : Prop :=
  (1 / 2 : ℝ) * N < (primesBetweenSquares n).card * Real.log N

open Classical in
def crowded (N L b : ℕ) : Prop := L < 64 * ((roots L b).filter (fertile N)).card

open Classical in
private theorem many_runs {L D : ℕ} (hL : 0 < L)
    (h : D * L < 32 * ((Ico (D * L) (2 * (D * L))).filter (fertile (D * L))).card) :
    D < 64 * ((Ico D (2 * D)).filter (crowded (D * L) L)).card := by
  classical
  let S := (Ico (D * L) (2 * (D * L))).filter (fertile (D * L))
  let B := Ico D (2 * D)
  let f (n : ℕ) := n / L
  have map (n : ℕ) (hn : n ∈ S) : f n ∈ B := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    unfold f
    rw [mem_Ico, Nat.le_div_iff_mul_le hL, Nat.div_lt_iff_lt_mul hL]
    exact ⟨hl, by rwa [mul_assoc]⟩
  have row (b : ℕ) (_hb : b ∈ B) :
      64 * (S.filter (fun n ↦ f n = b)).card ≤
        L + if crowded (D * L) L b then 64 * L else 0 := by
    have hs : (S.filter (fun n ↦ f n = b)) ⊆ (roots L b).filter (fertile (D * L)) := by
      intro n hn
      obtain ⟨hm, he⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨mem_Ico.mpr ?_, (mem_filter.mp hm).2⟩
      rw [← Nat.le_div_iff_mul_le hL, ← Nat.div_lt_iff_lt_mul hL]
      change b ≤ f n ∧ f n < b + 1
      omega
    have hc := card_le_card hs
    have hu : ((roots L b).filter (fertile (D * L))).card ≤ L :=
      (card_filter_le _ _).trans (by simp [roots, Nat.succ_mul])
    unfold crowded
    split <;> omega
  have hh := sum_le_sum row
  rw [← mul_sum, ← card_eq_sum_card_fiberwise map, sum_add_distrib, ← sum_filter, sum_const,
    sum_const, smul_eq_mul, smul_eq_mul, show B.card = D by simp [B]; omega] at hh
  change D * L < 32 * S.card at h
  change D < 64 * (B.filter (crowded (D * L) L)).card
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le L)
  linarith

def width (L q : ℕ) := 64 * q * L

/-- A run of L cells and an injection to nearby primes in the same residue classes. -/
structure Move (L q : ℕ) where
  N : ℕ
  b : ℕ
  f : ℕ → ℕ
  large : 4 ≤ N
  lower : N ≤ b * L
  upper : (b + 1) * L ≤ 2 * N
  many : crowded N L b
  cost : ((sites L b).card : ℝ) * Real.log N ≤ 18 * L * N
  inj : Set.InjOn f (sites L b)
  target : ∀ p ∈ sites L b, (f p).Prime ∧ N ^ 2 ≤ f p ∧ f p ≤ (2 * N) ^ 2 ∧
    f p ∉ sites L b ∧ f p % q = p % q
  near : ∀ p ∈ sites L b, p ≤ f p + 4 * width L q * N ∧ f p ≤ p + 4 * width L q * N

private theorem cost_bound {b L N : ℕ} (hN : 4 ≤ N)
    (hlo : N ≤ b * L) (hhi : (b + 1) * L ≤ 2 * N)
    (hu : ∀ n ≥ N, ((primesBetweenSquares n).card : ℝ) * Real.log n ≤ 9 * n) :
    ((sites L b).card : ℝ) * Real.log N ≤ 18 * L * N := by
  have hh : 0 < (N : ℝ) := by positivity
  calc
    _ ≤ ((∑ i ∈ roots L b, (primesBetweenSquares i).card : ℕ) : ℝ) * Real.log N :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Real.log_natCast_nonneg _)
    _ ≤ ∑ _i ∈ roots L b, 18 * (N : ℝ) := by
      rw [Nat.cast_sum, sum_mul]
      apply sum_le_sum
      intro i hi
      have hl := hlo.trans (mem_Ico.mp hi).1
      have hh' : (i : ℝ) ≤ 2 * N := by exact_mod_cast (mem_Ico.mp hi).2.le.trans hhi
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hh (Nat.cast_le.mpr hl))
        (Nat.cast_nonneg _)).trans (by linarith only [hu i hl, hh'])
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, show (roots L b).card = L by simp [roots, Nat.succ_mul]]
      ring

private theorem root_dist {p r N W : ℕ} (hp : p.sqrt < 2 * N) (hr : r.sqrt < 2 * N)
    (h : p.sqrt < r.sqrt + W) : p ≤ r + 4 * W * N := by
  have hd := Nat.mul_le_mul_right (r.sqrt + (p.sqrt + 1))
    (show p.sqrt + 1 ≤ r.sqrt + W by omega)
  have hw := Nat.mul_le_mul_left W (show r.sqrt + (p.sqrt + 1) ≤ 4 * N by omega)
  nlinarith only [hd, hw, Nat.lt_succ_sqrt' p, Nat.sqrt_le' r]

/-- The supply follows from the ordinary PNT and an upper sieve. -/
theorem move_exists {L q : ℕ} (hL : 0 < L) (hq : 0 < q) (M : ℕ) :
    ∃ P : Move L q, M ≤ P.N := by
  classical
  obtain ⟨a, ha⟩ := eventually_atTop.mp (eventually_many_prime_rich_square_intervals
    (b := 1 / 2) (r := 1 / 32) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨c, hc⟩ := eventually_atTop.mp
    (eventually_card_primesBetweenSquares_mul_log_le (c := 9) (by norm_num))
  let m := a + c + M + 4
  let k := 64 * q
  let D := m * k
  let N := D * L
  have hk : 0 < k := by unfold k; positivity
  have hm : m ≤ N :=
    (Nat.le_mul_of_pos_right m hk).trans (Nat.le_mul_of_pos_right D hL)
  have hN : 4 ≤ N := by unfold m at hm; omega
  have hs := ha N (by unfold m at hm; omega)
  change (1 / 32 : ℝ) * N < (((Ico N (2 * N)).filter (fertile N)).card : ℝ) at hs
  have hs' : N < 32 * ((Ico N (2 * N)).filter (fertile N)).card := by
    exact_mod_cast (show (N : ℝ) < 32 * ((Ico N (2 * N)).filter (fertile N)).card by linarith)
  let S := (Ico D (2 * D)).filter (crowded N L)
  have hmany : D < 64 * S.card := many_runs hL hs'
  have hmap (j : ℕ) (hj : j ∈ S) : j / k ∈ Ico m (2 * m) := by
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hj).1
    rw [mem_Ico, Nat.le_div_iff_mul_le hk, Nat.div_lt_iff_lt_mul hk, mul_assoc]
    exact ⟨hl, hu⟩
  have hcard : (Ico m (2 * m)).card * q < S.card := by
    rw [show (Ico m (2 * m)).card = m by simp; omega]
    unfold D k at hmany
    nlinarith
  obtain ⟨i, _, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hcard
  let B := S.filter (fun j ↦ j / k = i)
  obtain ⟨b, hb, f, hinj, hf⟩ := reserve hq B (sites L) hi
  have win (j : ℕ) (hj : j ∈ B) :
      N ≤ j * L ∧ (j + 1) * L ≤ 2 * N ∧ (i * k) * L ≤ j * L ∧ (j + 1) * L ≤ (i + 1) * k * L := by
    obtain ⟨hsj, he⟩ := mem_filter.mp hj
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hsj).1
    refine ⟨Nat.mul_le_mul_right L hl, ?_, Nat.mul_le_mul_right L
      ((Nat.le_div_iff_mul_le hk).mp he.ge), Nat.mul_le_mul_right L
      ((Nat.div_lt_iff_lt_mul hk).mp (show j / k < i + 1 by omega))⟩
    exact (Nat.mul_le_mul_right L hu).trans (by rw [mul_assoc])
  have fit (j : ℕ) (hj : j ∈ B) (p : ℕ) (hp : p ∈ sites L j) :
      N ≤ p.sqrt ∧ p.sqrt < 2 * N ∧ (i * k) * L ≤ p.sqrt ∧ p.sqrt < (i * k) * L + width L q := by
    obtain ⟨_, hl, hu⟩ := mem_sites.mp hp
    obtain ⟨h1, h2, h3, h4⟩ := win j hj
    have hw : (i + 1) * k * L = (i * k) * L + width L q := by unfold width k; ring
    omega
  refine ⟨⟨N, b, f, hN, (win b hb).1, (win b hb).2.1,
    (mem_filter.mp (mem_filter.mp hb).1).2,
    cost_bound hN (win b hb).1 (win b hb).2.1
      (fun n hn ↦ hc n (by unfold m at hm; omega)), hinj, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨he, j, hj, hne, hp'⟩ := hf p hp
    obtain ⟨hl, hu, _⟩ := fit j hj _ hp'
    refine ⟨(mem_sites.mp hp').1, Nat.le_sqrt'.mp hl, (Nat.sqrt_lt'.mp hu).le, ?_, he⟩
    intro hbad
    have label (t : ℕ) (ht : f p ∈ sites L t) : (f p).sqrt / L = t := by
      obtain ⟨_, h1, h2⟩ := mem_sites.mp ht
      exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hL).mpr h2))
        ((Nat.le_div_iff_mul_le hL).mpr h1)
    exact hne ((label _ hp').symm.trans (label _ hbad))
  · intro p hp
    obtain ⟨_, j, hj, _, hp'⟩ := hf p hp
    obtain ⟨_, hu, hl, h1⟩ := fit b hb p hp
    obtain ⟨_, hu', hl', h2⟩ := fit j hj _ hp'
    exact ⟨root_dist hu hu' (by omega), root_dist hu' hu (by omega)⟩
  · change M ≤ N
    unfold m at hm
    omega

end LegendreConjecture.Critical
