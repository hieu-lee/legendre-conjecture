module

public import LegendreConjecture.HyperbolaForest
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Tactic

/-!
# Adjacent factor rows between squares

A missing common cofactor gives a short-remainder quadratic equation. Repeated roots
of the associated affine forms force one exceptional pair of quotients. A Pell
recurrence realizes that pair together with a third missing overlap.
-/

public section

namespace LegendreConjecture.RowGeometry

open HyperbolaForest ArithmeticFunction

/-- Neighboring rows of the multiplication table have entries with the same cofactor
in the open interval between the squares. -/
def Overlap (n p : ℕ) : Prop :=
  ∃ q : ℕ, n ^ 2 < p * q ∧ (p + 1) * q ≤ n ^ 2 + 2 * n

/-- The remainder of the division of the square controls overlap exactly. -/
theorem overlap_iff_remainder {n t p s r : ℕ}
    (hn : n = p + t) (hdiv : t ^ 2 = s * p + r) (hr : r < p) :
    Overlap n p ↔ s < r := by
  let q₀ := n + t + s
  have heq : p * q₀ + r = n ^ 2 := by dsimp [q₀]; rw [hn] at *; nlinarith
  have hnext : (p + 1) * (q₀ + 1) + r = n ^ 2 + 2 * n + s + 1 := by
    dsimp [q₀] at *
    nlinarith
  constructor
  · rintro ⟨q, hl, hh⟩
    have hq : q₀ < q := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    have hu := Nat.mul_le_mul_left (p + 1) (show q₀ + 1 ≤ q from hq)
    omega
  · intro h
    refine ⟨q₀ + 1, ?_, by omega⟩
    rw [Nat.mul_succ]
    omega

/-- A failed overlap produces an integral point on an explicit affine quadratic,
with the remainder in the short range from zero to the quotient. -/
theorem square_of_failed_overlap {n t p s r : ℕ} (ht : 0 < t)
    (hn : n = p + t) (hdiv : t ^ 2 = s * p + r) (hr : r < p)
    (h : ¬ Overlap n p) :
    1 ≤ s ∧ r ≤ s ∧ (2 * t + s) ^ 2 = 4 * s * n + s ^ 2 + 4 * r := by
  have hrs : r ≤ s := by
    by_contra! hh
    exact h ((overlap_iff_remainder hn hdiv hr).2 hh)
  refine ⟨?_, hrs, ?_⟩
  · by_contra! hh
    have hs : s = 0 := by omega
    subst s
    simp at hdiv
    nlinarith
  · rw [hn]
    nlinarith only [hdiv]

/-- Three failed overlaps yield an integral point on the product of three affine forms.
The roots are distinct exactly when the ratios of their constant and linear coefficients differ. -/
theorem cubic_of_three_squares {n t₁ t₂ t₃ s₁ s₂ s₃ r₁ r₂ r₃ : ℕ}
    (h₁ : (2 * t₁ + s₁) ^ 2 = 4 * s₁ * n + s₁ ^ 2 + 4 * r₁)
    (h₂ : (2 * t₂ + s₂) ^ 2 = 4 * s₂ * n + s₂ ^ 2 + 4 * r₂)
    (h₃ : (2 * t₃ + s₃) ^ 2 = 4 * s₃ * n + s₃ ^ 2 + 4 * r₃) :
    ∃ y : ℕ, y ^ 2 = (4 * s₁ * n + s₁ ^ 2 + 4 * r₁) *
      (4 * s₂ * n + s₂ ^ 2 + 4 * r₂) * (4 * s₃ * n + s₃ ^ 2 + 4 * r₃) := by
  exact ⟨(2 * t₁ + s₁) * (2 * t₂ + s₂) * (2 * t₃ + s₃),
    by rw [mul_pow, mul_pow, h₁, h₂, h₃]⟩

/-- Once multiples of two are sifted out, a common cofactor cannot connect distinct rows. -/
theorem odd_rows_unique {n a b q : ℕ} (ha : InHyperbola n a q) (hb : InHyperbola n b q)
    (hoa : Odd a) (hob : Odd b) : a = b := by
  have h := inHyperbola_consecutive ha hb
  obtain ⟨u, hu⟩ := hoa
  obtain ⟨v, hv⟩ := hob
  omega

/-- If a consecutive run of overlapping rows contains a square and twice a square,
the products in those rows have both Liouville signs. -/
theorem opposite_liouville_products_of_run {n lo hi a b : ℕ} (hlo : 2 ≤ lo)
    (hhi : hi ≤ n) (hrun : ∀ p, lo ≤ p → p < hi → Overlap n p)
    (ha : a ^ 2 ∈ Set.Icc lo hi) (hb : 2 * b ^ 2 ∈ Set.Icc lo hi) :
    ∃ p q : ℕ, lo ≤ p ∧ p < hi ∧ InHyperbola n p q ∧ InHyperbola n (p + 1) q ∧
      liouville (p * q) = -liouville ((p + 1) * q) := by
  have hsq (k : ℕ) (hk : 0 < k) : liouville (k ^ 2) = 1 := by
    rw [pow_two, liouville_apply_mul, liouville_apply hk.ne', ← pow_add]
    rw [← two_mul, pow_mul]
    norm_num
  have ha' : 0 < a := by
    have := ha.1
    by_contra! hh
    simp [show a = 0 from by omega] at this
    omega
  have hb' : 0 < b := by
    have := hb.1
    by_contra! hh
    simp [show b = 0 from by omega] at this
    omega
  have htwo : liouville 2 = -1 := by
    rw [liouville_apply (by decide), cardFactors_apply_prime Nat.prime_two, pow_one]
  have hneg : liouville (2 * b ^ 2) = -1 := by rw [liouville_apply_mul, hsq _ hb', htwo, mul_one]
  have hchange : ∃ p, lo ≤ p ∧ p < hi ∧ liouville p ≠ liouville (p + 1) := by
    by_contra! hall
    have hconst (k : ℕ) (hk : lo ≤ k) (hkh : k ≤ hi) : liouville k = liouville lo := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hkl ih => exact (hall k hkl (by omega)).symm.trans (ih (by omega))
    have heq := (hconst _ ha.1 ha.2).trans (hconst _ hb.1 hb.2).symm
    rw [hsq _ ha', hneg] at heq
    norm_num at heq
  obtain ⟨p, hpl, hph, hpchange⟩ := hchange
  obtain ⟨q, hleft, hright⟩ := hrun p hpl hph
  have hpq : p + 1 ≤ q := by
    by_contra! h
    have hh := Nat.mul_le_mul (by omega : p ≤ n) (by omega : q ≤ n)
    rw [← pow_two] at hh
    omega
  have hs (k : ℕ) (hk : 0 < k) : liouville k = 1 ∨ liouville k = -1 := by
    rw [liouville_apply hk.ne']
    rcases Nat.even_or_odd (cardFactors k) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hx := hs p (by omega)
  have hy := hs (p + 1) (by omega)
  have hsign : liouville p = -liouville (p + 1) := by omega
  have hu : (p + 1) * q < (n + 1) ^ 2 := by nlinarith
  have hstep : p * q ≤ (p + 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨p, q, hpl, hph, ⟨by omega, by omega, hleft, hstep.trans_lt hu⟩,
    ⟨by omega, hpq, hleft.trans_le hstep, hu⟩, ?_⟩
  rw [liouville_apply_mul, liouville_apply_mul, hsign, neg_mul]

private theorem square_product_of_square_ratio {a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (h : b * u ^ 2 = a * v ^ 2) : IsSquare (a * b) := by
  apply Nat.isSquare_iff_even_factorization.mpr
  intro p _
  have hh := congrArg (fun z : ℕ ↦ z.factorization p) h
  simp only [Nat.factorization_mul hb.ne' (pow_pos hu _).ne',
    Nat.factorization_mul ha.ne' (pow_pos hv _).ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hh
  rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply, Nat.even_iff]
  omega

private theorem close_square_product {a b : ℕ} (ha : 0 < a) (hab : a < b) (hgap : b ≤ a + 4)
    (hs : IsSquare (a * b)) : a = 1 ∧ b = 4 := by
  obtain ⟨w, hw⟩ := hs
  by_cases h : a = 1
  · subst a
    simp at hw
    have hw₂ : w ≤ 2 := by
      by_contra! hh
      nlinarith [Nat.mul_le_mul hh hh]
    interval_cases w <;> omega
  · have hh : a + 1 ≤ w := by
      by_contra! hh
      nlinarith [Nat.mul_le_mul hh hh, Nat.mul_le_mul_left a hab]
    have hi : w ≤ a + 1 := by
      by_contra! hw'
      have hm := Nat.mul_le_mul hw' hw'
      nlinarith [Nat.mul_le_mul_left a hgap]
    have he : w = a + 1 := by omega
    rw [he] at hw
    have hd : a ∣ 1 := by
      have h₁ : a ∣ (a + 1) * (a + 1) := hw ▸ dvd_mul_right _ _
      have heq : (a + 1) * (a + 1) = a * (a + 2) + 1 := by ring
      rw [heq, Nat.dvd_add_right (dvd_mul_right ..)] at h₁
      exact h₁
    exact (h (Nat.dvd_one.mp hd)).elim

/-- Two different positive quotients giving the same root of the affine forms
force the unique pair of quotients 1 and 4. Both remainders then equal one. -/
theorem repeated_root_classification {n a b r s u v : ℕ}
    (ha : 0 < a) (hab : a < b) (hr : r ≤ a) (hs : s ≤ b)
    (hu : 0 < u) (hv : 0 < v)
    (huq : u ^ 2 = 4 * a * n + a ^ 2 + 4 * r)
    (hvq : v ^ 2 = 4 * b * n + b ^ 2 + 4 * s)
    (heq : b * (a ^ 2 + 4 * r) = a * (b ^ 2 + 4 * s)) :
    a = 1 ∧ b = 4 ∧ r = 1 ∧ s = 1 := by
  have hb : 0 < b := ha.trans hab
  have hratio : b * u ^ 2 = a * v ^ 2 := by rw [huq, hvq]; nlinarith only [heq]
  have hgap : b ≤ a + 4 := by
    by_contra! hl
    have hlo := Nat.mul_le_mul_left (a * b) hl
    have hbr := Nat.mul_le_mul_left b hr
    have hpos : 0 < a * b := by positivity
    nlinarith only [heq, hlo, hbr, hpos, Nat.zero_le (a * s)]
  obtain ⟨rfl, rfl⟩ := close_square_product ha hab hgap
    (square_product_of_square_ratio ha hb hu hv hratio)
  norm_num at heq
  omega

private theorem arbitrarily_large_pell (K : ℕ) :
    ∃ t v : ℕ, K + 8 ≤ t ∧ v ^ 2 = 2 * t * (t + 1) := by
  induction K with
  | zero => exact ⟨8, 12, by decide, by decide⟩
  | succ K ih =>
    obtain ⟨t, v, hlarge, hr⟩ := ih
    exact ⟨3 * t + 2 * v + 1, 4 * t + 3 * v + 2, by omega, by nlinarith only [hr]⟩

/-- The three failed overlaps with quotients 1, 2 and 4 occur together
arbitrarily far out, within twice the square root of the index. -/
theorem infinitely_often_three_failed_overlaps (K : ℕ) :
    ∃ n a b c : ℕ, K ≤ n ∧ 0 < a ∧ a < b ∧ b < c ∧ c ^ 2 ≤ 4 * n ∧
      ¬Overlap n (n - a) ∧ ¬Overlap n (n - b) ∧ ¬Overlap n (n - c) := by
  obtain ⟨t, v, ht, hP⟩ := arbitrarily_large_pell K
  let n := t * (t + 1) - 1
  have hn : n + 1 = t * (t + 1) := by dsimp [n]; exact Nat.sub_add_cancel (by nlinarith)
  have hv1 : t + 1 < v := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hh hh]
  have hv2 : v < 2 * t := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul hh hh]
  let b := v - 1
  let c := 2 * t - 1
  have hb : b + 1 = v := Nat.sub_add_cancel (by omega)
  have hc : c + 1 = 2 * t := Nat.sub_add_cancel (by omega)
  have hcn : c + 2 ≤ n := by nlinarith
  have h₁ : n = n - t + t := (Nat.sub_add_cancel (by omega)).symm
  have h₂ : n = n - b + b := (Nat.sub_add_cancel (by omega)).symm
  have h₃ : n = n - c + c := (Nat.sub_add_cancel (by omega)).symm
  have hdiv₁ : t ^ 2 = 1 * (n - t) + 1 := by nlinarith only [h₁, hn]
  have hdiv₂ : b ^ 2 = 2 * (n - b) + 1 := by rw [← hb] at hP; nlinarith only [h₂, hn, hP]
  have hdiv₃ : c ^ 2 = 4 * (n - c) + 1 := by
    have hh := congrArg (fun u : ℕ ↦ u ^ 2) hc
    nlinarith only [h₃, hn, hh, hc]
  refine ⟨n, t, b, c, by nlinarith, by omega, by omega, by omega, by nlinarith [hdiv₃, h₃],
    ?_, ?_, ?_⟩
  · rw [overlap_iff_remainder h₁ hdiv₁ (by omega)]; decide
  · rw [overlap_iff_remainder h₂ hdiv₂ (by omega)]; decide
  · rw [overlap_iff_remainder h₃ hdiv₃ (by omega)]; decide

/-- Four failures force three different shifts of the affine forms. The labels
are scaled by four, which avoids an extra denominator in the comparison. -/
theorem three_distinct_shifts_of_four {n : ℕ} (T : Finset ℕ) (s r : ℕ → ℕ)
    (hsize : 4 ≤ T.card)
    (hrows : ∀ t ∈ T, 0 < s t ∧ r t ≤ s t ∧
      (2 * t + s t) ^ 2 = 4 * s t * n + (s t) ^ 2 + 4 * r t) :
    let label := fun t ↦ (((s t) ^ 2 + 4 * r t : ℕ) : ℚ) / s t
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, label a ≠ label b ∧ label a ≠ label c ∧ label b ≠ label c := by
  classical
  intro label
  have hinj : Set.InjOn s T := by
    intro a ha b hb he
    obtain ⟨_, hra, hqa⟩ := hrows a ha
    obtain ⟨_, hrb, hqb⟩ := hrows b hb
    rw [← he] at hrb hqb
    have hlt {x y k i j : ℕ} (hxy : x < y) (hj : j ≤ k)
        (hx : (2 * x + k) ^ 2 = 4 * k * n + k ^ 2 + 4 * i)
        (hy : (2 * y + k) ^ 2 = 4 * k * n + k ^ 2 + 4 * j) : False := by
      have hh := Nat.pow_le_pow_left
        (show (2 * x + k) + 2 ≤ 2 * y + k by omega) 2
      nlinarith only [hh, hx, hy, hj, Nat.zero_le i, Nat.zero_le x]
    by_contra! hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt h hrb hqa hqb
    · exact hlt h hra hqb hqa
  let U := T.filter (fun t ↦ s t ≠ 4)
  have hre : (T.filter (fun t ↦ ¬ s t ≠ 4)).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
    exact hinj ha hb (by omega)
  have hcard : 3 ≤ U.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := T) (fun t ↦ s t ≠ 4)
    change 3 ≤ (T.filter (fun t ↦ s t ≠ 4)).card
    omega
  have hclass {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hab : s a < s b)
      (h : label a = label b) : False := by
    obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hsa, hra, hqa⟩ := hrows a ha
    obtain ⟨hsb, hrb, hqb⟩ := hrows b hb
    have hcross := (div_eq_div_iff (by exact_mod_cast hsa.ne' : (s a : ℚ) ≠ 0)
      (by exact_mod_cast hsb.ne' : (s b : ℚ) ≠ 0)).mp h
    have hn : ((s a) ^ 2 + 4 * r a) * s b = ((s b) ^ 2 + 4 * r b) * s a := by
      exact_mod_cast hcross
    exact hb' (repeated_root_classification hsa hab hra hrb (by omega) (by omega) hqa hqb
      (by nlinarith only [hn])).2.1
  have hlabel : Set.InjOn label U := by
    intro a ha b hb h
    rcases lt_trichotomy (s a) (s b) with hh | hh | hh
    · exact (hclass ha hb hh h).elim
    · exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hh
    · exact (hclass hb ha hh h.symm).elim
  have hbig : 2 < (U.image label).card := by
    rw [Finset.card_image_of_injOn hlabel]
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hbig
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1,
    c, (Finset.mem_filter.mp hc).1, hxy, hxz, hyz⟩

private theorem scaled_row {n t s r L k : ℕ} (hs : 0 < s) (hL : L = k * s)
    (hq : (2 * t + s) ^ 2 = 4 * s * n + s ^ 2 + 4 * r) :
    ((s * (k * (2 * t + s)) ^ 2 : ℕ) : ℚ) =
      4 * (L : ℚ) ^ 2 * n + (L : ℚ) ^ 2 * (((s ^ 2 + 4 * r : ℕ) : ℚ) / s) := by
  subst L
  rw [mul_pow, hq]
  push_cast
  field_simp
  ring

/-- The failed adjacent overlaps in the first T rows below the central factor. -/
noncomputable def failedRows (n T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter (fun t ↦ ¬Overlap n (n - t))

/-- Four failed rows in a strip force three distinct square multiples in a
short interval. The multiplier bound S and the interval width depend only on
the width of the strip through S = T²/(n-T). -/
theorem four_failed_rows_force_three_square_multiples {n T : ℕ} (hT : T < n)
    (hcount : 4 ≤ (failedRows n T).card) :
    let S := T ^ 2 / (n - T)
    ∃ N K : ℕ, n ≤ N ∧ 3 ≤ K ∧ K ≤ (S + 4) ^ 7 ∧
      ∃ a x : Fin 3 → ℕ, (∀ i, 1 ≤ a i ∧ a i ≤ S ∧ 0 < x i ∧
        a i * (x i) ^ 2 ∈ Set.Icc N (N + K)) ∧
        Function.Injective (fun i ↦ a i * (x i) ^ 2) := by
  classical
  intro S
  let s (t : ℕ) := t ^ 2 / (n - t)
  let r (t : ℕ) := t ^ 2 % (n - t)
  let F := failedRows n T
  have hbound (t : ℕ) (ht : t ∈ F) : 1 ≤ t ∧ t ≤ T ∧ ¬ Overlap n (n - t) := by
    obtain ⟨hm, hfail⟩ := Finset.mem_filter.mp (show t ∈ (Finset.Icc 1 T).filter _ from ht)
    exact ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, hfail⟩
  have hrows (t : ℕ) (ht : t ∈ F) : 0 < s t ∧ r t ≤ s t ∧
      (2 * t + s t) ^ 2 = 4 * s t * n + (s t) ^ 2 + 4 * r t := by
    obtain ⟨htp, htt, hf⟩ := hbound t ht
    have hdiv : t ^ 2 = s t * (n - t) + r t := by
      dsimp [s, r]
      rw [Nat.div_add_mod']
    exact square_of_failed_overlap htp (by omega : n = n - t + t) hdiv
      (Nat.mod_lt _ (by omega)) hf
  have hsle (t : ℕ) (ht : t ∈ F) : s t ≤ S := by
    have htt := (hbound t ht).2.1
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n - T)).mpr
    exact ((Nat.mul_le_mul_left (s t) (by omega : n - T ≤ n - t)).trans
      (Nat.div_mul_le_self _ _)).trans (Nat.pow_le_pow_left htt 2)
  let label := fun t ↦ (((s t) ^ 2 + 4 * r t : ℕ) : ℚ) / s t
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    three_distinct_shifts_of_four F s r hcount hrows
  let w : Fin 3 → ℕ := ![a, b, c]
  have hw (i : Fin 3) : w i ∈ F := by fin_cases i <;> assumption
  have hwi : Function.Injective (label ∘ w) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [w] at he ⊢ <;> grind
  let L := s a * s b * s c
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos (hrows a ha).1 (hrows b hb).1) (hrows c hc).1
  have hdiv (i : Fin 3) : s (w i) ∣ L := by
    fin_cases i
    · exact (dvd_mul_right (s a) (s b)).trans (dvd_mul_right ..)
    · exact (dvd_mul_left (s b) (s a)).trans (dvd_mul_right ..)
    · exact dvd_mul_left ..
  let k (i : Fin 3) := L / s (w i)
  let x (i : Fin 3) := k i * (2 * w i + s (w i))
  have he (i : Fin 3) : ((s (w i) * (x i) ^ 2 : ℕ) : ℚ) =
      4 * (L : ℚ) ^ 2 * n + (L : ℚ) ^ 2 * label (w i) :=
    scaled_row (hrows _ (hw i)).1 (Nat.div_mul_cancel (hdiv i)).symm (hrows _ (hw i)).2.2
  have hcap : L ≤ S ^ 3 := by
    simpa [L, pow_succ] using Nat.mul_le_mul
      (Nat.mul_le_mul (hsle _ ha) (hsle _ hb)) (hsle _ hc)
  refine ⟨4 * L ^ 2 * n, L ^ 2 * (S + 4), ?_, ?_, ?_, s ∘ w, x, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_right n (show 1 ≤ 4 * L ^ 2 by have := Nat.one_le_pow 2 L hL; omega)]
  · have h1 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_right (S + 4) h1]
  · calc
      _ ≤ ((S + 4) ^ 3) ^ 2 * (S + 4) := by
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hcap.trans
          (Nat.pow_le_pow_left (Nat.le_add_right S 4) 3)) 2)
      _ = _ := by ring
  · intro i
    obtain ⟨hs, hr, _⟩ := hrows _ (hw i)
    have hlS := hsle _ (hw i)
    have hkpos : 0 < k i := Nat.div_pos (Nat.le_of_dvd hL (hdiv i)) hs
    refine ⟨hs, hlS, Nat.mul_pos hkpos (by omega), ?_, ?_⟩
    · have h0 : 0 ≤ label (w i) := by dsimp [label]; positivity
      have le' := le_add_of_nonneg_right (mul_nonneg (sq_nonneg (L : ℚ)) h0)
        (a := 4 * (L : ℚ) ^ 2 * n)
      rw [← he i] at le'
      exact_mod_cast le'
    · have hs' : (0 : ℚ) < s (w i) := by exact_mod_cast hs
      have hr' : (r (w i) : ℚ) ≤ s (w i) := by exact_mod_cast hr
      have hlS' : (s (w i) : ℚ) ≤ S := by exact_mod_cast hlS
      have hlim : label (w i) ≤ (S : ℚ) + 4 := by
        dsimp [label]
        push_cast
        apply (div_le_iff₀ hs').mpr
        nlinarith only [hr', mul_le_mul_of_nonneg_right hlS' hs'.le]
      have le' := add_le_add_right (mul_le_mul_of_nonneg_left hlim (sq_nonneg (L : ℚ)))
        (4 * (L : ℚ) ^ 2 * n)
      rw [← he i] at le'
      exact_mod_cast le'
  · intro i j hij
    apply hwi
    have hr : ((s (w i) * (x i) ^ 2 : ℕ) : ℚ) = ((s (w j) * (x j) ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hij
    rw [he i, he j] at hr
    exact mul_left_cancel₀ (by positivity : (L : ℚ) ^ 2 ≠ 0) (add_left_cancel hr)

end LegendreConjecture.RowGeometry

/-- info: 'LegendreConjecture.RowGeometry.four_failed_rows_force_three_square_multiples' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.four_failed_rows_force_three_square_multiples

/-- info: 'LegendreConjecture.RowGeometry.infinitely_often_three_failed_overlaps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.infinitely_often_three_failed_overlaps
