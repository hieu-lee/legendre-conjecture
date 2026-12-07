module

public import LegendreConjecture.GaussianFermatGeometry
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Multiplicative relations on primitive Fermat slices -/

@[expose] public section

namespace LegendreConjecture.FermatSliceDependence

open Finset GaussianFermatGeometry

private lemma gaussian_prime_of_norm {p : ℕ} (hp : p.Prime) {z : GaussianInt}
    (hz : z.norm = (p : ℤ)) : Prime z := by
  rw [← irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (Zsqrtd.norm_eq_one_iff' (by decide) z).mpr hu
    rw [hz] at h
    have hp₂ := hp.two_le
    omega
  · intro a b hab
    have hm : a.norm.natAbs * b.norm.natAbs = p := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab, hz, Int.natAbs_natCast]
    rcases (Nat.dvd_prime hp).mp (show a.norm.natAbs ∣ p from ⟨_, hm.symm⟩) with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · rw [ha] at hm
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (by nlinarith [hp.pos]))

private lemma gaussian_split_from_squares {a b p : ℕ} (hp : p.Prime)
    (ha : 0 < b) (hab : b < a) (hs : a ^ 2 + b ^ 2 = p) :
    ∃ z : GaussianInt, 0 < z.im ∧ z.im < z.re ∧ z.norm = (p : ℤ) ∧
      Prime z ∧ Prime (star z) ∧ ¬ Associated z (star z) := by
  let z : GaussianInt := ⟨a, b⟩
  have hz : z.norm = (p : ℤ) := by
    rw [Zsqrtd.norm_def]
    change (a : ℤ) * a - (-1) * (b : ℤ) * b = p
    have hs' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hs
    linarith only [hs']
  have hzs : (star z).norm = (p : ℤ) := by simpa using hz
  refine ⟨z, by change (0 : ℤ) < b; exact_mod_cast ha,
    by change (b : ℤ) < a; exact_mod_cast hab, hz, gaussian_prime_of_norm hp hz,
    gaussian_prime_of_norm hp hzs, ?_⟩
  rintro ⟨u, hu⟩
  have hsc : z * star z = (p : GaussianInt) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz, Int.cast_natCast]
  have h := congrArg (fun w : GaussianInt ↦ (w * star z).im) hu
  change ((z * (u : GaussianInt)) * star z).im = (star z * star z).im at h
  rw [mul_right_comm, hsc] at h
  simp only [Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, Zsqrtd.re_star,
    Zsqrtd.im_star, zero_mul, add_zero, z] at h
  have ha' : (0 : ℤ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb' : (0 : ℤ) < b := by exact_mod_cast ha
  have hpos : (0 : ℤ) < 2 * a * b := by positivity
  have hlt : (2 : ℤ) * a * b < p := by
    have hlt' : (b : ℤ) < a := by exact_mod_cast hab
    have hsq := mul_pos (sub_pos.mpr hlt') (sub_pos.mpr hlt')
    have hs' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hs
    nlinarith
  by_cases hu₀ : 0 ≤ (u : GaussianInt).im
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ p by positivity) hu₀]
  · have hu₁ : (u : GaussianInt).im ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left hu₁ (show (0 : ℤ) ≤ p by positivity)]

/-- A split rational prime has two non-associate conjugate Gaussian prime divisors. -/
theorem gaussian_prime_of_one_mod_four {p : ℕ} (hp : p.Prime) (hp₄ : p % 4 = 1) :
    ∃ z : GaussianInt, 0 < z.im ∧ z.im < z.re ∧ z.norm = (p : ℤ) ∧
      Prime z ∧ Prime (star z) ∧ ¬ Associated z (star z) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have both_pos : 0 < a ∧ 0 < b := by
    constructor
    · by_contra! h
      have ha : a = 0 := by omega
      subst a
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at hab
      have hd := (Nat.dvd_prime hp).mp (show b ∣ p from ⟨b, by simpa [pow_two] using hab.symm⟩)
      rcases hd with hd | hd <;> nlinarith [hp.two_le]
    · by_contra! h
      have hb : b = 0 := by omega
      subst b
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hab
      have hd := (Nat.dvd_prime hp).mp (show a ∣ p from ⟨a, by simpa [pow_two] using hab.symm⟩)
      rcases hd with hd | hd <;> nlinarith [hp.two_le]
  have hne : a ≠ b := by
    rintro rfl
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact gaussian_split_from_squares hp both_pos.1 h (by rwa [add_comm])
  · exact gaussian_split_from_squares hp both_pos.2 h hab

private lemma factorization_pow_eq (a e p : ℕ) :
    (a ^ e).factorization p = e * a.factorization p := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- Three distinct members with the singleton base in the middle cannot satisfy a positive
power identity. -/
theorem legendre_no_general_three_term_relation {n a c b e₁ e₂ e₃ : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hc : c ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (hb : b ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hac : a < c) (hcb : c < b)
    (_he₁ : 1 ≤ e₁) (_he₂ : 1 ≤ e₂) (he₃ : 1 ≤ e₃) :
    a ^ e₁ * b ^ e₂ ≠ c ^ e₃ := by
  intro heq
  simp only [mem_Ioc] at ha hc hb
  have hn₂ : 2 ≤ n := by
    by_contra! h
    interval_cases n
    norm_num at ha hc hb
    omega
  have ha₀ : a ≠ 0 := by omega
  have hb₀ : b ≠ 0 := by omega
  have hc₀ : c ≠ 0 := by omega
  have hv (p : ℕ) : e₁ * a.factorization p + e₂ * b.factorization p =
      e₃ * c.factorization p := by
    have h := congrArg (fun x : ℕ ↦ x.factorization p) heq
    simpa only [Nat.factorization_mul (pow_ne_zero _ ha₀) (pow_ne_zero _ hb₀),
      Finsupp.add_apply, factorization_pow_eq] using h
  have hnotdvd {x : ℕ} (hx : n ^ 2 < x) (hxc : x ≠ c) : ¬ x ∣ c := by
    rintro ⟨k, hk⟩
    have hk₂ : 2 ≤ k := by
      by_contra! hh
      interval_cases k <;> simp_all
    nlinarith [Nat.mul_le_mul_left x hk₂]
  have he₁' : e₁ ≤ e₃ := by
    by_contra! h
    apply hnotdvd ha.1 hac.ne
    apply (Nat.factorization_le_iff_dvd ha₀ hc₀).mp
    intro p
    have hle := Nat.mul_le_mul_right (a.factorization p) h.le
    exact Nat.le_of_mul_le_mul_left
      (hle.trans ((Nat.le_add_right _ _).trans_eq (hv p))) (by omega)
  have he₂' : e₂ ≤ e₃ := by
    by_contra! h
    apply hnotdvd hb.1 hcb.ne'
    apply (Nat.factorization_le_iff_dvd hb₀ hc₀).mp
    intro p
    have hle := Nat.mul_le_mul_right (b.factorization p) h.le
    exact Nat.le_of_mul_le_mul_left
      (hle.trans ((Nat.le_add_left _ _).trans_eq (hv p))) (by omega)
  have hg₁ := (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero ha₀)).ne'
  have hg₂ := (Nat.gcd_pos_of_pos_left c (Nat.pos_of_ne_zero hb₀)).ne'
  have hd : c ^ e₃ ∣ (a.gcd c * b.gcd c) ^ e₃ := by
    apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hc₀)
      (pow_ne_zero _ (mul_ne_zero hg₁ hg₂))).mp
    intro p
    simp only [factorization_pow_eq, Nat.factorization_mul hg₁ hg₂, Finsupp.add_apply,
      Nat.factorization_gcd ha₀ hc₀, Nat.factorization_gcd hb₀ hc₀, Finsupp.inf_apply]
    have h₁ : e₁ * a.factorization p ≤ e₃ * min (a.factorization p) (c.factorization p) := by
      rw [mul_min]
      exact le_min (Nat.mul_le_mul_right _ he₁') ((Nat.le_add_right _ _).trans_eq (hv p))
    have h₂ : e₂ * b.factorization p ≤ e₃ * min (b.factorization p) (c.factorization p) := by
      rw [mul_min]
      exact le_min (Nat.mul_le_mul_right _ he₂') ((Nat.le_add_left _ _).trans_eq (hv p))
    rw [mul_add, ← hv p]
    exact Nat.add_le_add h₁ h₂
  have hle : c ≤ a.gcd c * b.gcd c :=
    (Nat.pow_le_pow_iff_left (by omega : e₃ ≠ 0)).mp
      (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (mul_ne_zero hg₁ hg₂)) _) hd)
  have h₁ : a.gcd c ≤ c - a :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have h₂ : b.gcd c ≤ b - c :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hprod := hle.trans (Nat.mul_le_mul h₁ h₂)
  have hgap : c - a + (b - c) ≤ 2 * n := by omega
  have hsq := Nat.pow_le_pow_left hgap 2
  nlinarith [sq_nonneg ((c - a : ℕ) - (b - c : ℕ) : ℤ)]

/-- Balanced positive powers cannot form a three-term identity in a Legendre interval. -/
theorem legendre_no_balanced_three_term_relation {n a c b e₁ e₂ : ℕ} (hn : 1 ≤ n)
    (ha : a ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hc : c ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n))
    (hb : b ∈ Ioc (n ^ 2) (n ^ 2 + 2 * n)) (hac : a < c) (hcb : c < b)
    (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) :
    a ^ e₁ * b ^ e₂ ≠ c ^ (e₁ + e₂) :=
  legendre_no_general_three_term_relation hn ha hc hb hac hcb he₁ he₂ (by omega)

/-- Integer coefficients on a finite set of positive slice values. -/
def HasRelation (n : ℕ) (T : Finset ℕ) : Prop :=
  ∃ e : ℕ → ℤ, (∀ t ∉ T, e t = 0) ∧ (∃ t ∈ T, e t ≠ 0) ∧
    ∏ t ∈ T, (↑(n ^ 2 + t ^ 2) : ℚ) ^ e t = 1

private lemma slice_value_ne_zero {n t : ℕ} (ht : t ∈ FermatSlice n) :
    n ^ 2 + t ^ 2 ≠ 0 :=
  (fermat_slice_mem_legendre ht).1.ne_bot

private lemma factorization_pow_prod {T : Finset ℕ} {a k : ℕ → ℕ}
    (ha : ∀ t ∈ T, a t ≠ 0) (p : ℕ) :
    (∏ t ∈ T, a t ^ k t).factorization p =
      ∑ t ∈ T, k t * (a t).factorization p := by
  rw [Nat.factorization_prod (fun t ht ↦ pow_ne_zero _ (ha t ht)), Finsupp.finsetSum_apply]
  exact sum_congr rfl fun t _ ↦ factorization_pow_eq _ _ _

private lemma zpow_product_iff_factorization {T : Finset ℕ} {a : ℕ → ℕ}
    (ha : ∀ t ∈ T, a t ≠ 0) (e : ℕ → ℤ) :
    (∏ t ∈ T, (↑(a t) : ℚ) ^ e t = 1) ↔
      ∀ p : ℕ, ∑ t ∈ T, e t * ((a t).factorization p : ℤ) = 0 := by
  let kpos (t : ℕ) := (e t).toNat
  let kneg (t : ℕ) := (-e t).toNat
  have he (t : ℕ) : (kpos t : ℤ) - (kneg t : ℤ) = e t := by
    dsimp [kpos, kneg]
    omega
  have hz : (∏ t ∈ T, (↑(a t) : ℚ) ^ e t) =
      (↑(∏ t ∈ T, a t ^ kpos t) : ℚ) / (↑(∏ t ∈ T, a t ^ kneg t) : ℚ) := by
    push_cast
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro t ht
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by exact_mod_cast ha t ht), he]
  have hpos : (∏ t ∈ T, a t ^ kpos t) ≠ 0 :=
    prod_ne_zero_iff.mpr fun t ht ↦ pow_ne_zero _ (ha t ht)
  have hneg : (∏ t ∈ T, a t ^ kneg t) ≠ 0 :=
    prod_ne_zero_iff.mpr fun t ht ↦ pow_ne_zero _ (ha t ht)
  rw [hz, div_eq_one_iff_eq (by exact_mod_cast hneg), Nat.cast_inj]
  have hsum (p : ℕ) : (∑ t ∈ T, e t * ((a t).factorization p : ℤ)) =
      (↑(∑ t ∈ T, kpos t * (a t).factorization p) : ℤ) -
      (↑(∑ t ∈ T, kneg t * (a t).factorization p) : ℤ) := by
    push_cast
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ ↦ by rw [← sub_mul, he]
  constructor
  · intro h p
    have := congrArg (fun v : ℕ ↦ v.factorization p) h
    rw [factorization_pow_prod ha, factorization_pow_prod ha] at this
    simp [hsum, this]
  · intro h
    apply Nat.factorization_inj hpos hneg
    ext p
    rw [factorization_pow_prod ha, factorization_pow_prod ha]
    exact_mod_cast sub_eq_zero.mp ((hsum p).symm ▸ h p)

private def peelable (n : ℕ) : Prop :=
  ∀ T ∈ (FermatSlice n).powerset, T.Nonempty → ∃ t ∈ T,
    ∃ p ∈ (n ^ 2 + t ^ 2).primeFactors,
      ∀ u ∈ T.erase t, ¬ p ∣ n ^ 2 + u ^ 2

private instance (n : ℕ) : Decidable (peelable n) :=
  inferInstanceAs (Decidable (∀ T ∈ (FermatSlice n).powerset, _))

private lemma peelable_small {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 15) : peelable n := by
  interval_cases n <;> decide +kernel

/-- All primitive slices through index fifteen are multiplicatively independent. -/
theorem fermat_slice_independent_le_15 {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 15) :
    ¬ HasRelation n (FermatSlice n) := by
  rintro ⟨e, _, ⟨t₀, ht₀, he₀⟩, hprod⟩
  let T := (FermatSlice n).filter fun t ↦ e t ≠ 0
  have hT : T ⊆ FermatSlice n := filter_subset _ _
  have hnonempty : T.Nonempty := ⟨t₀, mem_filter.mpr ⟨ht₀, he₀⟩⟩
  obtain ⟨t, ht, p, hp, hprivate⟩ :=
    peelable_small hn hn' T (mem_powerset.mpr hT) hnonempty
  have h := (zpow_product_iff_factorization (fun _ ↦ slice_value_ne_zero) e).mp hprod p
  have hsum : ∑ u ∈ FermatSlice n, e u * (↑((n ^ 2 + u ^ 2).factorization p) : ℤ) =
      e t * (↑((n ^ 2 + t ^ 2).factorization p) : ℤ) := by
    apply sum_eq_single_of_mem t (hT ht)
    intro u hu hne
    by_cases hz : e u = 0
    · simp [hz]
    · simp [Nat.factorization_eq_zero_of_not_dvd
        (hprivate u (mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hu, hz⟩⟩))]
  rw [hsum] at h
  have hp₀ : (n ^ 2 + t ^ 2).factorization p ≠ 0 := by
    rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
  exact (mul_ne_zero (mem_filter.mp ht).2 (by exact_mod_cast hp₀)) h

/-- The factorization matrix has a column for each offset and a row for each prime. -/
noncomputable def valuationMap (n : ℕ) (T P : Finset ℕ) : (T → ℚ) →ₗ[ℚ] (P → ℚ) :=
  { toFun := fun x p ↦ ∑ t : T, ((n ^ 2 + (t : ℕ) ^ 2).factorization p : ℚ) * x t
    map_add' := fun x y ↦ by
      ext p
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
    map_smul' := fun a x ↦ by
      ext p
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _ }

/-- All primes that occur in the full slice. -/
def slicePrimeSupport (n : ℕ) : Finset ℕ :=
  (FermatSlice n).biUnion fun t ↦ (n ^ 2 + t ^ 2).primeFactors

/-- The dimension of the rational relation space of the full primitive slice. -/
noncomputable def relationNullity (n : ℕ) : ℕ :=
  Module.finrank ℚ (valuationMap n (FermatSlice n) (slicePrimeSupport n)).ker

/-- Columns confined to one prime set contribute at least their number minus its cardinality. -/
theorem fermat_slice_nullity_of_supported_subset {n : ℕ} {T P : Finset ℕ}
    (hT : T ⊆ FermatSlice n) (hP : ∀ t ∈ T, (n ^ 2 + t ^ 2).primeFactors ⊆ P) :
    T.card - P.card ≤ relationNullity n := by
  classical
  let f := valuationMap n T P
  have hrange : Module.finrank ℚ f.range ≤ P.card := by
    simpa [Module.finrank_pi] using
      (LinearMap.finrank_le_finrank_of_injective (f := f.range.subtype) Subtype.val_injective)
  have hdim := f.ker.finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange, Module.finrank_pi,
    Fintype.card_coe] at hdim
  let extend : (T → ℚ) →ₗ[ℚ] (FermatSlice n → ℚ) :=
    { toFun := fun x t ↦ if h : (t : ℕ) ∈ T then x ⟨t, h⟩ else 0
      map_add' := fun x y ↦ by ext t; by_cases h : (t : ℕ) ∈ T <;> simp [h]
      map_smul' := fun a x ↦ by ext t; by_cases h : (t : ℕ) ∈ T <;> simp [h] }
  have hextend (x : T → ℚ) {t : ℕ} (ht : t ∈ T) :
      extend x ⟨t, hT ht⟩ = x ⟨t, ht⟩ := by simp [extend, ht]
  let g := valuationMap n (FermatSlice n) (slicePrimeSupport n)
  have hker : ∀ x : f.ker, extend x ∈ g.ker := by
    intro x
    rw [LinearMap.mem_ker]
    ext p
    change (g (extend x)) p = 0
    change (∑ t : FermatSlice n, ((n ^ 2 + (t : ℕ) ^ 2).factorization p : ℚ) *
      (if h : (t : ℕ) ∈ T then (x : T → ℚ) ⟨t, h⟩ else 0)) = 0
    rw [Finset.univ_eq_attach, sum_attach (FermatSlice n)
      (fun t ↦ ((n ^ 2 + t ^ 2).factorization p : ℚ) *
      (if h : t ∈ T then (x : T → ℚ) ⟨t, h⟩ else 0))]
    rw [← sum_subset hT (fun t ht hnt ↦ by
      simp [hnt])]
    rw [← sum_attach T, ← Finset.univ_eq_attach]
    simp only [Subtype.prop, ↓reduceDIte]
    by_cases hp : (p : ℕ) ∈ P
    · have h := congrFun (LinearMap.mem_ker.mp x.prop) ⟨p, hp⟩
      exact h
    · apply sum_eq_zero
      intro t _
      have hzero : (n ^ 2 + (t : ℕ) ^ 2).factorization p = 0 := by
        by_contra hval
        apply hp
        apply hP t t.prop
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      simp [hzero]
  let lift : f.ker →ₗ[ℚ] g.ker := (extend.comp f.ker.subtype).codRestrict g.ker hker
  have hinj : Function.Injective lift := by
    intro x y heq
    apply Subtype.ext
    funext t
    have h := congrFun (congrArg Subtype.val heq) ⟨t, hT t.prop⟩
    change extend x ⟨t, hT t.prop⟩ = extend y ⟨t, hT t.prop⟩ at h
    simpa only [hextend _ t.prop] using h
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  change T.card - P.card ≤ Module.finrank ℚ g.ker
  omega

private lemma small_support_oriented {n : ℕ} (hn : 1 ≤ n) {T P : Finset ℕ}
    (hT : T ⊆ FermatSlice n) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hsupp : ∀ t ∈ T, (n ^ 2 + t ^ 2).primeFactors ⊆ insert 2 P)
    {k l : ℕ → ℕ} (hdis : ∀ t ∈ T, k t = 0 ∨ l t = 0)
    (hk : 0 < ∑ t ∈ T, k t) (hkl : ∑ t ∈ T, l t ≤ ∑ t ∈ T, k t)
    (heq : ∀ p : ℕ, ∑ t ∈ T, k t * (n ^ 2 + t ^ 2).factorization p =
      ∑ t ∈ T, l t * (n ^ 2 + t ^ 2).factorization p) :
    n ^ 2 < 2 * (2 * Nat.sqrt (2 * n) - 1) ^ P.card := by
  let D := 2 * Nat.sqrt (2 * n) - 1
  let cap (p : ℕ) := Nat.log p D
  let B := 2 * ∏ p ∈ P, p ^ cap p
  let s := ∑ t ∈ T, k t
  let a (t : ℕ) := n ^ 2 + t ^ 2
  have ha (t : ℕ) (ht : t ∈ T) : a t ≠ 0 := slice_value_ne_zero (hT ht)
  have hD : D ≠ 0 := by
    have := Nat.le_sqrt.mpr (show 1 * 1 ≤ 2 * n by omega)
    dsimp [D]
    omega
  have hB : B ≠ 0 := by
    exact mul_ne_zero (by decide)
      (prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).1.ne_zero)
  have htwo (t : ℕ) (ht : t ∈ T) : (a t).factorization 2 ≤ 1 := by
    by_contra! h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (ha t ht)).mpr
      (show 2 ≤ (a t).factorization 2 by omega)
    exact fermat_slice_two_val_le_one (hT ht) hd
  have hbound {p : ℕ} (hp : p ∈ P) :
      ∑ t ∈ T, k t * (a t).factorization p ≤ s * cap p := by
    have hprime := (hP p hp).1
    have hopen {u v : ℕ} (hu : u ∈ T) (hv : v ∈ T)
        (hne : u ≠ v) (hu' : cap p < (a u).factorization p) :
        (a v).factorization p ≤ cap p := by
      by_contra! hv'
      have hd_u := (hprime.pow_dvd_iff_le_factorization (ha u hu)).mpr hu'
      have hd_v := (hprime.pow_dvd_iff_le_factorization (ha v hv)).mpr hv'
      have hshare := fermat_slice_shared_prime_power (hT hu) (hT hv) hne hprime
        (hP p hp).2 (Nat.succ_pos (cap p)) hd_u hd_v
      exact (not_le_of_gt (Nat.lt_pow_succ_log_self hprime.one_lt D))
        (hshare.2.1.trans hshare.2.2)
    by_cases h : ∃ t ∈ T, k t ≠ 0 ∧ cap p < (a t).factorization p
    · obtain ⟨u, hu, hku, huv⟩ := h
      rw [heq p]
      calc
        _ ≤ ∑ t ∈ T, l t * cap p := by
          apply sum_le_sum
          intro v hv
          by_cases hne : u = v
          · subst v
            simp [(hdis u hu).resolve_left hku]
          · exact Nat.mul_le_mul_left _ (hopen hu hv hne huv)
        _ ≤ s * cap p := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hkl
    · rw [sum_mul]
      exact sum_le_sum fun t ht ↦ by
        by_cases he : k t = 0
        · simp [he]
        · exact Nat.mul_le_mul_left _ (le_of_not_gt fun hv ↦ h ⟨t, ht, he, hv⟩)
  have hBval (p : ℕ) :
      ∑ t ∈ T, k t * (a t).factorization p ≤ s * B.factorization p := by
    by_cases hp : p ∈ P
    · have hdiv : p ^ cap p ∣ B :=
        dvd_mul_of_dvd_right (dvd_prod_of_mem _ hp) _
      exact (hbound hp).trans (Nat.mul_le_mul_left _
        (((hP p hp).1.pow_dvd_iff_le_factorization hB).mp hdiv))
    by_cases h2 : p = 2
    · subst p
      have hdiv : 2 ^ 1 ∣ B := by exact ⟨_, rfl⟩
      calc
        _ ≤ ∑ t ∈ T, k t * 1 :=
          sum_le_sum fun t ht ↦ Nat.mul_le_mul_left _ (htwo t ht)
        _ ≤ _ := by
          rw [← sum_mul]
          exact Nat.mul_le_mul_left _
            ((Nat.prime_two.pow_dvd_iff_le_factorization hB).mp hdiv)
    have hzero (t : ℕ) (ht : t ∈ T) : (a t).factorization p = 0 := by
      by_contra hv
      have hm : p ∈ (a t).primeFactors := by
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact (mem_insert.mp (hsupp t ht hm)).elim h2 hp
    have hz : (∑ t ∈ T, k t * (a t).factorization p) = 0 :=
      sum_eq_zero fun t ht ↦ by rw [hzero t ht, mul_zero]
    rw [hz]
    exact Nat.zero_le _
  have hprod₀ : (∏ t ∈ T, a t ^ k t) ≠ 0 :=
    prod_ne_zero_iff.mpr fun t ht ↦ pow_ne_zero _ (ha t ht)
  have hdiv : (∏ t ∈ T, a t ^ k t) ∣ B ^ s := by
    apply (Nat.factorization_le_iff_dvd hprod₀ (pow_ne_zero _ hB)).mp
    intro p
    rw [factorization_pow_prod ha, factorization_pow_eq]
    exact hBval p
  have hstrict : (n ^ 2) ^ s < ∏ t ∈ T, a t ^ k t := by
    rw [← prod_pow_eq_pow_sum]
    obtain ⟨t, ht, hkt⟩ : ∃ t ∈ T, k t ≠ 0 := by
      by_contra! hh
      have hz := sum_eq_zero hh
      omega
    refine prod_lt_prod₀ (fun _ _ ↦ by positivity) (fun u hu ↦ ?_) ⟨t, ht, ?_⟩
    · exact Nat.pow_le_pow_left (fermat_slice_mem_legendre (hT hu)).1.le _
    · exact (Nat.pow_lt_pow_iff_left hkt).mpr (fermat_slice_mem_legendre (hT ht)).1
  have hlt : n ^ 2 < B := (Nat.pow_lt_pow_iff_left hk.ne').mp
    (hstrict.trans_le (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hB) _) hdiv))
  refine hlt.trans_le (Nat.mul_le_mul_left 2 ?_)
  rw [← prod_const]
  exact prod_le_prod fun p _ ↦ Nat.pow_log_le_self p hD

/-- A relation on a slice supported by at most r odd primes obeys the shared-power cutoff. -/
theorem fermat_slice_small_support_bound {n r : ℕ} (hn : 1 ≤ n) {T P : Finset ℕ}
    (hT : T ⊆ FermatSlice n) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hcard : P.card ≤ r)
    (hsupp : ∀ t ∈ T, (n ^ 2 + t ^ 2).primeFactors ⊆ insert 2 P)
    (hrel : HasRelation n T) : n ^ 2 < 2 * (2 * Nat.sqrt (2 * n) - 1) ^ r := by
  obtain ⟨e, _, ⟨t₀, ht₀, he₀⟩, hprod⟩ := hrel
  let k (t : ℕ) := (e t).toNat
  let l (t : ℕ) := (-e t).toNat
  have hdis (t : ℕ) : k t = 0 ∨ l t = 0 := by
    dsimp [k, l]
    omega
  have hsum (p : ℕ) : ∑ t ∈ T, k t * (n ^ 2 + t ^ 2).factorization p =
      ∑ t ∈ T, l t * (n ^ 2 + t ^ 2).factorization p := by
    have h := (zpow_product_iff_factorization (fun _ ht ↦ slice_value_ne_zero (hT ht))
      e).mp hprod p
    have he (t : ℕ) : e t = (k t : ℤ) - (l t : ℤ) := by
      dsimp [k, l]
      omega
    simp only [he, sub_mul, sum_sub_distrib, sub_eq_zero] at h
    exact_mod_cast h
  have hnonzero :
      (0 < ∑ t ∈ T, k t) ∨ (0 < ∑ t ∈ T, l t) := by
    rcases lt_or_gt_of_ne he₀ with he | he
    · exact Or.inr (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t₀, ht₀, by dsimp [l]; omega⟩)
    · exact Or.inl (sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨t₀, ht₀, by dsimp [k]; omega⟩)
  have hlt : n ^ 2 < 2 * (2 * Nat.sqrt (2 * n) - 1) ^ P.card := by
    rcases le_total (∑ t ∈ T, l t) (∑ t ∈ T, k t) with h | h
    · exact small_support_oriented hn hT hP hsupp (fun t _ ↦ hdis t) (by omega) h hsum
    · exact small_support_oriented hn hT hP hsupp (fun t _ ↦ (hdis t).symm)
        (by omega) h fun p ↦ (hsum p).symm
  have hD : 1 ≤ 2 * Nat.sqrt (2 * n) - 1 := by
    have := Nat.le_sqrt.mpr (show 1 * 1 ≤ 2 * n by omega)
    omega
  exact hlt.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hcard))

/-- The arithmetic cutoff for one, two or three odd primes. -/
theorem fermat_slice_small_support_numeric_cutoffs {n r : ℕ} (hn : 1 ≤ n)
    (h : n ^ 2 < 2 * (2 * Nat.sqrt (2 * n) - 1) ^ r) :
    (r = 1 → n ≤ 3) ∧ (r = 2 → n ≤ 15) ∧ (r = 3 → n ≤ 2047) := by
  let T := Nat.sqrt (2 * n)
  have hT : T ^ 2 ≤ 2 * n := Nat.sqrt_le' _
  have h' : n ^ 2 < 2 * (2 * T) ^ r :=
    h.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    by_contra! hh
    have hsq := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
    have hu : n ^ 4 < 32 * n := calc
      n ^ 4 = (n ^ 2) ^ 2 := by ring
      _ < (2 * (2 * T) ^ 1) ^ 2 := hsq
      _ = 16 * T ^ 2 := by ring
      _ ≤ 32 * n := by omega
    have hpow : 64 ≤ n ^ 3 := Nat.pow_le_pow_left hh 3
    have := Nat.mul_le_mul_right n hpow
    nlinarith
  · rintro rfl
    have hu : n ^ 2 < 16 * n := calc
      _ < 2 * (2 * T) ^ 2 := h'
      _ = 8 * T ^ 2 := by ring
      _ ≤ 16 * n := by omega
    by_contra! hh
    nlinarith [Nat.mul_le_mul_right n hh]
  · rintro rfl
    by_contra! hh
    have hsq := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
    have hu : n ^ 4 < 2048 * n ^ 3 := calc
      n ^ 4 = (n ^ 2) ^ 2 := by ring
      _ < (2 * (2 * T) ^ 3) ^ 2 := hsq
      _ = 256 * (T ^ 2) ^ 3 := by ring
      _ ≤ 256 * (2 * n) ^ 3 := by gcongr
      _ = 2048 * n ^ 3 := by ring
    have := Nat.mul_le_mul_right (n ^ 3) hh
    nlinarith

/-- The Gaussian integer represented by a slice offset. -/
def sliceGaussian (n t : ℕ) : GaussianInt := ⟨n, t⟩

private lemma sliceGaussian_norm (n t : ℕ) :
    (sliceGaussian n t).norm = (↑(n ^ 2 + t ^ 2) : ℤ) := by
  simp only [Zsqrtd.norm_def, sliceGaussian, Nat.cast_add, Nat.cast_pow]
  ring

private lemma gaussianNorm_dvd_of_primitive {g : GaussianInt} {d : ℤ}
    (hcop : IsCoprime g.re g.im) (hdiv : g ∣ (d : GaussianInt)) :
    g.norm ∣ d := by
  obtain ⟨q, hq⟩ := hdiv
  have he : (g.norm : GaussianInt) * q = (d : GaussianInt) * star g := by
    rw [Zsqrtd.norm_eq_mul_conj, hq]
    ring
  have hre := congrArg Zsqrtd.re he
  have him := congrArg Zsqrtd.im he
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero,
    zero_mul, add_zero, Zsqrtd.re_star] at hre
  simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, zero_mul,
    add_zero, Zsqrtd.im_star] at him
  have h₁ : g.norm ∣ d * g.re := ⟨q.re, hre.symm⟩
  have h₂ : g.norm ∣ d * g.im := by
    refine ⟨-q.im, ?_⟩
    linarith only [him]
  obtain ⟨x, y, hxy⟩ := hcop
  have hd := dvd_add (dvd_mul_of_dvd_right h₁ x) (dvd_mul_of_dvd_right h₂ y)
  convert hd using 1
  calc
    d = (x * g.re + y * g.im) * d := by rw [hxy, one_mul]
    _ = x * (d * g.re) + y * (d * g.im) := by ring

private lemma gaussian_gcd_norm_le_gap {n t u : ℕ} (ht : t ∈ FermatSlice n)
    (hu : u ∈ FermatSlice n) (hne : t ≠ u) (b : Bool) :
    gaussianNorm (EuclideanDomain.gcd (sliceGaussian n t)
      (if b then star (sliceGaussian n u) else sliceGaussian n u)) ≤
      2 * Nat.sqrt (2 * n) - 1 := by
  let z := sliceGaussian n t
  let w := if b then star (sliceGaussian n u) else sliceGaussian n u
  let g := EuclideanDomain.gcd z w
  have hcop : IsCoprime z.re z.im := by
    change IsCoprime (n : ℤ) (t : ℤ)
    exact (mem_filter.mp ht).2.symm.isCoprime
  have hprim := Zsqrtd.isCoprime_of_dvd_isCoprime hcop (EuclideanDomain.gcd_dvd_left z w)
  let d := z.im - w.im
  have hd' : g ∣ z - w :=
    dvd_sub (EuclideanDomain.gcd_dvd_left z w) (EuclideanDomain.gcd_dvd_right z w)
  have he : (d : GaussianInt) = (z - w) * -(⟨0, 1⟩ : GaussianInt) := by
    ext
    · simp [Zsqrtd.re_mul, d, Zsqrtd.im_sub]
    · cases b <;> simp [Zsqrtd.im_mul, w, z, Zsqrtd.re_sub, sliceGaussian]
  have hd : g ∣ (d : GaussianInt) := he ▸ dvd_mul_of_dvd_left hd' _
  obtain ⟨ht₀, ht₁⟩ := mem_Icc.mp (mem_filter.mp ht).1
  obtain ⟨hu₀, hu₁⟩ := mem_Icc.mp (mem_filter.mp hu).1
  have hgap : t + u ≤ 2 * Nat.sqrt (2 * n) - 1 := by omega
  have hd₀ : d ≠ 0 := by
    cases b <;> simp [d, z, w, sliceGaussian] <;> omega
  have habs : d.natAbs ≤ t + u := by
    cases b <;> simp [d, z, w, sliceGaussian] <;> omega
  exact (Int.natAbs_le_of_dvd_ne_zero (gaussianNorm_dvd_of_primitive hprim hd) hd₀).trans
    (habs.trans hgap)

private lemma dvd_prod_gaussian_gcd {ι : Type*} (s : Finset ι) (z : GaussianInt)
    (f : ι → GaussianInt) (h : z ∣ ∏ j ∈ s, f j) :
    z ∣ ∏ j ∈ s, EuclideanDomain.gcd z (f j) := by
  classical
  let : GCDMonoid GaussianInt := EuclideanDomain.gcdMonoid GaussianInt
  suffices hh : ∀ s : Finset ι, gcd z (∏ j ∈ s, f j) ∣ ∏ j ∈ s, gcd z (f j) from
    (dvd_gcd (dvd_refl z) h).trans (hh s)
  intro ss
  induction ss using Finset.induction_on with
  | empty => simpa only [prod_empty] using gcd_dvd_right z 1
  | insert j ss hj ih =>
    rw [prod_insert hj, prod_insert hj]
    exact (gcd_mul_dvd_mul_gcd z _ _).trans (mul_dvd_mul_left _ ih)

private lemma gaussianNorm_prod {ι : Type*} (s : Finset ι) (g : ι → GaussianInt) :
    gaussianNorm (∏ j ∈ s, g j) = ∏ j ∈ s, gaussianNorm (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gaussianNorm]
  | insert j s hj ih =>
    simp only [prod_insert hj, gaussianNorm, Zsqrtd.norm_mul, Int.natAbs_mul] at ih ⊢
    rw [ih]

private lemma gaussianNorm_pos {z : GaussianInt} (h : z ≠ 0) : 0 < gaussianNorm z :=
  Int.natAbs_pos.mpr (mt GaussianInt.norm_eq_zero.mp h)

private lemma cubic_gap_bound {n : ℕ} (hn : 512 ≤ n) :
    (2 * Nat.sqrt (2 * n)) ^ 3 ≤ n ^ 2 := by
  let T := Nat.sqrt (2 * n)
  have hsq : T ^ 2 ≤ 2 * n := Nat.sqrt_le' _
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    ((2 * T) ^ 3) ^ 2 = 64 * (T ^ 2) ^ 3 := by ring
    _ ≤ 64 * (2 * n) ^ 3 := by gcongr
    _ = 512 * n ^ 3 := by ring
    _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
    _ = (n ^ 2) ^ 2 := by ring

/-- At least four indexed same-sign or conjugate Gaussian GCDs are nonunits. -/
theorem fermat_slice_three_fold_four_shared_factors {n : ℕ} (hn : 512 ≤ n)
    (t u : Fin 3 → ℕ) (ht : ∀ i, t i ∈ FermatSlice n) (hu : ∀ j, u j ∈ FermatSlice n)
    (hdis : ∀ i j, t i ≠ u j)
    (heq : (∏ i, (n ^ 2 + (t i) ^ 2)) = ∏ j, (n ^ 2 + (u j) ^ 2)) (i : Fin 3) :
    4 ≤ ({j : Fin 3 × Bool | gaussianNorm
      (EuclideanDomain.gcd (sliceGaussian n (t i))
        (if j.2 then star (sliceGaussian n (u j.1)) else sliceGaussian n (u j.1))) ≠ 1} :
      Finset (Fin 3 × Bool)).card := by
  classical
  let z := sliceGaussian n (t i)
  let w (j : Fin 3) := sliceGaussian n (u j)
  let f (j : Fin 3 × Bool) := if j.2 then star (w j.1) else w j.1
  let g (j : Fin 3 × Bool) := EuclideanDomain.gcd z (f j)
  let S : Finset (Fin 3 × Bool) := univ.filter fun j ↦ gaussianNorm (g j) ≠ 1
  change 4 ≤ S.card
  have cast_norm (v : ℕ) :
      (↑(n ^ 2 + v ^ 2) : GaussianInt) = sliceGaussian n v * star (sliceGaussian n v) := by
    rw [← Int.cast_natCast, ← sliceGaussian_norm, Zsqrtd.norm_eq_mul_conj]
  have hcast := congrArg (fun k : ℕ ↦ (k : GaussianInt)) heq
  push_cast at hcast
  simp only [← Nat.cast_pow, ← Nat.cast_add, cast_norm] at hcast
  have hdiv : z ∣ ∏ j, f j := by
    rw [Fintype.prod_prod_type]
    have hsplit (j : Fin 3) : (∏ b : Bool, f (j, b)) = w j * star (w j) := by
      rw [Fintype.prod_bool]
      simp [f, mul_comm]
    simp only [hsplit]
    rw [← hcast]
    exact dvd_trans (dvd_mul_right z _) (dvd_prod_of_mem _ (mem_univ i))
  have hg := dvd_prod_gaussian_gcd univ z f hdiv
  have hz : z ≠ 0 := by
    intro hh
    have := congrArg Zsqrtd.re hh
    simp [z, sliceGaussian] at this
    omega
  have hpos (j : Fin 3 × Bool) : 0 < gaussianNorm (g j) := by
    apply gaussianNorm_pos
    intro hzero
    have hd := EuclideanDomain.gcd_dvd_left z (f j)
    change g j ∣ z at hd
    exact hz (zero_dvd_iff.mp (hzero ▸ hd))
  have hnorm_le : gaussianNorm z ≤ ∏ j, gaussianNorm (g j) := by
    obtain ⟨q, hq⟩ := hg
    change (∏ j, g j) = z * q at hq
    have hq₀ : q ≠ 0 := by
      intro hh
      have hprod₀ : (∏ j, g j) ≠ 0 :=
        prod_ne_zero_iff.mpr fun j _ hzero ↦ by
          have hp := hpos j
          simp [hzero, gaussianNorm] at hp
      exact hprod₀ (by simp [hq, hh])
    rw [← gaussianNorm_prod, hq]
    simp only [gaussianNorm, Zsqrtd.norm_mul, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ (gaussianNorm_pos hq₀)
  have hsum : (∏ j, gaussianNorm (g j)) = ∏ j ∈ S, gaussianNorm (g j) := by
    symm
    apply prod_subset (filter_subset _ _)
    intro j _ hj
    simpa [S] using hj
  by_contra! hsmall
  have hle : (∏ j ∈ S, gaussianNorm (g j)) ≤ (2 * Nat.sqrt (2 * n)) ^ S.card := by
    rw [← prod_const]
    apply prod_le_prod
    intro j _
    exact (gaussian_gcd_norm_le_gap (ht i) (hu j.1) (hdis i j.1) j.2).trans
      (Nat.sub_le _ _)
  have hbase : 1 ≤ 2 * Nat.sqrt (2 * n) := by
    have := Nat.le_sqrt.mpr (show 1 * 1 ≤ 2 * n by omega)
    omega
  have hlower : n ^ 2 < gaussianNorm z := by
    change n ^ 2 < (sliceGaussian n (t i)).norm.natAbs
    rw [sliceGaussian_norm, Int.natAbs_natCast]
    exact (fermat_slice_mem_legendre (ht i)).1
  rw [hsum] at hnorm_le
  exact (not_le_of_gt hlower) (hnorm_le.trans (hle.trans
    ((Nat.pow_le_pow_right hbase (by omega : S.card ≤ 3)).trans (cubic_gap_bound hn))))

/-- Positive rational nullity gives an integer multiplicative relation by clearing denominators. -/
theorem fermat_slice_relation_of_nullity {n : ℕ} (h : 0 < relationNullity n) :
    HasRelation n (FermatSlice n) := by
  classical
  let T := FermatSlice n
  let f := valuationMap n T (slicePrimeSupport n)
  obtain ⟨v, hv⟩ : ∃ v : f.ker, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp h
  let x : T → ℚ := v
  let D : ℕ := ∏ t : T, (x t).den
  let k (t : T) : ℤ := (x t).num * (∏ u ∈ (univ : Finset T).erase t, (x u).den : ℕ)
  let e (t : ℕ) : ℤ := if ht : t ∈ T then k ⟨t, ht⟩ else 0
  have hD₀ : D ≠ 0 := prod_ne_zero_iff.mpr fun t _ ↦ (x t).den_nz
  have hcast (t : T) : (k t : ℚ) = x t * D := by
    have hd := mul_prod_erase (univ : Finset T) (fun u ↦ (x u).den) (mem_univ t)
    change (↑((x t).num * (∏ u ∈ (univ : Finset T).erase t, (x u).den : ℕ)) : ℚ) = x t * D
    rw [show D = (x t).den * ∏ u ∈ (univ : Finset T).erase t, (x u).den from hd.symm]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  obtain ⟨t₀, ht₀⟩ : ∃ t, x t ≠ 0 := by
    by_contra! hh
    exact hv (Subtype.ext (funext hh))
  refine ⟨e, fun _ ht ↦ dite_eq_right ht, ⟨t₀, t₀.prop, ?_⟩, ?_⟩
  · have hne := mul_ne_zero ht₀ (show (D : ℚ) ≠ 0 by exact_mod_cast hD₀)
    rw [← hcast t₀] at hne
    simpa [e, t₀.prop] using hne
  · apply (zpow_product_iff_factorization (fun _ ht ↦ slice_value_ne_zero ht) e).mpr
    intro p
    have hp : (∑ t : T, ((n ^ 2 + (t : ℕ) ^ 2).factorization p : ℚ) * x t) = 0 := by
      by_cases hp : p ∈ slicePrimeSupport n
      · exact congrFun (LinearMap.mem_ker.mp v.prop) ⟨p, hp⟩
      · apply sum_eq_zero
        intro t _
        have hz : (n ^ 2 + (t : ℕ) ^ 2).factorization p = 0 := by
          by_contra hval
          apply hp
          unfold slicePrimeSupport
          refine mem_biUnion.mpr ⟨(t : ℕ), t.prop, ?_⟩
          rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
        simp [hz]
    have hsum : (∑ t ∈ T, (e t : ℚ) * ((n ^ 2 + t ^ 2).factorization p : ℚ)) = 0 := by
      rw [← sum_attach T, ← Finset.univ_eq_attach]
      simp only [e, Subtype.prop, ↓reduceDIte, hcast]
      simp_rw [mul_right_comm (x _), mul_comm (x _), ← sum_mul]
      rw [hp, zero_mul]
    exact_mod_cast hsum

/-- At the angular width used for the finite engine, a squarefree Gaussian norm lands
in the primitive wedge. The ordinate must already have been made positive. -/
theorem gaussian_angular_difference_in_slice {n t L : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (hL : 3 * Real.sqrt R ≤ L) (ht : 0 < t)
    (hnorm : ‖(sliceGaussian n t : ℂ)‖ ≤ R)
    (harg : (sliceGaussian n t : ℂ).arg < Real.pi / (2 * L))
    (hsq : Squarefree (n ^ 2 + t ^ 2)) :
    t ∈ FermatSlice n ∧ ‖(sliceGaussian n t : ℂ)‖ / 2 < n ∧ (n : ℝ) ≤ R ∧
      (t : ℝ) ^ 2 / n < Real.pi ^ 2 / (18 * Real.sqrt 3) := by
  let z : ℂ := sliceGaussian n t
  let θ := z.arg
  have hθ : 0 ≤ θ := Complex.arg_nonneg_iff.mpr (by simp [z, sliceGaussian])
  have hsqrt : 1 ≤ Real.sqrt R := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa)
  have hL₀ : (0 : ℝ) < L := by linarith
  have hL₃ : (3 : ℝ) ≤ L := by linarith
  have hsmall : θ ≤ Real.pi / 6 := by
    have h₁ := (lt_div_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mp harg
    have h₂ := mul_le_mul_of_nonneg_left hL₃ hθ
    nlinarith
  have hc : Real.sqrt 3 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_six]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos]) hsmall
  have hc₀ : (1 / 2 : ℝ) < Real.cos θ := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hn_eq : ‖z‖ * Real.cos θ = (n : ℝ) := by
    change ‖z‖ * Real.cos z.arg = (n : ℝ)
    rw [Complex.norm_mul_cos_arg]
    simp [z, sliceGaussian]
  have ht_eq : ‖z‖ * Real.sin θ = (t : ℝ) := by
    change ‖z‖ * Real.sin z.arg = (t : ℝ)
    rw [Complex.norm_mul_sin_arg]
    simp [z, sliceGaussian]
  have hz : 0 < ‖z‖ := by
    by_contra! h
    have hz' : ‖z‖ = 0 := le_antisymm h (norm_nonneg _)
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    rw [hz', zero_mul] at ht_eq
    linarith
  have hn_lower : ‖z‖ / 2 < n := by
    rw [← hn_eq]
    nlinarith [mul_lt_mul_of_pos_left hc₀ hz]
  have hn_upper : (n : ℝ) ≤ R := by
    rw [← hn_eq]
    exact (mul_le_of_le_one_right hz.le (Real.cos_le_one _)).trans hnorm
  have hsqL : 9 * R ≤ (L : ℝ) ^ 2 := by
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * Real.sqrt R) hL 2
    nlinarith [Real.sq_sqrt (show 0 ≤ R by linarith)]
  have hsθ : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith [Real.pi_pos])
  have hθL : θ * (2 * L) < Real.pi := (lt_div_iff₀ (by positivity)).mp harg
  have hθL₀ : 0 ≤ θ * (2 * L) := by positivity
  have hφ : θ ^ 2 * ((2 * L : ℝ) ^ 2) < Real.pi ^ 2 := by
    rw [← mul_pow]
    exact pow_lt_pow_left₀ hθL hθL₀ (by decide : 2 ≠ 0)
  have hkey : R * θ ^ 2 < Real.pi ^ 2 / 36 := by
    have hle := mul_le_mul_of_nonneg_left hsqL (sq_nonneg θ)
    nlinarith only [hle, hφ]
  let C := Real.pi ^ 2 / (18 * Real.sqrt 3)
  have hC : 0 ≤ C := by positivity
  have hc' : Real.pi ^ 2 / 36 ≤ C * Real.cos θ := by
    calc
      _ = C * (Real.sqrt 3 / 2) := by dsimp [C]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hc hC
  have htan : ‖z‖ * Real.sin θ ^ 2 < C * Real.cos θ := by
    have hsmall' := pow_le_pow_left₀ hsθ (Real.sin_le hθ) 2
    calc
      _ ≤ R * θ ^ 2 := mul_le_mul hnorm hsmall' (sq_nonneg _) (by linarith)
      _ < _ := hkey
      _ ≤ _ := hc'
  have hn_pos : (0 : ℝ) < n := by linarith [hn_lower]
  have hratio : (t : ℝ) ^ 2 / n < C := by
    apply (div_lt_iff₀ hn_pos).mpr
    rw [← ht_eq, ← hn_eq]
    calc
      (‖z‖ * Real.sin θ) ^ 2 = ‖z‖ * (‖z‖ * Real.sin θ ^ 2) := by ring
      _ < ‖z‖ * (C * Real.cos θ) := mul_lt_mul_of_pos_left htan hz
      _ = C * (‖z‖ * Real.cos θ) := by ring
  have hC₂ : C < 2 := by
    have hs3 : 1 < Real.sqrt 3 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    have hπ : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    apply (div_lt_iff₀ (by positivity : 0 < 18 * Real.sqrt 3)).mpr
    linarith
  have htlt : (t : ℝ) ^ 2 < 2 * n := (div_lt_iff₀ hn_pos).mp (hratio.trans hC₂)
  have hcop : Nat.Coprime t n := by
    let d := t.gcd n
    have hdt : d ^ 2 ∣ t ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 2
    have hdn : d ^ 2 ∣ n ^ 2 := pow_dvd_pow_of_dvd (Nat.gcd_dvd_right _ _) 2
    have hdu := hsq d (by simpa only [pow_two] using dvd_add hdn hdt)
    exact Nat.isUnit_iff.mp hdu
  refine ⟨?_, hn_lower, hn_upper, hratio⟩
  have htmul : (t : ℝ) * (t : ℝ) ≤ 2 * n := by simpa only [pow_two] using htlt.le
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ht, Nat.le_sqrt.mpr (by exact_mod_cast htmul)⟩, hcop⟩

/-- Cauchy--Schwarz lower bound for the sum of unordered pair counts in a finite partition. -/
theorem finite_bucket_pair_lower_bound {ι : Type*} (s : Finset ι)
    {L : ℕ} (hL : 0 < L) (bucket : ι → ℕ) (hb : ∀ a ∈ s, bucket a < L) :
    (s.card : ℝ) ^ 2 / (2 * L) - s.card / 2 ≤
      ∑ j ∈ range L, ((#{a ∈ s | bucket a = j} : ℝ) ^ 2 - #{a ∈ s | bucket a = j}) / 2 := by
  let size (j : ℕ) : ℝ := #{a ∈ s | bucket a = j}
  have hsize : ∑ j ∈ range L, size j = (s.card : ℝ) := by
    simpa only [size, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one] using
      sum_fiberwise_of_maps_to (fun a ha ↦ mem_range.mpr (hb a ha)) (fun _ ↦ (1 : ℝ))
  have hCS : (s.card : ℝ) ^ 2 ≤ (L : ℝ) * ∑ j ∈ range L, size j ^ 2 := by
    rw [← hsize]
    simpa only [sum_const, nsmul_eq_mul, card_range, mul_one] using
      sum_sq_le_sum_mul_sum_of_sq_le_mul (range L) (r := size) (f := fun _ ↦ (1 : ℝ))
        (g := fun j ↦ size j ^ 2) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ sq_nonneg _)
        (fun _ _ ↦ by rw [one_mul])
  have hc : (s.card : ℝ) ^ 2 / (L : ℝ) ≤ ∑ j ∈ range L, size j ^ 2 := by
    rwa [div_le_iff₀ (by exact_mod_cast hL), mul_comm]
  change (s.card : ℝ) ^ 2 / (2 * L) - s.card / 2 ≤
    ∑ j ∈ range L, (size j ^ 2 - size j) / 2
  rw [← sum_div, sum_sub_distrib, hsize, mul_comm 2, ← div_div]
  linarith

/-- Two first-quadrant arguments in one sector differ by less than its width. -/
theorem same_angular_sector_difference {a b : ℝ} {L : ℕ} (hL : 0 < L)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a * (2 * L) / Real.pi⌋₊ = ⌊b * (2 * L) / Real.pi⌋₊) :
    |a - b| < Real.pi / (2 * L) := by
  have hp := Real.pi_pos
  have hs : (0 : ℝ) < 2 * L := by positivity
  have ha₀ := Nat.floor_le (show 0 ≤ a * (2 * L) / Real.pi by positivity)
  have hb₀ := Nat.floor_le (show 0 ≤ b * (2 * L) / Real.pi by positivity)
  have ha₁ := Nat.lt_floor_add_one (a * (2 * L) / Real.pi)
  have hb₁ := Nat.lt_floor_add_one (b * (2 * L) / Real.pi)
  rw [h] at ha₀ ha₁
  rw [abs_lt]
  constructor
  · have hh : b * (2 * L) / Real.pi - a * (2 * L) / Real.pi < 1 := by linarith
    rw [← sub_div, ← sub_mul, div_lt_iff₀ hp, one_mul] at hh
    have := (lt_div_iff₀ hs).mpr hh
    linarith
  · apply (lt_div_iff₀ hs).mpr
    have hh : a * (2 * L) / Real.pi - b * (2 * L) / Real.pi < 1 := by linarith
    rwa [← sub_div, ← sub_mul, div_lt_iff₀ hp, one_mul] at hh

/-- Distinct, supported wedge outputs imply the quantitative nullity bound by pigeonholing
over their real coordinates. -/
theorem fermat_slice_pigeonhole_of_distinct_outputs {P : Finset ℕ}
    {S : Finset (ℕ × ℕ)} {A U E : ℝ} (hU : 0 < U)
    (hS : ∀ z ∈ S, A < (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ U ∧ 0 < z.1 ∧
      z.2 ∈ FermatSlice z.1 ∧ (z.1 ^ 2 + z.2 ^ 2).primeFactors ⊆ P)
    (hcard : E ≤ (S.card : ℝ)) (hE : U * P.card < E) :
    ∃ n : ℕ, A < (n : ℝ) ∧ (n : ℝ) ≤ U ∧
      ⌈E / U⌉₊ - P.card ≤ relationNullity n ∧ HasRelation n (FermatSlice n) := by
  classical
  let W := S.image Prod.fst
  let k := ⌈E / U⌉₊
  have hk : P.card < k := by
    apply lt_of_not_ge
    intro h
    have hce := (Nat.ceil_le.mp h : E / U ≤ P.card)
    have hle := (div_le_iff₀ hU).mp hce
    linarith
  have hW : (W.card : ℝ) ≤ U := by
    have hsubset : W ⊆ Icc 1 ⌊U⌋₊ := by
      intro n hn
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨(hS z hz).2.2.1, (Nat.le_floor_iff hU.le).mpr (hS z hz).2.1⟩
    exact (by exact_mod_cast
      (show W.card ≤ ⌊U⌋₊ by simpa using card_le_card hsubset) :
      (W.card : ℝ) ≤ ⌊U⌋₊).trans (Nat.floor_le hU.le)
  have hkm : (↑(k - 1) : ℝ) < E / U := by
    apply lt_of_not_ge
    intro h
    have h' : k ≤ k - 1 := Nat.ceil_le.mpr h
    omega
  have hprod : W.card * (k - 1) < S.card := by
    have hr : (W.card : ℝ) * (↑(k - 1) : ℝ) < S.card := calc
      _ ≤ U * (↑(k - 1) : ℝ) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ < E := by
        have := (lt_div_iff₀ hU).mp hkm
        linarith
      _ ≤ _ := hcard
    exact_mod_cast hr
  obtain ⟨n, hn, hncard⟩ :=
    exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun z hz ↦ mem_image_of_mem Prod.fst hz) hprod
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
  let V := S.filter fun w ↦ w.1 = z.1
  let T := V.image Prod.snd
  have hTV : T.card = V.card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) heq
  have hT : T ⊆ FermatSlice z.1 := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨hwS, hwe⟩ := mem_filter.mp hw
    exact hwe ▸ (hS w hwS).2.2.2.1
  have hP : ∀ t ∈ T, (z.1 ^ 2 + t ^ 2).primeFactors ⊆ P := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := mem_image.mp ht
    obtain ⟨hwS, hwe⟩ := mem_filter.mp hw
    exact hwe ▸ (hS w hwS).2.2.2.2
  have hrank := fermat_slice_nullity_of_supported_subset hT hP
  have hcount : k ≤ T.card := by
    rw [hTV]
    change k - 1 < V.card at hncard
    omega
  refine ⟨z.1, (hS z hz).1, (hS z hz).2.1, by omega, ?_⟩
  exact fermat_slice_relation_of_nullity (by omega)

/-- One oriented Gaussian prime over each rational prime in a finite set. -/
structure GaussianSplitFamily (P : Finset ℕ) where
  factor : ℕ → GaussianInt
  rationalPrime : ∀ p ∈ P, p.Prime
  norm_eq : ∀ p ∈ P, (factor p).norm = (p : ℤ)
  nonassociate : ∀ p ∈ P, ¬Associated (factor p) (star (factor p))

private def GaussianSplitFamily.signed {P : Finset ℕ} (F : GaussianSplitFamily P)
    (b : Bool) (p : ℕ) : GaussianInt :=
  if b then star (F.factor p) else F.factor p

private lemma GaussianSplitFamily.signed_norm {P : Finset ℕ} (F : GaussianSplitFamily P)
    (b : Bool) {p : ℕ} (hp : p ∈ P) : (F.signed b p).norm = (p : ℤ) := by
  cases b <;> simp [GaussianSplitFamily.signed, F.norm_eq p hp]

private lemma GaussianSplitFamily.signed_prime {P : Finset ℕ} (F : GaussianSplitFamily P)
    (b : Bool) {p : ℕ} (hp : p ∈ P) : Prime (F.signed b p) :=
  gaussian_prime_of_norm (F.rationalPrime p hp) (F.signed_norm b hp)

private lemma GaussianSplitFamily.signed_dvd_signed {P : Finset ℕ}
    (F : GaussianSplitFamily P) {b c : Bool} {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) :
    F.signed b p ∣ F.signed c q ↔ b = c ∧ p = q := by
  constructor
  · intro hd
    have hass := (F.signed_prime b hp).associated_of_dvd (F.signed_prime c hq) hd
    have he := Zsqrtd.norm_eq_of_associated (by decide) hass
    rw [F.signed_norm b hp, F.signed_norm c hq] at he
    have hpq : p = q := by exact_mod_cast he
    subst q
    refine ⟨?_, rfl⟩
    cases b <;> cases c
    · rfl
    · exact (F.nonassociate p hp hass).elim
    · exact (F.nonassociate p hp hass.symm).elim
    · rfl
  · rintro ⟨rfl, rfl⟩
    exact dvd_refl _

/-- Gaussian products after eliminating the common rational prime factors. -/
def conjugateDifference {P : Finset ℕ} (F : GaussianSplitFamily P)
    (u v : GaussianIntˣ) (A B : Finset ℕ) : GaussianInt :=
  ((u : GaussianInt) * star (v : GaussianInt)) *
    (∏ p ∈ A \ B, F.factor p) * ∏ p ∈ B \ A, star (F.factor p)

/-- The residual product multiplied by the intersection product is the full difference. -/
theorem gaussian_conjugate_difference_cancel {P A B : Finset ℕ}
    (F : GaussianSplitFamily P) (u v : GaussianIntˣ) (hA : A ⊆ P) :
    (↑(∏ p ∈ A ∩ B, p) : GaussianInt) * conjugateDifference F u v A B =
      ((u : GaussianInt) * ∏ p ∈ A, F.factor p) *
        star ((v : GaussianInt) * ∏ p ∈ B, F.factor p) := by
  have hleft := prod_sdiff (f := F.factor)
    (show A ∩ B ⊆ A from inter_subset_left)
  have hright := prod_sdiff (f := fun p ↦ star (F.factor p))
    (show A ∩ B ⊆ B from inter_subset_right)
  rw [sdiff_inter_self_left] at hleft
  rw [inter_comm A B, sdiff_inter_self_left, inter_comm B A] at hright
  have hprod :
      (↑(∏ p ∈ A ∩ B, p) : GaussianInt) =
        (∏ p ∈ A ∩ B, F.factor p) * ∏ p ∈ A ∩ B, star (F.factor p) := by
    refine (map_prod (Nat.castRingHom GaussianInt) _ _).trans ?_
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    change (p : GaussianInt) = F.factor p * star (F.factor p)
    rw [← Zsqrtd.norm_eq_mul_conj, F.norm_eq p (hA (mem_inter.mp hp).1), Int.cast_natCast]
  have hs : star (∏ p ∈ B, F.factor p) = ∏ p ∈ B, star (F.factor p) :=
    map_prod (starRingEnd GaussianInt) F.factor B
  rw [hprod, star_mul, hs, ← hleft, ← hright]
  unfold conjugateDifference
  ac_rfl

private lemma residual_disjoint (A B : Finset ℕ) : Disjoint (A \ B) (B \ A) := by
  exact disjoint_left.mpr fun _ hp hq ↦ (mem_sdiff.mp hp).2 (mem_sdiff.mp hq).1

/-- The residual norm is the product over the symmetric difference. -/
theorem gaussian_conjugate_difference_norm {P A B : Finset ℕ}
    (F : GaussianSplitFamily P) (u v : GaussianIntˣ) (hA : A ⊆ P) (hB : B ⊆ P) :
    gaussianNorm (conjugateDifference F u v A B) = ∏ p ∈ (A \ B) ∪ (B \ A), p := by
  rw [prod_union (residual_disjoint A B)]
  unfold conjugateDifference
  simp only [gaussianNorm, Zsqrtd.norm_mul, Int.natAbs_mul]
  have hu : (u : GaussianInt).norm.natAbs = 1 :=
    Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  have hv : (star (v : GaussianInt)).norm.natAbs = 1 :=
    Zsqrtd.norm_eq_one_iff.mpr v.isUnit.star
  rw [hu, hv, one_mul, one_mul]
  change gaussianNorm (∏ p ∈ A \ B, F.factor p) *
    gaussianNorm (∏ p ∈ B \ A, star (F.factor p)) = _
  rw [gaussianNorm_prod, gaussianNorm_prod]
  congr 1
  · exact prod_congr rfl fun p hp ↦ by
      rw [gaussianNorm, F.norm_eq p (hA (mem_sdiff.mp hp).1), Int.natAbs_natCast]
  · exact prod_congr rfl fun p hp ↦ by
      change (F.signed true p).norm.natAbs = p
      rw [F.signed_norm true (hB (mem_sdiff.mp hp).1), Int.natAbs_natCast]

private lemma prime_dvd_product {z : GaussianInt} (hz : Prime z)
    (s : Finset ℕ) (f : ℕ → GaussianInt) :
    z ∣ ∏ p ∈ s, f p ↔ ∃ p ∈ s, z ∣ f p := by
  induction s using Finset.induction_on with
  | empty => simp [hz.not_dvd_one]
  | insert p s hp ih => simp [prod_insert hp, hz.dvd_mul, ih, or_and_right, exists_or]

private lemma GaussianSplitFamily.dvd_difference {P A B : Finset ℕ}
    (F : GaussianSplitFamily P) (u v : GaussianIntˣ) (hA : A ⊆ P) (hB : B ⊆ P)
    {p : ℕ} (hp : p ∈ P) (b : Bool) :
    F.signed b p ∣ conjugateDifference F u v A B ↔ p ∈ if b then B \ A else A \ B := by
  have hu := u.isUnit.mul v.isUnit.star
  unfold conjugateDifference
  rw [mul_assoc, hu.dvd_mul_left, (F.signed_prime b hp).dvd_mul]
  change (F.signed b p ∣ ∏ q ∈ A \ B, F.signed false q) ∨
    (F.signed b p ∣ ∏ q ∈ B \ A, F.signed true q) ↔ _
  rw [prime_dvd_product (F.signed_prime b hp), prime_dvd_product (F.signed_prime b hp)]
  have hleft (q : ℕ) (hq : q ∈ A \ B) :=
    F.signed_dvd_signed (b := b) (c := false) hp (hA (mem_sdiff.mp hq).1)
  have hright (q : ℕ) (hq : q ∈ B \ A) :=
    F.signed_dvd_signed (b := b) (c := true) hp (hB (mem_sdiff.mp hq).1)
  cases b
  · constructor
    · rintro (⟨q, hq, hd⟩ | ⟨q, hq, hd⟩)
      · exact ((hleft q hq).mp hd).2 ▸ hq
      · cases ((hright q hq).mp hd).1
    · intro h
      exact Or.inl ⟨p, h, dvd_refl _⟩
  · constructor
    · rintro (⟨q, hq, hd⟩ | ⟨q, hq, hd⟩)
      · cases ((hleft q hq).mp hd).1
      · exact ((hright q hq).mp hd).2 ▸ hq
    · intro h
      exact Or.inr ⟨p, h, dvd_refl _⟩

/-- The ordered residual prime sets are recoverable from the Gaussian output. -/
theorem gaussian_conjugate_difference_recover {P A B C D : Finset ℕ}
    (F : GaussianSplitFamily P) (u v x y : GaussianIntˣ)
    (hA : A ⊆ P) (hB : B ⊆ P) (hC : C ⊆ P) (hD : D ⊆ P)
    (heq : conjugateDifference F u v A B = conjugateDifference F x y C D) :
    A \ B = C \ D ∧ B \ A = D \ C := by
  have hmem {p : ℕ} (hp : p ∈ P) (b : Bool) :
      p ∈ (if b then B \ A else A \ B) ↔ p ∈ (if b then D \ C else C \ D) := by
    rw [← F.dvd_difference u v hA hB hp b, ← F.dvd_difference x y hC hD hp b, heq]
  constructor
  · ext p
    by_cases hp : p ∈ P
    · exact hmem hp false
    · have h₁ : p ∉ A \ B := fun h ↦ hp (hA (mem_sdiff.mp h).1)
      have h₂ : p ∉ C \ D := fun h ↦ hp (hC (mem_sdiff.mp h).1)
      simp [h₁, h₂]
  · ext p
    by_cases hp : p ∈ P
    · exact hmem hp true
    · have h₁ : p ∉ B \ A := fun h ↦ hp (hB (mem_sdiff.mp h).1)
      have h₂ : p ∉ D \ C := fun h ↦ hp (hD (mem_sdiff.mp h).1)
      simp [h₁, h₂]

private lemma residual_card {A B : Finset ℕ} (h : A.card = B.card) :
    ((A \ B) ∪ (B \ A)).card = 2 * (A.card - (A ∩ B).card) := by
  rw [card_union_of_disjoint (residual_disjoint A B)]
  have hA := card_sdiff_of_subset (show A ∩ B ⊆ A from inter_subset_left)
  have hB := card_sdiff_of_subset (show B ∩ A ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hA hB
  rw [hA, hB, inter_comm B A, ← h]
  omega

/-- At fixed residual size, recovering the residual sets bounds the output fiber. -/
theorem gaussian_conjugate_difference_fiber_bound {P : Finset ℕ}
    (F : GaussianSplitFamily P) (units : Finset ℕ → GaussianIntˣ)
    {m r : ℕ} (S : Finset (Finset ℕ × Finset ℕ)) (w : GaussianInt)
    (hS : ∀ a ∈ S, a.1 ⊆ P ∧ a.2 ⊆ P ∧ a.1.card = m ∧ a.2.card = m ∧
      m - (a.1 ∩ a.2).card = r ∧ conjugateDifference F (units a.1) (units a.2) a.1 a.2 = w) :
    S.card ≤ Nat.choose (P.card - 2 * r) (m - r) := by
  classical
  by_cases hempty : S.Nonempty
  · obtain ⟨a, ha⟩ := hempty
    obtain ⟨ha₁, ha₂, ham₁, ham₂, har, haw⟩ := hS a ha
    let R := (a.1 \ a.2) ∪ (a.2 \ a.1)
    have hR : R ⊆ P := union_subset
      (fun _ hx ↦ ha₁ (mem_sdiff.mp hx).1) (fun _ hx ↦ ha₂ (mem_sdiff.mp hx).1)
    have hRc : R.card = 2 * r := by
      change ((a.1 \ a.2) ∪ (a.2 \ a.1)).card = _
      rw [residual_card (ham₁.trans ham₂.symm), ham₁, har]
    rw [← hRc, ← card_sdiff_of_subset hR, ← card_powersetCard]
    apply card_le_card_of_injOn (fun b ↦ b.1 ∩ b.2)
    · intro b hb
      obtain ⟨hb₁, hb₂, hbm₁, _, hbr, hbw⟩ := hS b hb
      have ⟨hleft, hright⟩ := gaussian_conjugate_difference_recover F
        (units a.1) (units a.2) (units b.1) (units b.2)
        ha₁ ha₂ hb₁ hb₂ (haw.trans hbw.symm)
      have hcap : (b.1 ∩ b.2).card ≤ m := (card_le_card inter_subset_left).trans_eq hbm₁
      apply mem_powersetCard.mpr
      refine ⟨?_, ?_⟩
      swap
      · change (b.1 ∩ b.2).card = m - r
        omega
      intro p hp
      obtain ⟨hp₁, hp₂⟩ := mem_inter.mp hp
      apply mem_sdiff.mpr
      refine ⟨hb₁ hp₁, ?_⟩
      change p ∉ (a.1 \ a.2) ∪ (a.2 \ a.1)
      rw [hleft, hright]
      simp [hp₁, hp₂]
    · intro b hb c hc he
      change b.1 ∩ b.2 = c.1 ∩ c.2 at he
      obtain ⟨hb₁, hb₂, _, _, _, hbw⟩ := hS b hb
      obtain ⟨hc₁, hc₂, _, _, _, hcw⟩ := hS c hc
      have ⟨hleft, hright⟩ := gaussian_conjugate_difference_recover F
        (units b.1) (units b.2) (units c.1) (units c.2)
        hb₁ hb₂ hc₁ hc₂ (hbw.trans hcw.symm)
      apply Prod.ext
      · rw [← sdiff_union_inter b.1 b.2, hleft, he, sdiff_union_inter]
      · rw [← sdiff_union_inter b.2 b.1, hright, inter_comm b.2 b.1, he,
          inter_comm c.1 c.2, sdiff_union_inter]
  · have hh : S = ∅ := not_nonempty_iff_eq_empty.mp hempty
    simp [hh]

private lemma gaussian_first_quadrant {z : GaussianInt} (hz : z ≠ 0) :
    ∃ u : GaussianIntˣ, 0 < ((u : GaussianInt) * z).re ∧
      0 ≤ ((u : GaussianInt) * z).im := by
  let I : GaussianInt := ⟨0, 1⟩
  have hI : IsUnit I := (Zsqrtd.norm_eq_one_iff' (by decide) I).mp (by decide)
  obtain ⟨i, hi⟩ := hI
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra! h
    apply hz
    exact Zsqrtd.ext h.1 h.2
  by_cases hr : 0 < z.re
  · by_cases hm : 0 ≤ z.im
    · exact ⟨1, by simpa using hr, by simpa using hm⟩
    · refine ⟨i, ?_, ?_⟩ <;> simp [hi, I, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
  · by_cases hm : 0 < z.im
    · refine ⟨-i, ?_, ?_⟩ <;> simp [hi, I, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega
    · by_cases hl : z.re < 0
      · refine ⟨-1, ?_, ?_⟩ <;> simp <;> omega
      · refine ⟨i, ?_, ?_⟩ <;> simp [hi, I, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> omega

private lemma gaussian_norm_complex (z : GaussianInt) :
    (gaussianNorm z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  rw [gaussianNorm, ← Int.cast_natCast, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z),
    GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]

private lemma normalized_arg {z : GaussianInt} (hre : 0 < z.re) (him : 0 ≤ z.im) :
    (z : ℂ).arg ∈ Set.Ico 0 (Real.pi / 2) := by
  have hr : (0 : ℝ) < (z : ℂ).re := by
    rw [← GaussianInt.intCast_re]
    exact_mod_cast hre
  have hi : (0 : ℝ) ≤ (z : ℂ).im := by
    rw [← GaussianInt.intCast_im]
    exact_mod_cast him
  exact ⟨Complex.arg_nonneg_iff.mpr hi, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)⟩

private lemma gaussian_conjugate_difference_arg {P A B : Finset ℕ}
    (F : GaussianSplitFamily P) (u v : GaussianIntˣ) (hA : A ⊆ P)
    {a b : GaussianInt} (ha : a = (u : GaussianInt) * ∏ p ∈ A, F.factor p)
    (hb : b = (v : GaussianInt) * ∏ p ∈ B, F.factor p)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (harg₁ : (a : ℂ).arg ∈ Set.Ico 0 (Real.pi / 2))
    (harg₂ : (b : ℂ).arg ∈ Set.Ico 0 (Real.pi / 2)) :
    (conjugateDifference F u v A B : ℂ).arg = (a : ℂ).arg - (b : ℂ).arg := by
  let d := ∏ p ∈ A ∩ B, p
  let w := conjugateDifference F u v A B
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (prod_pos fun p hp ↦ (F.rationalPrime p (hA (mem_inter.mp hp).1)).pos)
  have he : (d : GaussianInt) * w = a * star b := by
    rw [ha, hb]
    exact gaussian_conjugate_difference_cancel F u v hA
  have hc : ((d : ℝ) : ℂ) * (w : ℂ) = (a : ℂ) * star (b : ℂ) := by
    have h := congrArg GaussianInt.toComplex he
    simpa only [map_mul, map_natCast, GaussianInt.toComplex_star,
      Complex.ofReal_natCast, Complex.star_def] using h
  have hargb : (star (b : ℂ)).arg = -(b : ℂ).arg := by
    rw [Complex.star_def, Complex.arg_conj, ite_eq_right]
    have := harg₂.2
    linarith [Real.pi_pos]
  rw [← Complex.arg_real_mul (w : ℂ) hd, hc, sub_eq_add_neg, ← hargb]
  apply (Complex.arg_mul_eq_add_arg_iff
    (by simpa using ha₀) (by simpa using hb₀)).mpr
  rw [hargb, ← sub_eq_add_neg]
  exact ⟨by linarith [harg₁.1, harg₂.2, Real.pi_pos],
    by linarith [harg₁.2, harg₂.1, Real.pi_pos]⟩

private lemma gaussian_conjugate_difference_radius {P A B : Finset ℕ}
    (F : GaussianSplitFamily P) (u v : GaussianIntˣ)
    {X U : ℝ} (hX : 1 ≤ X) (hU : X ≤ U)
    (hP : ∀ p ∈ P, X < (p : ℝ) ∧ (p : ℝ) ≤ U)
    (hA : A ⊆ P) (hB : B ⊆ P) (hcard : A.card = B.card)
    (hr : 0 < A.card - (A ∩ B).card) :
    X ^ (A.card - (A ∩ B).card) < ‖(conjugateDifference F u v A B : ℂ)‖ ∧
      ‖(conjugateDifference F u v A B : ℂ)‖ ≤ U ^ (A.card - (A ∩ B).card) := by
  let r := A.card - (A ∩ B).card
  let D := (A \ B) ∪ (B \ A)
  have hD : D ⊆ P := union_subset
    (fun _ hx ↦ hA (mem_sdiff.mp hx).1) (fun _ hx ↦ hB (mem_sdiff.mp hx).1)
  have hc : D.card = 2 * r := residual_card hcard
  have hne : D.Nonempty := card_pos.mp (by omega)
  have hpow (V : ℝ) : (∏ _ ∈ D, V) = (V ^ r) ^ 2 := by
    rw [prod_const, hc, ← pow_mul, mul_comm 2]
  have hnorm : (∏ p ∈ D, (p : ℝ)) = ‖(conjugateDifference F u v A B : ℂ)‖ ^ 2 := by
    rw [← Nat.cast_prod, ← gaussian_conjugate_difference_norm F u v hA hB,
      gaussian_norm_complex]
  have hl : (∏ _ ∈ D, X) < ∏ p ∈ D, (p : ℝ) :=
    prod_lt_prod_of_nonempty₀ (fun _ _ ↦ by linarith) (fun p hp ↦ (hP p (hD hp)).1) hne
  have hu : (∏ p ∈ D, (p : ℝ)) ≤ ∏ _ ∈ D, U :=
    prod_le_prod₀ (fun _ _ ↦ by positivity) (fun p hp ↦ (hP p (hD hp)).2)
  rw [hpow, hnorm] at hl
  rw [hpow, hnorm] at hu
  exact ⟨(pow_lt_pow_iff_left₀ (by positivity) (norm_nonneg _) (by decide)).mp hl,
    (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (by linarith : 0 ≤ U) _)
      (by decide)).mp hu⟩

private lemma gaussian_coords_of_arg {z : GaussianInt}
    (hz : z ≠ 0) (ha : (z : ℂ).arg ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < z.re ∧ 0 < z.im := by
  have hz' : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (by simpa using hz)
  have hcos := Real.cos_pos_of_mem_Ioo
    (show (z : ℂ).arg ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  have hr := mul_pos hz' hcos
  have hi := mul_pos hz' hsin
  rw [Complex.norm_mul_cos_arg, ← GaussianInt.intCast_re] at hr
  rw [Complex.norm_mul_sin_arg, ← GaussianInt.intCast_im] at hi
  exact ⟨by exact_mod_cast hr, by exact_mod_cast hi⟩

private lemma gaussian_squarefree_coordinate {z : GaussianInt} {N : ℕ}
    (hN : gaussianNorm z = N) (hsq : Squarefree N) (hone : N ≠ 1) : z.im ≠ 0 := by
  intro hi
  have hs : N = z.re.natAbs * z.re.natAbs := by
    rw [← hN, gaussianNorm, Zsqrtd.norm_def, hi]
    simp only [mul_zero, sub_zero, Int.natAbs_mul]
  have hu := Nat.isUnit_iff.mp (hsq z.re.natAbs (by rw [hs]))
  exact hone (by simp [hs, hu])

private lemma ordered_sector_pairs_count {ι : Type*} [LinearOrder ι]
    (s : Finset ι) {L : ℕ} (hL : 0 < L) (bucket : ι → ℕ)
    (hb : ∀ a ∈ s, bucket a < L) :
    (s.card : ℝ) ^ 2 / (2 * L) - s.card / 2 ≤
      (#{w ∈ s ×ˢ s | w.2 < w.1 ∧ bucket w.1 = bucket w.2} : ℝ) := by
  let S := (s ×ˢ s).filter fun w ↦ w.2 < w.1 ∧ bucket w.1 = bucket w.2
  have hcard : S.card = ∑ j ∈ range L, (#{x ∈ s | bucket x = j}).choose 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun w ↦ bucket w.1) (t := range L)
      (fun w hw ↦ mem_range.mpr (hb _ (mem_product.mp (mem_filter.mp hw).1).1))]
    apply sum_congr rfl
    intro j _
    rw [← card_product_filter_lt]
    let T := s.filter fun x ↦ bucket x = j
    have he : (S.filter fun w ↦ bucket w.1 = j) =
        ((T ×ˢ T).filter fun w ↦ w.2 < w.1) := by
      ext w
      simp only [S, T, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h₁, h₂⟩, hlt, heq⟩, hj⟩
        exact ⟨⟨⟨h₁, hj⟩, ⟨h₂, heq.symm.trans hj⟩⟩, hlt⟩
      · rintro ⟨⟨⟨h₁, hj₁⟩, ⟨h₂, hj₂⟩⟩, hlt⟩
        exact ⟨⟨⟨h₁, h₂⟩, hlt, hj₁.trans hj₂.symm⟩, hj₁⟩
    rw [he]
    apply card_bij (fun w _ ↦ Prod.swap w)
    · intro w hw
      rcases mem_filter.mp hw with ⟨hw, hlt⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hw).2, (mem_product.mp hw).1⟩, hlt⟩
    · exact fun a _ b _ he ↦ Prod.swap_injective he
    · intro w hw
      rcases mem_filter.mp hw with ⟨hw, hlt⟩
      exact ⟨w.swap, mem_filter.mpr
        ⟨mem_product.mpr ⟨(mem_product.mp hw).2, (mem_product.mp hw).1⟩, hlt⟩, rfl⟩
  change _ ≤ (S.card : ℝ)
  rw [hcard, Nat.cast_sum]
  simp_rw [Nat.cast_choose_two]
  convert finite_bucket_pair_lower_bound s hL bucket hb using 1
  apply sum_congr rfl
  intro j _
  ring

/-- Capacity of the positive integral Fermat wedge with real coordinate at most R. -/
noncomputable def wedgeCapacity (R : ℝ) : ℕ :=
  ∑ n ∈ Icc 1 ⌊R⌋₊, Nat.sqrt (2 * n)

private noncomputable def wedgePoints (R : ℝ) : Finset (ℕ × ℕ) :=
  (Icc 1 ⌊R⌋₊).biUnion fun n ↦ (Icc 1 (Nat.sqrt (2 * n))).image fun t ↦ (n, t)

private lemma wedgePoints_card (R : ℝ) : (wedgePoints R).card ≤ wedgeCapacity R := by
  classical
  unfold wedgePoints wedgeCapacity
  refine card_biUnion_le.trans (sum_le_sum fun n _ ↦ ?_)
  exact card_image_le.trans (by simp)

private lemma mem_wedgePoints {R : ℝ} {n t : ℕ} (hR : 0 ≤ R) (hn : 0 < n)
    (hnR : (n : ℝ) ≤ R) (ht : t ∈ FermatSlice n) : (n, t) ∈ wedgePoints R := by
  apply mem_biUnion.mpr
  refine ⟨n, mem_Icc.mpr ⟨hn, (Nat.le_floor_iff hR).mpr hnR⟩, ?_⟩
  exact mem_image.mpr ⟨t, (mem_filter.mp ht).1, rfl⟩

private lemma finite_engine_of_close_pairs {P : Finset ℕ} (F : GaussianSplitFamily P)
    (units : Finset ℕ → GaussianIntˣ) {m L : ℕ} {X U : ℝ} (hX : 1 ≤ X) (hU : X ≤ U)
    (S : Finset (Finset ℕ × Finset ℕ))
    (hsubsets : ∀ a ∈ S, a.1 ⊆ P ∧ a.2 ⊆ P ∧ a.1.card = m ∧ a.2.card = m)
    (hsize : (Nat.choose P.card m : ℝ) ^ 2 / (2 * L) - (Nat.choose P.card m : ℝ) / 2 ≤
      (S.card : ℝ))
    (hpoints : ∀ a ∈ S, let w := conjugateDifference F (units a.1) (units a.2) a.1 a.2
      let r := m - (a.1 ∩ a.2).card
      let n := w.re.toNat
      let t := w.im.toNat
      0 < r ∧ 0 < w.re ∧ 0 < w.im ∧ X ^ r / 2 < (n : ℝ) ∧ (n : ℝ) ≤ U ^ r ∧
        t ∈ FermatSlice n ∧ (n ^ 2 + t ^ 2).primeFactors ⊆ P)
    {E : ℝ} (hE : E = (Nat.choose P.card m : ℝ) ^ 2 / (2 * L) -
      (Nat.choose P.card m : ℝ) / 2 -
      ∑ r ∈ Icc 1 (m - 1), ((Nat.choose (P.card - 2 * r) (m - r) * wedgeCapacity (U ^ r) : ℕ) : ℝ))
    (hexcess : U ^ m * P.card < E) :
    ∃ n : ℕ, X ^ m / 2 < (n : ℝ) ∧ (n : ℝ) ≤ U ^ m ∧
      ⌈E / U ^ m⌉₊ - P.card ≤ relationNullity n ∧ HasRelation n (FermatSlice n) := by
  classical
  let r (a : Finset ℕ × Finset ℕ) := m - (a.1 ∩ a.2).card
  let w (a : Finset ℕ × Finset ℕ) := conjugateDifference F (units a.1) (units a.2) a.1 a.2
  let point (a : Finset ℕ × Finset ℕ) : ℕ × ℕ := ((w a).re.toNat, (w a).im.toNat)
  have hU₀ : 0 < U := by linarith
  let top := S.filter fun a ↦ r a = m
  let small := S.filter fun a ↦ r a ≠ m
  have heq_point {a b : Finset ℕ × Finset ℕ} (ha : a ∈ S) (hb : b ∈ S)
      (heq : point a = point b) : w a = w b := by
    obtain ⟨_, ha₁, ha₂, _, _, _, _⟩ := hpoints a ha
    obtain ⟨_, hb₁, hb₂, _, _, _, _⟩ := hpoints b hb
    change 0 < (w a).re at ha₁
    change 0 < (w a).im at ha₂
    change 0 < (w b).re at hb₁
    change 0 < (w b).im at hb₂
    have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    exact Zsqrtd.ext (by change (w a).re.toNat = (w b).re.toNat at h₁; omega)
      (by change (w a).im.toNat = (w b).im.toNat at h₂; omega)
  have hfiber {R : ℕ} {T : Finset (Finset ℕ × Finset ℕ)} (hT : T ⊆ S)
      (hR : ∀ a ∈ T, r a = R) (u : ℕ × ℕ) :
      (T.filter fun a ↦ point a = u).card ≤ Nat.choose (P.card - 2 * R) (m - R) := by
    let V := T.filter fun a ↦ point a = u
    by_cases hV : V.Nonempty
    · obtain ⟨a, ha⟩ := hV
      apply gaussian_conjugate_difference_fiber_bound F units V (w a)
      intro b hb
      obtain ⟨hbt, hbp⟩ := mem_filter.mp hb
      obtain ⟨hat, hap⟩ := mem_filter.mp ha
      obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hsubsets b (hT hbt)
      exact ⟨hb₁, hb₂, hb₃, hb₄, hR b hbt,
        heq_point (hT hbt) (hT hat) (hbp.trans hap.symm)⟩
    · change V.card ≤ _
      rw [show V = ∅ from not_nonempty_iff_eq_empty.mp hV]
      exact Nat.zero_le _
  have hsmall : small.card ≤
      ∑ R ∈ Icc 1 (m - 1), Nat.choose (P.card - 2 * R) (m - R) * wedgeCapacity (U ^ R) := by
    have hr a (ha : a ∈ small) : r a ∈ Icc 1 (m - 1) := by
      obtain ⟨has, ham⟩ := mem_filter.mp ha
      have h := (hpoints a has).1
      have hle : r a ≤ m := Nat.sub_le _ _
      exact mem_Icc.mpr ⟨h, by omega⟩
    rw [card_eq_sum_card_fiberwise hr]
    apply sum_le_sum
    intro R _
    let T := small.filter fun a ↦ r a = R
    have hTs : T ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
    have hTR a (ha : a ∈ T) : r a = R := (mem_filter.mp ha).2
    have hmap a (ha : a ∈ T) : point a ∈ wedgePoints (U ^ R) := by
      obtain ⟨_, hn, _, _, hnU, ht, _⟩ := hpoints a (hTs ha)
      change 0 < (w a).re at hn
      rw [← hTR a ha]
      exact mem_wedgePoints (by positivity) (by omega) hnU ht
    change T.card ≤ _
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _ ∈ wedgePoints (U ^ R), Nat.choose (P.card - 2 * R) (m - R) :=
        sum_le_sum fun u _ ↦ hfiber hTs hTR u
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (wedgePoints_card _)
  have htop : (top.image point).card = top.card := by
    apply card_image_of_injOn
    intro a ha b hb heq
    have hmem {z : Finset ℕ × Finset ℕ} (hz : z ∈ top) (hp : point z = point a) :
        z ∈ top.filter fun y ↦ point y = point a := mem_filter.mpr ⟨hz, hp⟩
    have h := hfiber (R := m) (T := top) (filter_subset _ _)
      (fun z hz ↦ (mem_filter.mp hz).2) (point a)
    have hchoose : Nat.choose (P.card - 2 * m) (m - m) = 1 := by simp
    rw [hchoose] at h
    exact (card_le_one.mp h) a (hmem ha rfl) b (hmem hb heq.symm)
  have hsplit : top.card + small.card = S.card := card_filter_add_card_filter_not _
  have htopE : E ≤ ((top.image point).card : ℝ) := by
    rw [htop, hE]
    have hsmall' : (small.card : ℝ) ≤
        ∑ R ∈ Icc 1 (m - 1), ((Nat.choose (P.card - 2 * R) (m - R) *
          wedgeCapacity (U ^ R) : ℕ) : ℝ) := by exact_mod_cast hsmall
    have hsplit' : (top.card : ℝ) + (small.card : ℝ) = S.card := by exact_mod_cast hsplit
    linarith
  apply fermat_slice_pigeonhole_of_distinct_outputs (by positivity : 0 < U ^ m)
    (S := top.image point) ?_ htopE hexcess
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
  obtain ⟨has, har⟩ := mem_filter.mp ha
  obtain ⟨_, hn, _, hlt, hle, ht, hp⟩ := hpoints a has
  change 0 < (w a).re at hn
  change r a = m at har
  change X ^ r a / 2 < (↑(point a).1 : ℝ) at hlt
  change (↑(point a).1 : ℝ) ≤ U ^ r a at hle
  rw [har] at hlt hle
  exact ⟨hlt, hle, by change 0 < (w a).re.toNat; omega, ht, hp⟩

private noncomputable def splitFamilyOfPrimes (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) : GaussianSplitFamily P := by
  classical
  have hex (p : ℕ) (hp : p ∈ P) := gaussian_prime_of_one_mod_four (hP p hp).1 (hP p hp).2
  let factor (p : ℕ) : GaussianInt := if hp : p ∈ P then (hex p hp).choose else 1
  refine ⟨factor, fun p hp ↦ (hP p hp).1, ?_, ?_⟩
  · intro p hp
    simpa [factor, hp] using (hex p hp).choose_spec.2.2.1
  · intro p hp
    simpa [factor, hp] using (hex p hp).choose_spec.2.2.2.2.2

private lemma split_product_ne_zero {P A : Finset ℕ} (F : GaussianSplitFamily P)
    (hA : A ⊆ P) : (∏ p ∈ A, F.factor p) ≠ 0 :=
  prod_ne_zero_iff.mpr fun p hp ↦ (gaussian_prime_of_norm
    (F.rationalPrime p (hA hp)) (F.norm_eq p (hA hp))).ne_zero

private lemma positive_residual_size {A B : Finset ℕ} (hc : A.card = B.card)
    (hne : A ≠ B) : 0 < A.card - (A ∩ B).card := by
  by_contra! h
  have h₁ : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by omega)
  have h₂ : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (h₁.symm.trans h₂)

private lemma residual_prime_support {P A B : Finset ℕ} (F : GaussianSplitFamily P)
    (u v : GaussianIntˣ) (hA : A ⊆ P) (hB : B ⊆ P) :
    Squarefree (gaussianNorm (conjugateDifference F u v A B)) ∧
      (gaussianNorm (conjugateDifference F u v A B)).primeFactors ⊆ P := by
  let D := (A \ B) ∪ (B \ A)
  have hD : D ⊆ P := union_subset
    (fun _ hx ↦ hA (mem_sdiff.mp hx).1) (fun _ hx ↦ hB (mem_sdiff.mp hx).1)
  have hh : (∏ p ∈ D, p).primeFactors = D :=
    Nat.primeFactors_prod fun p hp ↦ F.rationalPrime p (hD hp)
  rw [gaussian_conjugate_difference_norm F u v hA hB]
  change Squarefree (∏ p ∈ D, p) ∧ (∏ p ∈ D, p).primeFactors ⊆ P
  exact ⟨by simpa only [hh] using Nat.squarefree_prod_primeFactors (∏ p ∈ D, p), by rwa [hh]⟩

/-- Pair-count excess after subtracting the maximum contribution from overlapping inputs. -/
noncomputable def conjugateExcess (P : Finset ℕ) (m L : ℕ) (U : ℝ) : ℝ :=
  (Nat.choose P.card m : ℝ) ^ 2 / (2 * L) - (Nat.choose P.card m : ℝ) / 2 -
    ∑ r ∈ Icc 1 (m - 1), ((Nat.choose (P.card - 2 * r) (m - r) * wedgeCapacity (U ^ r) : ℕ) : ℝ)

/-- The finite Gaussian conjugate-difference engine, with the discrete wedge capacity. -/
theorem fermat_slice_conjugate_difference_pigeonhole {X U : ℝ} (hX : 1 ≤ X) (hU : X ≤ U)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ U)
    (m L : ℕ) (hL : 3 * Real.sqrt (U ^ m) ≤ L)
    (hexcess : U ^ m * P.card < conjugateExcess P m L U) :
    ∃ n : ℕ, X ^ m / 2 < (n : ℝ) ∧ (n : ℝ) ≤ U ^ m ∧
      ⌈conjugateExcess P m L U / U ^ m⌉₊ - P.card ≤ relationNullity n ∧
      HasRelation n (FermatSlice n) := by
  classical
  have hU₁ : 1 ≤ U := hX.trans hU
  have hU₀ : 0 < U := by linarith
  have hL₀ : 0 < L := by
    have hs := Real.sqrt_pos.mpr (pow_pos hU₀ m)
    have h : (0 : ℝ) < L := by linarith
    exact_mod_cast h
  let F := splitFamilyOfPrimes P fun p hp ↦ ⟨(hP p hp).1, (hP p hp).2.1⟩
  let sets := P.powersetCard m
  have hu_exists (A : Finset ℕ) (hA : A ⊆ P) :
      ∃ u : GaussianIntˣ, 0 < ((u : GaussianInt) * ∏ p ∈ A, F.factor p).re ∧
        0 ≤ ((u : GaussianInt) * ∏ p ∈ A, F.factor p).im :=
    gaussian_first_quadrant (split_product_ne_zero F hA)
  let units (A : Finset ℕ) : GaussianIntˣ :=
    if hA : A ⊆ P then (hu_exists A hA).choose else 1
  let z (A : Finset ℕ) : GaussianInt := (units A : GaussianInt) * ∏ p ∈ A, F.factor p
  let angle (A : Finset ℕ) : ℝ := (z A : ℂ).arg
  have harg (A : Finset ℕ) (hA : A ⊆ P) : angle A ∈ Set.Ico 0 (Real.pi / 2) := by
    have h := (hu_exists A hA).choose_spec
    exact normalized_arg (by simpa only [z, units, dite_eq_left hA] using h.1)
      (by simpa only [z, units, dite_eq_left hA] using h.2)
  have hz₀ (A : Finset ℕ) (hA : A ⊆ P) : z A ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (split_product_ne_zero F hA)
  have hdiff (A B : Finset ℕ) (hA : A ⊆ P) (hB : B ⊆ P) :
      (conjugateDifference F (units A) (units B) A B : ℂ).arg = angle A - angle B :=
    gaussian_conjugate_difference_arg F _ _ hA rfl rfl (hz₀ A hA) (hz₀ B hB)
      (harg A hA) (harg B hB)
  have hrad (A B : Finset ℕ) (hA : A ⊆ P) (hB : B ⊆ P) (hc : A.card = B.card)
      (hr : 0 < A.card - (A ∩ B).card) :=
    gaussian_conjugate_difference_radius F (units A) (units B) hX hU
      (fun p hp ↦ (hP p hp).2.2) hA hB hc hr
  have hinj : Function.Injective (fun A : sets ↦ angle A) := by
    intro A B heq
    apply Subtype.ext
    change angle A = angle B at heq
    by_contra hne
    obtain ⟨hA, ha⟩ := mem_powersetCard.mp A.prop
    obtain ⟨hB, hb⟩ := mem_powersetCard.mp B.prop
    have hc := ha.trans hb.symm
    let w := conjugateDifference F (units A) (units B) A B
    have hr := positive_residual_size hc hne
    have hrad' : X ^ ((A : Finset ℕ).card - ((A : Finset ℕ) ∩ (B : Finset ℕ)).card) < ‖(w : ℂ)‖ :=
      (hrad _ _ hA hB hc hr).1
    have hrad₁ : 1 < ‖(w : ℂ)‖ := (one_le_pow₀ hX).trans_lt hrad'
    have hnorm₁ : gaussianNorm w ≠ 1 := by
      intro h
      have hh := gaussian_norm_complex w
      rw [h, Nat.cast_one] at hh
      nlinarith
    have hθ : (w : ℂ).arg = 0 := by
      rw [hdiff _ _ hA hB, heq, sub_self]
    have hi := Complex.norm_mul_sin_arg (w : ℂ)
    rw [hθ, Real.sin_zero, mul_zero, ← GaussianInt.intCast_im] at hi
    have hsq := (residual_prime_support F (units A) (units B) hA hB).1
    exact (gaussian_squarefree_coordinate rfl hsq hnorm₁) (by exact_mod_cast hi.symm)
  let bucket (A : Finset ℕ) : ℕ := ⌊angle A * (2 * L) / Real.pi⌋₊
  have hb (A : sets) : bucket A < L := by
    have hA := harg A (mem_powersetCard.mp A.prop).1
    have h₀ : 0 ≤ angle A := hA.1
    have h₁ : angle A < Real.pi / 2 := hA.2
    apply (Nat.floor_lt (by positivity)).mpr
    apply (div_lt_iff₀ Real.pi_pos).mpr
    have h := mul_lt_mul_of_pos_right h₁ (show (0 : ℝ) < L by exact_mod_cast hL₀)
    linarith
  let ord : LinearOrder sets := LinearOrder.lift' (fun A : sets ↦ angle A) hinj
  let C := ((univ : Finset sets) ×ˢ (univ : Finset sets)).filter fun a ↦
    angle a.2 < angle a.1 ∧ bucket a.1 = bucket a.2
  let emb : sets × sets ↪ Finset ℕ × Finset ℕ :=
    ⟨fun a ↦ (a.1, a.2), fun a b h ↦
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩
  let S := C.map emb
  have hsize := @ordered_sector_pairs_count sets ord univ L hL₀
    (fun A ↦ bucket A) (fun A _ ↦ hb A)
  rw [card_univ, Fintype.card_coe, card_powersetCard] at hsize
  refine finite_engine_of_close_pairs F units hX hU S ?_ ?_ ?_ rfl hexcess
  · intro a ha
    obtain ⟨b, _, rfl⟩ := mem_map.mp ha
    obtain ⟨hA, ha⟩ := mem_powersetCard.mp b.1.prop
    obtain ⟨hB, hb⟩ := mem_powersetCard.mp b.2.prop
    exact ⟨hA, hB, ha, hb⟩
  · rw [card_map]
    convert hsize using 3
  · intro a ha
    obtain ⟨b, hbC, rfl⟩ := mem_map.mp ha
    obtain ⟨hA, ha⟩ := mem_powersetCard.mp b.1.prop
    obtain ⟨hB, hb⟩ := mem_powersetCard.mp b.2.prop
    obtain ⟨_, hlt, hbucket⟩ := mem_filter.mp hbC
    have hne : (b.1 : Finset ℕ) ≠ (b.2 : Finset ℕ) := by
      intro hh
      rw [hh] at hlt
      exact (lt_irrefl _) hlt
    let A : Finset ℕ := b.1
    let B : Finset ℕ := b.2
    let r := m - (A ∩ B).card
    let w := conjugateDifference F (units A) (units B) A B
    have hr : 0 < r := by
      change 0 < m - (A ∩ B).card
      rw [← ha]
      exact positive_residual_size (ha.trans hb.symm) hne
    have hrm : r ≤ m := Nat.sub_le _ _
    have hwa : (w : ℂ).arg = angle A - angle B := hdiff A B hA hB
    have hwa₀ : 0 < (w : ℂ).arg := by rw [hwa]; exact sub_pos.mpr hlt
    have hwa₁ : (w : ℂ).arg < Real.pi / 2 := by
      rw [hwa]
      linarith [(harg A hA).2, (harg B hB).1]
    have hwaL : (w : ℂ).arg < Real.pi / (2 * L) := by
      have hh := same_angular_sector_difference hL₀ (harg A hA).1 (harg B hB).1 hbucket
      rwa [abs_of_pos (sub_pos.mpr hlt), ← hwa] at hh
    have hR : X ^ r < ‖(w : ℂ)‖ ∧ ‖(w : ℂ)‖ ≤ U ^ r := by
      have ha' : A.card = m := ha
      have h := hrad A B hA hB (ha.trans hb.symm) (by simpa only [ha', r] using hr)
      rw [ha'] at h
      exact h
    have hw₀ : w ≠ 0 := by
      intro he
      simp only [he, GaussianInt.toComplex_zero, norm_zero] at hR
      exact (not_lt_of_ge (pow_nonneg (by linarith : 0 ≤ X) _)) hR.1
    obtain ⟨hwre, hwim⟩ := gaussian_coords_of_arg hw₀ ⟨hwa₀, hwa₁⟩
    let n := w.re.toNat
    let t := w.im.toNat
    have hew : sliceGaussian n t = w :=
      Zsqrtd.ext (Int.toNat_of_nonneg hwre.le) (Int.toNat_of_nonneg hwim.le)
    have hN : gaussianNorm w = n ^ 2 + t ^ 2 := by
      rw [← hew, gaussianNorm, sliceGaussian_norm, Int.natAbs_natCast]
    obtain ⟨hsq, hp⟩ := residual_prime_support F (units A) (units B) hA hB
    change Squarefree (gaussianNorm w) at hsq
    change (gaussianNorm w).primeFactors ⊆ P at hp
    rw [hN] at hsq hp
    have hL' := (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ hU₁ hrm)) (by norm_num : (0 : ℝ) ≤ 3)).trans hL
    have hgeo := gaussian_angular_difference_in_slice (n := n) (t := t) (L := L)
      (R := U ^ r) (one_le_pow₀ hU₁) hL' (by dsimp [t]; omega)
      (by rw [hew]; exact hR.2) (by rw [hew]; exact hwaL) hsq
    obtain ⟨ht, hn, hnU, _⟩ := hgeo
    rw [hew] at hn
    have hn' : X ^ r / 2 < (n : ℝ) := by linarith [hR.1]
    exact ⟨hr, hwre, hwim, hn', hnU, ht, hp⟩

/-- No slice has a relation supported on at most two odd primes. -/
theorem fermat_slice_no_relation_le_two_odd_primes {n : ℕ} (hn : 1 ≤ n) {T P : Finset ℕ}
    (hT : T ⊆ FermatSlice n) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hcard : P.card ≤ 2)
    (hsupp : ∀ t ∈ T, (n ^ 2 + t ^ 2).primeFactors ⊆ insert 2 P) :
    ¬ HasRelation n T := by
  intro hrel
  have hcut := fermat_slice_small_support_bound hn hT hP hcard hsupp hrel
  have hn' := (fermat_slice_small_support_numeric_cutoffs hn hcut).2.1 rfl
  obtain ⟨e, hs, ⟨t, ht, he⟩, hprod⟩ := hrel
  apply fermat_slice_independent_le_15 hn hn'
  refine ⟨e, fun t ht ↦ hs t (fun h ↦ ht (hT h)), ⟨t, hT ht, he⟩, ?_⟩
  rw [← prod_subset hT (fun t _ ht ↦ by rw [hs t ht, zpow_zero])]
  exact hprod

/-- Rational primes congruent to one modulo four in a bounded real window. -/
noncomputable def splitPrimesIn (X U : ℝ) : Finset ℕ :=
  (Icc 1 ⌊U⌋₊).filter fun p ↦ p.Prime ∧ p % 4 = 1 ∧ X < (p : ℝ)

private lemma wedgeCapacity_le {R : ℝ} (hR : 0 ≤ R) :
    (wedgeCapacity R : ℝ) ≤ R * Real.sqrt (2 * R) := by
  unfold wedgeCapacity
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Icc 1 ⌊R⌋₊, Real.sqrt (2 * R) := by
      apply sum_le_sum
      intro n hn
      have hnR : (n : ℝ) ≤ R := (Nat.le_floor_iff hR).mp (mem_Icc.mp hn).2
      have hn' : (((2 * n).sqrt : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
        exact_mod_cast Nat.sqrt_le' (2 * n)
      exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      simp only [Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hR) (Real.sqrt_nonneg _)

private lemma sqrt_cubic_increment (n : ℕ) :
    Real.sqrt n ≤ (2 / 3 : ℝ) * (Real.sqrt ((n : ℝ) + 1) ^ 3 - Real.sqrt n ^ 3) := by
  let a := Real.sqrt n
  let b := Real.sqrt ((n : ℝ) + 1)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have ha₂ : a ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hb₂ : b ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hdiff : b ^ 2 - a ^ 2 = 1 := by linarith
  have h := mul_nonneg (sq_nonneg (b - a)) (show 0 ≤ 2 * b + a by positivity)
  have he := congrArg (fun x : ℝ ↦ 3 * a * x) hdiff
  change a ≤ (2 / 3 : ℝ) * (b ^ 3 - a ^ 3)
  nlinarith only [h, he]

private lemma sum_sqrt_le_cubic (k : ℕ) :
    ∑ n ∈ Icc 1 k, Real.sqrt n ≤ (2 / 3 : ℝ) * Real.sqrt k ^ 3 + Real.sqrt k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
    have hi := sqrt_cubic_increment k
    push_cast
    linarith only [ih, hi]

/-- The discrete wedge loss is at most the integral upper bound. -/
theorem wedgeCapacity_le_integral {R : ℝ} (hR : 0 ≤ R) :
    (wedgeCapacity R : ℝ) ≤ (2 * Real.sqrt 2 / 3) * Real.sqrt R ^ 3 + Real.sqrt (2 * R) := by
  let k := ⌊R⌋₊
  have hk : (k : ℝ) ≤ R := Nat.floor_le hR
  have hs := Real.sqrt_le_sqrt hk
  unfold wedgeCapacity
  rw [Nat.cast_sum]
  change ∑ n ∈ Icc 1 k, ((2 * n).sqrt : ℝ) ≤ _
  calc
    _ ≤ ∑ n ∈ Icc 1 k, Real.sqrt 2 * Real.sqrt n := by
      apply sum_le_sum
      intro n _
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.sqrt_le' (2 * n)
    _ = Real.sqrt 2 * ∑ n ∈ Icc 1 k, Real.sqrt n := (mul_sum ..).symm
    _ ≤ Real.sqrt 2 * ((2 / 3 : ℝ) * Real.sqrt k ^ 3 + Real.sqrt k) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_le_cubic k) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * ((2 / 3 : ℝ) * Real.sqrt R ^ 3 + Real.sqrt R) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma choose_three_lower {Q : ℕ} (hQ : 4 ≤ Q) :
    (Q : ℝ) ^ 3 / 24 ≤ (Q.choose 3 : ℝ) := by
  have he := Nat.descFactorial_eq_factorial_mul_choose Q 3
  norm_num [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at he
  have hr : (Q : ℝ) * (Q - 1) * (Q - 2) = 6 * (Q.choose 3 : ℝ) := by
    have h₁ : (↑(Q - 1) : ℝ) = (Q : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ Q by omega)
    have h₂ : (↑(Q - 2) : ℝ) = (Q : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (show 2 ≤ Q by omega)
    have he' : (↑(Q - 2) : ℝ) * (↑(Q - 1) * (Q : ℝ)) = 6 * (Q.choose 3 : ℝ) := by
      exact_mod_cast he
    rw [h₁, h₂] at he'
    linarith
  have hq : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hm : (Q : ℝ) / 2 * ((Q : ℝ) / 2) ≤ ((Q : ℝ) - 1) * ((Q : ℝ) - 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ Q by positivity)
  nlinarith only [this, hr]

private lemma cubic_excess_loss {U : ℝ} (hU : 1 ≤ U) {P : Finset ℕ}
    (hQ : (P.card : ℝ) ≤ U) (L : ℕ) :
    (P.card.choose 3 : ℝ) ^ 2 / (2 * L) - 6 * U ^ 4 ≤
      conjugateExcess P 3 L U - U ^ 3 * P.card := by
  have hu₀ : 0 ≤ U := by linarith
  have h₁ : Real.sqrt (2 * U) ≤ 2 * U := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith, by nlinarith⟩
  have h₂ : Real.sqrt (2 * U ^ 2) ≤ 2 * U := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by linarith, by nlinarith⟩
  have hw₁ : (wedgeCapacity U : ℝ) ≤ 2 * U ^ 2 := by
    calc
      _ ≤ U * Real.sqrt (2 * U) := wedgeCapacity_le hu₀
      _ ≤ U * (2 * U) := mul_le_mul_of_nonneg_left h₁ hu₀
      _ = _ := by ring
  have hw₂ : (wedgeCapacity (U ^ 2) : ℝ) ≤ 2 * U ^ 3 := by
    calc
      _ ≤ U ^ 2 * Real.sqrt (2 * U ^ 2) := wedgeCapacity_le (sq_nonneg _)
      _ ≤ U ^ 2 * (2 * U) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = _ := by ring
  have hc (i k : ℕ) : ((P.card - i).choose k : ℝ) ≤ U ^ k := by
    have hd : ((P.card - i : ℕ) : ℝ) ≤ U :=
      (by exact_mod_cast Nat.sub_le P.card i : ((P.card - i : ℕ) : ℝ) ≤ P.card).trans hQ
    exact (by exact_mod_cast Nat.choose_le_pow (P.card - i) k :
      ((P.card - i).choose k : ℝ) ≤ ((P.card - i : ℕ) : ℝ) ^ k).trans (by gcongr)
  have hm : (P.card.choose 3 : ℝ) ≤ U ^ 4 := by
    have h := hc 0 3
    simp only [Nat.sub_zero] at h
    exact h.trans (pow_le_pow_right₀ hU (by decide))
  have hl₁ : ((P.card - 2).choose 2 : ℝ) * (wedgeCapacity U : ℝ) ≤ 2 * U ^ 4 := by
    calc
      _ ≤ U ^ 2 * (2 * U ^ 2) := mul_le_mul (hc 2 2) hw₁ (by positivity) (by positivity)
      _ = _ := by ring
  have hl₂ : ((P.card - 4).choose 1 : ℝ) * (wedgeCapacity (U ^ 2) : ℝ) ≤ 2 * U ^ 4 := by
    calc
      _ ≤ U ^ 1 * (2 * U ^ 3) := mul_le_mul (hc 4 1) hw₂ (by positivity) (by positivity)
      _ = _ := by ring
  have hp : U ^ 3 * P.card ≤ U ^ 4 := by
    calc
      _ ≤ U ^ 3 * U := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring
  have hI : Icc 1 (3 - 1 : ℕ) = {1, 2} := by decide
  unfold conjugateExcess
  rw [hI, sum_pair (by decide : (1 : ℕ) ≠ 2)]
  norm_num only [Nat.reduceMul, Nat.reduceSub, pow_one, Nat.cast_mul]
  nlinarith only [hm, hl₁, hl₂, hp, show 0 ≤ U ^ 4 by positivity]

open Filter Topology in
/-- An eventual supply of split primes yields polynomially many independent rational relations. -/
theorem fermat_slice_giant_collapse_of_prime_supply
    (hsupply : ∃ c : ℝ, 1 < c ∧ ∀ᶠ X : ℝ in atTop,
      X / Real.log (c * X) ≤ ((splitPrimesIn X (c * X)).card : ℝ)) :
    ∃ c : ℝ, 1 < c ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ X : ℝ in atTop,
      ∃ n : ℕ, X ^ 3 / 2 < (n : ℝ) ∧ (n : ℝ) ≤ (c * X) ^ 3 ∧
        c₀ * Real.sqrt n / Real.log n ^ 6 ≤ (relationNullity n : ℝ) ∧
        HasRelation n (FermatSlice n) := by
  obtain ⟨c, hc, hcount⟩ := hsupply
  have hc₀ : 0 < c := by linarith
  let K := 9216 * c ^ 6
  have hK : 0 < K := by positivity
  have hscale : Tendsto (fun X : ℝ ↦ c * X) atTop atTop :=
    tendsto_const_mul_atTop_of_pos hc₀ |>.mpr tendsto_id
  have hlog : Tendsto (fun U : ℝ ↦ Real.log U / U) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := 1) (by norm_num)).tendsto_div_nhds_zero
  have hpowlog : Tendsto (fun U : ℝ ↦ Real.log U ^ (6 : ℕ) / Real.sqrt U) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) ((6 : ℕ) : ℝ)
        (by norm_num)).tendsto_div_nhds_zero
  refine ⟨c, hc, 1 / K, by positivity, ?_⟩
  filter_upwards [hcount, eventually_ge_atTop (2 * c),
    (hlog.comp hscale).eventually_lt_const (show 0 < 1 / (4 * c) by positivity),
    (hpowlog.comp hscale).eventually_lt_const (show 0 < 1 / (6 * K) by positivity)] with
    X hQ hX hlogX hrX
  let U := c * X
  let P := splitPrimesIn X U
  let Q : ℝ := P.card
  let M : ℝ := P.card.choose 3
  let L := ⌈3 * Real.sqrt (U ^ 3)⌉₊
  let E := conjugateExcess P 3 L U
  let d := Real.log U
  let s := Real.sqrt U
  let F := U ^ 4 * s / (K * d ^ 6)
  have hX₁ : 1 ≤ X := by linarith
  have hXU : X ≤ U := le_mul_of_one_le_left (by linarith) hc.le
  have hU₁ : 1 < U := by linarith
  have hU₀ : 0 < U := by linarith
  have hd : 0 < d := Real.log_pos hU₁
  have hs : 0 < s := Real.sqrt_pos.mpr hU₀
  have hF : 0 < F := by positivity
  have hQU : Q ≤ U := by
    have hsub : P ⊆ Icc 1 ⌊U⌋₊ := filter_subset _ _
    have hle : P.card ≤ ⌊U⌋₊ := by simpa using card_le_card hsub
    exact (by change (P.card : ℝ) ≤ _; exact_mod_cast hle : Q ≤ ⌊U⌋₊).trans (Nat.floor_le hU₀.le)
  change X / d ≤ Q at hQ
  change d / U < 1 / (4 * c) at hlogX
  change d ^ 6 / s < 1 / (6 * K) at hrX
  have hQ₄ : (4 : ℝ) ≤ Q := by
    have h := (div_lt_div_iff₀ hU₀ (by positivity : 0 < 4 * c)).mp hlogX
    have hx : 4 * d ≤ X := by dsimp [U] at h; nlinarith
    exact ((le_div_iff₀ hd).mpr hx).trans hQ
  have hF₆ : 6 * U ^ 4 ≤ F := by
    have h := (div_lt_div_iff₀ hs (by positivity : 0 < 6 * K)).mp hrX
    apply (le_div_iff₀ (by positivity : 0 < K * d ^ 6)).mpr
    have he := mul_le_mul_of_nonneg_left h.le (show 0 ≤ U ^ 4 by positivity)
    nlinarith only [he]
  have hsU : Real.sqrt (U ^ 3) = U * s := by
    rw [show U ^ 3 = U ^ 2 * U by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hU₀.le]
  have hL : 3 * Real.sqrt (U ^ 3) ≤ (L : ℝ) := Nat.le_ceil _
  have hL₀ : (0 : ℝ) < L := by
    rw [hsU] at hL
    positivity
  have hL₁ : (L : ℝ) ≤ 4 * (U * s) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.sqrt (U ^ 3) by positivity)
    change (L : ℝ) < 3 * Real.sqrt (U ^ 3) + 1 at h
    rw [hsU] at h
    have hs₁ : 1 ≤ s := (Real.le_sqrt (by norm_num) hU₀.le).mpr (by simpa using hU₁.le)
    nlinarith [mul_le_mul (le_refl U) hs₁ (by norm_num : (0 : ℝ) ≤ 1) hU₀.le]
  have hM : (X / d) ^ 3 / 24 ≤ M :=
    (div_le_div_of_nonneg_right (by gcongr) (by norm_num)).trans
      (choose_three_lower (by change (4 : ℝ) ≤ (P.card : ℝ) at hQ₄; exact_mod_cast hQ₄))
  have hmain : 2 * F ≤ M ^ 2 / (2 * L) := by
    calc
      2 * F = ((X / d) ^ 3 / 24) ^ 2 / (8 * (U * s)) := by
        dsimp only [F, K]
        have hs2 : s ^ 2 = U := Real.sq_sqrt hU₀.le
        field_simp
        rw [hs2]
        dsimp only [U]
        ring
      _ ≤ M ^ 2 / (2 * L) := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
        linarith
  have hE : F ≤ E - U ^ 3 * Q := by
    have h := cubic_excess_loss hU₁.le hQU L
    change M ^ 2 / (2 * L) - 6 * U ^ 4 ≤ E - U ^ 3 * Q at h
    linarith
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p % 4 = 1 ∧ X < (p : ℝ) ∧ (p : ℝ) ≤ U := by
    obtain ⟨hp', hpr, hp₄, hlt⟩ := mem_filter.mp hp
    exact ⟨hpr, hp₄, hlt, (Nat.le_floor_iff hU₀.le).mp (mem_Icc.mp hp').2⟩
  obtain ⟨n, hn₁, hn₂, hnrank, hnrel⟩ :=
    fermat_slice_conjugate_difference_pigeonhole hX₁ hXU P hP 3 L hL (by linarith)
  have hceil : P.card ≤ ⌈E / U ^ 3⌉₊ := by
    have hl := Nat.le_ceil (E / U ^ 3)
    have hh : Q ≤ E / U ^ 3 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h : (P.card : ℝ) ≤ (⌈E / U ^ 3⌉₊ : ℕ) := hh.trans hl
    exact_mod_cast h
  have hrank : F / U ^ 3 ≤ (relationNullity n : ℝ) := by
    have hN : E / U ^ 3 ≤ (relationNullity n : ℝ) + Q := by
      have hh : (↑(⌈E / U ^ 3⌉₊ - P.card) : ℝ) ≤ relationNullity n := by exact_mod_cast hnrank
      rw [Nat.cast_sub hceil] at hh
      linarith [Nat.le_ceil (E / U ^ 3)]
    have hh : F / U ^ 3 ≤ E / U ^ 3 - Q := by
      have he : E / U ^ 3 - Q = (E - Q * U ^ 3) / U ^ 3 := by field_simp
      rw [he, div_le_div_iff_of_pos_right (by positivity : 0 < U ^ 3)]
      linarith
    linarith
  have hnU : U ≤ (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (show 2 * c ≤ X by exact hX)
      (show 0 ≤ X by linarith)
    have h' := mul_le_mul_of_nonneg_right (show X ≤ X ^ 2 by nlinarith)
      (show 0 ≤ X by linarith)
    dsimp only [U]
    nlinarith
  have hlogn : d ≤ Real.log n := Real.log_le_log hU₀ hnU
  refine ⟨n, hn₁, hn₂, ?_, hnrel⟩
  calc
    _ ≤ (1 / K) * Real.sqrt (U ^ 3) / d ^ 6 := by
      apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
      gcongr
    _ = F / U ^ 3 := by
      rw [hsU]
      dsimp only [F]
      field_simp
    _ ≤ _ := hrank

end LegendreConjecture.FermatSliceDependence
