module

public import LegendreConjecture.MirrorLorentzianLayers
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-!
# Quadratic Jacobsthal ceilings

Rootless primes can cover an offset in a fixed square class only if they divide both
the square shift's root and the offset's multiplier. This gives a uniform product
ceiling and, by finite Chinese remaindering, an exact boundedness criterion.
-/

@[expose] public section

namespace LegendreConjecture.QuadraticJacobsthalTheory

open Finset MirrorLorentzianLayers
open scoped BigOperators

private theorem not_coprime_iff_prime_dvd {n P : ℕ} :
    ¬ Nat.Coprime n P ↔ ∃ p, p.Prime ∧ p ∣ P ∧ p ∣ n := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n.gcd P ≠ 1 from h)
    exact ⟨p, hp, hd.trans (Nat.gcd_dvd_right _ _), hd.trans (Nat.gcd_dvd_left _ _)⟩
  · rintro ⟨p, hp, hpP, hpn⟩ h
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hpn hpP)

private theorem prime_dvd_prod_iff_mem {F : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hF : ∀ q ∈ F, Nat.Prime q) :
    p ∣ ∏ q ∈ F, q ↔ p ∈ F := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ ↦ q)).mp hd
    have heq : p = q := ((Nat.dvd_prime (hF q hq)).mp hpq).resolve_left hp.ne_one
    exact heq ▸ hq
  · exact Finset.dvd_prod_of_mem _

/-- A cover of an interval also covers every shorter prefix. -/
theorem isQuadCovered_mono {P L M : ℕ} (h : IsQuadCovered P M) (hLM : L ≤ M) :
    IsQuadCovered P L := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun k hk ↦ ha k (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hLM⟩)⟩

/-- Prime powers have no effect on a quadratic cover. -/
theorem isQuadCovered_iff_rad {P L : ℕ} (hP : 1 ≤ P) :
    IsQuadCovered P L ↔ IsQuadCovered (UniqueFactorizationMonoid.radical P) L := by
  have h (n : ℕ) : ¬ Nat.Coprime n P ↔
      ¬ Nat.Coprime n (UniqueFactorizationMonoid.radical P) := by
    simp only [not_coprime_iff_prime_dvd, Nat.radical_eq_prod_primeFactors]
    exact exists_congr fun p ↦ and_congr_right fun hp ↦
      and_congr_left' ((prime_dvd_prod_iff_mem hp
        (fun _ hq ↦ (Nat.mem_primeFactors.mp hq).1)).trans
        ((Nat.mem_primeFactors_of_ne_zero (by omega : P ≠ 0)).trans
          (and_iff_right hp))).symm
  simp only [IsQuadCovered, h]

private theorem exists_coprime_add {P : ℕ} (hP : 1 ≤ P) (n : ℕ) :
    ∃ k ∈ Finset.Icc 1 P, Nat.Coprime (n + k) P := by
  let r := n % P
  have hr : r < P := Nat.mod_lt _ (by omega)
  let k := (P - r) % P + 1
  have hk : k ≤ P := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
  refine ⟨k, Finset.mem_Icc.mpr ⟨by simp [k], hk⟩, ?_⟩
  have hmod : n + k ≡ r + (P - r + 1) [MOD P] :=
    (Nat.mod_modEq _ _).symm.add ((Nat.mod_modEq _ _).add_right 1)
  have heq : r + (P - r + 1) = P + 1 := by omega
  rw [heq, Nat.modEq_modulus_add_iff] at hmod
  change (n + k).gcd P = 1
  rw [hmod.gcd_eq, Nat.gcd_one_left]

/-- Every length-\(P\) interval contains a term congruent to one modulo \(P\). -/
theorem not_isQuadCovered_self {P : ℕ} (hP : 1 ≤ P) : ¬ IsQuadCovered P P := by
  rintro ⟨a, ha⟩
  obtain ⟨k, hk, hcop⟩ := exists_coprime_add hP (a ^ 2)
  exact ha k hk hcop

private theorem exists_quad_failure {P : ℕ} (hP : 1 ≤ P) :
    ∃ L, ¬ IsQuadCovered P (L + 1) := by
  refine ⟨P - 1, ?_⟩
  rw [Nat.sub_add_cancel hP]
  exact not_isQuadCovered_self hP

/-- The largest quadratic covering length for a positive modulus. At zero the value is zero. -/
noncomputable def J_sq (P : ℕ) : ℕ := by
  classical
  exact if hP : 1 ≤ P then
    Nat.find (show ∃ L, ¬ IsQuadCovered P (L + 1) from
      ⟨P - 1, by rw [Nat.sub_add_cancel hP]; exact not_isQuadCovered_self hP⟩)
    else 0

/-- The maximum is itself covered. -/
theorem isQuadCovered_J_sq {P : ℕ} (hP : 1 ≤ P) : IsQuadCovered P (J_sq P) := by
  classical
  rw [J_sq, dite_eq_left hP]
  generalize he : Nat.find (exists_quad_failure hP) = m
  cases m with
  | zero => exact ⟨0, by simp⟩
  | succ m =>
    have hm : m < Nat.find (exists_quad_failure hP) := by omega
    exact not_not.mp (Nat.find_min (exists_quad_failure hP) hm)

/-- The next length after the maximum is impossible. -/
theorem not_isQuadCovered_J_sq_succ {P : ℕ} (hP : 1 ≤ P) :
    ¬ IsQuadCovered P (J_sq P + 1) := by
  classical
  rw [J_sq, dite_eq_left hP]
  exact Nat.find_spec (exists_quad_failure hP)

/-- Characterization of the covered lengths by the maximum. -/
theorem isQuadCovered_iff_le_J_sq {P L : ℕ} (hP : 1 ≤ P) :
    IsQuadCovered P L ↔ L ≤ J_sq P := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun h ↦ isQuadCovered_mono (isQuadCovered_J_sq hP) h⟩
  exact not_isQuadCovered_J_sq_succ hP (isQuadCovered_mono h hlt)

/-- A prime is rootless for `d` if `-d` has no root in its residue field. -/
def IsRootless (p d : ℕ) : Prop :=
  p.Prime ∧ ¬ ∃ r : ZMod p, r ^ 2 + (d : ZMod p) = 0

private theorem dvd_add_sq_iff_cast {p a k : ℕ} :
    p ∣ a ^ 2 + k ↔ (a : ZMod p) ^ 2 + (k : ZMod p) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

/-- A rootless prime divides the sum exactly when it divides both variables. -/
theorem rootless_dvd_add_mul_sq_iff {p d a t : ℕ} (hp : IsRootless p d) :
    p ∣ a ^ 2 + d * t ^ 2 ↔ p ∣ a ∧ p ∣ t := by
  let : Fact p.Prime := ⟨hp.1⟩
  rw [dvd_add_sq_iff_cast, ← ZMod.natCast_eq_zero_iff a, ← ZMod.natCast_eq_zero_iff t]
  push_cast
  constructor
  · intro hs
    by_cases ht : (t : ZMod p) = 0
    · have ha : (a : ZMod p) = 0 := by simpa [ht, pow_two] using hs
      exact ⟨ha, ht⟩
    · exfalso
      apply hp.2
      refine ⟨(a : ZMod p) / (t : ZMod p), ?_⟩
      rw [div_pow, ← eq_neg_iff_add_eq_zero, div_eq_iff (pow_ne_zero _ ht)]
      linear_combination hs
  · rintro ⟨ha, ht⟩
    simp [ha, ht]

/-- The filtered product yields an uncovered offset for every starting square. -/
theorem product_witness_uncovered {P d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (hFd : ∀ p ∈ F, ¬ p ∣ d)
    (hP : ∀ p, Nat.Prime p → p ∣ P → p ∈ F ∨ IsRootless p d) (a : ℕ) :
    ∃ t, 0 < t ∧ t ∣ (∏ p ∈ F, p) ∧ Nat.Coprime (a ^ 2 + d * t ^ 2) P := by
  let G := F.filter fun p ↦ ¬ p ∣ a
  let t := ∏ p ∈ G, p
  have hGF : G ⊆ F := Finset.filter_subset _ _
  refine ⟨t, Finset.prod_pos (fun p hp ↦ (hF p (hGF hp)).pos),
    Finset.prod_dvd_prod_of_subset G F id hGF, ?_⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpP hs
  have hpt : p ∣ t ↔ p ∈ G := prime_dvd_prod_iff_mem hp fun q hq ↦ hF q (hGF hq)
  by_cases hpF : p ∈ F
  · by_cases hpa : p ∣ a
    · have hm := (Nat.dvd_add_iff_right (dvd_pow hpa (by decide : 2 ≠ 0))).mpr hs
      have ht := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hm).resolve_left (hFd p hpF))
      exact (Finset.mem_filter.mp (hpt.mp ht)).2 hpa
    · have ht := hpt.mpr (Finset.mem_filter.mpr ⟨hpF, hpa⟩)
      have hd : p ∣ d * t ^ 2 := dvd_mul_of_dvd_right (dvd_pow ht (by decide : 2 ≠ 0)) d
      exact hpa (hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hd).mpr hs))
  · have hroot := (hP p hp hpP).resolve_left hpF
    exact hpF (hGF (hpt.mp ((rootless_dvd_add_mul_sq_iff hroot).mp hs).2))

/-- The universal ceiling uses the product of the finitely many exceptional primes. -/
theorem quad_jacobsthal_product_ceiling {P d : ℕ} (hP : 1 ≤ P) (hd : 1 ≤ d) (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (hFd : ∀ p ∈ F, ¬ p ∣ d)
    (hs : ∀ p, Nat.Prime p → p ∣ P → p ∈ F ∨ IsRootless p d) :
    J_sq P ≤ d * (∏ p ∈ F, p) ^ 2 - 1 := by
  by_contra! h
  obtain ⟨a, ha⟩ := isQuadCovered_J_sq hP
  obtain ⟨t, ht, htdvd, hcop⟩ := product_witness_uncovered F hF hFd hs a
  have htle := Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (hF p hp).pos) htdvd
  have hle := Nat.mul_le_mul_left d (Nat.pow_le_pow_left htle 2)
  exact ha _ (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), by omega⟩) hcop

/-- A positive modulus is supported on `S` when all its prime factors belong to `S`. -/
def SupportedOn (S : Set ℕ) (P : ℕ) : Prop :=
  1 ≤ P ∧ ∀ p, p.Prime → p ∣ P → p ∈ S

/-- Primes in `S` at which the offset `k` has a negative-square residue. -/
def QuadRootPrimes (S : Set ℕ) (k : ℕ) : Set ℕ :=
  {p | p ∈ S ∧ p.Prime ∧ ∃ r : ZMod p, r ^ 2 + (k : ZMod p) = 0}

private theorem mem_quadRootPrimes_of_dvd {S : Set ℕ} {p a k : ℕ}
    (hpS : p ∈ S) (hp : p.Prime) (hd : p ∣ a ^ 2 + k) :
    p ∈ QuadRootPrimes S k :=
  ⟨hpS, hp, (a : ZMod p), dvd_add_sq_iff_cast.mp hd⟩

private theorem exists_dvd_of_mem_quadRootPrimes {S : Set ℕ} {p k : ℕ}
    (hp : p ∈ QuadRootPrimes S k) : ∃ a : ℕ, p ∣ a ^ 2 + k := by
  obtain ⟨_, hp, r, hr⟩ := hp
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨r.val, dvd_add_sq_iff_cast.mpr (by rwa [ZMod.natCast_zmod_val])⟩

private theorem dvd_offset_of_modEq {p a b k : ℕ} (h : a ≡ b [MOD p])
    (hd : p ∣ b ^ 2 + k) : p ∣ a ^ 2 + k :=
  Nat.modEq_zero_iff_dvd.mp (((h.pow 2).add_right k).trans (Nat.modEq_zero_iff_dvd.mpr hd))

private theorem extend_root_cover {S : Set ℕ} (E : Finset ℕ)
    (hE : ∀ k ∈ E, (QuadRootPrimes S k).Infinite)
    (F : Finset ℕ) (a : ℕ) (hF : ∀ p ∈ F, p ∈ S ∧ p.Prime) :
    ∃ G : Finset ℕ, ∃ b : ℕ, F ⊆ G ∧ (∀ p ∈ G, p ∈ S ∧ p.Prime) ∧
      (∀ p ∈ F, b ≡ a [MOD p]) ∧ (∀ k ∈ E, ∃ p ∈ G, p ∣ b ^ 2 + k) := by
  classical
  induction E using Finset.induction_on generalizing F a with
  | empty => exact ⟨F, a, Subset.rfl, hF, fun _ _ ↦ Nat.ModEq.refl _, by simp⟩
  | insert k E hk ih =>
    obtain ⟨p, hp, hpF⟩ := (hE k (mem_insert_self _ _)).exists_notMem_finset F
    obtain ⟨r, hr⟩ := exists_dvd_of_mem_quadRootPrimes hp
    have hc : p.Coprime (∏ q ∈ F, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp.2.1 (hF q hq).2).2 (fun he ↦ hpF (he ▸ hq))
    obtain ⟨c, hcp, hcF⟩ := Nat.chineseRemainder hc r a
    have hF' : ∀ q ∈ insert p F, q ∈ S ∧ q.Prime := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hqF
      · exact ⟨hp.1, hp.2.1⟩
      · exact hF q hqF
    obtain ⟨G, b, hG, hGS, hb, hcover⟩ :=
      ih (fun j hj ↦ hE j (mem_insert_of_mem hj)) (insert p F) c hF'
    refine ⟨G, b, (subset_insert _ _).trans hG, hGS, fun q hq ↦
      (hb q (mem_insert_of_mem hq)).trans (hcF.of_dvd (dvd_prod_of_mem _ hq)), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hjE
    · have hp' : p ∈ insert p F := mem_insert_self _ _
      exact ⟨p, hG hp', dvd_offset_of_modEq ((hb p hp').trans hcp) hr⟩
    · exact hcover j hjE

/-- For a fixed length only the offsets with finite root support need a simultaneous assignment. -/
theorem quad_jacobsthal_simultaneous_test (S : Set ℕ) (L : ℕ) :
    (∃ P, SupportedOn S P ∧ IsQuadCovered P L) ↔
      ∃ a : ℕ, ∀ k ∈ Finset.Icc 1 L, (QuadRootPrimes S k).Finite →
        ∃ p ∈ QuadRootPrimes S k, p ∣ a ^ 2 + k := by
  classical
  constructor
  · rintro ⟨P, hP, a, ha⟩
    refine ⟨a, fun k hk _ ↦ ?_⟩
    obtain ⟨p, hp, hpP, hd⟩ := not_coprime_iff_prime_dvd.mp (ha k hk)
    exact ⟨p, mem_quadRootPrimes_of_dvd (hP.2 p hp hpP) hp hd, hd⟩
  · rintro ⟨a, ha⟩
    let E := Finset.Icc 1 L
    let roots := fun k ↦ if h : (QuadRootPrimes S k).Finite then h.toFinset else ∅
    let F := E.biUnion roots
    have hF : ∀ p ∈ F, p ∈ S ∧ p.Prime := by
      intro p hp
      obtain ⟨k, _, hpk⟩ := Finset.mem_biUnion.mp hp
      dsimp only [roots] at hpk
      split at hpk
      next h =>
        have hm := h.mem_toFinset.mp hpk
        exact ⟨hm.1, hm.2.1⟩
      next => simp at hpk
    let E' := E.filter fun k ↦ (QuadRootPrimes S k).Infinite
    obtain ⟨G, b, hFG, hG, hb, hc⟩ :=
      extend_root_cover E' (fun k hk ↦ (mem_filter.mp hk).2) F a hF
    refine ⟨∏ p ∈ G, p, ⟨Nat.succ_le_of_lt (Finset.prod_pos fun p hp ↦ (hG p hp).2.pos),
      fun p hp hpd ↦ (hG p ((prime_dvd_prod_iff_mem hp fun q hq ↦ (hG q hq).2).mp hpd)).1⟩,
      b, fun k hk ↦ not_coprime_iff_prime_dvd.mpr ?_⟩
    suffices ∃ p ∈ G, p ∣ b ^ 2 + k by
      obtain ⟨p, hp, hd⟩ := this
      exact ⟨p, (hG p hp).2, dvd_prod_of_mem _ hp, hd⟩
    by_cases hfin : (QuadRootPrimes S k).Finite
    · obtain ⟨p, hp, hd⟩ := ha k hk hfin
      have hpF : p ∈ F := Finset.mem_biUnion.mpr
        ⟨k, hk, by simpa [roots, hfin] using hp⟩
      exact ⟨p, hFG hpF, dvd_offset_of_modEq (hb p hpF) hd⟩
    · exact hc k (mem_filter.mpr ⟨hk, hfin⟩)

private theorem quadRootPrimes_subset_mul_sq (S : Set ℕ) (d t : ℕ) :
    QuadRootPrimes S d ⊆ QuadRootPrimes S (d * t ^ 2) := by
  rintro p ⟨hpS, hp, r, hr⟩
  refine ⟨hpS, hp, r * (t : ZMod p), ?_⟩
  push_cast
  linear_combination (t : ZMod p) ^ 2 * hr

/-- The quadratic Jacobsthal maxima on a prime set are bounded exactly when a positive
squarefree class avoids ramification and has only finitely many roots on the set. -/
theorem quad_jacobsthal_bounded_iff (S : Set ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∃ M, ∀ P, SupportedOn S P → J_sq P ≤ M) ↔
      ∃ d : ℕ, 1 ≤ d ∧ Squarefree d ∧ (∀ p ∈ S, ¬ p ∣ d) ∧
        (QuadRootPrimes S d).Finite := by
  classical
  constructor
  · intro hb
    by_contra! h
    obtain ⟨M, hM⟩ := hb
    have hc : ∃ P, SupportedOn S P ∧ IsQuadCovered P (M + 1) := by
      apply (quad_jacobsthal_simultaneous_test S (M + 1)).mpr
      refine ⟨0, fun k hk hfin ↦ ?_⟩
      obtain ⟨t, d, he, hd⟩ := exists_sq_mul_squarefree k
      have hdk : d * t ^ 2 = k := by rwa [mul_comm]
      have hdpos : 1 ≤ d := by
        by_contra! hd0
        have hzero : d = 0 := by omega
        have hkpos := (Finset.mem_Icc.mp hk).1
        simp [hzero] at hdk
        omega
      have hfind : (QuadRootPrimes S d).Finite :=
        (hdk ▸ hfin).subset (quadRootPrimes_subset_mul_sq S d t)
      by_cases hdiv : ∃ p ∈ S, p ∣ d
      · obtain ⟨p, hpS, hp⟩ := hdiv
        have hdvd : p ∣ 0 ^ 2 + k := by
          simpa using hdk ▸ dvd_mul_of_dvd_left hp (t ^ 2)
        exact ⟨p, mem_quadRootPrimes_of_dvd hpS (hS p hpS) hdvd, hdvd⟩
      · exact (h d hdpos hd (fun p hp hpd ↦ hdiv ⟨p, hp, hpd⟩) hfind).elim
    obtain ⟨P, hP, hcover⟩ := hc
    have := (isQuadCovered_iff_le_J_sq hP.1).mp hcover
    have := hM P hP
    omega
  · rintro ⟨d, hd, _, hdiv, hfin⟩
    let F := hfin.toFinset
    refine ⟨d * (∏ p ∈ F, p) ^ 2 - 1, fun P hP ↦
      quad_jacobsthal_product_ceiling hP.1 hd F
        (fun p hp ↦ (hfin.mem_toFinset.mp hp).2.1)
        (fun p hp ↦ hdiv p (hfin.mem_toFinset.mp hp).1) ?_⟩
    intro p hp hpP
    by_cases hr : ∃ r : ZMod p, r ^ 2 + (d : ZMod p) = 0
    · exact Or.inl (hfin.mem_toFinset.mpr ⟨hP.2 p hp hpP, hp, hr⟩)
    · exact Or.inr ⟨hp, hr⟩

/-- Coverage of square-class offsets whose multipliers avoid the tail primes. -/
def IsSquareClassCovered (P d : ℕ) (A : Set ℕ) (L : ℕ) : Prop :=
  ∃ a : ℕ, ∀ t ∈ Finset.Icc 1 L, (∀ p ∈ A, ¬ p ∣ t) →
    ¬ Nat.Coprime (a ^ 2 + d * t ^ 2) P

private theorem isSquareClassCovered_mono {P d L M : ℕ} {A : Set ℕ}
    (h : IsSquareClassCovered P d A M) (hLM : L ≤ M) :
    IsSquareClassCovered P d A L := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun t ht ↦ ha t (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp ht).1, (Finset.mem_Icc.mp ht).2.trans hLM⟩)⟩

private theorem squareClass_failure {P d : ℕ} {A : Set ℕ}
    (hP : 1 ≤ P) (hPd : ∀ p, p.Prime → p ∣ P → ¬ p ∣ d)
    (hA : ∀ p ∈ A, p.Prime ∧ ¬ p ∣ P) :
    ¬ IsSquareClassCovered P d A P := by
  rintro ⟨a, ha⟩
  let F := P.primeFactors
  have hF : ∀ p ∈ F, p.Prime := fun p hp ↦ (Nat.mem_primeFactors.mp hp).1
  have hmem (p : ℕ) (hp : p.Prime) (hpP : p ∣ P) : p ∈ F :=
    Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩
  obtain ⟨t, htpos, htdvd, hcop⟩ := product_witness_uncovered F hF
    (fun p hp ↦ hPd p (hF p hp) (Nat.mem_primeFactors.mp hp).2.1)
    (fun p hp hpP ↦ Or.inl (hmem p hp hpP)) a
  have htP : t ∣ P := htdvd.trans (Nat.prod_primeFactors_dvd P)
  have htA : ∀ p ∈ A, ¬ p ∣ t := fun p hp hd ↦ (hA p hp).2 (hd.trans htP)
  exact ha t (Finset.mem_Icc.mpr ⟨htpos, Nat.le_of_dvd (by omega) htP⟩) htA hcop

/-- The first failed square-class test for a base modulus and tail set. -/
noncomputable def B_d (P d : ℕ) (A : Set ℕ) : ℕ :=
  sInf {b : ℕ | 1 ≤ b ∧ ¬ IsSquareClassCovered P d A b}

private theorem B_d_spec {P d : ℕ} {A : Set ℕ} (hP : 1 ≤ P)
    (hPd : ∀ p, p.Prime → p ∣ P → ¬ p ∣ d)
    (hA : ∀ p ∈ A, p.Prime ∧ ¬ p ∣ P) :
    1 ≤ B_d P d A ∧ ¬ IsSquareClassCovered P d A (B_d P d A) :=
  csInf_mem (s := {b : ℕ | 1 ≤ b ∧ ¬ IsSquareClassCovered P d A b})
    ⟨P, hP, squareClass_failure hP hPd hA⟩

private theorem squareClass_covered_pred_B_d {P d : ℕ} {A : Set ℕ} (hB : 1 ≤ B_d P d A) :
    IsSquareClassCovered P d A (B_d P d A - 1) := by
  by_cases h0 : B_d P d A = 1
  · exact ⟨0, by simp [h0]⟩
  · by_contra hn
    have hpos : 1 ≤ B_d P d A - 1 := by omega
    have hle : B_d P d A ≤ B_d P d A - 1 := csInf_le'
      (show B_d P d A - 1 ∈ {b : ℕ | 1 ≤ b ∧ ¬ IsSquareClassCovered P d A b} from ⟨hpos, hn⟩)
    omega

private theorem squareClass_covered_of_quad {P Q d B : ℕ} {A : Set ℕ} (hd : 1 ≤ d)
    (hA : ∀ p ∈ A, IsRootless p d)
    (hQ : ∀ p, p.Prime → p ∣ Q → p ∈ A)
    (h : IsQuadCovered (P * Q) (d * B ^ 2)) : IsSquareClassCovered P d A B := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun t ht htA ↦ not_coprime_iff_prime_dvd.mpr ?_⟩
  have ht' := Finset.mem_Icc.mp ht
  have htpos : 0 < t := ht'.1
  have hle := Nat.mul_le_mul_left d (Nat.pow_le_pow_left ht'.2 2)
  obtain ⟨p, hp, hpPQ, hpdt⟩ := not_coprime_iff_prime_dvd.mp
    (ha (d * t ^ 2) (Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), hle⟩))
  refine ⟨p, hp, (hp.dvd_mul.mp hpPQ).resolve_right (fun hpQ ↦ ?_), hpdt⟩
  have hpA := hQ p hp hpQ
  exact htA p hpA ((rootless_dvd_add_mul_sq_iff (hA p hpA)).mp hpdt).2

/-- The first failed square-class test bounds every modulus with the specified rootless tail. -/
theorem rootless_tail_ceiling {P Q d : ℕ} {A : Set ℕ} (hP : 1 ≤ P) (hQ : SupportedOn A Q)
    (hd : 1 ≤ d) (hPd : ∀ p, p.Prime → p ∣ P → ¬ p ∣ d)
    (hA : ∀ p ∈ A, IsRootless p d ∧ ¬ p ∣ P) :
    J_sq (P * Q) ≤ d * (B_d P d A) ^ 2 - 1 := by
  have hPQ : 1 ≤ P * Q := Nat.mul_pos hP hQ.1
  have hfail := (B_d_spec hP hPd (fun p hp ↦ ⟨(hA p hp).1.1, (hA p hp).2⟩)).2
  by_contra! h
  have hle : d * (B_d P d A) ^ 2 ≤ J_sq (P * Q) := by omega
  exact hfail (squareClass_covered_of_quad hd (fun p hp ↦ (hA p hp).1) hQ.2
    (isQuadCovered_mono (isQuadCovered_J_sq hPQ) hle))

/-- The ceiling is attained if every offset outside the tested class has infinitely many roots
in the tail. -/
theorem rootless_tail_sharpness {P d : ℕ} {A : Set ℕ} (hP : 1 ≤ P)
    (hd : 1 ≤ d) (hPd : ∀ p, p.Prime → p ∣ P → ¬ p ∣ d)
    (hA : ∀ p ∈ A, IsRootless p d ∧ ¬ p ∣ P)
    (hinf : ∀ k ≥ 1, (¬ ∃ t : ℕ, k = d * t ^ 2) → (QuadRootPrimes A k).Infinite) :
    ∃ Q, SupportedOn A Q ∧ J_sq (P * Q) = d * (B_d P d A) ^ 2 - 1 := by
  classical
  let B := B_d P d A
  let L := d * B ^ 2 - 1
  have hB : 1 ≤ B := (B_d_spec hP hPd (fun p hp ↦ ⟨(hA p hp).1.1, (hA p hp).2⟩)).1
  obtain ⟨a, ha⟩ := squareClass_covered_pred_B_d hB
  let S := {p : ℕ | p.Prime ∧ p ∣ P} ∪ A
  let F := (Finset.range B).filter fun p ↦ p ∈ A
  let R := ∏ p ∈ F, p
  have hcop : P.Coprime R := Nat.Coprime.prod_right fun p hp ↦
    ((hA p (mem_filter.mp hp).2).1.1.coprime_iff_not_dvd.mpr
      (hA p (mem_filter.mp hp).2).2).symm
  obtain ⟨b, hbP, hbR⟩ := Nat.chineseRemainder hcop a 0
  have hcover : ∃ U, SupportedOn S U ∧ IsQuadCovered U L := by
    apply (quad_jacobsthal_simultaneous_test S L).mpr
    refine ⟨b, fun k hk hkfin ↦ ?_⟩
    have hk' := Finset.mem_Icc.mp hk
    have hclass : ∃ t : ℕ, k = d * t ^ 2 := by
      by_contra hn
      have hsub : QuadRootPrimes A k ⊆ QuadRootPrimes S k := fun p hp ↦
        ⟨Or.inr hp.1, hp.2⟩
      exact (hinf k hk'.1 hn) (hkfin.subset hsub)
    obtain ⟨t, rfl⟩ := hclass
    have ht : 1 ≤ t := by
      by_contra! h
      have hz : t = 0 := by omega
      simp [hz] at hk'
    have hlt : t < B := by
      by_contra! hn
      have hle := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hn 2)
      have hdpos : 0 < d * B ^ 2 := by positivity
      omega
    by_cases htest : ∀ p ∈ A, ¬ p ∣ t
    · obtain ⟨p, hp, hpP, hpd⟩ := not_coprime_iff_prime_dvd.mp
        (ha t (mem_Icc.mpr ⟨ht, by omega⟩) htest)
      have hbd := dvd_offset_of_modEq (hbP.of_dvd hpP) hpd
      exact ⟨p, mem_quadRootPrimes_of_dvd (Or.inl ⟨hp, hpP⟩) hp hbd, hbd⟩
    · push Not at htest
      obtain ⟨p, hpA, hpt⟩ := htest
      have hp := (hA p hpA).1.1
      have hpF : p ∈ F := mem_filter.mpr
        ⟨mem_range.mpr ((Nat.le_of_dvd ht hpt).trans_lt hlt), hpA⟩
      have hpR : p ∣ R := dvd_prod_of_mem _ hpF
      have hpd : p ∣ 0 ^ 2 + d * t ^ 2 := by
        simpa using dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) d
      have hbd := dvd_offset_of_modEq (hbR.of_dvd hpR) hpd
      exact ⟨p, mem_quadRootPrimes_of_dvd (Or.inr hpA) hp hbd, hbd⟩
  obtain ⟨U, hU, b', hb'⟩ := hcover
  let G := U.primeFactors.filter fun p ↦ p ∈ A
  let Q := ∏ p ∈ G, p
  have hG : ∀ p ∈ G, p.Prime := fun p hp ↦ (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
  have hQ : SupportedOn A Q := ⟨Finset.prod_pos fun p hp ↦ (hG p hp).pos,
    fun p hp hpd ↦ (mem_filter.mp ((prime_dvd_prod_iff_mem hp hG).mp hpd)).2⟩
  refine ⟨Q, hQ, le_antisymm (rootless_tail_ceiling hP hQ hd hPd hA)
    ((isQuadCovered_iff_le_J_sq (Nat.mul_pos hP hQ.1)).mp ⟨b', fun k hk ↦
      not_coprime_iff_prime_dvd.mpr ?_⟩)⟩
  obtain ⟨p, hp, hpU, hpk⟩ := not_coprime_iff_prime_dvd.mp (hb' k hk)
  refine ⟨p, hp, ?_, hpk⟩
  rcases hU.2 p hp hpU with hpP | hpA
  · exact dvd_mul_of_dvd_left hpP.2 Q
  · have hU₀ : U ≠ 0 := Nat.ne_of_gt hU.1
    have hpG : p ∈ G := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpU, hU₀⟩, hpA⟩
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ hpG) P

section DirichletSharpness

open ZMod

local notation "J(" a " | " b ")" => jacobiSym a b

private theorem exists_jacobi_sign {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) {s : ℤ}
    (hs : s = 1 ∨ s = -1) : ∃ r : ℕ, J((r : ℤ) | p) = s := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rcases hs with rfl | rfl
  · exact ⟨1, by simp⟩
  · have hc : ringChar (ZMod p) ≠ 2 := by rwa [ringChar_zmod_n]
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) hc
    exact ⟨r.val, ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by simpa using hr)⟩

private theorem jacobi_nat_congr {p a b : ℕ} (h : a ≡ b [MOD p]) :
    J((a : ℤ) | p) = J((b : ℤ) | p) :=
  jacobiSym.mod_left' (by exact_mod_cast h)

private theorem jacobi_squarefree_prod {d b : ℕ} (hd : Squarefree d) (hb : Odd b) :
    J(-(d : ℤ) | b) = χ₄ b * ∏ p ∈ d.primeFactors, J((p : ℤ) | b) := by
  rw [jacobiSym.neg _ hb]
  congr 1
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  rw [Nat.cast_prod]
  induction d.primeFactors using Finset.cons_induction with
  | empty => simp
  | cons p F hp ih => rw [prod_cons, prod_cons, jacobiSym.mul_left, ih]

private theorem exists_reduced_jacobi_signs {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hne : d ≠ e) :
    ∃ b : ℕ, b.Coprime (8 * d * e) ∧ Odd b ∧
      J(-(d : ℤ) | b) = -1 ∧ J(-(e : ℤ) | b) = 1 := by
  classical
  let D := d.primeFactors
  let E := e.primeFactors
  have hDE : D ≠ E := by
    intro h
    apply hne
    rw [← Nat.prod_primeFactors_of_squarefree hd, ← Nat.prod_primeFactors_of_squarefree he]
    change (∏ p ∈ D, p) = (∏ p ∈ E, p)
    rw [h]
  obtain ⟨q, hq⟩ : ∃ q, ¬ (q ∈ D ↔ q ∈ E) := by
    by_contra! h
    exact hDE (Finset.ext h)
  let F := (D ∪ E).erase 2
  let ε : ℤ := if q ∈ D then 1 else -1
  let ζ : ℤ := if q = 2 then -1 else 1
  let u : ℕ := if q ∈ D then (if q = 2 then 5 else 1) else (if q = 2 then 3 else 7)
  let target (p : ℕ) : ℤ := if p = q then -1 else 1
  let flip (p : ℕ) : Prop := u % 4 = 3 ∧ p % 4 = 3
  have hF (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≠ 2 := by
    obtain ⟨hp₂, hpD | hpE⟩ := mem_erase.mp hp |>.imp_right mem_union.mp
    · exact ⟨(Nat.mem_primeFactors.mp hpD).1, hp₂⟩
    · exact ⟨(Nat.mem_primeFactors.mp hpE).1, hp₂⟩
  have hsign (p : ℕ) :
      let s := if flip p then -target p else target p
      s = 1 ∨ s = -1 := by
    dsimp only [target]
    by_cases h : flip p <;> simp only [h, ite_true, ite_false] <;> split <;> decide
  have hl (p : ℕ) (hp : p ∈ F) :
      ∃ r : ℕ, J((r : ℤ) | p) = (if flip p then -target p else target p) :=
    exists_jacobi_sign (hF p hp).1 (hF p hp).2 (hsign p)
  let f (p : ℕ) := if hp : p ∈ F then (hl p hp).choose else u
  have hnat (p : ℕ) (hp : p ∈ insert 8 F) : p ≠ 0 := by
    rcases mem_insert.mp hp with rfl | hp
    · decide
    · exact (hF p hp).1.ne_zero
  have h8 : 8 ∉ F := fun h ↦ (by decide : ¬ Nat.Prime 8) ((hF 8 h).1)
  have hc8 (p : ℕ) (hp : p ∈ F) : p.Coprime 8 := by
    change p.Coprime (2 ^ 3)
    exact (Nat.coprime_primes (hF p hp).1 Nat.prime_two |>.mpr (hF p hp).2).pow_right 3
  have hcop : Set.Pairwise (↑(insert 8 F) : Set ℕ) Nat.Coprime := by
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact (hc8 b hb).symm
    · exact hc8 a ha
    · exact (Nat.coprime_primes (hF a ha).1 (hF b hb).1).mpr hab
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset f id (insert 8 F) hnat hcop
  have hbu := hb 8 (mem_insert_self _ _)
  have hbu' : b ≡ u [MOD 8] := by
    simpa only [id_eq, f, dite_eq_right h8] using hbu
  have hb₄ : b % 4 = u % 4 := hbu'.of_dvd (by decide : 4 ∣ 8)
  have hb₈ : b % 8 = u % 8 := hbu'
  have hb₂ : b % 2 = 1 := by
    have hu₂ : u % 2 = 1 := by
      by_cases hqD : q ∈ D <;> simp only [u, hqD, ite_true, ite_false] <;> split <;> decide
    have hu : b % 2 = u % 2 := hbu'.of_dvd (by decide : 2 ∣ 8)
    exact hu.trans hu₂
  have hodd := Nat.odd_iff.mpr hb₂
  have hχ₄ : χ₄ b = ε := by
    rw [χ₄_nat_eq_if_mod_four, hb₂, hb₄]
    by_cases hqD : q ∈ D <;> simp only [u, ε, hqD, ite_true, ite_false] <;>
      by_cases hq₂ : q = 2 <;> simp only [hq₂, ite_true, ite_false] <;> decide
  have hχ₈ : χ₈ b = ζ := by
    rw [χ₈_nat_eq_if_mod_eight, hb₂, hb₈]
    by_cases hqD : q ∈ D <;> simp only [u, ζ, hqD, ite_true, ite_false] <;>
      by_cases hq₂ : q = 2 <;> simp only [hq₂, ite_true, ite_false] <;> decide
  have hj (p : ℕ) (hp : p ∈ F) :
      J((b : ℤ) | p) = (if flip p then -target p else target p) := by
    have hbp : b ≡ (hl p hp).choose [MOD p] := by
      simpa only [id_eq, f, dite_eq_left hp] using hb p (mem_insert_of_mem hp)
    exact (jacobi_nat_congr hbp).trans (hl p hp).choose_spec
  have hj' (p : ℕ) (hp : p ∈ F) : J((p : ℤ) | b) = target p := by
    have hpo := ((hF p hp).1.eq_two_or_odd').resolve_left (hF p hp).2
    rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hpo) hb₂, hj p hp, hb₄]
    by_cases hf : flip p
    · have hfp : p % 4 = 3 ∧ u % 4 = 3 := ⟨hf.2, hf.1⟩
      simp [hf, hfp]
    · have hfp : ¬ (p % 4 = 3 ∧ u % 4 = 3) := fun h ↦ hf ⟨h.2, h.1⟩
      simp [hf, hfp]
  have htarget (p : ℕ) (hp : p ∈ D ∨ p ∈ E) : J((p : ℤ) | b) = target p := by
    by_cases h : p = 2
    · subst p
      rw [Nat.cast_two, jacobiSym.at_two hodd, hχ₈]
      by_cases hq₂ : q = 2 <;> simp [ζ, target, hq₂, eq_comm]
    · exact hj' p (mem_erase.mpr ⟨h, mem_union.mpr hp⟩)
  have hprod (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ D ∨ p ∈ E) :
      (∏ p ∈ T, J((p : ℤ) | b)) = if q ∈ T then -1 else 1 := by
    rw [show (∏ p ∈ T, J((p : ℤ) | b)) = ∏ p ∈ T, target p from
      Finset.prod_congr rfl fun p hp ↦ htarget p (hT p hp)]
    by_cases h : q ∈ T
    · rw [ite_eq_left h, Finset.prod_eq_single_of_mem q h (by
        intro p _ hp
        simp [target, hp])]
      simp [target]
    · rw [ite_eq_right h]
      exact Finset.prod_eq_one fun p hp ↦
        ite_eq_right (show p ≠ q from fun hep ↦ h (hep ▸ hp))
  have hdval : J(-(d : ℤ) | b) = ε * (if q ∈ D then -1 else 1) := by
    rw [jacobi_squarefree_prod hd hodd, hχ₄, hprod D (fun _ hp ↦ Or.inl hp)]
  have heval : J(-(e : ℤ) | b) = ε * (if q ∈ E then -1 else 1) := by
    rw [jacobi_squarefree_prod he hodd, hχ₄, hprod E (fun _ hp ↦ Or.inr hp)]
  have hb8cop : b.Coprime 8 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by simp [Nat.dvd_iff_mod_eq_zero, hb₂])).symm.pow_right 3
  have hbFcop (p : ℕ) (hp : p ∈ D ∨ p ∈ E) (hp₂ : p ≠ 2) : b.Coprime p := by
    have hpF := mem_erase.mpr ⟨hp₂, mem_union.mpr hp⟩
    have hnon : J((b : ℤ) | p) ≠ 0 := by
      rcases hsign p with hs | hs
      · rw [hj p hpF, hs]; decide
      · rw [hj p hpF, hs]; decide
    have : NeZero p := ⟨(hF p hpF).1.ne_zero⟩
    simpa only [ne_eq, jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast, not_not]
      using hnon
  have hbdcop (T : Finset ℕ) (hT : ∀ p ∈ T, p ∈ D ∨ p ∈ E) :
      b.Coprime (∏ p ∈ T, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    by_cases h : p = 2
    · subst p
      exact hb8cop.coprime_dvd_right (by decide : 2 ∣ 8)
    · exact hbFcop p (hT p hp) h
  have hbd : b.Coprime d :=
    Nat.prod_primeFactors_of_squarefree hd ▸ hbdcop D (fun _ hp ↦ Or.inl hp)
  have hbe : b.Coprime e :=
    Nat.prod_primeFactors_of_squarefree he ▸ hbdcop E (fun _ hp ↦ Or.inr hp)
  refine ⟨b, (hb8cop.mul_right hbd).mul_right hbe, hodd, ?_, ?_⟩
  · rw [hdval]
    by_cases hqD : q ∈ D <;> simp [ε, hqD]
  · rw [heval]
    by_cases hqD : q ∈ D
    · have hqE : q ∉ E := fun h ↦ hq (iff_of_true hqD h)
      simp [ε, hqD, hqE]
    · have hqE : q ∈ E := by by_contra h; exact hq (iff_of_false hqD h)
      simp [ε, hqD, hqE]

private theorem infinite_rootless_roots {d k : ℕ} (hd : Squarefree d)
    (hk : ¬ ∃ t : ℕ, k = d * t ^ 2) {D : Set ℕ} (hD : D.Finite) :
    (QuadRootPrimes ({p | IsRootless p d} \ D) k).Infinite := by
  obtain ⟨t, e, he, hesq⟩ := exists_sq_mul_squarefree k
  have he' : k = e * t ^ 2 := by rw [← he, mul_comm]
  have hne : d ≠ e := fun h ↦ hk ⟨t, h ▸ he'⟩
  obtain ⟨b, hb, hbodd, hbd, hbe⟩ := exists_reduced_jacobi_signs hd hesq hne
  let M := 8 * d * e
  have hdn := hd.ne_zero
  have hen := hesq.ne_zero
  let : NeZero M := ⟨by dsimp only [M]; positivity⟩
  have hunit : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).mpr hb
  have hi := (Nat.infinite_setOfPred_prime_and_eq_mod hunit).sdiff
    (hD.union (Set.finite_Iic 2))
  refine hi.mono (fun p hp ↦ ?_)
  obtain ⟨⟨hpp, hpM⟩, hpD⟩ := hp
  have hpd : p ∉ D := fun h ↦ hpD (Or.inl h)
  have h2 : p ≠ 2 := fun h ↦ hpD (Or.inr (by simp [h]))
  have hodd := hpp.eq_two_or_odd'.resolve_left h2
  have hmod := (ZMod.natCast_eq_natCast_iff p b M).mp hpM
  have hcongr (c : ℕ) (hc : 4 * c ∣ M) :
      J(-(c : ℤ) | p) = J(-(c : ℤ) | b) := by
    rw [jacobiSym.mod_right _ hodd, jacobiSym.mod_right _ hbodd]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [show p % (4 * c) = b % (4 * c) from hmod.of_dvd hc]
  have hmd : 4 * d ∣ M := ⟨2 * e, by dsimp only [M]; ring⟩
  have hme : 4 * e ∣ M := ⟨2 * d, by dsimp only [M]; ring⟩
  let : Fact p.Prime := ⟨hpp⟩
  have hrootless : IsRootless p d := by
    refine ⟨hpp, ?_⟩
    rintro ⟨r, hr⟩
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one ((hcongr d hmd).trans hbd)
    exact ⟨r, by push_cast; rw [← eq_neg_iff_add_eq_zero, pow_two] at hr; exact hr.symm⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one ((hcongr e hme).trans hbe)
  refine ⟨⟨hrootless, hpd⟩, hpp, r * (t : ZMod p), ?_⟩
  have hr' : r ^ 2 + (e : ZMod p) = 0 := by
    rw [← eq_neg_iff_add_eq_zero, pow_two]
    push_cast at hr
    exact hr.symm
  rw [he']
  push_cast
  linear_combination (t : ZMod p) ^ 2 * hr'

/-- The ceiling is attained on the full rootless family after any finite exclusions
that make it disjoint from the base. -/
theorem rootless_tail_sharpness_dirichlet {P d : ℕ} {D : Set ℕ}
    (hP : 1 ≤ P) (hd : Squarefree d) (hD : D.Finite)
    (hPd : ∀ p, p.Prime → p ∣ P → ¬ p ∣ d)
    (hdisj : ∀ p, IsRootless p d → p ∣ P → p ∈ D) :
    ∃ Q, SupportedOn ({p | IsRootless p d} \ D) Q ∧
      J_sq (P * Q) = d * (B_d P d ({p | IsRootless p d} \ D)) ^ 2 - 1 :=
  rootless_tail_sharpness hP (Nat.pos_of_ne_zero hd.ne_zero) hPd
    (fun p hp ↦ ⟨hp.1, fun h ↦ hp.2 (hdisj p hp.1 h)⟩)
    (fun _ _ hk ↦ infinite_rootless_roots hd hk hD)

end DirichletSharpness

/-- The centered square-offset maximum is the first failure minus one. -/
noncomputable def T_max (P : ℕ) : ℕ := B_d P 1 ∅ - 1

/-- The largest classical covering length, conventionally written `j(P) - 1`. -/
noncomputable def classicalRunMax (P : ℕ) : ℕ := sSup {L : ℕ | IsClassicalCovered P L}

private theorem isRootless_one_of_mod_four {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    IsRootless p 1 := by
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, ?_⟩
  rintro ⟨r, hr⟩
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one
    (by simpa only [Nat.cast_one, ← eq_neg_iff_add_eq_zero] using hr)) h4

/-- Allowing the two symmetric classes at each base prime includes any classical cover. -/
theorem classicalRunMax_le_T_max {P : ℕ} (hP : 1 ≤ P)
    (hsplit : ∀ p, p.Prime → p ∣ P → p % 4 ≠ 3) :
    classicalRunMax P ≤ T_max P := by
  classical
  have hB := B_d_spec (d := 1) (A := ∅) hP (fun p hp _ ↦ hp.not_dvd_one) (by simp)
  have hT : T_max P + 1 = B_d P 1 ∅ := by unfold T_max; omega
  have hroot (p : ℕ) (hp : p ∈ P.primeFactors) : ∃ r : ℕ, p ∣ r ^ 2 + 1 := by
    obtain ⟨hp', hpP, _⟩ := Nat.mem_primeFactors.mp hp
    let : Fact p.Prime := ⟨hp'⟩
    obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (hsplit p hp' hpP)
    refine exists_dvd_of_mem_quadRootPrimes (S := Set.univ) (p := p) (k := 1)
      ⟨Set.mem_univ _, hp', r, ?_⟩
    rw [Nat.cast_one, ← eq_neg_iff_add_eq_zero, pow_two]
    exact hr.symm
  let f (p : ℕ) := if hp : p ∈ P.primeFactors then (hroot p hp).choose else 0
  have hcop : Set.Pairwise (↑P.primeFactors : Set ℕ) Nat.Coprime := fun p hp q hq hne ↦
    (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).2 hne
  obtain ⟨i, hi⟩ := Nat.chineseRemainderOfFinset f id P.primeFactors
    (fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.ne_zero) hcop
  apply csSup_le' (a := T_max P)
  rintro L ⟨x, hx⟩
  by_contra! hL
  apply hB.2
  refine ⟨i * x, fun t ht _ ↦ not_coprime_iff_prime_dvd.mpr ?_⟩
  have ht' := Finset.mem_Icc.mp ht
  obtain ⟨p, hp, hpP, hpx⟩ := not_coprime_iff_prime_dvd.mp
    (hx t (Finset.mem_Icc.mpr ⟨ht'.1, ht'.2.trans (by omega)⟩))
  have hpF : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpP, by omega⟩
  have hip : p ∣ i ^ 2 + 1 := dvd_offset_of_modEq (hi p hpF)
    (by
      dsimp only [f]
      rw [dite_eq_left hpF]
      exact (hroot p hpF).choose_spec)
  refine ⟨p, hp, hpP, dvd_add_sq_iff_cast.mpr ?_⟩
  have hi₀ : (i : ZMod p) ^ 2 + 1 = 0 := by
    simpa using (dvd_add_sq_iff_cast (p := p)).mp hip
  have ht₀ : (x : ZMod p) + (t : ZMod p) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpx
    exact_mod_cast h
  push_cast
  linear_combination (x : ZMod p) ^ 2 * hi₀ + ((t : ZMod p) - x) * ht₀

/-- Inert primes above the first failed square test cannot change that test. -/
theorem inert_tail_large_ceiling {P Q : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hcut : ∀ q, q.Prime → q ∣ Q → q % 4 = 3 ∧ T_max P + 1 < q) :
    J_sq (P * Q) ≤ (T_max P + 1) ^ 2 - 1 := by
  let A := {q : ℕ | q % 4 = 3 ∧ T_max P + 1 < q}
  have hB := B_d_spec (d := 1) (A := ∅) hP (fun p hp _ ↦ hp.not_dvd_one) (by simp)
  have hT : T_max P + 1 = B_d P 1 ∅ := by unfold T_max; omega
  have hPQ : 1 ≤ P * Q := Nat.mul_pos hP hQ
  by_contra! h
  have hle : 1 * (T_max P + 1) ^ 2 ≤ J_sq (P * Q) := by omega
  obtain ⟨a, ha⟩ := squareClass_covered_of_quad (A := {q | q.Prime ∧ q ∈ A})
    (by decide : 1 ≤ 1) (fun p hp ↦ isRootless_one_of_mod_four hp.1 hp.2.1)
    (fun p hp hpQ ↦ ⟨hp, hcut p hp hpQ⟩) (isQuadCovered_mono (isQuadCovered_J_sq hPQ) hle)
  refine hB.2 ⟨a, fun t ht _ ↦ ha t (by rwa [hT]) (fun p hp hd ↦ ?_)⟩
  have ht' := Finset.mem_Icc.mp ht
  have hp_le := Nat.le_of_dvd ht'.1 hd
  exact (not_lt_of_ge (hp_le.trans (ht'.2.trans_eq hT.symm))) hp.2.2

private theorem no_squareClass_cover_of_finite {P B : ℕ} {A : Set ℕ} (T : Finset ℕ)
    (hP : 1 ≤ P) (hT : ∀ t ∈ T, t ∈ Finset.Icc 1 B ∧ ∀ p ∈ A, ¬ p ∣ t)
    (hcheck : ∀ a : Fin P, ∃ t ∈ T, Nat.Coprime (a.val ^ 2 + t ^ 2) P) :
    ¬ IsSquareClassCovered P 1 A B := by
  rintro ⟨a, ha⟩
  let r : Fin P := ⟨a % P, Nat.mod_lt _ hP⟩
  obtain ⟨t, ht, hc⟩ := hcheck r
  apply ha t (hT t ht).1 (hT t ht).2
  rw [one_mul]
  have hmod := ((Nat.mod_modEq a P).pow 2).add_right (t ^ 2)
  change (a ^ 2 + t ^ 2).gcd P = 1
  rw [← hmod.gcd_eq]
  exact hc.gcd_eq_one

private def InertPrimes : Set ℕ := {p | p.Prime ∧ p % 4 = 3}

private theorem inert_tail_finite_ceiling {P Q B : ℕ} (T : Finset ℕ)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hQ₀ : ∀ q, q.Prime → q ∣ Q → q % 4 = 3)
    (hT : ∀ t ∈ T, t ∈ Finset.Icc 1 B ∧
      ∀ p : Fin (B + 1), p.val.Prime → p.val % 4 = 3 → ¬ p.val ∣ t)
    (hcheck : ∀ a : Fin P, ∃ t ∈ T, Nat.Coprime (a.val ^ 2 + t ^ 2) P) :
    J_sq (P * Q) ≤ B ^ 2 - 1 := by
  have hn := no_squareClass_cover_of_finite (A := InertPrimes) T hP (fun t ht ↦ by
    obtain ⟨htB, htI⟩ := hT t ht
    refine ⟨htB, fun p hp hd ↦ ?_⟩
    have hle := Nat.le_of_dvd (Finset.mem_Icc.mp htB).1 hd
    exact htI ⟨p, by have := (Finset.mem_Icc.mp htB).2; omega⟩ hp.1 hp.2 hd) hcheck
  by_contra! h
  have hle : 1 * B ^ 2 ≤ J_sq (P * Q) := by omega
  exact hn (squareClass_covered_of_quad (by decide : 1 ≤ 1)
    (fun p hp ↦ isRootless_one_of_mod_four hp.1 hp.2)
    (fun p hp hpQ ↦ ⟨hp, hQ₀ p hp hpQ⟩)
    (isQuadCovered_mono (isQuadCovered_J_sq (Nat.mul_pos hP hQ)) hle))

private theorem quad_cover_of_gcd_check {P L a : ℕ}
    (h : ∀ k : Fin L, ¬ Nat.Coprime (a ^ 2 + (k.val + 1)) P) : IsQuadCovered P L := by
  refine ⟨a, fun k hk ↦ ?_⟩
  have hk' := Finset.mem_Icc.mp hk
  let i : Fin L := ⟨k - 1, by omega⟩
  have he : i.val + 1 = k := by dsimp [i]; omega
  simpa only [he] using h i

private theorem inert_prime_dvd_product {Q : ℕ} (F : Finset ℕ) (hQ : Q = ∏ p ∈ F, p)
    (hF : ∀ p ∈ F, p.Prime ∧ p % 4 = 3) : ∀ p, p.Prime → p ∣ Q → p % 4 = 3 := by
  intro p hp hpQ
  rw [hQ] at hpQ
  have hpF := (prime_dvd_prod_iff_mem hp fun q hq ↦ (hF q hq).1).mp hpQ
  exact (hF p hpF).2

/-- Every inert tail over base two has quadratic covering length at most three. -/
theorem inert_tail_supremum_two {Q : ℕ} (hQ : 1 ≤ Q)
    (h : ∀ q, q.Prime → q ∣ Q → q % 4 = 3) : J_sq (2 * Q) ≤ 3 := by
  exact inert_tail_finite_ceiling (B := 2) {1, 2} (by decide) hQ h
    (by decide +kernel) (by decide +kernel)

/-- Base two attains its ceiling with the single inert prime three. -/
theorem J_sq_six : J_sq 6 = 3 := by
  apply le_antisymm
  · exact inert_tail_supremum_two (Q := 3) (by decide) (fun q hq hqd ↦ by
      have h := ((Nat.dvd_prime Nat.prime_three).mp hqd).resolve_left hq.ne_one
      simp [h])
  · exact (isQuadCovered_iff_le_J_sq (by decide)).mp
      (quad_cover_of_gcd_check (a := 1) (by decide +kernel))

/-- Every inert tail over base ten has quadratic covering length at most twenty-four. -/
theorem inert_tail_supremum_ten {Q : ℕ} (hQ : 1 ≤ Q)
    (h : ∀ q, q.Prime → q ∣ Q → q % 4 = 3) : J_sq (10 * Q) ≤ 24 := by
  exact inert_tail_finite_ceiling (B := 5) {1, 2, 4, 5} (by decide) hQ h
    (by decide +kernel) (by decide +kernel)

/-- The explicit CRT witness at base ten. -/
theorem inert_tail_ten_attainment : IsQuadCovered 31293570 24 :=
  quad_cover_of_gcd_check (a := 13263582) (by decide +kernel)

/-- The base-ten witness gives the exact maximum in its inert family. -/
theorem inert_tail_ten_exact :
    (∀ p, p.Prime → p ∣ 3129357 → p % 4 = 3) ∧ J_sq 31293570 = 24 := by
  have hQ := inert_prime_dvd_product (Q := 3129357) {3, 7, 11, 19, 23, 31}
    (by decide +kernel) (by decide +kernel)
  exact ⟨hQ, le_antisymm (inert_tail_supremum_ten (by decide : 1 ≤ 3129357) hQ)
    ((isQuadCovered_iff_le_J_sq (by decide)).mp inert_tail_ten_attainment)⟩

/-- Every inert tail over base 130 has quadratic covering length at most 168. -/
theorem inert_tail_supremum_130 {Q : ℕ} (hQ : 1 ≤ Q)
    (h : ∀ q, q.Prime → q ∣ Q → q % 4 = 3) : J_sq (130 * Q) ≤ 168 := by
  exact inert_tail_finite_ceiling (B := 13) {1, 2, 4, 5, 8, 10, 13} (by decide) hQ h
    (by decide +kernel) (by decide +kernel)

/-- A finite inert tail attains the ceiling over base 130. -/
theorem inert_tail_130_attainment :
    ∃ Q, 1 ≤ Q ∧ (∀ p, p.Prime → p ∣ Q → p % 4 = 3) ∧ J_sq (130 * Q) = 168 := by
  let Q : ℕ := 681383432147041039107806008653624882485333703476931270817325879703931223618169
  let F : Finset ℕ :=
    {3, 7, 11, 23, 31, 71, 83, 127, 131, 163, 167, 191, 239, 251, 263, 283,
     307, 347, 359, 379, 383, 419, 431, 487, 491, 499, 503, 523, 563, 587, 599, 607, 647, 743}
  have hQ : 1 ≤ Q := by decide +kernel
  have hI := inert_prime_dvd_product F (by decide +kernel : Q = ∏ p ∈ F, p)
    (by decide +kernel)
  have hc : IsQuadCovered (130 * Q) 168 :=
    quad_cover_of_gcd_check
      (a := 75316918884438568296227047319250552562767138410575121923279733649922504276605972)
      (by decide +kernel)
  exact ⟨Q, hQ, hI, le_antisymm (inert_tail_supremum_130 hQ hI)
    ((isQuadCovered_iff_le_J_sq (Nat.mul_pos (by decide) hQ)).mp hc)⟩

/-- The cutoff must exclude the prime three when the base is 221. -/
theorem strict_cutoff_sharp_221 :
    T_max 221 = 2 ∧ IsQuadCovered (221 * (3 * 7 * 11 * 19 * 23)) 9 := by
  refine ⟨?_, quad_cover_of_gcd_check (a := 2566413) (by decide +kernel)⟩
  have hcheck : ∀ a : Fin 221, ∃ t ∈ ({1, 2, 3} : Finset ℕ),
      Nat.Coprime (a.val ^ 2 + t ^ 2) 221 := by decide +kernel
  have hno := no_squareClass_cover_of_finite (A := ∅) (B := 3) {1, 2, 3} (by decide)
    (fun t ht ↦ ⟨(by decide : ∀ t ∈ ({1, 2, 3} : Finset ℕ), t ∈ Icc 1 3) t ht, by simp⟩)
    hcheck
  have hb : B_d 221 1 ∅ ≤ 3 := csInf_le'
    (show 3 ∈ {b : ℕ | 1 ≤ b ∧ ¬ IsSquareClassCovered 221 1 ∅ b} from ⟨by decide, hno⟩)
  have hc : IsSquareClassCovered 221 1 ∅ 2 := by
    refine ⟨161, fun t ht _ ↦ ?_⟩
    exact (by decide +kernel : ∀ t ∈ Icc 1 2, ¬ Nat.Coprime (161 ^ 2 + 1 * t ^ 2) 221) t ht
  have hspec := B_d_spec (P := 221) (d := 1) (A := ∅) (by decide)
    (fun p hp _ ↦ hp.not_dvd_one) (by simp)
  have hlow : 2 < B_d 221 1 ∅ :=
    lt_of_not_ge fun h ↦ hspec.2 (isSquareClassCovered_mono hc h)
  unfold T_max
  omega

private theorem pow_dvd_from_period {p a m order r : ℕ} (hm : m % order = r)
    (horder : 4 ^ order ≡ 1 [MOD p]) (hr : p ∣ a ^ 2 + 4 ^ r) :
    p ∣ a ^ 2 + 4 ^ m := by
  have he : m = order * (m / order) + r := by rw [← hm, Nat.div_add_mod]
  have hpow : 4 ^ m ≡ 4 ^ r [MOD p] := by
    conv_lhs => rw [he, pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (horder.pow (m / order)).mul_right (4 ^ r)
  exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_left (a ^ 2)).trans (Nat.modEq_zero_iff_dvd.mpr hr))

/-- One CRT square shift covers every positive offset `4^m` with six Fermat factors. -/
theorem fermat_six_primes_cover_all_four_pows :
    ∃ a : ℕ, ∀ m : ℕ, ¬ Nat.Coprime (a ^ 2 + 4 ^ m)
      (5 * 17 * 257 * 65537 * 641 * 6700417) := by
  refine ⟨3055131224730544384, fun m hc ↦ ?_⟩
  let P : ℕ := 5 * 17 * 257 * 65537 * 641 * 6700417
  let a : ℕ := 3055131224730544384
  have hcontra {p : ℕ} (hp : 1 < p) (hpP : p ∣ P) (h : p ∣ a ^ 2 + 4 ^ m) : False := by
    have hd := Nat.dvd_gcd h hpP
    have hg : Nat.gcd (a ^ 2 + 4 ^ m) P = 1 := hc.gcd_eq_one
    rw [hg, Nat.dvd_one] at hd
    omega
  have hclasses : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨
      m % 16 = 8 ∨ m % 32 = 16 ∨ m % 32 = 0 := by omega
  rcases hclasses with h | h | h | h | h | h
  · exact hcontra (p := 5) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))
  · exact hcontra (p := 17) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))
  · exact hcontra (p := 257) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))
  · exact hcontra (p := 65537) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))
  · exact hcontra (p := 641) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))
  · exact hcontra (p := 6700417) (by decide) (by decide)
      (pow_dvd_from_period h (by decide +kernel) (by decide +kernel))

private theorem primorial_values_eight_to_ten :
    primorialK 8 = 9699690 ∧ primorialK 9 = 223092870 ∧ primorialK 10 = 6469693230 := by
  have hn {p i : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) :
      Nat.nth Nat.Prime i = p := hc ▸ Nat.nth_count hp
  have h5 : Nat.nth Nat.Prime 5 = 13 := hn (by decide) (by decide +kernel)
  have h6 : Nat.nth Nat.Prime 6 = 17 := hn (by decide) (by decide +kernel)
  have h7 : Nat.nth Nat.Prime 7 = 19 := hn (by decide) (by decide +kernel)
  have h8 : Nat.nth Nat.Prime 8 = 23 := hn (by decide) (by decide +kernel)
  have h9 : Nat.nth Nat.Prime 9 = 29 := hn (by decide) (by decide +kernel)
  norm_num [primorialK, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven,
    Nat.nth_prime_four_eq_eleven, h5, h6, h7, h8, h9]

/-- A direct gcd certificate for the eighth primorial. -/
theorem primorial_eight_cover_27 : IsQuadCovered (primorialK 8) 27 := by
  rw [primorial_values_eight_to_ten.1]
  exact quad_cover_of_gcd_check (a := 8197387) (by decide +kernel)

/-- A direct gcd certificate for the ninth primorial. -/
theorem primorial_nine_cover_34 : IsQuadCovered (primorialK 9) 34 := by
  rw [primorial_values_eight_to_ten.2.1]
  exact quad_cover_of_gcd_check (a := 85023732) (by decide +kernel)

/-- A direct gcd certificate for the tenth primorial. -/
theorem primorial_ten_cover_41 : IsQuadCovered (primorialK 10) 41 := by
  rw [primorial_values_eight_to_ten.2.2]
  exact quad_cover_of_gcd_check (a := 6173298421) (by decide +kernel)

end LegendreConjecture.QuadraticJacobsthalTheory
