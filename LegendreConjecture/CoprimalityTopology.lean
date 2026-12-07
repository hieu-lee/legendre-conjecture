module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

/-!
# Non-coprimality graphs of Legendre intervals

The even vertices form a clique. Least prime factors control the attachments to this clique,
including for prefixes. The connected components index the indicator basis of the Laplacian kernel.
-/

@[expose] public section

namespace LegendreConjecture.CoprimalityTopology

open SimpleGraph Matrix
open scoped BigOperators

/-- The first `d` integers strictly above `n²`. -/
abbrev PrefixVertex (n d : ℕ) := {m : ℕ // m ∈ Set.Ioc (n ^ 2) (n ^ 2 + d)}

/-- The integers strictly between consecutive squares. -/
abbrev Vertex (n : ℕ) := PrefixVertex n (2 * n)

/-- Distinct vertices are adjacent exactly when they have a common divisor greater than one. -/
def prefixGraph (n d : ℕ) : SimpleGraph (PrefixVertex n d) where
  Adj a b := a ≠ b ∧ 1 < Nat.gcd a.val b.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, Nat.gcd_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n d : ℕ) : DecidableRel (prefixGraph n d).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ 1 < Nat.gcd _ _))

/-- The non-coprimality graph on the full Legendre interval. -/
abbrev nonCoprimeGraph (n : ℕ) : SimpleGraph (Vertex n) := prefixGraph n (2 * n)

private lemma above_one {n d : ℕ} (hn : 1 ≤ n) (a : PrefixVertex n d) : 1 < a.val := by
  have ha := a.property.1
  have : 1 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

private lemma adj_of_dvd {n d p : ℕ} {a b : PrefixVertex n d} (hab : a ≠ b)
    (hp : 1 < p) (ha : p ∣ a.val) (hb : p ∣ b.val) : (prefixGraph n d).Adj a b := by
  refine ⟨hab, hp.trans_le (Nat.le_of_dvd ?_ (Nat.dvd_gcd ha hb))⟩
  exact Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt a.property.1)

private lemma not_coprime_of_adj {n d : ℕ} {a b : PrefixVertex n d}
    (h : (prefixGraph n d).Adj a b) : ¬ a.val.Coprime b.val :=
  fun hc => (ne_of_gt h.2) hc

private lemma adj_even {n d : ℕ} {a b : PrefixVertex n d} (hab : a ≠ b)
    (ha : Even a.val) (hb : Even b.val) : (prefixGraph n d).Adj a b :=
  adj_of_dvd hab (by decide : 1 < 2) (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)

private lemma prime_isolated_prefix {n d : ℕ} (hd : d ≤ 2 * n) {a : PrefixVertex n d}
    (ha : a.val.Prime) (b : PrefixVertex n d) : ¬ (prefixGraph n d).Adj a b := by
  intro h
  have hdvd : a.val ∣ b.val := by
    by_contra hnd
    exact not_coprime_of_adj h (ha.coprime_iff_not_dvd.mpr hnd)
  obtain ⟨k, hk⟩ := hdvd
  have hlo := a.property.1
  have hb₁ := b.property.1
  have hb₂ := b.property.2
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k
    · simp [hk] at hb₁
    · exact h.1 (Subtype.ext (by simpa using hk.symm))
  have hm := Nat.mul_le_mul_left a.val hk2
  have hs : 0 ≤ ((n : ℤ) - 1) ^ 2 := sq_nonneg _
  zify at hlo hb₂ hk hd hm
  nlinarith

private lemma minFac_le_n {n d : ℕ} (hd : d ≤ 2 * n) (a : PrefixVertex n d)
    (ha : ¬ a.val.Prime) : a.val.minFac ≤ n := by
  have hsq := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt a.property.1) ha
  have hhi := a.property.2
  by_contra! h
  have h' : (n + 1) ^ 2 ≤ a.val.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

private lemma even_shift {n d : ℕ} {a : PrefixVertex n d} (ha : Odd a.val)
    {p : ℕ} (hp : p.Prime) (hpa : p ∣ a.val)
    (hroom : n ^ 2 + p < a.val ∨ a.val + p ≤ n ^ 2 + d) :
    ∃ e, Even e.val ∧ (prefixGraph n d).Adj a e := by
  have hpodd : Odd p := by
    apply Nat.not_even_iff_odd.mp
    intro he
    exact (Nat.not_even_iff_odd.mpr ha) (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hpa))
  have hpp := hp.one_lt
  have hlo := a.property.1
  have hhi := a.property.2
  rcases hroom with h | h
  · let e : PrefixVertex n d := ⟨a.val - p, by exact ⟨by omega, by omega⟩⟩
    refine ⟨e, ?_, adj_of_dvd ?_ hpp hpa (Nat.dvd_sub hpa dvd_rfl)⟩
    · change Even (a.val - p)
      rw [Nat.even_iff]
      have ha' := Nat.odd_iff.mp ha
      have hp' := Nat.odd_iff.mp hpodd
      omega
    · intro he
      have := congrArg Subtype.val he
      change a.val = a.val - p at this
      omega
  · let e : PrefixVertex n d := ⟨a.val + p, by exact ⟨by omega, h⟩⟩
    refine ⟨e, ha.add_odd hpodd, adj_of_dvd ?_ hpp hpa (dvd_add hpa dvd_rfl)⟩
    intro he
    have := congrArg Subtype.val he
    change a.val = a.val + p at this
    omega

/-- Every odd composite attaches to the even clique through a least-prime-factor shift. -/
theorem composite_adj_even {n : ℕ} (hn : 2 ≤ n) (a : Vertex n) (hao : Odd a.val)
    (ha : ¬ a.val.Prime) : ∃ e, Even e.val ∧ (nonCoprimeGraph n).Adj a e := by
  have hl := minFac_le_n le_rfl a ha
  have hp := Nat.minFac_prime (ne_of_gt (above_one (by omega) a))
  exact even_shift hao hp (Nat.minFac_dvd _) (by omega)

/-- The smallest even vertex of a prefix of length at least two. -/
def firstEven (n d : ℕ) (hd : 2 ≤ d) : PrefixVertex n d :=
  ⟨n ^ 2 + 2 - n ^ 2 % 2, by constructor <;> omega⟩

lemma firstEven_even (n d : ℕ) (hd : 2 ≤ d) : Even (firstEven n d hd).val := by
  change Even (n ^ 2 + 2 - n ^ 2 % 2)
  rw [Nat.even_iff]
  omega

private lemma even_has_neighbor {n d : ℕ} (hd : 4 ≤ d)
    (a : PrefixVertex n d) (ha : Even a.val) : ∃ b, (prefixGraph n d).Adj a b := by
  let e := firstEven n d (by omega : 2 ≤ d)
  by_cases h : a = e
  · let f : PrefixVertex n d := ⟨e.val + 2, by
      change n ^ 2 < (n ^ 2 + 2 - n ^ 2 % 2) + 2 ∧
        (n ^ 2 + 2 - n ^ 2 % 2) + 2 ≤ n ^ 2 + d
      omega⟩
    refine ⟨f, adj_even ?_ ha ((firstEven_even _ _ _).add (by decide))⟩
    intro haf
    have hval : e.val = e.val + 2 := congrArg Subtype.val (h.symm.trans haf)
    omega
  · exact ⟨e, adj_even h ha (firstEven_even _ _ _)⟩

private lemma interval_one_prime (a : Vertex 1) : a.val.Prime := by
  have hlo : 1 < a.val := a.property.1
  have hhi : a.val ≤ 3 := a.property.2
  have : a.val = 2 ∨ a.val = 3 := by omega
  rcases this with h | h
  · exact h.symm ▸ Nat.prime_two
  · exact h.symm ▸ Nat.prime_three

/-- At every positive index the isolated vertices are exactly the primes. -/
theorem isolated_iff_prime {n : ℕ} (hn : 1 ≤ n) (a : Vertex n) :
    (∀ b, ¬ (nonCoprimeGraph n).Adj a b) ↔ a.val.Prime := by
  refine ⟨fun hi => ?_, prime_isolated_prefix le_rfl⟩
  by_cases hn' : n = 1
  · subst n
    exact interval_one_prime a
  by_contra hc
  by_cases he : Even a.val
  · obtain ⟨b, hb⟩ := even_has_neighbor (by omega) a he
    exact hi b hb
  · obtain ⟨b, _, hb⟩ := composite_adj_even (by omega) a (Nat.not_even_iff_odd.mp he) hc
    exact hi b hb

private lemma reach_even {n d : ℕ}
    (attach : ∀ a : PrefixVertex n d, ¬ a.val.Prime → Odd a.val →
      ∃ e, Even e.val ∧ (prefixGraph n d).Adj a e)
    (a : PrefixVertex n d) (ha : ¬ a.val.Prime) :
    ∃ e, Even e.val ∧ (prefixGraph n d).Reachable a e ∧
      (prefixGraph n d).edist a e ≤ (if Even a.val then 0 else 1) := by
  by_cases he : Even a.val
  · exact ⟨a, he, .rfl, by simp [he]⟩
  · obtain ⟨e, he', h⟩ := attach a ha (Nat.not_even_iff_odd.mp he)
    exact ⟨e, he', h.reachable, by simp [he, edist_eq_one_iff_adj.mpr h]⟩

private lemma composite_reach_bound {n d : ℕ}
    (attach : ∀ a : PrefixVertex n d, ¬ a.val.Prime → Odd a.val →
      ∃ e, Even e.val ∧ (prefixGraph n d).Adj a e)
    (a b : PrefixVertex n d) (ha : ¬ a.val.Prime) (hb : ¬ b.val.Prime) :
    (prefixGraph n d).Reachable a b ∧
      (prefixGraph n d).edist a b ≤
        (if Even a.val then 0 else 1) + 1 + (if Even b.val then 0 else 1) := by
  obtain ⟨e, he, hae, hde⟩ := reach_even attach a ha
  obtain ⟨f, hf, hbf, hdf⟩ := reach_even attach b hb
  have hef : (prefixGraph n d).edist e f ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr (or_iff_not_imp_right.mpr fun h => adj_even h he hf)
  have hreach : (prefixGraph n d).Reachable e f := by
    rcases edist_le_one_iff_adj_or_eq.mp hef with h | rfl
    · exact h.reachable
    · exact .rfl
  refine ⟨hae.trans (hreach.trans hbf.symm), ?_⟩
  calc
    _ ≤ (prefixGraph n d).edist a e + (prefixGraph n d).edist e b := SimpleGraph.edist_triangle
    _ ≤ (prefixGraph n d).edist a e +
        ((prefixGraph n d).edist e f + (prefixGraph n d).edist f b) :=
      add_le_add_right SimpleGraph.edist_triangle _
    _ ≤ _ := by
      rw [edist_comm (u := f) (v := b), add_assoc]
      exact add_le_add hde (add_le_add hef hdf)

/-- The composite vertices are mutually reachable. -/
theorem composite_connected {n : ℕ} (hn : 2 ≤ n) (a b : Vertex n)
    (ha : ¬ a.val.Prime) (hb : ¬ b.val.Prime) : (nonCoprimeGraph n).Reachable a b :=
  (composite_reach_bound (fun x hx ho => composite_adj_even hn x ho hx) a b ha hb).1

/-- The parity-sensitive upper bound is one, two, or three. -/
theorem composite_dist_le_three {n : ℕ} (hn : 2 ≤ n) (a b : Vertex n)
    (ha : ¬ a.val.Prime) (hb : ¬ b.val.Prime) :
    (nonCoprimeGraph n).dist a b ≤
      (if Even a.val then 0 else 1) + 1 + (if Even b.val then 0 else 1) ∧
    (nonCoprimeGraph n).dist a b ≤ 3 := by
  obtain ⟨hr, hd⟩ :=
    composite_reach_bound (fun x hx ho => composite_adj_even hn x ho hx) a b ha hb
  have h : (nonCoprimeGraph n).dist a b ≤
      (if Even a.val then 0 else 1) + 1 + (if Even b.val then 0 else 1) := by
    apply ENat.natCast_le_natCast.mp
    simpa [← hr.coe_dist_eq_edist, apply_ite] using hd
  refine ⟨h, h.trans ?_⟩
  split_ifs <;> decide

lemma prime_reachable_eq {n d : ℕ} (hd : d ≤ 2 * n) {a b : PrefixVertex n d}
    (ha : a.val.Prime) (h : (prefixGraph n d).Reachable a b) : a = b := by
  obtain ⟨w⟩ := h
  cases w with
  | nil => rfl
  | cons h _ => exact (prime_isolated_prefix hd ha _ h).elim

/-- Legendre's prime-existence condition is precisely graph disconnection. -/
theorem legendre_iff_disconnected {n : ℕ} (hn : 1 ≤ n) :
    (∃ a : Vertex n, a.val.Prime) ↔ ¬ (nonCoprimeGraph n).Connected := by
  have hlo : n ^ 2 < n ^ 2 + 1 := by omega
  let a₁ : Vertex n := ⟨n ^ 2 + 1, ⟨hlo, by omega⟩⟩
  let a₂ : Vertex n := ⟨n ^ 2 + 2, ⟨by omega, by omega⟩⟩
  have hne : a₁ ≠ a₂ := by
    intro h
    have h' : n ^ 2 + 1 = n ^ 2 + 2 := congrArg Subtype.val h
    omega
  refine ⟨fun ⟨a, hp⟩ hc => hne
    ((prime_reachable_eq le_rfl hp (hc.preconnected a a₁)).symm.trans
      (prime_reachable_eq le_rfl hp (hc.preconnected a a₂))), ?_⟩
  contrapose!
  intro hp
  have hn₂ : 2 ≤ n := by
    by_contra! h
    have h₁ : n = 1 := by omega
    subst n
    exact hp a₁ (interval_one_prime a₁)
  exact (connected_iff_exists_forall_reachable _).mpr
    ⟨a₁, fun b => composite_connected hn₂ a₁ b (hp a₁) (hp b)⟩

/-- For coprime composites the length-two paths are detected by prime-product divisibility. -/
theorem composite_dist_eq_two_iff {n : ℕ} (hn : 2 ≤ n) (a b : Vertex n)
    (ha : ¬ a.val.Prime) (hb : ¬ b.val.Prime) (hc : a.val.Coprime b.val) :
    (nonCoprimeGraph n).dist a b = 2 ↔
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ a.val ∧ q ∣ b.val ∧
        ∃ c : Vertex n, p * q ∣ c.val := by
  have hne : a ≠ b := by
    intro h
    subst b
    have : a.val = 1 := by simpa [Nat.Coprime] using hc
    exact (ne_of_gt (above_one (by omega) a)) this
  have hna : ¬ (nonCoprimeGraph n).Adj a b := fun h => not_coprime_of_adj h hc
  have hr := composite_connected hn a b ha hb
  have hd : (nonCoprimeGraph n).dist a b = 2 ↔ (nonCoprimeGraph n).edist a b = 2 := by
    exact_mod_cast (show ((↑((nonCoprimeGraph n).dist a b) : ℕ∞) = (2 : ℕ∞)) ↔
      (nonCoprimeGraph n).edist a b = 2 by rw [hr.coe_dist_eq_edist])
  rw [hd, edist_eq_two_iff, and_iff_right hne, and_iff_right hna]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨hac, hbc⟩ := (mem_commonNeighbors _).mp h
    obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp (not_coprime_of_adj hac)
    obtain ⟨q, hq, hqb, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp (not_coprime_of_adj hbc)
    have hpq : p ≠ q := by
      intro h
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, h ▸ hqb⟩) hc
    exact ⟨p, q, hp, hq, hpa, hqb, c, hp.dvd_mul_of_dvd_ne hpq hq hpc hqc⟩
  · rintro ⟨p, q, hp, hq, hpa, hqb, c, hpqc⟩
    have hpc : p ∣ c.val := (dvd_mul_right p q).trans hpqc
    have hqc : q ∣ c.val := (dvd_mul_left q p).trans hpqc
    have hac : a ≠ c := by
      intro h
      subst c
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqc, hqb⟩) hc
    have hbc : b ≠ c := by
      intro h
      subst c
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hpc⟩) hc
    exact ⟨c, (mem_commonNeighbors _).mpr
      ⟨adj_of_dvd hac hp.one_lt hpa hpc, adj_of_dvd hbc hq.one_lt hqb hqc⟩⟩

/-- The composite component attains diameter three at index nine. -/
theorem diam_three_witness_nine :
    (nonCoprimeGraph 9).dist ⟨85, by decide⟩ ⟨91, by decide⟩ = 3 := by
  let a : Vertex 9 := ⟨85, by decide⟩
  let b : Vertex 9 := ⟨91, by decide⟩
  change (nonCoprimeGraph 9).dist a b = 3
  have ha : ¬ a.val.Prime := by decide
  have hb : ¬ b.val.Prime := by decide
  have hr := composite_connected (by decide) a b ha hb
  have h₃ := (composite_dist_le_three (by decide) a b ha hb).2
  have h₂ : 2 < (nonCoprimeGraph 9).edist a b := by
    apply two_lt_edist_iff.mpr
    refine ⟨by decide, by decide, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro c hc
    obtain ⟨hc₁, hc₂⟩ := (mem_commonNeighbors _).mp hc
    have hlo : 81 < c.val := c.property.1
    have hhi : c.val ≤ 99 := c.property.2
    have h₁ : 1 < Nat.gcd 85 c.val := hc₁.2
    have h₂ : 1 < Nat.gcd 91 c.val := hc₂.2
    interval_cases c.val <;> norm_num at h₁ <;> norm_num at h₂
  rw [← hr.coe_dist_eq_edist] at h₂
  have : 2 < (nonCoprimeGraph 9).dist a b := by exact_mod_cast h₂
  omega

/-- The real Laplacian of the full-interval graph. -/
noncomputable def laplacianMatrix (n : ℕ) : Matrix (Vertex n) (Vertex n) ℝ :=
  (nonCoprimeGraph n).lapMatrix ℝ

/-- The ordered sum counts each edge energy twice. -/
theorem laplacian_quadratic_form (n : ℕ) (x : Vertex n → ℝ) :
    x ⬝ᵥ (laplacianMatrix n *ᵥ x) =
      (1 / 2) * ∑ u, ∑ v, if (nonCoprimeGraph n).Adj u v then (x u - x v) ^ 2 else 0 := by
  rw [laplacianMatrix, ← Matrix.toLinearMap₂'_apply', lapMatrix_toLinearMap₂']
  ring

theorem laplacian_posSemidef (n : ℕ) : (laplacianMatrix n).PosSemidef :=
  (nonCoprimeGraph n).posSemidef_lapMatrix ℝ

theorem laplacian_mulVec_eq_zero_iff (n : ℕ) (x : Vertex n → ℝ) :
    laplacianMatrix n *ᵥ x = 0 ↔
      ∀ a b, (nonCoprimeGraph n).Adj a b → x a = x b :=
  (nonCoprimeGraph n).lapMatrix_mulVec_eq_zero_iff_forall_adj

/-- Prime vertices, counted by the interval prime-counting function. -/
abbrev PrimeVertex (n : ℕ) := {a : Vertex n // a.val.Prime}

/-- The cardinality of the prime subset of the full interval. -/
def primeCount (n : ℕ) : ℕ := Fintype.card (PrimeVertex n)

lemma even_not_prime {n d : ℕ} (hn : 2 ≤ n) (a : PrefixVertex n d)
    (ha : Even a.val) : ¬ a.val.Prime := by
  intro hp
  have he := hp.even_iff.mp ha
  have hlo := a.property.1
  have hsq : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  omega

/-- Each component is indexed by a prime vertex, or by `none` for the composite component. -/
noncomputable def componentEquiv {n : ℕ} (hn : 2 ≤ n) :
    Option (PrimeVertex n) ≃ (nonCoprimeGraph n).ConnectedComponent := by
  let e := firstEven n (2 * n) (by omega)
  have he := even_not_prime hn e (firstEven_even _ _ _)
  let pick : Option (PrimeVertex n) → (nonCoprimeGraph n).ConnectedComponent :=
    fun a => (nonCoprimeGraph n).connectedComponentMk (a.elim e Subtype.val)
  refine Equiv.ofBijective pick ⟨?_, ?_⟩
  · intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have hbe : b.val = e :=
          prime_reachable_eq le_rfl b.property (ConnectedComponent.exact h).symm
        rw [← hbe] at he
        exact (he b.property).elim
    | some a =>
      cases b with
      | none =>
        have hae : a.val = e :=
          prime_reachable_eq le_rfl a.property (ConnectedComponent.exact h)
        rw [← hae] at he
        exact (he a.property).elim
      | some b =>
        exact congrArg some (Subtype.ext
          (prime_reachable_eq le_rfl a.property (ConnectedComponent.exact h)))
  · intro c
    induction c using ConnectedComponent.ind with
    | _ a =>
      by_cases ha : a.val.Prime
      · exact ⟨some ⟨a, ha⟩, rfl⟩
      · exact ⟨none, ConnectedComponent.sound (composite_connected hn e a he ha)⟩

/-- The indicator basis of the Laplacian kernel, indexed by primes and the composite component. -/
noncomputable def laplacianKernelBasis {n : ℕ} (hn : 2 ≤ n) :
    Module.Basis (Option (PrimeVertex n)) ℝ (LinearMap.ker (laplacianMatrix n).mulVecLin) := by
  classical
  rw [laplacianMatrix, ← Matrix.toLin'_apply']
  exact (SimpleGraph.lapMatrix_ker_basis (nonCoprimeGraph n)).reindex (componentEquiv hn).symm

/-- The kernel has one dimension per prime and one for the composite component. -/
theorem laplacian_ker_finrank {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℝ (LinearMap.ker (laplacianMatrix n).mulVecLin) = primeCount n + 1 := by
  rw [Module.finrank_eq_card_basis (laplacianKernelBasis hn), Fintype.card_option, primeCount]

/-- At every positive index the prime condition is equivalent to Laplacian nullity at least two. -/
theorem legendre_iff_laplacian_ker_ge_two {n : ℕ} (hn : 1 ≤ n) :
    (∃ a : Vertex n, a.val.Prime) ↔
      2 ≤ Module.finrank ℝ (LinearMap.ker (laplacianMatrix n).mulVecLin) := by
  classical
  rw [legendre_iff_disconnected hn, laplacianMatrix, ← Matrix.toLin'_apply',
    ← card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
  let a : Vertex n := ⟨n ^ 2 + 1, ⟨by omega, by omega⟩⟩
  have hpos : 0 < Nat.card (nonCoprimeGraph n).ConnectedComponent :=
    Nat.card_pos_iff.mpr ⟨⟨(nonCoprimeGraph n).connectedComponentMk a⟩, inferInstance⟩
  rw [← card_connectedComponent_eq_one_iff, ← Nat.card_eq_fintype_card]
  omega

theorem prefixParameter_exists (n : ℕ) : ∃ s : ℕ, n ≤ s * (s + 1) :=
  ⟨n, by nlinarith⟩

/-- The least `s` whose product with its successor is at least `n`. -/
def prefixParameter (n : ℕ) : ℕ := Nat.find (prefixParameter_exists n)

private lemma prefixParameter_bounds {n : ℕ} (hn : 9 ≤ n) :
    let s := prefixParameter n
    3 ≤ s ∧ (s - 1) * s < n ∧ n ≤ s * (s + 1) := by
  let s := prefixParameter n
  have hhi : n ≤ s * (s + 1) := Nat.find_spec (prefixParameter_exists n)
  have hs : 3 ≤ s := by
    by_contra! h
    interval_cases s <;> omega
  have hlo : (s - 1) * (s - 1 + 1) < n :=
    Nat.lt_of_not_ge (Nat.find_min (prefixParameter_exists n) (show s - 1 < s by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at hlo
  exact ⟨hs, hlo, hhi⟩

private lemma uniform_shift {n d s : ℕ} (hn : 9 ≤ n) (hs : 3 ≤ s)
    (hslo : (s - 1) * s < n) (hshi : n ≤ s * (s + 1))
    (hdlo : 2 * n - 2 * s - 3 ≤ d) (hdhi : d ≤ 2 * n)
    (a : PrefixVertex n d) (ha : ¬ a.val.Prime) (hao : Odd a.val) :
    ∃ e, Even e.val ∧ (prefixGraph n d).Adj a e := by
  let p := a.val.minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt (above_one (by omega) a))
  have hpa : p ∣ a.val := Nat.minFac_dvd _
  have hpn : p ≤ n := minFac_le_n hdhi a ha
  have hp₂ := hp.two_le
  refine even_shift hao hp hpa ?_
  by_contra! hroom
  obtain ⟨hle, hgt⟩ := hroom
  let k := n - p
  have hnform : n = p + k := by dsimp [k]; omega
  have hk : k ≤ s + 1 := by omega
  have ha₁ := a.property.1
  obtain ⟨b, hb⟩ := hpa
  have hbase : p * (n + k) ≤ n ^ 2 := by rw [hnform]; nlinarith
  have hblt : n + k < b := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  let j := b - (n + k)
  have hj : 0 < j := by dsimp [j]; omega
  have hbform : b = n + k + j := by dsimp [j]; omega
  have hjmod : j % 2 = 0 := by
    have ⟨hpo, hbo⟩ := Nat.odd_mul.mp (show Odd (p * b) by rwa [← hb])
    have := Nat.odd_iff.mp hpo
    have := Nat.odd_iff.mp hbo
    omega
  have heq : a.val + k ^ 2 = n ^ 2 + j * p := by
    rw [hb, hbform, hnform]
    ring
  have hm : 2 * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
  have hpred : s - 1 + 1 = s := by omega
  have hlo : (s - 1) ^ 2 + (s - 1) < n := by
    have h : (s - 1) ^ 2 + (s - 1) = (s - 1) * s := by
      calc
        _ = (s - 1) * (s - 1 + 1) := by ring
        _ = _ := congrArg ((s - 1) * ·) hpred
    exact h.trans_lt hslo
  have hsl : s ^ 2 < n + s := by
    have h := congrArg (· * s) hpred
    rw [add_mul, one_mul, ← pow_two] at h
    omega
  have hks : s ≤ k := by
    by_contra! h
    have hk' : k ^ 2 ≤ (s - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  rcases (show k = s ∨ k = s + 1 by omega) with hks' | hks'
  · have hpbig : s ^ 2 < 3 * p := by
      have hh := Nat.mul_le_mul_right s hs
      nlinarith only [hsl, hnform, hks', hh]
    have hj₂ : j = 2 := by
      by_contra h
      have hj₄ : 4 * p ≤ j * p := Nat.mul_le_mul_right p (by omega)
      have hs' : k ^ 2 = s ^ 2 := by rw [hks']
      omega
    have hjp : j * p = 2 * p := by rw [hj₂]
    have hshi' : n ≤ s ^ 2 + s := by nlinarith only [hshi]
    have hr : n = s ^ 2 + s ∨ n + 1 = s ^ 2 + s ∨ n + 2 = s ^ 2 + s := by
      rw [hks'] at heq
      omega
    rcases hr with h | h | h
    · have h' : p = s * s := by rw [← pow_two]; omega
      exact Nat.not_prime_mul (by omega) (by omega) (h' ▸ hp)
    · have h' : p = (s - 1) * (s + 1) := by
        have hh : (s - 1) * (s + 1) = (s - 1) * s + (s - 1) := by ring
        have hsq : (s - 1) * s + s = s ^ 2 := by
          have hh' := congrArg (· * s) hpred
          rwa [add_mul, one_mul, ← pow_two] at hh'
        omega
      exact Nat.not_prime_mul (by omega) (by omega) (h' ▸ hp)
    · have hb' : b = s * (s + 2) := by
        rw [mul_add, ← pow_two]
        omega
      have hsdvd : s ∣ a.val := by
        rw [hb, hb', ← mul_assoc, mul_comm p s, mul_assoc]
        exact dvd_mul_right _ _
      have hmin : p ≤ s := Nat.minFac_le_of_dvd (by omega) hsdvd
      have hsq := Nat.mul_le_mul_right s hs
      nlinarith only [hmin, hsq, hnform, hks', h, hs]
  · have heq' : a.val = n ^ 2 + p := by omega
    have hpdvd : p ∣ k ^ 2 := by
      apply (Nat.dvd_add_iff_left (dvd_rfl : p ∣ p)).mpr
      rw [show k ^ 2 + p = j * p by omega]
      exact dvd_mul_left _ _
    have hpk : p ∣ k := hp.dvd_of_dvd_pow hpdvd
    have hkp : k < p := by
      rcases eq_or_lt_of_le hs with rfl | hs'
      · omega
      · have hh := Nat.mul_le_mul_right s (show 4 ≤ s by omega)
        nlinarith only [hsl, hnform, hks', hh, hs']
    exact (not_le_of_gt hkp) (Nat.le_of_dvd (by omega) hpk)

private lemma induced_composites_connected {n d : ℕ} (hn : 2 ≤ n) (hd : d ≤ 2 * n)
    (hwidth : 2 ≤ d)
    (hreach : ∀ a b : PrefixVertex n d, ¬ a.val.Prime → ¬ b.val.Prime →
      (prefixGraph n d).Reachable a b) :
    ((prefixGraph n d).induce {a | ¬ a.val.Prime}).Connected := by
  let e := firstEven n d hwidth
  rw [connected_iff]
  refine ⟨?_, ⟨⟨e, even_not_prime hn e (firstEven_even _ _ _)⟩⟩⟩
  intro a b
  obtain ⟨w⟩ := hreach a.val b.val a.property b.property
  have hw (v) (hv : v ∈ w.support) : v ∈ {u : PrefixVertex n d | ¬ u.val.Prime} := by
    intro hp
    have h := prime_reachable_eq hd hp (Walk.reachable_of_mem_support hv w.start_mem_support)
    exact a.property (h ▸ hp)
  exact (w.induce {a | ¬ a.val.Prime} hw).reachable

/-- The subgraph induced by the composites is connected. -/
theorem composite_induced_connected {n : ℕ} (hn : 2 ≤ n) :
    ((nonCoprimeGraph n).induce {a | ¬ a.val.Prime}).Connected :=
  induced_composites_connected hn le_rfl (by omega) (composite_connected hn)

/-- Every sufficiently long prefix has precisely the prime isolates and one composite component. -/
theorem prefix_transition_uniform {n d : ℕ} (hn : 9 ≤ n)
    (hdlo : 2 * n - 2 * prefixParameter n - 3 ≤ d) (hdhi : d ≤ 2 * n) :
    (∀ a : PrefixVertex n d, (∀ b, ¬ (prefixGraph n d).Adj a b) ↔ a.val.Prime) ∧
    ((prefixGraph n d).induce {a | ¬ a.val.Prime}).Connected := by
  obtain ⟨hs, hslo, hshi⟩ := prefixParameter_bounds hn
  let s := prefixParameter n
  change 3 ≤ s at hs
  change (s - 1) * s < n at hslo
  change 2 * n - 2 * s - 3 ≤ d at hdlo
  have hmul := Nat.mul_le_mul_right s (show 2 ≤ s - 1 by omega)
  have hd : 4 ≤ d := by omega
  have attach := uniform_shift hn hs hslo hshi hdlo hdhi
  refine ⟨fun a => ⟨?_, prime_isolated_prefix hdhi⟩,
    induced_composites_connected (by omega) hdhi (by omega) fun a b ha hb =>
      (composite_reach_bound attach a b ha hb).1⟩
  intro hi
  by_contra hc
  by_cases he : Even a.val
  · obtain ⟨e, h⟩ := even_has_neighbor hd a he
    exact hi e h
  · obtain ⟨e, _, h⟩ := attach a hc (Nat.not_even_iff_odd.mp he)
    exact hi e h

/-- A prefix contains the specified isolated composite. -/
def IsolatedComposite (n d m : ℕ) : Prop :=
  ∃ a : PrefixVertex n d, a.val = m ∧ ¬ a.val.Prime ∧ ∀ b, ¬ (prefixGraph n d).Adj a b

/-- Two distinct positive multiples of the same divisor are at least that divisor apart. -/
private lemma multiple_gap {p a b : ℕ} (h : a < b) (ha : p ∣ a) (hb : p ∣ b) :
    p ≤ b - a :=
  Nat.le_of_dvd (by omega) (Nat.dvd_sub hb ha)

/-- When both displayed factors are prime, the composite loses isolation exactly at the bound. -/
theorem prefix_transition_sharp_family (s : ℕ) (hs : 3 ≤ s)
    (hp : (s ^ 2 - 3).Prime) (hq : ((s + 1) ^ 2 - 2).Prime) :
    let n := s * (s + 1) - 3
    let d := 2 * n - 2 * s - 4
    prefixParameter n = s ∧ IsolatedComposite n d ((s ^ 2 - 3) * ((s + 1) ^ 2 - 2)) := by
  let p := s ^ 2 - 3
  let q := (s + 1) ^ 2 - 2
  let n := s * (s + 1) - 3
  let d := 2 * n - 2 * s - 4
  change prefixParameter n = s ∧ IsolatedComposite n d (p * q)
  have hsq : 9 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
  have hsq' : 16 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left (show 4 ≤ s + 1 by omega) 2
  have hp₀ : p + 3 = s ^ 2 := Nat.sub_add_cancel (by omega)
  have hq₀ : q + 2 = (s + 1) ^ 2 := Nat.sub_add_cancel (by omega)
  have hn₀ : n + 3 = s * (s + 1) := Nat.sub_add_cancel (by nlinarith only [hsq])
  have hn₁ : n = p + s := by nlinarith only [hn₀, hp₀]
  have hd₀ : d + 2 * s + 4 = 2 * n := by dsimp [d]; omega
  have hsearch : prefixParameter n = s := by
    rw [prefixParameter, Nat.find_eq_iff]
    refine ⟨by omega, fun m hm hmp => ?_⟩
    have hm' : m + 1 ≤ s := by omega
    have hmul := Nat.mul_le_mul_right s (show m ≤ s - 1 by omega)
    have hmul' := Nat.mul_le_mul_left m hm'
    have hpred : s - 1 + 1 = s := by omega
    have hpred' := congrArg (· * s) hpred
    simp only [add_mul, one_mul] at hpred'
    nlinarith only [hn₀, hmp, hmul, hmul', hpred', hs]
  have hpI : (p : ℤ) = (s : ℤ) ^ 2 - 3 := by zify at hp₀; linarith
  have hqI : (q : ℤ) = ((s : ℤ) + 1) ^ 2 - 2 := by zify at hq₀; linarith
  have hnI : (n : ℤ) = (s : ℤ) * ((s : ℤ) + 1) - 3 := by zify at hn₀; linarith
  have hdI : (d : ℤ) = 2 * (n : ℤ) - 2 * (s : ℤ) - 4 := by zify at hd₀; linarith
  have hgap : p * q + p = n ^ 2 + d + 1 := by
    zify
    rw [hpI, hqI, hdI, hnI]
    ring
  have hpq : p ≤ q := by nlinarith only [hp₀, hq₀, hs]
  let a : PrefixVertex n d := ⟨p * q, ⟨by omega, by omega⟩⟩
  have hp' : p.Prime := hp
  have hq' : q.Prime := hq
  refine ⟨hsearch, a, rfl, Nat.not_prime_mul hp'.ne_one hq'.ne_one, ?_⟩
  intro b h
  obtain ⟨r, hr, hra, hrb⟩ := Nat.Prime.not_coprime_iff_dvd.mp (not_coprime_of_adj h)
  have hrmin : p ≤ r := by
    rcases hr.dvd_mul.mp hra with hrp | hrq
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hp').mp hrp).symm
    · exact hpq.trans (le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq').mp hrq).symm)
  have hne : p * q ≠ b.val := fun he => h.1 (Subtype.ext he)
  have hb₁ := b.property.1
  have hb₂ := b.property.2
  rcases lt_or_gt_of_ne hne with hab | hba
  · have := hrmin.trans (multiple_gap hab hra hrb)
    omega
  · have := hrmin.trans (multiple_gap hba hrb hra)
    omega

/-- Four explicit witnesses one vertex below the uniform bound. -/
theorem prefix_transition_sharp_witnesses :
    IsolatedComposite 17 22 299 ∧ IsolatedComposite 69 118 4819 ∧
    IsolatedComposite 207 382 43039 ∧ IsolatedComposite 417 790 174283 :=
  ⟨(prefix_transition_sharp_family 4 (by decide) (by norm_num) (by norm_num)).2,
    (prefix_transition_sharp_family 8 (by decide) (by norm_num) (by norm_num)).2,
    (prefix_transition_sharp_family 14 (by decide) (by norm_num) (by norm_num)).2,
    (prefix_transition_sharp_family 20 (by decide) (by norm_num) (by norm_num)).2⟩

private def pairIndex (n : ℕ) (a : Vertex n) : Fin n :=
  ⟨(a.val - (n ^ 2 + 1)) / 2, by
    have hlo := a.property.1
    have hhi := a.property.2
    omega⟩

private lemma pair_cases (n : ℕ) (a : Vertex n) :
    a.val = n ^ 2 + 1 + 2 * (pairIndex n a).val ∨
    a.val = n ^ 2 + 2 + 2 * (pairIndex n a).val := by
  have := a.property.1
  dsimp [pairIndex]
  omega

private lemma coprime_of_gap {a b d : ℕ} (h : a + d = b) (hd : a.Coprime d) :
    a.Coprime b :=
  h ▸ Nat.coprime_self_add_right.mpr hd

private lemma ne_of_coprime {n : ℕ} (hn : 1 ≤ n) {a b : Vertex n}
    (h : a.val.Coprime b.val) : a ≠ b := by
  rintro rfl
  have : a.val = 1 := by simpa [Nat.Coprime] using h
  have := above_one hn a
  omega

private lemma pairIndex_injOn {n : ℕ} {K : Finset (Vertex n)}
    (hK : (nonCoprimeGraph n).IsClique K) :
    Set.InjOn (pairIndex n) (↑K : Set (Vertex n)) := by
  intro a ha b hb h
  by_contra hne
  have hidx := congrArg Fin.val h
  have hval : a.val ≠ b.val := fun he => hne (Subtype.ext he)
  have hc : ¬ a.val.Coprime b.val := not_coprime_of_adj (hK ha hb hne)
  rcases pair_cases n a with h₁ | h₁ <;> rcases pair_cases n b with h₂ | h₂
  · exact hval (by omega)
  · exact hc (coprime_of_gap (d := 1) (by omega) (Nat.coprime_one_right _))
  · exact hc (coprime_of_gap (d := 1) (by omega) (Nat.coprime_one_right _)).symm
  · exact hval (by omega)

/-- Each consecutive pair contributes at most one element of a clique. -/
theorem clique_card_le_n {n : ℕ} (K : Finset (Vertex n)) (hK : (nonCoprimeGraph n).IsClique K) :
    K.card ≤ n := by
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) (pairIndex n)
    (fun _ _ => Finset.mem_univ _) (pairIndex_injOn hK)

private lemma clique_fills_pair {n : ℕ} {K : Finset (Vertex n)}
    (hK : (nonCoprimeGraph n).IsClique K)
    (hcard : K.card = n) (i : Fin n) : ∃ a ∈ K, pairIndex n a = i := by
  have hU : K.image (pairIndex n) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn (pairIndex_injOn hK), Finset.card_univ, Fintype.card_fin, hcard]
  exact Finset.mem_image.mp (hU ▸ Finset.mem_univ i)

/-- The set of even vertices in the full interval. -/
def evenClique (n : ℕ) : Finset (Vertex n) := Finset.univ.filter fun a => Even a.val

private lemma mem_evenClique {n : ℕ} {a : Vertex n} : a ∈ evenClique n ↔ Even a.val := by
  simp [evenClique]

/-- Every pair contains exactly one even, and these evens form a clique of size `n`. -/
theorem even_clique_card (n : ℕ) :
    (nonCoprimeGraph n).IsClique (evenClique n) ∧ (evenClique n).card = n := by
  have hK : (nonCoprimeGraph n).IsClique (evenClique n) := fun _ ha _ hb hab =>
    adj_even hab (mem_evenClique.mp ha) (mem_evenClique.mp hb)
  refine ⟨hK, le_antisymm (clique_card_le_n _ hK) ?_⟩
  let e (i : Fin n) : Vertex n := ⟨n ^ 2 + 2 - n ^ 2 % 2 + 2 * i.val, by
    have := i.isLt
    constructor <;> omega⟩
  suffices h : (Finset.univ : Finset (Fin n)).card ≤ (evenClique n).card by simpa using h
  apply Finset.card_le_card_of_injOn e
  · intro i _
    apply mem_evenClique.mpr
    change Even (n ^ 2 + 2 - n ^ 2 % 2 + 2 * i.val)
    rw [Nat.even_iff]
    omega
  · intro i _ j _ h
    have hv := congrArg Subtype.val h
    change n ^ 2 + 2 - n ^ 2 % 2 + 2 * i.val = n ^ 2 + 2 - n ^ 2 % 2 + 2 * j.val at hv
    exact Fin.ext (by omega)

private lemma clique_excludes_coprime {n : ℕ} (hn : 1 ≤ n) {K : Finset (Vertex n)}
    (hK : (nonCoprimeGraph n).IsClique K) {a b : Vertex n}
    (ha : a ∈ K) (hb : b ∈ K) (hc : a.val.Coprime b.val) : False :=
  not_coprime_of_adj (hK ha hb (ne_of_coprime hn hc)) hc

private lemma clique_odd_endpoint {n : ℕ} (hn : 2 ≤ n) {K : Finset (Vertex n)}
    (hK : (nonCoprimeGraph n).IsClique K) (hcard : K.card = n)
    {a : Vertex n} (ha : a ∈ K) (hao : Odd a.val) :
    a.val = if Even (n ^ 2) then n ^ 2 + 1 else n ^ 2 + 2 * n := by
  have ham := Nat.odd_iff.mp hao
  have hi := (pairIndex n a).isLt
  by_cases hn' : Even (n ^ 2)
  · rw [ite_eq_left hn']
    have hnm := Nat.even_iff.mp hn'
    have hleft : a.val = n ^ 2 + 1 + 2 * (pairIndex n a).val := by
      rcases pair_cases n a with h | h <;> omega
    by_contra hne
    let j : Fin n := ⟨(pairIndex n a).val - 1, by omega⟩
    obtain ⟨b, hb, hbj⟩ := clique_fills_pair hK hcard j
    have hj : (pairIndex n b).val = (pairIndex n a).val - 1 := congrArg Fin.val hbj
    rcases pair_cases n b with h | h
    · have hbo : Odd b.val := Nat.odd_iff.mpr (by omega)
      exact clique_excludes_coprime (by omega) hK hb ha
        (coprime_of_gap (d := 2) (by omega) hbo.coprime_two_right)
    · exact clique_excludes_coprime (by omega) hK hb ha
        (coprime_of_gap (d := 1) (by omega) (Nat.coprime_one_right _))
  · rw [ite_eq_right hn']
    have hnm := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn')
    have hright : a.val = n ^ 2 + 2 + 2 * (pairIndex n a).val := by
      rcases pair_cases n a with h | h <;> omega
    by_contra hne
    let j : Fin n := ⟨(pairIndex n a).val + 1, by omega⟩
    obtain ⟨b, hb, hbj⟩ := clique_fills_pair hK hcard j
    have hj : (pairIndex n b).val = (pairIndex n a).val + 1 := congrArg Fin.val hbj
    rcases pair_cases n b with h | h
    · exact clique_excludes_coprime (by omega) hK ha hb
        (coprime_of_gap (d := 1) (by omega) (Nat.coprime_one_right _))
    · exact clique_excludes_coprime (by omega) hK ha hb
        (coprime_of_gap (d := 2) (by omega) hao.coprime_two_right)

private lemma mem_full_clique_of_even_gap {n : ℕ} (hn : 2 ≤ n) {K : Finset (Vertex n)}
    (hK : (nonCoprimeGraph n).IsClique K) (hcard : K.card = n) {a e : Vertex n}
    (ha : a ∈ K) (hao : Odd a.val) (he : Even e.val)
    (hgap : a.val + 2 ≤ e.val ∨ e.val + 2 ≤ a.val) : e ∈ K := by
  obtain ⟨b, hb, hbi⟩ := clique_fills_pair hK hcard (pairIndex n e)
  have hi := congrArg Fin.val hbi
  have hbe : Even b.val := by
    by_contra h
    have hab := (clique_odd_endpoint hn hK hcard ha hao)
    have hba := clique_odd_endpoint hn hK hcard hb (Nat.not_even_iff_odd.mp h)
    have h₁ := pair_cases n b
    have h₂ := pair_cases n e
    omega
  have hb' := Nat.even_iff.mp hbe
  have he' := Nat.even_iff.mp he
  have h₁ := pair_cases n b
  have h₂ := pair_cases n e
  exact (Subtype.ext (show b.val = e.val by omega)) ▸ hb

/-- Apart from index three, every maximum clique consists exactly of the even vertices. -/
theorem even_clique_unique {n : ℕ} (hn : 2 ≤ n) (hn₃ : n ≠ 3)
    (K : Finset (Vertex n)) (hK : (nonCoprimeGraph n).IsClique K) (hcard : K.card = n) :
    K = evenClique n := by
  apply Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, (even_clique_card n).2])
  intro a ha
  apply mem_evenClique.mpr
  by_contra hae
  have hao := Nat.not_even_iff_odd.mp hae
  have hend := clique_odd_endpoint hn hK hcard ha hao
  by_cases hn' : Even (n ^ 2)
  · rw [ite_eq_left hn'] at hend
    let e : Vertex n := ⟨n ^ 2 + 4, ⟨by omega, by omega⟩⟩
    have he : Even e.val := hn'.add (by decide : Even 4)
    have hgap : a.val + 3 = e.val := by change _ = n ^ 2 + 4; omega
    have hce : a.val.Coprime 3 := by
      apply Nat.coprime_comm.mp
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      rw [Nat.dvd_iff_mod_eq_zero, hend, Nat.add_mod, Nat.pow_mod]
      have hmod := Nat.mod_lt n (by decide : 0 < 3)
      interval_cases (n % 3) <;> decide
    exact clique_excludes_coprime (by omega) hK ha
      (mem_full_clique_of_even_gap hn hK hcard ha hao he (Or.inl (by omega)))
      (coprime_of_gap hgap hce)
  · rw [ite_eq_right hn'] at hend
    have hno : Odd n := by
      apply Nat.not_even_iff_odd.mp
      exact fun he => hn' (he.pow_of_ne_zero (by decide))
    have hnmod := Nat.odd_iff.mp hno
    have hn₅ : 5 ≤ n := by omega
    let d := n - 2
    have hdodd : Odd d := Nat.odd_iff.mpr (by dsimp [d]; omega)
    have hd₃ : 3 ≤ d := by dsimp [d]; omega
    let e : Vertex n := ⟨a.val - d, by
      dsimp [d]
      constructor <;> omega⟩
    have hgap : e.val + d = a.val := by change a.val - d + d = a.val; dsimp [d]; omega
    have he : Even e.val := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp hao
      have := Nat.odd_iff.mp hdodd
      omega
    have h₂ : d.Coprime 2 := hdodd.coprime_two_right
    have h₄ : d.Coprime 4 := h₂.mul_right h₂
    have hdn : n = d + 2 := by dsimp [d]; omega
    have hdn' : n + 2 = d + 4 := by omega
    have hc : d.Coprime a.val := by
      rw [hend, show n ^ 2 + 2 * n = n * (n + 2) by ring]
      exact ((hdn ▸ Nat.coprime_self_add_right.mpr h₂) : d.Coprime n).mul_right
        (hdn' ▸ Nat.coprime_self_add_right.mpr h₄)
    have hec : e.val.Coprime a.val := by
      have h : d.Coprime (d + e.val) := by rwa [add_comm, hgap]
      exact coprime_of_gap hgap (Nat.coprime_self_add_right.mp h).symm
    exact clique_excludes_coprime (by omega) hK
      (mem_full_clique_of_even_gap hn hK hcard ha hao he (Or.inr (by omega))) ha hec

/-- The extra maximum clique at index three. -/
theorem clique_anomaly_three :
    let a : Vertex 3 := ⟨10, by decide⟩
    let b : Vertex 3 := ⟨12, by decide⟩
    let c : Vertex 3 := ⟨15, by decide⟩
    let K : Finset (Vertex 3) := {a, b, c}
    (nonCoprimeGraph 3).IsClique K ∧ K.card = 3 ∧ K ≠ evenClique 3 := by
  intro a b c K
  refine ⟨?_, by decide, ?_⟩
  · intro u hu v hv huv
    change u ∈ K at hu
    change v ∈ K at hv
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (huv rfl).elim | decide
  · intro h
    have hc : c ∈ K := by decide
    have he := mem_evenClique.mp (h ▸ hc)
    exact (by decide : ¬ Even 15) he

/-- The listed cycle is induced, and the step-two order is induced in the complement. -/
theorem coprimality_induced_C5_twenty :
    let v : Fin 5 → Vertex 20 :=
      ![⟨403, by decide⟩, ⟨429, by decide⟩, ⟨405, by decide⟩,
        ⟨410, by decide⟩, ⟨434, by decide⟩]
    Function.Injective v ∧
    (∀ i j, (nonCoprimeGraph 20).Adj (v i) (v j) ↔ i + 1 = j ∨ j + 1 = i) ∧
    (∀ i j, (nonCoprimeGraph 20)ᶜ.Adj (v (2 * i)) (v (2 * j)) ↔ i + 1 = j ∨ j + 1 = i) := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide

end LegendreConjecture.CoprimalityTopology
