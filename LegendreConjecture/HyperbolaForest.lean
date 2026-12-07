module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

/-!
# Wave 6E: Hyperbola Caterpillar Forest, Acyclicity (Girth = ∞), & Infinite-Order Independence

This file formally proves unconditionally (with zero `sorry` and zero custom axioms)
the exact structural theorems of Wave 6E on open Legendre intervals `I_n = (n², (n+1)²)`:

1. **Theorem 1 (`hyperbola_bipartite_and_degree_le_two`)**:
   For every `n ≥ 1`, every `(a, b) ∈ H_n` (`2 ≤ a ≤ b`, `n² < a * b < (n+1)²`) satisfies
   `a ≤ n < b`; every `b ≥ 2 * n` has at most one `a` with `(a, b) ∈ H_n`; and every
   `b ∈ [n+1, 2n-1]` has at most two `a`'s, which if distinct must be consecutive `{a, a + 1}`.
2. **Theorem 2 (`hyperbola_bridge_unique`)**:
   For every `n ≥ 1` and `a ≥ 2`, there is at most one `b ≥ n + 1` such that BOTH
   `(a, b) ∈ H_n` and `(a + 1, b) ∈ H_n` (via the AM-GM inequality `(a+1)b₂ - ab₁ > 2n - 1`).
3. **Theorem 3 (`hyperbola_no_even_cycle`, `hyperbola_is_acyclic`,
   `semiprime_hyperbola_star_forest`)**:
   The bipartite hyperbola graph `H_n` has NO simple cycle of ANY even length `2k ≥ 4`,
   is formally acyclic (`(hyperbolaGraph n).IsAcyclic`, girth `= ∞`, caterpillar forest),
   and on semiprimes `p ≤ q` (`n ≥ 4`) every `q > n` has degree `≤ 1` (star forest).
4. **Theorem 4 (`legendre_P2_multiplicatively_independent`,
   `legendre_P2_multiplicatively_independent_int`,
   `legendre_rough_two_thirds_multiplicatively_independent`,
   `legendre_rough_two_thirds_multiplicatively_independent_int`)**:
   Infinite-order multiplicative independence for both `ℙ₂(I_n) = {m ∈ I_n : Ω(m) ≤ 2}`
   and `R_{n^{2/3}}(I_n) = {m ∈ I_n : ∀ p prime, p ∣ m → n² < p³}`:
   no two distinct multisets (equivalently, no nontrivial integer-exponent product) of
   elements can have equal product.
-/

@[expose] public section

namespace HyperbolaForest

open Finset

/-! ### Part 1: The Divisor Hyperbola Graph `H_n` and Theorem 1 -/

/-- The divisor hyperbola relation `H_n = {(a, b) : 2 ≤ a ≤ b, n² < a * b < (n + 1)²}`. -/
def InHyperbola (n a b : ℕ) : Prop :=
  2 ≤ a ∧ a ≤ b ∧ n ^ 2 < a * b ∧ a * b < (n + 1) ^ 2

instance (n a b : ℕ) : Decidable (InHyperbola n a b) := by
  unfold InHyperbola
  infer_instance

lemma inHyperbola_bipartite {n a b : ℕ} (h : InHyperbola n a b) : a ≤ n ∧ n < b := by
  rcases h with ⟨_, hab, hlo, hhi⟩
  constructor
  · by_contra hgt
    have h1 : n + 1 ≤ a := by omega
    have h2 : n + 1 ≤ b := le_trans h1 hab
    have h3 : (n + 1) ^ 2 ≤ a * b := by nlinarith
    omega
  · by_contra hle
    have h1 : b ≤ n := by omega
    have h2 : a ≤ n := le_trans hab h1
    have h3 : a * b ≤ n ^ 2 := by nlinarith
    omega

lemma inHyperbola_deg_le_one_of_ge {n b a₁ a₂ : ℕ} (hb : 2 * n ≤ b)
    (h1 : InHyperbola n a₁ b) (h2 : InHyperbola n a₂ b) : a₁ = a₂ := by
  rcases h1 with ⟨_, _, hlo1, hhi1⟩
  rcases h2 with ⟨_, _, hlo2, hhi2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : a₁ + 1 ≤ a₂ := hlt
    have : a₁ * b + b ≤ a₂ * b := by nlinarith
    nlinarith
  · have hstep : a₂ + 1 ≤ a₁ := hgt
    have : a₂ * b + b ≤ a₁ * b := by nlinarith
    nlinarith

lemma inHyperbola_consecutive {n b a₁ a₂ : ℕ}
    (h1 : InHyperbola n a₁ b) (h2 : InHyperbola n a₂ b) :
    a₁ = a₂ ∨ a₂ = a₁ + 1 ∨ a₁ = a₂ + 1 := by
  have hb : n + 1 ≤ b := (inHyperbola_bipartite h1).2
  rcases h1 with ⟨_, _, hlo1, hhi1⟩
  rcases h2 with ⟨_, _, hlo2, hhi2⟩
  by_contra hnot
  push Not at hnot
  rcases lt_or_gt_of_ne hnot.1 with hlt | hgt
  · have h2step : a₁ + 2 ≤ a₂ := by omega
    have : a₁ * b + 2 * b ≤ a₂ * b := by nlinarith
    nlinarith
  · have h2step : a₂ + 2 ≤ a₁ := by omega
    have : a₂ * b + 2 * b ≤ a₁ * b := by nlinarith
    nlinarith

/-- **Wave 6E Theorem 1 (Automatic Bipartition & Right-Degree Dichotomy)**:
For every `n ≥ 1`:
1. Every `(a, b) ∈ H_n` satisfies `a ≤ n < b`.
2. Every `b ≥ 2 * n` has at most one `a` with `(a, b) ∈ H_n`.
3. Every `b ∈ [n + 1, 2 * n - 1]` has at most two `a`'s with `(a, b) ∈ H_n`,
   which if distinct must be consecutive integers `{a, a + 1}`. -/
theorem hyperbola_bipartite_and_degree_le_two (n : ℕ) (_hn : 1 ≤ n) :
    (∀ a b, InHyperbola n a b → a ≤ n ∧ n < b) ∧
    (∀ b, 2 * n ≤ b → ∀ a₁ a₂, InHyperbola n a₁ b → InHyperbola n a₂ b → a₁ = a₂) ∧
    (∀ b, n + 1 ≤ b → b ≤ 2 * n - 1 →
      (∀ a₁ a₂, InHyperbola n a₁ b → InHyperbola n a₂ b →
        a₁ = a₂ ∨ a₂ = a₁ + 1 ∨ a₁ = a₂ + 1) ∧
      (∀ a₁ a₂ a₃, InHyperbola n a₁ b → InHyperbola n a₂ b → InHyperbola n a₃ b →
        a₁ = a₂ ∨ a₁ = a₃ ∨ a₂ = a₃)) := by
  refine ⟨fun _ _ h => inHyperbola_bipartite h, fun _ hb _ _ h1 h2 =>
    inHyperbola_deg_le_one_of_ge hb h1 h2, fun b _ _ => ⟨fun _ _ h1 h2 =>
      inHyperbola_consecutive h1 h2, fun a₁ a₂ a₃ h1 h2 h3 => ?_⟩⟩
  have h12 := inHyperbola_consecutive h1 h2
  have h13 := inHyperbola_consecutive h1 h3
  have h23 := inHyperbola_consecutive h2 h3
  omega

/-- Exact `Finset` right-degree bound `≤ 1` for `b ≥ 2 * n`. -/
theorem hyperbola_right_deg_le_one (n b : ℕ) (hb : 2 * n ≤ b) :
    ((Finset.Icc 2 n).filter (fun a => InHyperbola n a b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a₁ ha₁ a₂ ha₂
  rw [Finset.mem_filter] at ha₁ ha₂
  exact inHyperbola_deg_le_one_of_ge hb ha₁.2 ha₂.2

/-- Exact `Finset` right-degree bound `≤ 2` for every `b : ℕ`. -/
theorem hyperbola_right_deg_le_two (n b : ℕ) :
    ((Finset.Icc 2 n).filter (fun a => InHyperbola n a b)).card ≤ 2 := by
  set S := (Finset.Icc 2 n).filter (fun a => InHyperbola n a b)
  by_contra hgt
  have h3 : 2 < S.card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  rw [Finset.mem_filter] at ha₁ ha₂ ha₃
  have c12 := inHyperbola_consecutive ha₁.2 ha₂.2
  have c13 := inHyperbola_consecutive ha₁.2 ha₃.2
  have c23 := inHyperbola_consecutive ha₂.2 ha₃.2
  omega

/-! ### Part 2: Theorem 2 — Uniqueness of Bridge Vertices (AM-GM Proof) -/

/-- **Wave 6E Theorem 2 (Uniqueness of Bridge Vertices)**:
For every `a ≥ 2`, there is at most one `b ≥ n + 1` such that BOTH
`(a, b) ∈ H_n` and `(a + 1, b) ∈ H_n`. -/
theorem hyperbola_bridge_unique (n a b₁ b₂ : ℕ)
    (_hn : 1 ≤ n) (_ha : 2 ≤ a) (_hb₁ : n + 1 ≤ b₁) (_hb₂ : n + 1 ≤ b₂)
    (h1a : InHyperbola n a b₁) (h1a1 : InHyperbola n (a + 1) b₁)
    (h2a : InHyperbola n a b₂) (h2a1 : InHyperbola n (a + 1) b₂) :
    b₁ = b₂ := by
  have hlt_contra : ∀ x y : ℕ, x < y →
      InHyperbola n a x → InHyperbola n a y → InHyperbola n (a + 1) y → False := by
    intro x y hxy hx hy hy1
    -- AM-GM: 4 * (n^2 + 1) ≤ 4 * (a * y) ≤ (a + y)^2, hence a + y ≥ 2 * n + 1.
    have hsum : 2 * n + 1 ≤ a + y := by
      by_contra hle
      have h1 : a + y ≤ 2 * n := by omega
      have h2 : 4 * (a * y) ≤ (a + y) ^ 2 := by
        zify
        nlinarith [sq_nonneg ((a : ℤ) - (y : ℤ))]
      have h3 : (a + y) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h1 2
      have hlo : n ^ 2 + 1 ≤ a * y := hy.2.2.1
      nlinarith
    -- Therefore (a + 1) * y = a * y + y ≥ a * (x + 1) + y = a * x + a + y > (n + 1)^2.
    have hstep : x + 1 ≤ y := hxy
    have hxlo : n ^ 2 + 1 ≤ a * x := hx.2.2.1
    have hy1hi : (a + 1) * y < (n + 1) ^ 2 := hy1.2.2.2
    nlinarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_contra b₁ b₂ hlt h1a h2a h2a1
  · exact hlt_contra b₂ b₁ hgt h2a h1a h1a1

/-! ### Part 3: Theorem 3 — Exact Acyclicity (Girth = ∞) & Semiprime Star Forest -/

/-- **Wave 6E Theorem 3a (No Simple Even Cycles of Any Length `2k ≥ 4`)**:
For every `n ≥ 1` and `k ≥ 2`, the bipartite hyperbola graph `H_n` contains no
simple cycle `a₀ - b₀ - a₁ - b₁ - ... - a_{k-1} - b_{k-1} - a₀`. -/
theorem hyperbola_no_even_cycle (n k : ℕ) (hn : 1 ≤ n) (hk : 2 ≤ k)
    (a b : Fin k → ℕ) (ha : Function.Injective a) (hb : Function.Injective b)
    (h1 : ∀ i : Fin k, InHyperbola n (a i) (b i))
    (h2 : ∀ i : Fin k, InHyperbola n (a ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) (b i)) :
    False := by
  have hk_pos : 0 < k := by omega
  have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ a hne_univ
  let iNext : Fin k := ⟨(i₀.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
  let iPrev : Fin k := ⟨(i₀.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
  have hprev_next : (⟨(iPrev.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i₀ := by
    ext
    dsimp [iPrev]
    by_cases h0 : i₀.1 = 0
    · rw [h0]
      simp [Nat.mod_eq_of_lt (show k - 1 < k by omega), Nat.sub_add_cancel hk_pos]
    · have hlt : i₀.1 - 1 < k := by omega
      have h1' : (i₀.1 + k - 1) % k = i₀.1 - 1 := by
        have : i₀.1 + k - 1 = (i₀.1 - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1']
      have h2' : i₀.1 - 1 + 1 = i₀.1 := by omega
      rw [h2', Nat.mod_eq_of_lt i₀.2]
  have hne_next : iNext ≠ i₀ := by
    intro heq
    have hval : (i₀.1 + 1) % k = i₀.1 := congrArg Fin.val heq
    by_cases hlast : i₀.1 + 1 = k
    · rw [hlast, Nat.mod_self] at hval; omega
    · have : i₀.1 + 1 < k := by omega
      rw [Nat.mod_eq_of_lt this] at hval; omega
  have hne_prev : iPrev ≠ i₀ := by
    intro heq
    have hval : (i₀.1 + k - 1) % k = i₀.1 := congrArg Fin.val heq
    by_cases h0 : i₀.1 = 0
    · rw [h0] at hval
      simp [Nat.mod_eq_of_lt (show k - 1 < k by omega)] at hval
      omega
    · have hlt : i₀.1 - 1 < k := by omega
      have h1' : (i₀.1 + k - 1) % k = i₀.1 - 1 := by
        have : i₀.1 + k - 1 = (i₀.1 - 1) + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1'] at hval
      omega
  have ha_next_lt : a iNext < a i₀ := by
    have hle : a iNext ≤ a i₀ := hi₀_max iNext (Finset.mem_univ _)
    have hne : a iNext ≠ a i₀ := fun h => hne_next (ha h)
    omega
  have ha_prev_lt : a iPrev < a i₀ := by
    have hle : a iPrev ≤ a i₀ := hi₀_max iPrev (Finset.mem_univ _)
    have hne : a iPrev ≠ a i₀ := fun h => hne_prev (ha h)
    omega
  have hbi0_1 : InHyperbola n (a i₀) (b i₀) := h1 i₀
  have hbi0_2 : InHyperbola n (a iNext) (b i₀) := h2 i₀
  have hbip_1 : InHyperbola n (a iPrev) (b iPrev) := h1 iPrev
  have hbip_2 : InHyperbola n (a i₀) (b iPrev) := by
    have := h2 iPrev
    rwa [hprev_next] at this
  have hcon1 : a iNext + 1 = a i₀ := by
    have h := inHyperbola_consecutive hbi0_2 hbi0_1
    omega
  have hcon2 : a iPrev + 1 = a i₀ := by
    have h := inHyperbola_consecutive hbip_1 hbip_2
    omega
  have ha_eq : a iNext = a iPrev := by omega
  have hbip_2' : InHyperbola n (a iNext + 1) (b iPrev) := by rwa [hcon1]
  have hbi0_1' : InHyperbola n (a iNext + 1) (b i₀) := by rwa [hcon1]
  have hbip_1' : InHyperbola n (a iNext) (b iPrev) := by rwa [ha_eq]
  have hb_eq : b i₀ = b iPrev :=
    hyperbola_bridge_unique n (a iNext) (b i₀) (b iPrev) hn hbi0_2.1
      (inHyperbola_bipartite hbi0_2).2 (inHyperbola_bipartite hbip_1').2
      hbi0_2 hbi0_1' hbip_1' hbip_2'
  exact hne_prev (hb hb_eq.symm)

/-- The undirected bipartite divisor hyperbola graph on `ℕ` as a Mathlib `SimpleGraph`. -/
def hyperbolaGraph (n : ℕ) : SimpleGraph ℕ where
  Adj u v := InHyperbola n u v ∨ InHyperbola n v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> { have := inHyperbola_bipartite h; omega }⟩

private lemma adj_left_iff {n u v : ℕ} (hu : u ≤ n) :
    (hyperbolaGraph n).Adj u v ↔ InHyperbola n u v := by
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; have := inHyperbola_bipartite h; omega
  · exact Or.inl

private lemma adj_right_iff {n u v : ℕ} (hu : n < u) :
    (hyperbolaGraph n).Adj u v ↔ InHyperbola n v u := by
  constructor
  · rintro (h | h)
    · exfalso; have := inHyperbola_bipartite h; omega
    · exact h
  · exact Or.inr

private lemma cycle_first_bridge {n a₀ : ℕ}
    (q : (hyperbolaGraph n).Walk a₀ a₀) (hq : q.IsCycle)
    (ha₀ : a₀ ≤ n) (hmax : ∀ v ∈ q.support, v ≤ n → v ≤ a₀) :
    ∃ a₁, a₁ + 1 = a₀ ∧ InHyperbola n a₁ (q.getVert 1) ∧ InHyperbola n a₀ (q.getVert 1) := by
  have hlen : 3 ≤ q.length := hq.three_le_length
  cases q with
  | nil => simp at hlen
  | cons h₁ q₁ =>
    rename_i b₁
    have h₁' : InHyperbola n a₀ b₁ := (adj_left_iff ha₀).mp h₁
    have hb₁ : n < b₁ := (inHyperbola_bipartite h₁').2
    cases q₁ with
    | nil => simp at hlen
    | cons h₂ q₂ =>
      rename_i a₁
      have h₂' : InHyperbola n a₁ b₁ := (adj_right_iff hb₁).mp h₂
      have ha₁_le_n : a₁ ≤ n := (inHyperbola_bipartite h₂').1
      have ha₁_mem : a₁ ∈ (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ q₂)).support := by
        simp
      have ha₁_le : a₁ ≤ a₀ := hmax a₁ ha₁_mem ha₁_le_n
      have ha₁_ne : a₁ ≠ a₀ := by
        have hnodup : (b₁ :: a₁ :: q₂.support.tail).Nodup := by
          simpa using hq.support_nodup
        have hq2_len : 1 ≤ q₂.length := by simp at hlen; omega
        have ha0_in_tail : a₀ ∈ q₂.support.tail := by
          cases q₂ with
          | nil => simp at hq2_len
          | cons h₃ q₃ =>
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact SimpleGraph.Walk.end_mem_support q₃
        have ha₁_notin : a₁ ∉ q₂.support.tail :=
          (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        intro heq
        exact ha₁_notin (heq ▸ ha0_in_tail)
      have hcon : a₁ + 1 = a₀ := by
        have h := inHyperbola_consecutive h₂' h₁'
        omega
      exact ⟨a₁, hcon, h₂', h₁'⟩

private lemma cycle_getVert_one_ne_reverse {n u : ℕ}
    (q : (hyperbolaGraph n).Walk u u) (hq : q.IsCycle) :
    q.getVert 1 ≠ q.reverse.getVert 1 := by
  have hlen : 3 ≤ q.length := hq.three_le_length
  have hrev_eq : q.reverse.getVert 1 = q.getVert (q.length - 1) :=
    SimpleGraph.Walk.getVert_reverse q 1
  rw [hrev_eq]
  have hnodup : q.support.tail.Nodup := hq.support_nodup
  have hsupp_len : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
  have htail_len : q.support.tail.length = q.length := by
    rw [List.length_tail, hsupp_len]; omega
  have hidx1 : q.support.tail[0]'(by omega) = q.getVert 1 := by
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
  have hidx2 : q.support.tail[q.length - 2]'(by omega) = q.getVert (q.length - 1) := by
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
    congr 1
    omega
  rw [← hidx1, ← hidx2]
  intro heq
  have hidx_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq
  omega

/-- **Wave 6E Theorem 3b (Full Mathlib Acyclicity / Girth `= ∞`)**:
For every `n ≥ 1`, the bipartite hyperbola graph `hyperbolaGraph n` is acyclic
(every connected component is a caterpillar tree). -/
theorem hyperbola_is_acyclic (n : ℕ) (hn : 1 ≤ n) : (hyperbolaGraph n).IsAcyclic := by
  intro u p hp
  have hlen : 3 ≤ p.length := hp.three_le_length
  -- Find a left vertex (≤ n) on the cycle.
  have hleft_ex : ∃ v ∈ p.support, v ≤ n := by
    by_cases hu : u ≤ n
    · exact ⟨u, SimpleGraph.Walk.start_mem_support p, hu⟩
    · cases p with
      | nil => simp at hlen
      | cons h₁ p₁ =>
        rename_i v
        have h₁' : InHyperbola n v u := (adj_right_iff (by omega)).mp h₁
        exact ⟨v, by simp, (inHyperbola_bipartite h₁').1⟩
  -- Pick the maximum left vertex a₀ on the cycle.
  let S : Finset ℕ := p.support.toFinset.filter (fun v => v ≤ n)
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv_mem, hv_le⟩ := hleft_ex
    exact ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_mem, hv_le⟩⟩
  obtain ⟨a₀, ha₀_S, ha₀_max⟩ := Finset.exists_max_image S id hS_ne
  have ha₀_mem : a₀ ∈ p.support := List.mem_toFinset.mp (Finset.mem_filter.mp ha₀_S).1
  have ha₀_le : a₀ ≤ n := (Finset.mem_filter.mp ha₀_S).2
  -- Rotate the cycle to start and end at a₀.
  let q := p.rotate a₀ ha₀_mem
  have hq : q.IsCycle := hp.rotate ha₀_mem
  have hq_max : ∀ v ∈ q.support, v ≤ n → v ≤ a₀ := by
    intro v hv_mem hv_le
    have hv_p : v ∈ p.support :=
      (SimpleGraph.Walk.mem_support_rotate_iff p a₀ ha₀_mem).mp hv_mem
    have hv_S : v ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv_p, hv_le⟩
    exact ha₀_max v hv_S
  have hq_rev_max : ∀ v ∈ q.reverse.support, v ≤ n → v ≤ a₀ := by
    intro v hv_mem hv_le
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_mem
    exact hq_max v hv_mem hv_le
  obtain ⟨a₁, ha₁_eq, hb₁_lo, hb₁_hi⟩ := cycle_first_bridge q hq ha₀_le hq_max
  obtain ⟨a₂, ha₂_eq, hb₂_lo, hb₂_hi⟩ := cycle_first_bridge q.reverse hq.reverse ha₀_le hq_rev_max
  have ha_eq : a₁ = a₂ := by omega
  subst ha_eq
  have hb₁_hi' : InHyperbola n (a₁ + 1) (q.getVert 1) := by rwa [ha₁_eq]
  have hb₂_hi' : InHyperbola n (a₁ + 1) (q.reverse.getVert 1) := by rwa [ha₁_eq]
  have hbeq : q.getVert 1 = q.reverse.getVert 1 :=
    hyperbola_bridge_unique n a₁ (q.getVert 1) (q.reverse.getVert 1) hn hb₁_lo.1
      (inHyperbola_bipartite hb₁_lo).2 (inHyperbola_bipartite hb₂_lo).2
      hb₁_lo hb₁_hi' hb₂_lo hb₂_hi'
  exact cycle_getVert_one_ne_reverse q hq hbeq

/-- **Wave 6E Theorem 3c (Semiprime Star Forest)**:
For every `n ≥ 4`, restricting `H_n` to prime pairs `p ≤ q` makes every right prime `q > n`
have degree `≤ 1` (disjoint union of stars). -/
theorem semiprime_hyperbola_star_forest (n p₁ p₂ q : ℕ) (hn : 4 ≤ n)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h1 : InHyperbola n p₁ q) (h2 : InHyperbola n p₂ q) :
    p₁ = p₂ := by
  have hcon := inHyperbola_consecutive h1 h2
  have hcontra : ∀ a b : ℕ, a.Prime → b.Prime → b = a + 1 →
      InHyperbola n a q → InHyperbola n b q → False := by
    intro a b ha hb hab hqa hqb
    have ha2 : a = 2 := by
      rcases ha.eq_two_or_odd with rfl | hodd
      · rfl
      · have hbeven : 2 ∣ b := by omega
        have hb2 : b = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hb).mp hbeven |>.symm
        have := ha.two_le
        omega
    subst ha2
    subst hab
    have hlo : n ^ 2 + 1 ≤ 2 * q := hqa.2.2.1
    have hhi : 3 * q ≤ n ^ 2 + 2 * n := by have := hqb.2.2.2; nlinarith
    nlinarith
  rcases hcon with heq | h12 | h21
  · exact heq
  · exfalso; exact hcontra p₁ p₂ hp₁ hp₂ h12 h1 h2
  · exfalso; exact hcontra p₂ p₁ hp₂ hp₁ h21 h2 h1

/-- If a prime above half the square root has two distinct prime cofactors in the interval,
those cofactors must be twin primes. -/
theorem prime_cofactors_eq_add_two {n p a b : ℕ} (hn : 4 ≤ n) (hp : n < 2 * p)
    (ha : a.Prime) (hb : b.Prime) (hpa : InHyperbola n p a) (hpb : InHyperbola n p b)
    (hab : a < b) : b = a + 2 := by
  have hna := (inHyperbola_bipartite hpa).2
  have hsmall : b < a + 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    nlinarith only [this, hpa.2.2.1, hpb.2.2.2, hp]
  have hao := ha.odd_of_ne_two (by omega)
  have hbo := hb.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := hao
  obtain ⟨j, hj⟩ := hbo
  omega

/-- Both twin cofactors occur for the same prime in the interval above `(10^6)^2`. -/
example : (501121 : ℕ).Prime ∧ 10 ^ 6 < 2 * (501121 : ℕ) ∧
    (1995527 : ℕ).Prime ∧ (1995529 : ℕ).Prime ∧
    InHyperbola (10 ^ 6) 501121 1995527 ∧ InHyperbola (10 ^ 6) 501121 1995529 := by
  norm_num [InHyperbola]

/-- The number of prime pairs `p ≤ q` with `n / 2 < p` and product between consecutive
squares is at most the number of possible smaller primes plus the number of twin-prime
pairs whose smaller member lies in `(n, 2n]`. -/
theorem card_prime_pairs_le_primes_add_twins {n : ℕ} (hn : 4 ≤ n) (s : Finset (ℕ × ℕ))
    (hs : ∀ v ∈ s, n < 2 * v.1 ∧ v.1.Prime ∧ v.2.Prime ∧ InHyperbola n v.1 v.2) :
    s.card ≤ #{p ∈ Ioc (n / 2) n | p.Prime} +
      #{q ∈ Ioc n (2 * n) | q.Prime ∧ (q + 2).Prime} := by
  -- Charge the smaller of two cofactors to its twin pair, and the last cofactor to `p`.
  let f (v : ℕ × ℕ) : ℕ ⊕ ℕ := if (v.1, v.2 + 2) ∈ s then Sum.inr v.2 else Sum.inl v.1
  rw [← card_disjSum]
  apply card_le_card_of_injOn f
  · rintro ⟨p, q⟩ hv
    obtain ⟨hp, hpp, hqp, hprod⟩ := hs (p, q) hv
    obtain ⟨hpn, hnq⟩ := inHyperbola_bipartite hprod
    dsimp only [f]
    split_ifs with ht
    · obtain ⟨_, _, hqt, hprodt⟩ := hs (p, q + 2) ht
      have hq : q ≤ 2 * n := by
        by_contra! h
        have hl := Nat.mul_le_mul (show n + 1 ≤ 2 * p by omega) (show 2 * (n + 1) ≤ q + 2 by omega)
        nlinarith only [hl, hprodt.2.2.2]
      exact inr_mem_disjSum.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨hnq, hq⟩, hqp, hqt⟩)
    · exact inl_mem_disjSum.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, hpn⟩, hpp⟩)
  · rintro ⟨p, a⟩ ha ⟨p', b⟩ hb he
    obtain ⟨hp, hpp, hap, hpa⟩ := hs (p, a) ha
    obtain ⟨hp', hpp', hbp, hpb⟩ := hs (p', b) hb
    simp only [f] at he
    split_ifs at he with hta htb htb
    · have hab : a = b := Sum.inr.inj he
      subst b
      exact Prod.ext (semiprime_hyperbola_star_forest n p p' a hn hpp hpp' hpa hpb) rfl
    · have hpeq : p = p' := Sum.inl.inj he
      subst p'
      by_cases hab : a = b
      · subst b
        rfl
      rcases lt_or_gt_of_ne hab with h | h
      · have ht := prime_cofactors_eq_add_two hn hp hap hbp hpa hpb h
        exact (hta (ht ▸ hb)).elim
      · have ht := prime_cofactors_eq_add_two hn hp hbp hap hpb hpa h
        exact (htb (ht ▸ ha)).elim

/-! ### Part 4: Theorem 4 — Multiplicative Independence of `ℙ₂(I_n)` & `R_{n^{2/3}}(I_n)` -/

/-- `ℙ₂(I_n)`: primes and semiprimes (`Ω(m) ≤ 2`) in the open Legendre interval `(n², (n+1)²)`. -/
def InP2 (n m : ℕ) : Prop :=
  n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ m.primeFactorsList.length ≤ 2

/-- `R_{n^{2/3}}(I_n)`: `n^{2/3}`-rough integers in `(n², (n+1)²)`, i.e., every prime factor
`p ∣ m` satisfies `p > n^{2/3}` (equivalently `n² < p³`). -/
def InRoughTwoThirds (n m : ℕ) : Prop :=
  n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ ∀ p, p.Prime → p ∣ m → n ^ 2 < p ^ 3

private lemma multiset_factorization_prod {M : Multiset ℕ} (hpos : ∀ x ∈ M, 0 < x) (p : ℕ) :
    M.prod.factorization p = (M.map (fun x => x.factorization p)).sum := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ha_ne : a ≠ 0 := Nat.ne_of_gt (hpos a (Multiset.mem_cons_self a s))
    have hs_pos : ∀ x ∈ s, 0 < x := fun x hx => hpos x (Multiset.mem_cons_of_mem hx)
    have hs_ne : s.prod ≠ 0 := by
      intro h0
      exact Nat.ne_of_gt (hs_pos 0 (Multiset.prod_eq_zero_iff.mp h0)) rfl
    rw [Multiset.prod_cons, Nat.factorization_mul ha_ne hs_ne, Finsupp.add_apply,
      Multiset.map_cons, Multiset.sum_cons, ih hs_pos]

private lemma multiset_sum_eq_count_mul {M : Multiset ℕ} {m : ℕ} {f : ℕ → ℕ}
    (hzero : ∀ x ∈ M, x ≠ m → f x = 0) :
    (M.map f).sum = M.count m * f m := by
  induction M using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ x ∈ s, x ≠ m → f x = 0 := fun x hx => hzero x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hs, Multiset.count_cons]
    by_cases ham : a = m
    · subst ham
      simp only [↓reduceIte]
      ring
    · have hma : m ≠ a := Ne.symm ham
      simp only [hma, ↓reduceIte, hzero a (Multiset.mem_cons_self a s) ham, zero_add, add_zero]

private lemma private_prime_not_mem_disjoint {A B : Multiset ℕ} {m p : ℕ}
    (hdisj : Disjoint A B) (hprod : A.prod = B.prod)
    (hpos : ∀ x ∈ A + B, 0 < x) (hp : p.Prime)
    (hm_mem : m ∈ A + B) (hdiv_m : p ∣ m)
    (hdiv_other : ∀ x ∈ A + B, x ≠ m → ¬ p ∣ x) : False := by
  have hposA : ∀ x ∈ A, 0 < x := fun x hx => hpos x (Multiset.mem_add.mpr (Or.inl hx))
  have hposB : ∀ x ∈ B, 0 < x := fun x hx => hpos x (Multiset.mem_add.mpr (Or.inr hx))
  have hA_zero : ∀ x ∈ A, x ≠ m → x.factorization p = 0 := fun x hx hne =>
    Nat.factorization_eq_zero_of_not_dvd (hdiv_other x (Multiset.mem_add.mpr (Or.inl hx)) hne)
  have hB_zero : ∀ x ∈ B, x ≠ m → x.factorization p = 0 := fun x hx hne =>
    Nat.factorization_eq_zero_of_not_dvd (hdiv_other x (Multiset.mem_add.mpr (Or.inr hx)) hne)
  have hfac_eq : A.prod.factorization p = B.prod.factorization p :=
    congrArg (fun k => k.factorization p) hprod
  rw [multiset_factorization_prod hposA p, multiset_factorization_prod hposB p,
    multiset_sum_eq_count_mul hA_zero, multiset_sum_eq_count_mul hB_zero] at hfac_eq
  have hm_ne : m ≠ 0 := Nat.ne_of_gt (hpos m hm_mem)
  have hfac_pos : 0 < m.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hm_ne hdiv_m
  have hcnt : A.count m = B.count m := Nat.eq_of_mul_eq_mul_right hfac_pos hfac_eq
  rcases Multiset.mem_add.mp hm_mem with hmA | hmB
  · have hApos : 0 < A.count m := Multiset.count_pos.mpr hmA
    have hB0 : B.count m = 0 := Multiset.count_eq_zero.mpr (Multiset.disjoint_left.mp hdisj hmA)
    omega
  · have hBpos : 0 < B.count m := Multiset.count_pos.mpr hmB
    have hA0 : A.count m = 0 := Multiset.count_eq_zero.mpr (Multiset.disjoint_right.mp hdisj hmB)
    omega

/-- No element of the open Legendre interval `(n², (n+1)²)` properly divides another. -/
theorem prime_in_legendre_no_other_dvd {n r x : ℕ}
    (hr1 : n ^ 2 < r) (hr2 : r < (n + 1) ^ 2)
    (hx1 : n ^ 2 < x) (hx2 : x < (n + 1) ^ 2)
    (hne : x ≠ r) : ¬ r ∣ x := by
  rintro ⟨k, rfl⟩
  rcases k with _ | _ | k
  · simp at hx1
  · exact hne (mul_one r)
  · have hge : 2 * r ≤ r * (k + 2) := by nlinarith
    by_cases hn2 : 2 ≤ n
    · nlinarith
    · interval_cases n <;> nlinarith

/-- Every integer in `ℙ₂(I_n)` is either prime or a semiprime lying in the divisor hyperbola. -/
theorem inP2_prime_or_semiprime {n m : ℕ} (hm : InP2 n m) :
    m.Prime ∨ ∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ m = p * q := by
  rcases hm with ⟨hlo, hhi, hlen⟩
  have hm_ne : m ≠ 0 := by omega
  have hm_ne1 : m ≠ 1 := by
    by_cases hn0 : n = 0
    · subst hn0; omega
    · nlinarith
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne
  cases hl : m.primeFactorsList with
  | nil =>
    rw [hl, List.prod_nil] at hprod
    exact absurd hprod.symm hm_ne1
  | cons p t =>
    cases t with
    | nil =>
      rw [hl] at hprod
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      left
      rw [← hprod]
      exact Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
    | cons q t' =>
      cases t' with
      | nil =>
        rw [hl] at hprod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        right
        rcases le_total p q with hpq | hqp
        · exact ⟨p, q, hp, hq, ⟨hp.two_le, hpq, hprod ▸ hlo, hprod ▸ hhi⟩, hprod.symm⟩
        · exact ⟨q, p, hq, hp, ⟨hq.two_le, hqp, by rw [mul_comm]; exact hprod ▸ hlo,
            by rw [mul_comm]; exact hprod ▸ hhi⟩, by rw [mul_comm]; exact hprod.symm⟩
      | cons r t'' =>
        rw [hl] at hlen
        simp at hlen

private lemma multiset_eq_of_disjoint_cancel {P : ℕ → Prop} {A B : Multiset ℕ}
    (hA : ∀ x ∈ A, P x) (hB : ∀ x ∈ B, P x)
    (hpos : ∀ x, P x → 0 < x)
    (hprod : A.prod = B.prod)
    (hdisj_thm : ∀ A' B' : Multiset ℕ, Disjoint A' B' →
      (∀ x ∈ A' + B', P x) → A'.prod = B'.prod → A' = 0 ∧ B' = 0) :
    A = B := by
  let A' := A - B
  let B' := B - A
  have hdisj : Disjoint A' B' := by
    rw [Multiset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have h1 : B.count a < A.count a := by
      have := Multiset.count_pos.mpr ha
      rw [Multiset.count_sub] at this
      omega
    have h2 : A.count a < B.count a := by
      have := Multiset.count_pos.mpr hb
      rw [Multiset.count_sub] at this
      omega
    omega
  have hmem : ∀ x ∈ A' + B', P x := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hxA | hxB
    · exact hA x (Multiset.mem_of_le (Multiset.sub_le_self A B) hxA)
    · exact hB x (Multiset.mem_of_le (Multiset.sub_le_self B A) hxB)
  have hprod' : A'.prod = B'.prod := by
    have hA_eq : A' + (A ∩ B) = A := Multiset.sub_add_inter A B
    have hB_eq : B' + (A ∩ B) = B := by rw [Multiset.inter_comm]; exact Multiset.sub_add_inter B A
    have hmul : A'.prod * (A ∩ B).prod = B'.prod * (A ∩ B).prod := by
      rw [← Multiset.prod_add, hA_eq, ← Multiset.prod_add, hB_eq, hprod]
    have hinter_pos : 0 < (A ∩ B).prod := by
      apply Nat.pos_of_ne_zero
      intro h0
      have h0mem := Multiset.prod_eq_zero_iff.mp h0
      exact Nat.ne_of_gt (hpos 0 (hA 0 (Multiset.mem_inter.mp h0mem).1)) rfl
    exact Nat.eq_of_mul_eq_mul_right hinter_pos hmul
  obtain ⟨hA'0, hB'0⟩ := hdisj_thm A' B' hdisj hmem hprod'
  ext x
  have h1 : A.count x - B.count x = 0 := by
    have := congrArg (fun M => M.count x) hA'0
    simpa [A', Multiset.count_sub] using this
  have h2 : B.count x - A.count x = 0 := by
    have := congrArg (fun M => M.count x) hB'0
    simpa [B', Multiset.count_sub] using this
  omega

private lemma finsupp_zero_of_multiset_indep {P : ℕ → Prop}
    (hpos : ∀ x, P x → 0 < x)
    (hmul : ∀ A B : Multiset ℕ, (∀ x ∈ A, P x) → (∀ x ∈ B, P x) → A.prod = B.prod → A = B)
    (c : ℕ →₀ ℤ) (hsupp : ∀ m ∈ c.support, P m)
    (hprod : ∏ m ∈ c.support, (m : ℚ) ^ (c m) = 1) :
    c = 0 := by
  let Spos := c.support.filter (fun m => 0 < c m)
  let Sneg := c.support.filter (fun m => c m < 0)
  let A : Multiset ℕ := ∑ m ∈ Spos, Multiset.replicate (c m).toNat m
  let B : Multiset ℕ := ∑ m ∈ Sneg, Multiset.replicate (-c m).toNat m
  have hA_mem : ∀ x ∈ A, P x := by
    intro x hx
    rw [Multiset.mem_sum] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hxm' : x = m := Multiset.eq_of_mem_replicate hxm
    subst hxm'
    exact hsupp x (Finset.mem_filter.mp hm).1
  have hB_mem : ∀ x ∈ B, P x := by
    intro x hx
    rw [Multiset.mem_sum] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hxm' : x = m := Multiset.eq_of_mem_replicate hxm
    subst hxm'
    exact hsupp x (Finset.mem_filter.mp hm).1
  have hA_prod : (A.prod : ℚ) = ∏ m ∈ Spos, (m : ℚ) ^ (c m) := by
    have hnat : A.prod = ∏ m ∈ Spos, m ^ (c m).toNat := by
      simp [A, Multiset.prod_sum, Multiset.prod_replicate]
    rw [hnat, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro m hm
    have hcpos : 0 ≤ c m := le_of_lt (Finset.mem_filter.mp hm).2
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hcpos]
  have hB_prod : (B.prod : ℚ) = ∏ m ∈ Sneg, (m : ℚ) ^ (-c m) := by
    have hnat : B.prod = ∏ m ∈ Sneg, m ^ (-c m).toNat := by
      simp [B, Multiset.prod_sum, Multiset.prod_replicate]
    rw [hnat, Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro m hm
    have hcneg : 0 ≤ -c m := by linarith [(Finset.mem_filter.mp hm).2]
    rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hcneg]
  have hsplit : c.support = Spos ∪ Sneg := by
    ext m
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finsupp.mem_support_iff]
    omega
  have hdisj_S : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (Finset.mem_filter.mp hm1).2
    have h2 := (Finset.mem_filter.mp hm2).2
    omega
  have hprod_split :
      ∏ m ∈ c.support, (m : ℚ) ^ (c m) =
        (∏ m ∈ Spos, (m : ℚ) ^ (c m)) * (∏ m ∈ Sneg, (m : ℚ) ^ (c m)) := by
    rw [hsplit, Finset.prod_union hdisj_S]
  have hneg_inv : (∏ m ∈ Sneg, (m : ℚ) ^ (c m)) * (∏ m ∈ Sneg, (m : ℚ) ^ (-c m)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro m hm
    have hm_ne : (m : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (hpos m (hsupp m (Finset.mem_filter.mp hm).1))
    rw [← zpow_add₀ hm_ne, add_neg_cancel, zpow_zero]
  have hAB_rat : (A.prod : ℚ) = (B.prod : ℚ) := by
    rw [hA_prod, hB_prod]
    calc ∏ m ∈ Spos, (m : ℚ) ^ (c m)
        = (∏ m ∈ Spos, (m : ℚ) ^ (c m)) *
            ((∏ m ∈ Sneg, (m : ℚ) ^ (c m)) * (∏ m ∈ Sneg, (m : ℚ) ^ (-c m))) := by
          rw [hneg_inv, mul_one]
      _ = ((∏ m ∈ Spos, (m : ℚ) ^ (c m)) * (∏ m ∈ Sneg, (m : ℚ) ^ (c m))) *
            (∏ m ∈ Sneg, (m : ℚ) ^ (-c m)) := by ring
      _ = (∏ m ∈ c.support, (m : ℚ) ^ (c m)) * (∏ m ∈ Sneg, (m : ℚ) ^ (-c m)) := by
          rw [← hprod_split]
      _ = ∏ m ∈ Sneg, (m : ℚ) ^ (-c m) := by rw [hprod, one_mul]
  have hAB_nat : A.prod = B.prod := by exact_mod_cast hAB_rat
  have hAB_eq : A = B := hmul A B hA_mem hB_mem hAB_nat
  ext m
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hm_supp : m ∈ c.support := Finsupp.mem_support_iff.mpr hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm_B : m ∈ B := by
      rw [Multiset.mem_sum]
      refine ⟨m, Finset.mem_filter.mpr ⟨hm_supp, hlt⟩, ?_⟩
      rw [Multiset.mem_replicate]
      exact ⟨by omega, rfl⟩
    have hm_A : m ∈ A := hAB_eq ▸ hm_B
    rw [Multiset.mem_sum] at hm_A
    obtain ⟨m', hm', hmm'⟩ := hm_A
    have heq : m = m' := Multiset.eq_of_mem_replicate hmm'
    subst heq
    have := (Finset.mem_filter.mp hm').2
    omega
  · have hm_A : m ∈ A := by
      rw [Multiset.mem_sum]
      refine ⟨m, Finset.mem_filter.mpr ⟨hm_supp, hgt⟩, ?_⟩
      rw [Multiset.mem_replicate]
      exact ⟨by omega, rfl⟩
    have hm_B : m ∈ B := hAB_eq ▸ hm_A
    rw [Multiset.mem_sum] at hm_B
    obtain ⟨m', hm', hmm'⟩ := hm_B
    have heq : m = m' := Multiset.eq_of_mem_replicate hmm'
    subst heq
    have := (Finset.mem_filter.mp hm').2
    omega

/-- **Wave 6E Theorem 4a (Infinite-Order Multiplicative Independence of `ℙ₂(I_n)`, Multiset Form)**:
For every `n : ℕ`, no two distinct multisets of elements of `ℙ₂(I_n)` can have equal product. -/
theorem legendre_P2_multiplicatively_independent (n : ℕ) (A B : Multiset ℕ)
    (hA : ∀ m ∈ A, InP2 n m) (hB : ∀ m ∈ B, InP2 n m) (hprod : A.prod = B.prod) :
    A = B := by
  apply multiset_eq_of_disjoint_cancel hA hB (fun x hx => by have := hx.1; omega) hprod
  intro A' B' hdisj hmem hprod'
  have hpos : ∀ x ∈ A' + B', 0 < x := fun x hx => by have := (hmem x hx).1; omega
  -- Step 1: No prime in I_n can belong to A' + B'.
  have hno_prime : ∀ r ∈ A' + B', ¬ r.Prime := by
    intro r hr hpr
    have hr_p2 := hmem r hr
    exact private_prime_not_mem_disjoint hdisj hprod' hpos hpr hr dvd_rfl fun x hx hne =>
      prime_in_legendre_no_other_dvd hr_p2.1 hr_p2.2.1 (hmem x hx).1 (hmem x hx).2.1 hne
  -- Step 2: Every element of A' + B' is a semiprime p * q with InHyperbola n p q.
  have hall_semi : ∀ x ∈ A' + B', ∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ x = p * q := by
    intro x hx
    rcases inP2_prime_or_semiprime (hmem x hx) with hpr | hsemi
    · exact absurd hpr (hno_prime x hx)
    · exact hsemi
  -- Step 3: Rule out A' + B' ≠ 0.
  suffices hzero : A' + B' = 0 by
    exact ⟨(add_eq_zero.mp hzero).1, (add_eq_zero.mp hzero).2⟩
  by_contra hne
  obtain ⟨m, hm_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  by_cases hn4 : 4 ≤ n
  · -- For n ≥ 4, every semiprime p * q has a 100% private prime q > n (Semiprime Star Forest).
    obtain ⟨p, q, hp, hq, hhyp, rfl⟩ := hall_semi m hm_mem
    have hq_gt : n < q := (inHyperbola_bipartite hhyp).2
    refine private_prime_not_mem_disjoint hdisj hprod' hpos hq hm_mem (dvd_mul_left q p) ?_
    intro x hx hne_x hq_dvd
    obtain ⟨p', q', hp', hq', hhyp', rfl⟩ := hall_semi x hx
    rcases hq.dvd_mul.mp hq_dvd with hqp' | hqq'
    · have heq : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp'
      have hp'_le : p' ≤ n := (inHyperbola_bipartite hhyp').1
      omega
    · have heq : q = q' := (Nat.prime_dvd_prime_iff_eq hq hq').mp hqq'
      subst heq
      have hp_eq : p = p' := semiprime_hyperbola_star_forest n p p' q hn4 hp hp' hhyp hhyp'
      exact hne_x (by rw [hp_eq])
  · -- Small cases n ∈ {0, 1, 2, 3}.
    interval_cases n
    · have := (hmem m hm_mem).1; have := (hmem m hm_mem).2.1; omega
    · obtain ⟨p, q, hp, hq, hhyp, rfl⟩ := hall_semi m hm_mem
      have := hp.two_le; have := hq.two_le; have := hhyp.2.2.2; nlinarith
    · -- n = 2: I_2 = {5, 6, 7, 8}; the unique semiprime is 6 = 2 * 3 (private prime 3).
      have h6 : ∀ x ∈ A' + B', x = 6 := by
        intro x hx
        obtain ⟨p, q, hp, hq, hhyp, rfl⟩ := hall_semi x hx
        have hp2 := hp.two_le; have hp_le := (inHyperbola_bipartite hhyp).1
        have hlo := hhyp.2.2.1; have hhi := hhyp.2.2.2
        have : p = 2 := by omega
        subst this
        have hq_cases : q = 3 ∨ q = 4 := by omega
        rcases hq_cases with rfl | rfl
        · rfl
        · exact absurd hq (by decide)
      have hm6 : m = 6 := h6 m hm_mem
      subst hm6
      exact private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_three hm_mem (by decide)
        (fun x hx hne_x => absurd (h6 x hx) hne_x)
    · -- n = 3: I_3 = {10..15}; the only semiprimes are 10 = 2*5, 14 = 2*7, 15 = 3*5.
      have hsemi3 : ∀ x ∈ A' + B', x = 10 ∨ x = 14 ∨ x = 15 := by
        intro x hx
        obtain ⟨p, q, hp, hq, hhyp, rfl⟩ := hall_semi x hx
        have hp2 := hp.two_le; have hp_le := (inHyperbola_bipartite hhyp).1
        have hlo := hhyp.2.2.1; have hhi := hhyp.2.2.2
        have hp_cases : p = 2 ∨ p = 3 := by omega
        rcases hp_cases with rfl | rfl
        · have hq_cases : q = 5 ∨ q = 6 ∨ q = 7 := by omega
          rcases hq_cases with rfl | rfl | rfl
          · left; rfl
          · exact absurd hq (by decide)
          · right; left; rfl
        · have : q = 4 ∨ q = 5 := by omega
          rcases this with rfl | rfl
          · exact absurd hq (by decide)
          · right; right; rfl
      -- 14 has private prime 7; 15 has private prime 3; then 10 is the unique remaining element.
      have h14 : 14 ∉ A' + B' := fun h14m =>
        private_prime_not_mem_disjoint hdisj hprod' hpos (by decide : Nat.Prime 7) h14m
          (by decide) fun x hx hne_x => by
            rcases hsemi3 x hx with rfl | rfl | rfl <;> [decide; exact absurd rfl hne_x; decide]
      have h15 : 15 ∉ A' + B' := fun h15m =>
        private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_three h15m
          (by decide) fun x hx hne_x => by
            rcases hsemi3 x hx with rfl | rfl | rfl <;> [decide; decide; exact absurd rfl hne_x]
      have h10 : ∀ x ∈ A' + B', x = 10 := by
        intro x hx
        rcases hsemi3 x hx with rfl | rfl | rfl
        · rfl
        · exact absurd hx h14
        · exact absurd hx h15
      have hm10 : m = 10 := h10 m hm_mem
      subst hm10
      exact private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_two hm_mem (by decide)
        (fun x hx hne_x => absurd (h10 x hx) hne_x)

/-- **Wave 6E Theorem 4b (Infinite-Order Multiplicative Independence of `ℙ₂(I_n)`, `ℤ`-Exponents)**:
If `∏_{m ∈ ℙ₂(I_n)} m^{c_m} = 1` with integer exponents `c_m ∈ ℤ`, then `c_m = 0` for all `m`. -/
theorem legendre_P2_multiplicatively_independent_int (n : ℕ) (c : ℕ →₀ ℤ)
    (hsupp : ∀ m ∈ c.support, InP2 n m)
    (hprod : ∏ m ∈ c.support, (m : ℚ) ^ (c m) = 1) :
    c = 0 :=
  finsupp_zero_of_multiset_indep (fun _ hx => by have := hx.1; omega)
    (legendre_P2_multiplicatively_independent n) c hsupp hprod

/-- For `n ≥ 3`, every `n^(2/3)`-rough integer in `I_n` is prime, a semiprime in the hyperbola,
or a prime cube `p³` with `p < n`. -/
theorem rough_two_thirds_classify {n m : ℕ} (hn : 3 ≤ n) (hm : InRoughTwoThirds n m) :
    m.Prime ∨
      (∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ m = p * q) ∨
      (∃ p, p.Prime ∧ p < n ∧ m = p ^ 3) := by
  rcases hm with ⟨hlo, hhi, hrough⟩
  have hm_ne : m ≠ 0 := by omega
  have hm_ne1 : m ≠ 1 := by nlinarith
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne
  -- Every element of m.primeFactorsList satisfies n^2 < p^3 and 3 ≤ p.
  have hfac_cube : ∀ p ∈ m.primeFactorsList, n ^ 2 < p ^ 3 ∧ 3 ≤ p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    have hcb : n ^ 2 < p ^ 3 := hrough p hpr hdvd
    have hp3 : 3 ≤ p := by
      have hp2 := hpr.two_le
      by_contra hlt
      have : p = 2 := by omega
      subst this
      nlinarith
    exact ⟨hcb, hp3⟩
  cases hl : m.primeFactorsList with
  | nil =>
    rw [hl, List.prod_nil] at hprod
    exact absurd hprod.symm hm_ne1
  | cons p₁ t₁ =>
    cases t₁ with
    | nil =>
      rw [hl] at hprod
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      left
      rw [← hprod]
      exact Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
    | cons p₂ t₂ =>
      cases t₂ with
      | nil =>
        rw [hl] at hprod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        right; left
        rcases le_total p₁ p₂ with hle | hle
        · exact ⟨p₁, p₂, hp₁, hp₂, ⟨hp₁.two_le, hle, hprod ▸ hlo, hprod ▸ hhi⟩, hprod.symm⟩
        · exact ⟨p₂, p₁, hp₂, hp₁, ⟨hp₂.two_le, hle, by rw [mul_comm]; exact hprod ▸ hlo,
            by rw [mul_comm]; exact hprod ▸ hhi⟩, by rw [mul_comm]; exact hprod.symm⟩
      | cons p₃ t₃ =>
        have hlen_le3 : t₃ = [] := by
          cases t₃ with
          | nil => rfl
          | cons p₄ t₄ =>
            exfalso
            have hp₁_c := (hfac_cube p₁ (by rw [hl]; simp)).1
            have hp₂_c := (hfac_cube p₂ (by rw [hl]; simp)).1
            have hp₃_c := (hfac_cube p₃ (by rw [hl]; simp)).1
            have hp₄_c := (hfac_cube p₄ (by rw [hl]; simp)).1
            have ht4_pos : 1 ≤ t₄.prod := by
              apply Nat.pos_of_ne_zero
              intro h0
              have h0mem : 0 ∈ t₄ := List.prod_eq_zero_iff.mp h0
              have h0p : Nat.Prime 0 :=
                Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp [h0mem])
              exact h0p.ne_zero rfl
            have hm_ge : p₁ * p₂ * p₃ * p₄ ≤ m := by
              rw [← hprod, hl]
              simp only [List.prod_cons]
              have hrew : p₁ * (p₂ * (p₃ * (p₄ * t₄.prod))) =
                  (p₁ * p₂ * p₃ * p₄) * t₄.prod := by ring
              rw [hrew]
              exact Nat.le_mul_of_pos_right _ ht4_pos
            have hcub_le : (p₁ * p₂ * p₃ * p₄) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left hm_ge 3
            have hcub_gt : (n ^ 2 + 1) ^ 4 ≤ (p₁ * p₂ * p₃ * p₄) ^ 3 := by
              have hrew : (p₁ * p₂ * p₃ * p₄) ^ 3 = p₁ ^ 3 * p₂ ^ 3 * p₃ ^ 3 * p₄ ^ 3 := by ring
              rw [hrew]
              have h1 : n ^ 2 + 1 ≤ p₁ ^ 3 := hp₁_c
              have h2 : n ^ 2 + 1 ≤ p₂ ^ 3 := hp₂_c
              have h3 : n ^ 2 + 1 ≤ p₃ ^ 3 := hp₃_c
              have h4 : n ^ 2 + 1 ≤ p₄ ^ 3 := hp₄_c
              have h12 : (n ^ 2 + 1) ^ 2 ≤ p₁ ^ 3 * p₂ ^ 3 := by nlinarith
              have h34 : (n ^ 2 + 1) ^ 2 ≤ p₃ ^ 3 * p₄ ^ 3 := by nlinarith
              have h1234 : (n ^ 2 + 1) ^ 4 ≤ (p₁ ^ 3 * p₂ ^ 3) * (p₃ ^ 3 * p₄ ^ 3) := by
                have : (n ^ 2 + 1) ^ 4 = (n ^ 2 + 1) ^ 2 * (n ^ 2 + 1) ^ 2 := by ring
                rw [this]
                exact Nat.mul_le_mul h12 h34
              linarith [show (p₁ ^ 3 * p₂ ^ 3) * (p₃ ^ 3 * p₄ ^ 3) =
                p₁ ^ 3 * p₂ ^ 3 * p₃ ^ 3 * p₄ ^ 3 by ring]
            have hm_lt : m ^ 3 < ((n + 1) ^ 2) ^ 3 := Nat.pow_lt_pow_left hhi (by decide)
            have hpoly : ((n + 1) ^ 2) ^ 3 < (n ^ 2 + 1) ^ 4 := by
              have h1 : (n ^ 2 + 1) ^ 4 = n ^ 8 + 4 * n ^ 6 + 6 * n ^ 4 + 4 * n ^ 2 + 1 := by ring
              have h2 : ((n + 1) ^ 2) ^ 3 =
                  n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 := by ring
              rw [h1, h2]
              have hn6 : 9 * n ^ 6 ≤ n ^ 8 := by
                have : 9 ≤ n ^ 2 := by nlinarith
                calc 9 * n ^ 6 ≤ n ^ 2 * n ^ 6 := Nat.mul_le_mul_right _ this
                  _ = n ^ 8 := by ring
              have h5 : 6 * n ^ 5 ≤ 2 * n ^ 6 := by
                calc 6 * n ^ 5 = 2 * (3 * n ^ 5) := by ring
                  _ ≤ 2 * (n * n ^ 5) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn)
                  _ = 2 * n ^ 6 := by ring
              have h4 : 9 * n ^ 4 ≤ n ^ 6 := by
                have : 9 ≤ n ^ 2 := by nlinarith
                calc 9 * n ^ 4 ≤ n ^ 2 * n ^ 4 := Nat.mul_le_mul_right _ this
                  _ = n ^ 6 := by ring
              have h3 : 20 * n ^ 3 ≤ n ^ 6 := by
                have : 20 ≤ n ^ 3 := by nlinarith
                calc 20 * n ^ 3 ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ this
                  _ = n ^ 6 := by ring
              have h2' : 11 * n ^ 2 + 6 * n < 2 * n ^ 6 := by
                have hn2 : 9 ≤ n ^ 2 := by nlinarith
                have hn4 : 81 ≤ n ^ 4 := by nlinarith
                have : 11 * n ^ 2 + 6 * n ≤ 13 * n ^ 2 := by nlinarith
                have : 13 * n ^ 2 < 2 * n ^ 6 := by nlinarith
                omega
              omega
            omega
        subst hlen_le3
        rw [hl] at hprod
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
        have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hp₃ : p₃.Prime := Nat.prime_of_mem_primeFactorsList (by rw [hl]; simp)
        have hsorted : m.primeFactorsList.Pairwise (· ≤ ·) :=
          (Nat.primeFactorsList_sorted m).pairwise
        rw [hl] at hsorted
        have hp12 : p₁ ≤ p₂ := (List.pairwise_cons.mp hsorted).1 p₂ (by simp)
        have hp23 : p₂ ≤ p₃ :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p₃ (by simp)
        -- All three primes must be equal; otherwise `p₁ + 2 ≤ p₃` gives `m ≥ (n + 1)²`.
        have hall_eq : p₁ = p₃ := by
          by_contra hne
          have hlt : p₁ < p₃ := lt_of_le_of_ne (le_trans hp12 hp23) hne
          have hp₁_3 : 3 ≤ p₁ := (hfac_cube p₁ (by rw [hl]; simp)).2
          rcases hp₁.odd_of_ne_two (by omega) with ⟨k₁, hk₁⟩
          rcases hp₃.odd_of_ne_two (by omega) with ⟨k₃, hk₃⟩
          have hgap : p₁ + 2 ≤ p₃ := by omega
          have hp1_cb : n ^ 2 + 1 ≤ p₁ ^ 3 := (hfac_cube p₁ (by rw [hl]; simp)).1
          have hp1_sq : n < p₁ ^ 2 := by
            by_contra hle
            have h1 : p₁ ^ 2 ≤ n := by omega
            have h2 : p₁ ^ 6 ≤ n ^ 3 := by
              have : p₁ ^ 6 = (p₁ ^ 2) ^ 3 := by ring
              rw [this]
              exact Nat.pow_le_pow_left h1 3
            have h3 : (n ^ 2 + 1) ^ 2 ≤ p₁ ^ 6 := by
              have : p₁ ^ 6 = (p₁ ^ 3) ^ 2 := by ring
              rw [this]
              exact Nat.pow_le_pow_left hp1_cb 2
            nlinarith
          have hm_ge : p₁ ^ 3 + 2 * p₁ ^ 2 ≤ m := by
            rw [← hprod]
            have : p₁ * p₁ * (p₁ + 2) ≤ p₁ * p₂ * p₃ := by
              have h1 : p₁ * p₁ ≤ p₁ * p₂ := Nat.mul_le_mul_left p₁ hp12
              have h2 : (p₁ * p₁) * (p₁ + 2) ≤ (p₁ * p₂) * p₃ := Nat.mul_le_mul h1 hgap
              linarith
            linarith [show p₁ * p₁ * (p₁ + 2) = p₁ ^ 3 + 2 * p₁ ^ 2 by ring,
              show p₁ * (p₂ * p₃) = p₁ * p₂ * p₃ by ring]
          nlinarith
        have hp12_eq : p₁ = p₂ := le_antisymm hp12 (hall_eq ▸ hp23)
        have hm_cube : m = p₁ ^ 3 := by
          rw [← hprod, ← hp12_eq, ← hall_eq]; ring
        have hp1_lt_n : p₁ < n := by
          by_contra hge
          have h1 : n ≤ p₁ := by omega
          have h2 : n ^ 3 ≤ p₁ ^ 3 := Nat.pow_le_pow_left h1 3
          have h3 : (n + 1) ^ 2 ≤ n ^ 3 := by nlinarith
          omega
        right; right
        exact ⟨p₁, hp₁, hp1_lt_n, hm_cube⟩

/-- **Wave 6E Theorem 4c (Multiplicative Independence of `R_{n^{2/3}}(I_n)`, Multiset Form)**:
For every `n : ℕ`, no two distinct multisets of elements of `R_{n^{2/3}}(I_n)` can have
equal product (even when `I_n` contains a prime cube `p³`). -/
theorem legendre_rough_two_thirds_multiplicatively_independent (n : ℕ) (A B : Multiset ℕ)
    (hA : ∀ m ∈ A, InRoughTwoThirds n m) (hB : ∀ m ∈ B, InRoughTwoThirds n m)
    (hprod : A.prod = B.prod) :
    A = B := by
  apply multiset_eq_of_disjoint_cancel hA hB (fun x hx => by have := hx.1; omega) hprod
  intro A' B' hdisj hmem hprod'
  have hpos : ∀ x ∈ A' + B', 0 < x := fun x hx => by have := (hmem x hx).1; omega
  have hno_prime : ∀ r ∈ A' + B', ¬ r.Prime := by
    intro r hr hpr
    have hr_r := hmem r hr
    exact private_prime_not_mem_disjoint hdisj hprod' hpos hpr hr dvd_rfl fun x hx hne =>
      prime_in_legendre_no_other_dvd hr_r.1 hr_r.2.1 (hmem x hx).1 (hmem x hx).2.1 hne
  suffices hzero : A' + B' = 0 by
    exact ⟨(add_eq_zero.mp hzero).1, (add_eq_zero.mp hzero).2⟩
  by_contra hne
  obtain ⟨m, hm_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  by_cases hn4 : 4 ≤ n
  · have hclass : ∀ x ∈ A' + B',
        (∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ x = p * q) ∨
        (∃ p, p.Prime ∧ p < n ∧ x = p ^ 3) := by
      intro x hx
      rcases rough_two_thirds_classify (by omega) (hmem x hx) with hpr | hsemi | hcube
      · exact absurd hpr (hno_prime x hx)
      · exact Or.inl hsemi
      · exact Or.inr hcube
    -- Step 1: No semiprime p * q can be in A' + B' (private prime q > n).
    have hno_semi : ∀ x ∈ A' + B', ¬ ∃ p q, p.Prime ∧ q.Prime ∧ InHyperbola n p q ∧ x = p * q := by
      rintro x hx ⟨p, q, hp, hq, hhyp, rfl⟩
      have hq_gt : n < q := (inHyperbola_bipartite hhyp).2
      refine private_prime_not_mem_disjoint hdisj hprod' hpos hq hx (dvd_mul_left q p) ?_
      intro y hy hne_y hq_dvd
      rcases hclass y hy with ⟨p', q', hp', hq', hhyp', rfl⟩ | ⟨p', hp', hp'_lt, rfl⟩
      · rcases hq.dvd_mul.mp hq_dvd with hqp' | hqq'
        · have heq : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp'
          have hp'_le : p' ≤ n := (inHyperbola_bipartite hhyp').1
          omega
        · have heq : q = q' := (Nat.prime_dvd_prime_iff_eq hq hq').mp hqq'
          subst heq
          have hp_eq : p = p' := semiprime_hyperbola_star_forest n p p' q hn4 hp hp' hhyp hhyp'
          exact hne_y (by rw [hp_eq])
      · have hqp' : q ∣ p' := hq.dvd_of_dvd_pow hq_dvd
        have heq : q = p' := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp'
        omega
    -- Step 2: Every remaining element is a prime cube p^3 with private prime p.
    have hall_cube : ∀ x ∈ A' + B', ∃ p, p.Prime ∧ p < n ∧ x = p ^ 3 := by
      intro x hx
      rcases hclass x hx with hsemi | hcube
      · exact absurd hsemi (hno_semi x hx)
      · exact hcube
    obtain ⟨p, hp, _, rfl⟩ := hall_cube m hm_mem
    refine private_prime_not_mem_disjoint hdisj hprod' hpos hp hm_mem
      (dvd_pow_self p (by decide)) ?_
    intro y hy hne_y hp_dvd
    obtain ⟨p', hp', _, rfl⟩ := hall_cube y hy
    have heq : p = p' := (Nat.prime_dvd_prime_iff_eq hp hp').mp (hp.dvd_of_dvd_pow hp_dvd)
    exact hne_y (by rw [heq])
  · -- Small cases n ∈ {0, 1, 2, 3}.
    interval_cases n
    · have := (hmem m hm_mem).1; have := (hmem m hm_mem).2.1; omega
    · -- n = 1: I_1 = {2, 3}, both prime.
      have hlo := (hmem m hm_mem).1; have hhi := (hmem m hm_mem).2.1
      have : m = 2 ∨ m = 3 := by omega
      rcases this with rfl | rfl
      · exact hno_prime 2 hm_mem Nat.prime_two
      · exact hno_prime 3 hm_mem Nat.prime_three
    · -- n = 2: I_2 = {5, 6, 7, 8}; primes 5, 7 ruled out; 6 has private prime 3; 8 remains alone.
      have h2_cases : ∀ x ∈ A' + B', x = 6 ∨ x = 8 := by
        intro x hx
        have hlo := (hmem x hx).1; have hhi := (hmem x hx).2.1
        have : x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact absurd (by decide : Nat.Prime 5) (hno_prime 5 hx)
        · left; rfl
        · exact absurd (by decide : Nat.Prime 7) (hno_prime 7 hx)
        · right; rfl
      have hno6 : 6 ∉ A' + B' := fun h6m =>
        private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_three h6m (by decide)
          fun x hx hne_x => by
            rcases h2_cases x hx with rfl | rfl
            · exact absurd rfl hne_x
            · decide
      have h8 : ∀ x ∈ A' + B', x = 8 := fun x hx => by
        rcases h2_cases x hx with rfl | rfl
        · exact absurd hx hno6
        · rfl
      have hm8 : m = 8 := h8 m hm_mem
      subst hm8
      exact private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_two hm_mem (by decide)
        (fun x hx hne_x => absurd (h8 x hx) hne_x)
    · -- n = 3: I_3 ∩ R_{3^{2/3}} = {11, 13, 15}; primes 11, 13 ruled out; 15 remains alone.
      have h15 : ∀ x ∈ A' + B', x = 15 := by
        intro x hx
        have hlo := (hmem x hx).1; have hhi := (hmem x hx).2.1
        have hno2 : ¬ 2 ∣ x := fun hd => by
          have := (hmem x hx).2.2 2 Nat.prime_two hd; omega
        have : x = 11 ∨ x = 13 ∨ x = 15 := by omega
        rcases this with rfl | rfl | rfl
        · exact absurd (by decide : Nat.Prime 11) (hno_prime 11 hx)
        · exact absurd (by decide : Nat.Prime 13) (hno_prime 13 hx)
        · rfl
      have hm15 : m = 15 := h15 m hm_mem
      subst hm15
      exact private_prime_not_mem_disjoint hdisj hprod' hpos Nat.prime_three hm_mem (by decide)
        (fun x hx hne_x => absurd (h15 x hx) hne_x)

/-- **Wave 6E Theorem 4d (Infinite-Order Multiplicative Independence of `R_{n^{2/3}}(I_n)`)**:
If `∏_{m ∈ R_{n^{2/3}}(I_n)} m^{c_m} = 1` with integer exponents `c_m ∈ ℤ`,
then `c_m = 0` for all `m`. -/
theorem legendre_rough_two_thirds_multiplicatively_independent_int (n : ℕ) (c : ℕ →₀ ℤ)
    (hsupp : ∀ m ∈ c.support, InRoughTwoThirds n m)
    (hprod : ∏ m ∈ c.support, (m : ℚ) ^ (c m) = 1) :
    c = 0 :=
  finsupp_zero_of_multiset_indep (fun _ hx => by have := hx.1; omega)
    (legendre_rough_two_thirds_multiplicatively_independent n) c hsupp hprod

end HyperbolaForest

/-- info: 'HyperbolaForest.hyperbola_bipartite_and_degree_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.hyperbola_bipartite_and_degree_le_two

/-- info: 'HyperbolaForest.hyperbola_bridge_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.hyperbola_bridge_unique

/-- info: 'HyperbolaForest.hyperbola_no_even_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.hyperbola_no_even_cycle

/-- info: 'HyperbolaForest.hyperbola_is_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.hyperbola_is_acyclic

/-- info: 'HyperbolaForest.semiprime_hyperbola_star_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.semiprime_hyperbola_star_forest

/-- info: 'HyperbolaForest.card_prime_pairs_le_primes_add_twins' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms HyperbolaForest.card_prime_pairs_le_primes_add_twins

/-- info: 'HyperbolaForest.legendre_P2_multiplicatively_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HyperbolaForest.legendre_P2_multiplicatively_independent

/--
info: 'HyperbolaForest.legendre_P2_multiplicatively_independent_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperbolaForest.legendre_P2_multiplicatively_independent_int

/--
info: 'HyperbolaForest.legendre_rough_two_thirds_multiplicatively_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperbolaForest.legendre_rough_two_thirds_multiplicatively_independent

/--
info: 'HyperbolaForest.legendre_rough_two_thirds_multiplicatively_independent_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HyperbolaForest.legendre_rough_two_thirds_multiplicatively_independent_int
