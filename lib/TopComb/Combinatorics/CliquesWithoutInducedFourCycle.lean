module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Large cliques in graphs without an induced four-cycle

Let `G` be a graph on `n` vertices with at least `α C(n, 2)` edges that does not contain `K_{2,2}`,
the cycle with four vertices, as an induced subgraph. A. Gyárfás, A. Hubenko and J. Solymosi proved
that `G` has a clique with at least `(α ^ 2 / 10) n` vertices. Here the bound is
`(1 - √(1 - α)) ^ 2 n` (`le_cliqueNum_of_not_isIndContained`), which is due to A. F. Holmsen, and
which is at least `(α ^ 2 / 4) n` (`sq_div_four_le_sq_one_sub_sqrt`).

A missing edge is a pair of distinct vertices that are not adjacent. The proof has three steps.

* A set `S` of vertices contains `t` disjoint missing edges such that the remaining vertices of `S`
  form a clique (`exists_missing_matching`).
* If `S` has `t` disjoint missing edges, it has at least `t (t + 1) / 2` missing edges, since there
  is a missing edge between any two of them (`card_mul_succ_le_card_missingPairs`).
* These estimates are applied to the neighbourhoods of all vertices. Some missing edge is contained
  in the neighbourhoods of many vertices, and these vertices form a clique.

## References

* A. F. Holmsen, *Large cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245.
* A. Gyárfás, A. Hubenko, J. Solymosi, *Large cliques in C₄-free graphs*, Combinatorica 22 (2002),
  269–274.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.InducedFourCycle

variable {V : Type*} {G : SimpleGraph V}

/-- In a graph without an induced `K_{2,2}`, two missing edges are not completely joined. -/
theorem not_adj_of_not_isIndContained
    (hG : ¬(completeBipartiteGraph (Fin 2) (Fin 2)).IsIndContained G) {a : Bool → V} {b : Bool → V}
    (ha : a false ≠ a true) (ha' : ¬G.Adj (a false) (a true)) (hb : b false ≠ b true)
    (hb' : ¬G.Adj (b false) (b true)) : ∃ x y, ¬G.Adj (a x) (b y) := by
  by_contra! h
  have ha₂ : ∀ x y, a x = a y → x = y := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h ha, absurd h.symm ha, rfl]
  have hb₂ : ∀ x y, b x = b y → x = y := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h hb, absurd h.symm hb, rfl]
  have ha₃ : ∀ x y, ¬G.Adj (a x) (a y) := by
    rintro (_ | _) (_ | _) h
    exacts [G.loopless.irrefl _ h, ha' h, ha' h.symm, G.loopless.irrefl _ h]
  have hb₃ : ∀ x y, ¬G.Adj (b x) (b y) := by
    rintro (_ | _) (_ | _) h
    exacts [G.loopless.irrefl _ h, hb' h, hb' h.symm, G.loopless.irrefl _ h]
  let e := finTwoEquiv
  refine hG ⟨⟨⟨Sum.elim (a ∘ e) (b ∘ e), ?_⟩, ?_⟩⟩
  · rintro (x | x) (y | y) hxy
    · exact congrArg _ (e.injective (ha₂ _ _ hxy))
    · exact absurd (hxy : a (e x) = b (e y)) (h _ _).ne
    · exact absurd (hxy : b (e x) = a (e y)) (h _ _).ne'
    · exact congrArg _ (e.injective (hb₂ _ _ hxy))
  · rintro (x | x) (y | y)
    · exact iff_of_false (ha₃ (e x) (e y)) (by simp)
    · exact iff_of_true (h (e x) (e y)) (by simp)
    · exact iff_of_true (h (e y) (e x)).symm (by simp)
    · exact iff_of_false (hb₃ (e x) (e y)) (by simp)

variable [DecidableEq V]

/-- **Disjoint missing edges**: a finite set `S` of vertices is the disjoint union of a clique and
of the vertices of `t` disjoint missing edges `{f i false, f i true}`. -/
theorem exists_missing_matching (G : SimpleGraph V) (S : Finset V) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Bool → V), (∀ i x, f i x ∈ S) ∧
      (∀ i x j y, f i x = f j y → i = j ∧ x = y) ∧ (∀ i, ¬G.Adj (f i false) (f i true)) ∧
      ∃ K ⊆ S, G.IsClique (K : Set V) ∧ K.card + 2 * Fintype.card ι = S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : G.IsClique (S : Set V)
    · exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
        fun i => i.elim, S, Subset.rfl, hS, by simp [hn]⟩
    obtain ⟨a, ha, b, hb, hab, hadj⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬G.Adj a b := by
      by_contra! h
      exact hS fun a ha b hb hab => h a ha b hb hab
    have hcard : (S \ {a, b}).card + 2 = n := by
      rw [← hn, ← card_pair hab]
      exact card_sdiff_add_card_eq_card (insert_subset ha (singleton_subset_iff.2 hb))
    obtain ⟨ι, _, f, hfS, hinj, hmiss, K, hK, hKc, hKn⟩ := ih _ (by omega) (S \ {a, b}) rfl
    have hfa (i x) : f i x ≠ a := fun h => by simpa [h] using hfS i x
    have hfb (i x) : f i x ≠ b := fun h => by simpa [h] using hfS i x
    refine ⟨Option ι, inferInstance, fun i => i.elim (fun x => cond x b a) f, ?_, ?_, ?_, K,
      hK.trans sdiff_subset, hKc, by rw [Fintype.card_option]; omega⟩
    · rintro (_ | i) x
      · cases x
        exacts [ha, hb]
      · exact (mem_sdiff.1 (hfS i x)).1
    · rintro (_ | i) x (_ | j) y h
      · refine ⟨rfl, ?_⟩
        cases x <;> cases y
        exacts [rfl, absurd h hab, absurd h.symm hab, rfl]
      · cases x
        exacts [absurd h.symm (hfa j y), absurd h.symm (hfb j y)]
      · cases y
        exacts [absurd h (hfa i x), absurd h (hfb i x)]
      · obtain ⟨rfl, rfl⟩ := hinj i x j y h
        exact ⟨rfl, rfl⟩
    · rintro (_ | i)
      exacts [hadj, hmiss i]

open Classical in
/-- The ordered pairs of distinct vertices in `S` that are not adjacent. Every missing edge of `S`
is counted twice. -/
def missingPairs (G : SimpleGraph V) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2

theorem mem_missingPairs {S : Finset V} {p : V × V} :
    p ∈ missingPairs G S ↔ (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2 := by
  simp [missingPairs]

/-- **Many missing edges**: in a graph without an induced `K_{2,2}`, a set with `t` disjoint missing
edges contains at least `t (t + 1) / 2` missing edges. -/
theorem card_mul_succ_le_card_missingPairs
    (hG : ¬(completeBipartiteGraph (Fin 2) (Fin 2)).IsIndContained G) {S : Finset V} {ι : Type}
    [Fintype ι] {f : ι → Bool → V} (hfS : ∀ i x, f i x ∈ S)
    (hinj : ∀ i x j y, f i x = f j y → i = j ∧ x = y) (hmiss : ∀ i, ¬G.Adj (f i false) (f i true)) :
    Fintype.card ι * (Fintype.card ι + 1) ≤ (missingPairs G S).card := by
  classical
  have hne (i) : f i false ≠ f i true := fun h => Bool.false_ne_true (hinj _ _ _ _ h).2
  have h1 (i j) : ∃ x y, ¬G.Adj (f i x) (f j y) ∧ (i = j → x = false ∧ y = true) := by
    by_cases hij : i = j
    · subst hij
      exact ⟨false, true, hmiss i, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨x, y, h⟩ := not_adj_of_not_isIndContained hG (hne i) (hmiss i) (hne j) (hmiss j)
      exact ⟨x, y, h, fun h => absurd h hij⟩
  choose x y hxy hdiag using h1
  let g : (ι × ι) ⊕ ι → V × V := Sum.elim (fun p => (f p.1 (x p.1 p.2), f p.2 (y p.1 p.2)))
    fun i => (f i true, f i false)
  have hg : Function.Injective g := by
    rintro (⟨i, j⟩ | i) (⟨i', j'⟩ | i') h
    · have h2 := Prod.ext_iff.1 h
      exact congrArg _ (Prod.ext (hinj _ _ _ _ h2.1).1 (hinj _ _ _ _ h2.2).1)
    · have h2 := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := hinj _ _ _ _ h2.1
      obtain ⟨h5, -⟩ := hinj _ _ _ _ h2.2
      have h6 := (hdiag i j (h3.trans h5.symm)).1
      exact absurd (h6.symm.trans h4) Bool.false_ne_true
    · have h2 := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := hinj _ _ _ _ h2.1
      obtain ⟨h5, -⟩ := hinj _ _ _ _ h2.2
      have h6 := (hdiag i' j' (h3.symm.trans h5)).1
      exact absurd (h6.symm.trans h4.symm) Bool.false_ne_true
    · exact congrArg _ (hinj _ _ _ _ (Prod.ext_iff.1 h).1).1
  have hgS : ∀ p, g p ∈ missingPairs G S := by
    rintro (⟨i, j⟩ | i)
    · refine mem_missingPairs.2 ⟨⟨hfS _ _, hfS _ _⟩, fun h => ?_, hxy i j⟩
      obtain ⟨h0, h⟩ := hinj _ _ _ _ h
      obtain ⟨h1, h2⟩ := hdiag i j h0
      exact Bool.false_ne_true (h1.symm.trans (h.trans h2))
    · exact mem_missingPairs.2 ⟨⟨hfS _ _, hfS _ _⟩, (hne i).symm, fun h => hmiss i h.symm⟩
  have h2 := card_le_card_of_injOn (s := univ) g (fun p _ => hgS p) hg.injOn
  rw [card_univ, Fintype.card_sum, Fintype.card_prod] at h2
  linarith

omit [DecidableEq V] in
/-- The set of the vertices that are adjacent to both ends of a missing edge is a clique, if the
graph has no induced `K_{2,2}`. -/
theorem isClique_of_forall_adj (hG : ¬(completeBipartiteGraph (Fin 2) (Fin 2)).IsIndContained G)
    {a b : V} (hab : a ≠ b) (hadj : ¬G.Adj a b) {S : Finset V}
    (hS : ∀ v ∈ S, G.Adj v a ∧ G.Adj v b) : G.IsClique (S : Set V) := by
  intro c hc d hd hcd
  by_contra h
  obtain ⟨x, y, hxy⟩ := not_adj_of_not_isIndContained hG (a := fun x => cond x d c)
    (b := fun x => cond x b a) hcd h hab hadj
  cases x <;> cases y
  exacts [hxy (hS c hc).1, hxy (hS c hc).2, hxy (hS d hd).1, hxy (hS d hd).2]

/-- The constant `(1 - √(1 - α)) ^ 2` is at least `α ^ 2 / 4`. -/
theorem sq_div_four_le_sq_one_sub_sqrt {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    α ^ 2 / 4 ≤ (1 - √(1 - α)) ^ 2 := by
  have h2 := Real.sq_sqrt (sub_nonneg.2 h1)
  have h3 := Real.sqrt_nonneg (1 - α)
  have h4 : √(1 - α) ≤ 1 := by nlinarith
  have h5 : α / 2 ≤ 1 - √(1 - α) := by nlinarith
  calc α ^ 2 / 4 = (α / 2) ^ 2 := by ring
    _ ≤ _ := by gcongr

end InducedFourCycle

open InducedFourCycle

/-- **Large cliques in graphs without an induced `K_{2,2}`** (Theorem 1.1 of A. F. Holmsen, *Large
cliques in hypergraphs with forbidden substructures*, arXiv:1903.00245). If a graph on `n` vertices
has at least `α C(n, 2)` edges and does not contain `K_{2,2}` as an induced subgraph, then it has a
clique with at least `(1 - √(1 - α)) ^ 2 n` vertices. -/
theorem le_cliqueNum_of_not_isIndContained {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {α : ℝ} (hα : 0 ≤ α)
    (hE : α * (Fintype.card V).choose 2 ≤ G.edgeFinset.card)
    (hG : ¬(completeBipartiteGraph (Fin 2) (Fin 2)).IsIndContained G) :
    (1 - √(1 - α)) ^ 2 * Fintype.card V ≤ G.cliqueNum := by
  classical
  obtain rfl : ‹Fintype G.edgeSet› = G.fintypeEdgeSet := Subsingleton.elim _ _
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : ℝ := √(1 - α) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  by_contra! hlt
  -- there is a missing edge
  have hD : (missingPairs G univ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : G.IsClique ((univ : Finset V) : Set V) := by
      intro a _ b _ hab
      by_contra h2
      exact notMem_empty (a, b) (h ▸ mem_missingPairs.2 ⟨⟨mem_univ _, mem_univ _⟩, hab, h2⟩)
    have h2 : n ≤ G.cliqueNum := by
      rw [hn, ← Finset.card_univ]
      exact Nat.cast_le.2 h1.card_le_cliqueNum
    have h3 : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hD0 : (0 : ℝ) < (missingPairs G univ).card := by exact_mod_cast hD.card_pos
  -- the number of the missing edges
  have hcardD : ((missingPairs G univ).card : ℝ) + 2 * G.edgeFinset.card = n * (n - 1) := by
    have h1 : (missingPairs G univ).card = ∑ a, (univ.filter fun b => a ≠ b ∧ ¬G.Adj a b).card := by
      rw [missingPairs, univ_product_univ, card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun a _ => (card_filter _ _).symm.trans (by congr)
    have h2 (a : V) : (univ.filter fun b => a ≠ b ∧ ¬G.Adj a b).card + G.degree a + 1 =
        Fintype.card V := by
      have h3 : (univ.filter fun b => a ≠ b ∧ ¬G.Adj a b) =
          univ \ insert a (G.neighborFinset a) := by
        ext b
        simp [eq_comm]
      have h4 : (insert a (G.neighborFinset a)).card = G.degree a + 1 :=
        card_insert_of_notMem (by simp)
      have h5 := card_sdiff_add_card_eq_card (subset_univ (insert a (G.neighborFinset a)))
      rw [h3]
      rw [h4, card_univ] at h5
      omega
    have h3 := sum_congr rfl fun a (_ : a ∈ (univ : Finset V)) => h2 a
    rw [sum_add_distrib, sum_add_distrib, ← h1, G.sum_degrees_eq_twice_card_edges, sum_const,
      sum_const, card_univ, smul_eq_mul, smul_eq_mul, mul_one] at h3
    have h4 : (((missingPairs G univ).card + 2 * G.edgeFinset.card + Fintype.card V : ℕ) : ℝ) =
        ((Fintype.card V * Fintype.card V : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    rw [← hn] at h4
    linarith
  have hchoose : ((Fintype.card V).choose 2 : ℝ) = n * (n - 1) / 2 := Nat.cast_choose_two ℝ _
  have hn1 : 0 < n * (n - 1) := by
    have : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
    linarith
  have hn2 : 1 < n := by nlinarith
  rw [hchoose] at hE
  have hα1 : α ≤ 1 := by
    by_contra! h
    nlinarith
  have hs2 : s ^ 2 = 1 - α := Real.sq_sqrt (by linarith)
  -- matchings of missing edges in the neighbourhoods
  have hmatch (v : V) : ∃ t : ℕ, t * (t + 1) ≤ (missingPairs G (G.neighborFinset v)).card ∧
      G.degree v + 1 ≤ G.cliqueNum + 2 * t := by
    obtain ⟨ι, _, f, hfS, hinj, hmiss, K, hK, hKc, hKn⟩ :=
      exists_missing_matching G (G.neighborFinset v)
    refine ⟨Fintype.card ι, card_mul_succ_le_card_missingPairs hG hfS hinj hmiss, ?_⟩
    have hv : v ∉ K := fun h => by simpa using hK h
    have h1 : G.IsClique ((insert v K : Finset V) : Set V) := by
      rw [coe_insert]
      exact hKc.insert fun w hw _ => by simpa using hK hw
    have h2 := h1.card_le_cliqueNum
    rw [card_insert_of_notMem hv] at h2
    have h3 : (G.neighborFinset v).card = G.degree v := rfl
    omega
  choose t ht1 ht2 using hmatch
  -- double counting
  have hdouble : ∑ v, (missingPairs G (G.neighborFinset v)).card ≤
      (missingPairs G univ).card * G.cliqueNum := by
    have h1 (v : V) : missingPairs G (G.neighborFinset v) = bipartiteAbove
        (fun (v : V) (p : V × V) => G.Adj v p.1 ∧ G.Adj v p.2) (missingPairs G univ) v := by
      ext p
      simp only [mem_missingPairs, mem_bipartiteAbove, SimpleGraph.mem_neighborFinset, mem_univ,
        and_self, true_and]
      tauto
    simp only [h1]
    rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨-, hp1, hp2⟩ := mem_missingPairs.1 hp
    exact (isClique_of_forall_adj hG hp1 hp2 fun v hv => (mem_filter.1 hv).2).card_le_cliqueNum
  -- the estimates
  have hdeg : ∑ v, (G.degree v : ℝ) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  let x : V → ℝ := fun v => t v + 1 / 2
  have hx1 : s * (1 - s) * n ^ 2 + n / 2 ≤ ∑ v, x v := by
    have h1 (v : V) : ((G.degree v : ℝ) + 2 - (1 - s) ^ 2 * n) / 2 ≤ x v := by
      have h2 : ((G.degree v + 1 : ℕ) : ℝ) ≤ ((G.cliqueNum + 2 * t v : ℕ) : ℝ) :=
        Nat.cast_le.2 (ht2 v)
      push_cast at h2
      simp only [x]
      linarith
    refine le_trans ?_ (sum_le_sum fun v _ => h1 v)
    rw [← sum_div, sum_sub_distrib, sum_add_distrib, hdeg, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, ← hn]
    have h3 : α = 1 - s ^ 2 := by linarith
    have h4 : (1 - s ^ 2) * (n * (n - 1) / 2) ≤ G.edgeFinset.card := h3 ▸ hE
    have h5 : 0 ≤ s ^ 2 * n := by positivity
    linarith
  have hx2 : (∑ v, x v) ^ 2 ≤ n * ∑ v, x v ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := x)
    rwa [card_univ, ← hn] at this
  have hx3 : ∑ v, x v ^ 2 ≤ (missingPairs G univ).card * G.cliqueNum + n / 4 := by
    have h1 (v : V) : x v ^ 2 = (t v * (t v + 1) : ℕ) + 1 / 4 := by
      simp only [x]
      push_cast
      ring
    simp only [h1]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hn, ← Nat.cast_sum]
    have h2 : ((∑ v, t v * (t v + 1) : ℕ) : ℝ) ≤ ((missingPairs G univ).card * G.cliqueNum : ℕ) :=
      Nat.cast_le.2 ((sum_le_sum fun v _ => ht1 v).trans hdouble)
    push_cast at h2 ⊢
    linarith
  set D : ℝ := ((missingPairs G univ).card : ℝ) with hDdef
  set q : ℝ := s * (1 - s) with hq
  have hq0 : 0 ≤ q := mul_nonneg hs0 (by linarith)
  have hD1 : D ≤ s ^ 2 * (n * (n - 1)) := by
    rw [hs2]
    linarith
  have h1 : D * G.cliqueNum < q ^ 2 * n ^ 2 * (n - 1) := by
    calc D * G.cliqueNum < D * ((1 - s) ^ 2 * n) := by gcongr
      _ ≤ s ^ 2 * (n * (n - 1)) * ((1 - s) ^ 2 * n) := by gcongr
      _ = q ^ 2 * n ^ 2 * (n - 1) := by rw [hq]; ring
  have h2 : (q * n ^ 2 + n / 2) ^ 2 ≤ (∑ v, x v) ^ 2 := by gcongr
  have h3 : (q * n ^ 2 + n / 2) ^ 2 ≤ n * (D * G.cliqueNum + n / 4) :=
    h2.trans (hx2.trans (by gcongr))
  have h4 : n * (D * G.cliqueNum) < n * (q ^ 2 * n ^ 2 * (n - 1)) := by gcongr
  have h5 : 0 ≤ q * n ^ 3 + q ^ 2 * n ^ 3 := by positivity
  nlinarith

/-- **The theorem of Gyárfás, Hubenko and Solymosi** (*Large cliques in C₄-free graphs*, 2002),
with the constant `1 / 4` in place of `1 / 10`: if a graph on `n` vertices has at least `α C(n, 2)`
edges, with `0 ≤ α ≤ 1`, and does not contain `K_{2,2}` as an induced subgraph, then it has a clique
with at least `(α ^ 2 / 4) n` vertices. -/
theorem sq_div_four_mul_le_cliqueNum_of_not_isIndContained {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hE : α * (Fintype.card V).choose 2 ≤ G.edgeFinset.card)
    (hG : ¬(completeBipartiteGraph (Fin 2) (Fin 2)).IsIndContained G) :
    α ^ 2 / 4 * Fintype.card V ≤ G.cliqueNum :=
  (mul_le_mul_of_nonneg_right (sq_div_four_le_sq_one_sub_sqrt hα hα1) (Nat.cast_nonneg _)).trans
    (le_cliqueNum_of_not_isIndContained G hα hE hG)

end TopComb
