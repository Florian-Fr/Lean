module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TopComb.Shelling.DecomposabilityCriteria

/-!
# Trees as complexes

A graph is identified with the complex whose faces are its vertices and edges.

* `TopComb.shellingEdgeGraph Δ`: the graph of the vertices and edges of the complex `Δ`.
* `TopComb.IsTreeComplex Δ`: the complex `Δ` is a tree.
* `TopComb.IsLeafTree Δ`: the complex `Δ` is obtained from an edge by adding leaves one at a time.
* `TopComb.IsTreeComplex.isLeafTree`: finite trees with at least two vertices are obtained from an
  edge by adding leaves.
* `TopComb.IsLeafTree.isDecomposable_zero`: these trees are vertex decomposable.
* `TopComb.isTreeComplex_of_path`: paths are trees.

## References

* S. Oh, *Completing shellings with `d - 2` extra vertices*, arXiv:2609.32721, Section 4.3.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb

variable {M : Type*} [DecidableEq M]

/-- The graph of the vertices and edges of the complex `Δ`. -/
def shellingEdgeGraph (Δ : PreAbstractSimplicialComplex M) : SimpleGraph {v : M // {v} ∈ Δ} where
  Adj x y := x ≠ y ∧ {x.1, y.1} ∈ Δ
  symm := ⟨fun x y h => ⟨h.1.symm, pair_comm x.1 y.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The complex `Δ` is a **tree**: its faces have at most two elements, and its vertices and edges
are the vertices and edges of a tree. -/
def IsTreeComplex (Δ : PreAbstractSimplicialComplex M) : Prop :=
  (∀ T ∈ Δ, #T ≤ 2) ∧ (shellingEdgeGraph Δ).IsTree

/-- The complexes that are obtained from an edge by adding leaves one at a time. -/
inductive IsLeafTree : PreAbstractSimplicialComplex M → Prop
  /-- An edge. -/
  | edge {u w : M} (h : u ≠ w) : IsLeafTree (simplex {u, w})
  /-- The leaf `l` with the neighbour `w` is added. -/
  | leaf {Δ : PreAbstractSimplicialComplex M} {l w : M} (hne : l ≠ w) (hw : {l, w} ∈ Δ)
      (hl : ∀ T ∈ Δ, l ∈ T → T ⊆ {l, w}) (h : IsLeafTree (deletion Δ {l})) : IsLeafTree Δ

variable {Δ : PreAbstractSimplicialComplex M} {T : Finset M}

/-- Every face is contained in an edge. -/
theorem IsLeafTree.exists_edge (h : IsLeafTree Δ) : ∀ T ∈ augFaces Δ, ∃ x y, x ≠ y ∧ {x, y} ∈ Δ ∧
    T ⊆ {x, y} := by
  induction h with
  | @edge u w h =>
    intro T hT
    refine ⟨u, w, h, mem_simplex.2 ⟨insert_nonempty _ _, Subset.rfl⟩, ?_⟩
    rcases hT with rfl | hT
    exacts [empty_subset _, (mem_simplex.1 hT).2]
  | @leaf Δ l w hne hw hl h ih =>
    intro T hT
    by_cases hlT : l ∈ T
    · exact ⟨l, w, hne, hw, hl T ((mem_augFaces_of_nonempty ⟨l, hlT⟩).1 hT) hlT⟩
    · obtain ⟨x, y, h1, h2, h3⟩ := ih T (hT.imp id fun h =>
        mem_deletion.2 ⟨h, fun h' => hlT (singleton_subset_iff.1 h')⟩)
      exact ⟨x, y, h1, (mem_deletion.1 h2).1, h3⟩

/-- The faces have at most two elements. -/
theorem IsLeafTree.card_le (h : IsLeafTree Δ) : ∀ T ∈ Δ, #T ≤ 2 := fun T hT => by
  obtain ⟨x, y, -, -, h3⟩ := h.exists_edge T (.inr hT)
  exact (card_le_card h3).trans card_le_two

/-- The complex is pure of dimension one. -/
theorem IsLeafTree.isPure (h : IsLeafTree Δ) : Δ.IsPure 1 := isPure_iff.2 fun T hT =>
  let ⟨x, y, h1, h2, h3⟩ := h.exists_edge T (.inr hT)
  ⟨{x, y}, h2, h3, card_pair h1⟩

/-- Every vertex has a neighbour. -/
theorem IsLeafTree.exists_neighbor (h : IsLeafTree Δ) {w : M} (hw : {w} ∈ Δ) :
    ∃ v, v ≠ w ∧ {v, w} ∈ Δ := by
  obtain ⟨x, y, h1, h2, h3⟩ := h.exists_edge _ (.inr hw)
  rcases mem_insert.1 (singleton_subset_iff.1 h3) with rfl | h4
  · exact ⟨y, h1.symm, pair_comm w y ▸ h2⟩
  · rw [mem_singleton.1 h4]
    exact ⟨x, h1, h2⟩

/-- In a tree with the leaf `l`, the neighbour of `l` has another neighbour if the deletion of `l`
is a tree with an edge. -/
theorem IsLeafTree.exists_neighbor_deletion {l w : M} (hne : l ≠ w) (hw : {l, w} ∈ Δ)
    (h : IsLeafTree (deletion Δ {l})) : ∃ v, v ≠ w ∧ v ≠ l ∧ {v, w} ∈ Δ := by
  have hw' : {w} ∈ deletion Δ {l} := mem_deletion.2
    ⟨(Δ.isRelLowerSet_faces hw).2 (by simp) (singleton_nonempty w), by simpa using hne⟩
  obtain ⟨v, h1, h2⟩ := h.exists_neighbor hw'
  obtain ⟨h3, h4⟩ := mem_deletion.1 h2
  exact ⟨v, h1, fun h => h4 (by simp [h]), h3⟩

/-- Trees with an edge are vertex decomposable. -/
theorem IsLeafTree.isDecomposable_zero (h : IsLeafTree Δ) : IsDecomposable 0 Δ := by
  induction h with
  | edge h => exact .simplex _
  | @leaf Δ l w hne hw hl h ih =>
    have hΔ : IsLeafTree Δ := .leaf hne hw hl h
    have hlΔ : {l} ∈ Δ := (Δ.isRelLowerSet_faces hw).2 (by simp) (singleton_nonempty l)
    have hlink : link Δ {l} = simplex {w} := by
      refine SetLike.ext fun T => ?_
      rw [mem_link_nonempty, mem_simplex, disjoint_singleton_right]
      refine and_congr_right fun hT => ⟨fun ⟨h1, h2⟩ x hx => ?_, fun h1 => ?_⟩
      · have h3 := hl _ h2 (by simp) (mem_union_left _ hx)
        simp only [mem_insert] at h3
        exact h3.resolve_left fun h => h1 (h ▸ hx)
      · refine ⟨fun h2 => hne (mem_singleton.1 (h1 h2)), ?_⟩
        rw [(subset_singleton_iff.1 h1).resolve_left hT.ne_empty, union_comm]
        exact hw
    refine .shed hΔ.isPure ((isGluableFace_iff hΔ.isPure hlΔ (by simp)).2 ?_) ih
      (hlink ▸ .simplex _)
    intro f hf H hH hHc hlH
    rw [mem_singleton] at hf
    subst hf
    obtain rfl : H = {f, w} := eq_of_subset_of_card_le (hl H hH (singleton_subset_iff.1 hlH))
      (by rw [hHc, card_pair hne])
    obtain ⟨v, h1, h2, h3⟩ := h.exists_neighbor_deletion hne hw
    refine ⟨{v, w}, h3, card_pair h1, ?_⟩
    ext x
    simp only [mem_inter, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ⟨rfl | rfl, h4 | h4⟩
      exacts [absurd h4 h2.symm, absurd h4 hne, ⟨hne.symm, .inr rfl⟩, ⟨hne.symm, .inr rfl⟩]
    · rintro ⟨h4, h5⟩
      exact ⟨h5, .inr (h5.resolve_left h4)⟩

/-- **Finite trees with at least two vertices are obtained from an edge by adding leaves.** -/
theorem IsTreeComplex.isLeafTree (h : IsTreeComplex Δ) (hfin : Finite {v : M // {v} ∈ Δ})
    (hnt : Nontrivial {v : M // {v} ∈ Δ}) : IsLeafTree Δ := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card {v : M // {v} ∈ Δ} = n := ⟨_, rfl⟩
  induction n generalizing Δ with
  | zero => exact absurd (Nat.card_pos (α := {v : M // {v} ∈ Δ})) (by omega)
  | succ n ih =>
    obtain ⟨hcard, htree⟩ := h
    have := Fintype.ofFinite {v : M // {v} ∈ Δ}
    obtain ⟨⟨l, hl⟩, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
    obtain ⟨⟨w, hw⟩, ⟨hne, hlw⟩, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.1 hdeg
    have hne' : l ≠ w := fun h => hne (Subtype.ext h)
    have hleaf : ∀ T ∈ Δ, l ∈ T → T ⊆ {l, w} := fun T hT hlT x hx => by
      by_cases hxl : x = l
      · simp [hxl]
      have h1 : ({x} : Finset M) ∈ Δ :=
        (Δ.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 hx) (singleton_nonempty x)
      have h2 : ({l, x} : Finset M) ∈ Δ := (Δ.isRelLowerSet_faces hT).2
        (insert_subset hlT (singleton_subset_iff.2 hx)) (insert_nonempty _ _)
      have h3 := huniq ⟨x, h1⟩ ⟨fun h => hxl (congrArg Subtype.val h).symm, h2⟩
      have h4 : x = w := congrArg Subtype.val h3
      simp [h4]
    -- the graph of the deletion of the leaf
    have hmem : ∀ v, {v} ∈ deletion Δ {l} ↔ {v} ∈ Δ ∧ v ≠ l := fun v => by
      rw [mem_deletion, singleton_subset_singleton, ne_comm]
    let e : shellingEdgeGraph (deletion Δ {l}) ≃g (shellingEdgeGraph Δ).induce {⟨l, hl⟩}ᶜ :=
      { toFun := fun v => ⟨⟨v.1, ((hmem v.1).1 v.2).1⟩, fun h =>
          ((hmem v.1).1 v.2).2 (congrArg Subtype.val h)⟩
        invFun := fun v => ⟨v.1.1, (hmem v.1.1).2 ⟨v.1.2, fun h => v.2 (Subtype.ext h)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by
          intro v v'
          change (_ ≠ _ ∧ _ ∈ Δ) ↔ (_ ≠ _ ∧ _ ∈ deletion Δ {l})
          rw [mem_deletion, singleton_subset_iff, mem_insert, mem_singleton]
          have h1 := ((hmem v.1).1 v.2).2
          have h2 := ((hmem v'.1).1 v'.2).2
          refine and_congr (not_congr ?_) (and_iff_left ?_).symm
          · rw [Subtype.ext_iff, Subtype.ext_iff]
            rfl
          · exact fun h => h.elim (fun h => h1 h.symm) fun h => h2 h.symm }
    have htree' : (shellingEdgeGraph (deletion Δ {l})).IsTree := by
      rw [e.isTree_iff]
      exact ⟨htree.connected.induce_compl_singleton_of_degree_eq_one hdeg, htree.isAcyclic.induce _⟩
    have hcard' : Nat.card {v : M // {v} ∈ deletion Δ {l}} = n := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_compl_set,
        ← Nat.card_eq_fintype_card, hn]
      simp
    have hfin' : Finite {v : M // {v} ∈ deletion Δ {l}} := Finite.of_equiv _ e.toEquiv.symm
    by_cases hnt' : Nontrivial {v : M // {v} ∈ deletion Δ {l}}
    · exact .leaf hne' hlw hleaf (ih ⟨fun T hT => hcard T (mem_deletion.1 hT).1, htree'⟩ hfin' hnt'
        hcard')
    · have hw' : {w} ∈ deletion Δ {l} := (hmem w).2 ⟨hw, hne'.symm⟩
      have hsub : ∀ v, {v} ∈ Δ → v = l ∨ v = w := fun v hv => by
        by_contra! hcon
        exact hnt' ⟨⟨v, (hmem v).2 ⟨hv, hcon.1⟩⟩, ⟨w, hw'⟩, fun h =>
          hcon.2 (congrArg Subtype.val h)⟩
      have : Δ = simplex {l, w} := by
        refine SetLike.ext fun T => ⟨fun hT => mem_simplex.2 ⟨(Δ.isRelLowerSet_faces hT).1,
          fun x hx => ?_⟩, fun hT => ?_⟩
        · simpa using hsub x ((Δ.isRelLowerSet_faces hT).2 (singleton_subset_iff.2 hx)
            (singleton_nonempty x))
        · obtain ⟨h1, h2⟩ := mem_simplex.1 hT
          exact (Δ.isRelLowerSet_faces hlw).2 h2 h1
      rw [this]
      exact .edge hne'

/-- A tree that is pure of dimension one is obtained from an edge by adding leaves. -/
theorem IsTreeComplex.isLeafTree_of_isPure (h : IsTreeComplex Δ) (hΔ : Δ.IsPure 1)
    (hfin : Finite {v : M // {v} ∈ Δ}) : IsLeafTree Δ := by
  refine h.isLeafTree hfin ?_
  obtain ⟨⟨v, hv⟩⟩ := h.2.connected.nonempty
  obtain ⟨e, he, -, hc⟩ := hΔ.exists_coface hv
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hc
  have hsub : ∀ z ∈ ({x, y} : Finset M), {z} ∈ Δ := fun z hz =>
    (Δ.isRelLowerSet_faces he).2 (singleton_subset_iff.2 hz) (singleton_nonempty z)
  exact ⟨⟨x, hsub x (by simp)⟩, ⟨y, hsub y (by simp)⟩, fun h => hxy (congrArg Subtype.val h)⟩

/-- **Paths are trees.** If the vertices of `Δ` are the different elements `f 0, …, f n`, and the
edges are the pairs of consecutive elements, then `Δ` is a tree. -/
theorem isTreeComplex_of_path {n : ℕ} (hΔ : ∀ T ∈ Δ, #T ≤ 2) (f : Fin (n + 1) → M)
    (hf : Function.Injective f) (hv : ∀ v, {v} ∈ Δ ↔ ∃ i, f i = v)
    (he : ∀ i j, i ≠ j → ({f i, f j} ∈ Δ ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) : IsTreeComplex Δ := by
  refine ⟨hΔ, ?_⟩
  let g : Fin (n + 1) → {v : M // {v} ∈ Δ} := fun i => ⟨f i, (hv _).2 ⟨i, rfl⟩⟩
  have hg : Function.Bijective g := ⟨fun i j h => hf (congrArg Subtype.val h), fun v =>
    ((hv v.1).1 v.2).imp fun i hi => Subtype.ext hi⟩
  let e : SimpleGraph.pathGraph (n + 1) ≃g shellingEdgeGraph Δ :=
    { toEquiv := Equiv.ofBijective g hg
      map_rel_iff' := by
        intro i j
        rw [SimpleGraph.pathGraph_adj]
        change (g i ≠ g j ∧ {f i, f j} ∈ Δ) ↔ _
        rw [hg.1.ne_iff]
        constructor
        · exact fun h => (he i j h.1).1 h.2
        · intro h
          have h1 : i ≠ j := by
            rintro rfl
            omega
          exact ⟨h1, (he i j h1).2 h⟩ }
  exact e.isTree_iff.1 (SimpleGraph.isTree_pathGraph_add_one n)

end TopComb
