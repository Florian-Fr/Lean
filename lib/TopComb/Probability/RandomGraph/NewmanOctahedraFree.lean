module

public import TopComb.Simplicial.EdgePathFree
public import TopComb.Probability.RandomGraph.ActualCrosspolytopeTerminal

/-!
# Complexes whose triangles lie in disjoint octahedra have free fundamental group

Let `K` be an abstract simplicial complex that contains pairwise vertex-disjoint boundaries of
octahedra, given by embeddings `rep i` of the six vertices `(j, ±)`, such that every face with
more than two vertices is contained in one of them and opposite vertices of an octahedron are not
adjacent in `K` (`TrianglesInOctahedra`). Then all edge-path groups of `K` are free
(`TrianglesInOctahedra.isFreeGroup_edgePathGroup`).

In each octahedron let `T` be the spanning tree that consists of the four edges at the vertex
`(0, +)` and the edge from `(1, +)` to `(0, -)`. Let `Z` be the graph obtained from the
`1`-skeleton of `K` by deleting the edges of the octahedra that are not in these trees
(`octahedraGraph`). An edge of an octahedron is homotopic in the octahedron to the path in `T`
with the same ends, and the three paths of a triangle in the octahedron compose. So `K` and the
graph `Z` have isomorphic edge-path groups.
-/

@[expose] public section
noncomputable section

open Set Finset AbstractSimplicialComplex
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V] {I : Type}

/-- The triangles of `K` lie in vertex-disjoint induced boundaries of octahedra. -/
structure TrianglesInOctahedra (K : AbstractSimplicialComplex V)
    (rep : I → (CrossVertex 2 ↪ V)) : Prop where
  /-- Different octahedra have no common vertex. -/
  disjoint : Pairwise fun i j => Disjoint (Set.range (rep i)) (Set.range (rep j))
  /-- Every face with more than two vertices lies in an octahedron. -/
  exists_subset : ∀ s ∈ K, 2 < s.card → ∃ i, (s : Set V) ⊆ Set.range (rep i)
  /-- The facets of the octahedra are faces. -/
  facet_mem : ∀ i c, crosspolytopeFacet (rep i) c ∈ K
  /-- Opposite vertices are not adjacent. -/
  induced : ∀ i x y, K.IsEdge (rep i x) (rep i y) → x = y ∨ x.1 ≠ y.1

/-- The relation of being equal or adjacent in the spanning tree of an octahedron. -/
def OctaTree (f : CrossVertex 2 ↪ V) (a b : V) : Prop :=
  a = b ∨ (a = f (0, false) ∧ b ≠ f (0, true)) ∨ (b = f (0, false) ∧ a ≠ f (0, true)) ∨
    (a = f (1, false) ∧ b = f (0, true)) ∨ (a = f (0, true) ∧ b = f (1, false))

omit [DecidableEq V] in
theorem OctaTree.symm {f : CrossVertex 2 ↪ V} {a b : V} (h : OctaTree f a b) :
    OctaTree f b a := by
  rcases h with rfl | h | h | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))

/-- The graph obtained from the `1`-skeleton of `K` by keeping, in each octahedron, only the edges
of a spanning tree. -/
def octahedraGraph (K : AbstractSimplicialComplex V) (rep : I → (CrossVertex 2 ↪ V)) :
    AbstractSimplicialComplex V where
  faces := {s | s ∈ K ∧ s.card ≤ 2 ∧ ∀ i, ∀ a ∈ s, ∀ b ∈ s, a ∈ Set.range (rep i) →
    b ∈ Set.range (rep i) → OctaTree (rep i) a b}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hc, h⟩
    refine ⟨(K.isRelLowerSet_faces hs).1, fun t hts ht => ⟨?_, ?_, ?_⟩⟩
    · exact K.isRelLowerSet_faces.mem_of_le hs hts ht
    · exact (Finset.card_le_card hts).trans hc
    · exact fun i a ha b hb => h i a (hts ha) b (hts hb)
  singleton_mem v := by
    refine ⟨K.singleton_mem v, by simp, fun i a ha b hb _ _ => Or.inl ?_⟩
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]

section Graph

variable {K : AbstractSimplicialComplex V} {rep : I → (CrossVertex 2 ↪ V)}

omit [DecidableEq V] in
theorem octahedraGraph_le : IsSimplicialVertexMap (octahedraGraph K rep) K id :=
  fun s hs => ⟨s, hs.1, fun _ h => h⟩

theorem octahedraGraph_isEdge {a b : V} (h : K.IsEdge a b)
    (ht : ∀ i, a ∈ Set.range (rep i) → b ∈ Set.range (rep i) → OctaTree (rep i) a b) :
    (octahedraGraph K rep).IsEdge a b := by
  obtain ⟨σ, hσ, ha, hb⟩ := K.isEdge_iff.1 h
  refine (isEdge_iff _).2 ⟨{a, b}, ⟨?_, Finset.card_le_two, ?_⟩, by simp, by simp⟩
  · refine K.isRelLowerSet_faces.mem_of_le hσ ?_ (Finset.insert_nonempty _ _)
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  · intro i x hx y hy hxi hyi
    rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact ht i hxi hyi
    · exact (ht i hyi hxi).symm
    · exact Or.inl rfl

omit [DecidableEq V] in
theorem octaTree_of_isEdge {a b : V} (h : (octahedraGraph K rep).IsEdge a b) {i : I}
    (ha : a ∈ Set.range (rep i)) (hb : b ∈ Set.range (rep i)) : OctaTree (rep i) a b := by
  obtain ⟨σ, hσ, haσ, hbσ⟩ := (isEdge_iff _).1 h
  exact hσ.2.2 i a haσ b hbσ ha hb

end Graph

/-- Two vertices of the octahedron are equal or not opposite. -/
def Compat (x y : CrossVertex 2) : Prop := x = y ∨ x.1 ≠ y.1

theorem Compat.symm {x y : CrossVertex 2} (h : Compat x y) : Compat y x :=
  h.elim (fun h => Or.inl h.symm) fun h => Or.inr h.symm

theorem compat_of_ne {x y : CrossVertex 2} (h : x.1 ≠ y.1) : Compat x y := Or.inr h

theorem compat_root {x : CrossVertex 2} (h : x ≠ (0, true)) : Compat (0, false) x := by
  obtain ⟨j, b⟩ := x
  by_cases hj : j = 0
  · subst hj
    cases b
    · exact Or.inl rfl
    · exact absurd rfl h
  · exact Or.inr (Ne.symm hj)

namespace TrianglesInOctahedra

variable {K : AbstractSimplicialComplex V} {rep : I → (CrossVertex 2 ↪ V)}
  (H : TrianglesInOctahedra K rep)
include H

theorem isTriangle (i : I) {x y z : CrossVertex 2} (hxy : Compat x y) (hyz : Compat y z)
    (hxz : Compat x z) : K.IsTriangle (rep i x) (rep i y) (rep i z) := by
  let c : Fin (2 + 1) → Bool := fun j =>
    if j = x.1 then x.2 else if j = y.1 then y.2 else z.2
  refine K.isTriangle_iff.2 ⟨_, H.facet_mem i c, ?_, ?_, ?_⟩
  · refine Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, ?_⟩
    simp [c]
  · refine Finset.mem_image.2 ⟨y.1, Finset.mem_univ _, ?_⟩
    rcases hxy with rfl | h
    · simp [c]
    · simp [c, h.symm]
  · refine Finset.mem_image.2 ⟨z.1, Finset.mem_univ _, ?_⟩
    rcases hxz with rfl | h
    · simp [c]
    · rcases hyz with rfl | h'
      · simp [c, h.symm]
      · simp [c, h.symm, h'.symm]

theorem isEdge (i : I) {x y : CrossVertex 2} (h : Compat x y) : K.IsEdge (rep i x) (rep i y) :=
  (H.isTriangle i h (Or.inl rfl) h).isEdge₁₂

theorem isEdge_root (i : I) {a : V} (ha : a ∈ Set.range (rep i)) (hne : a ≠ rep i (0, true)) :
    (octahedraGraph K rep).IsEdge (rep i (0, false)) a := by
  obtain ⟨x, rfl⟩ := ha
  refine octahedraGraph_isEdge (H.isEdge i (compat_root fun h => hne (h ▸ rfl)))
    fun j hj _ => ?_
  obtain rfl : j = i := by
    by_contra hji
    exact Set.disjoint_left.1 (H.disjoint hji) hj ⟨_, rfl⟩
  exact Or.inr (Or.inl ⟨rfl, hne⟩)

theorem isEdge_last (i : I) :
    (octahedraGraph K rep).IsEdge (rep i (1, false)) (rep i (0, true)) := by
  refine octahedraGraph_isEdge (H.isEdge i (compat_of_ne (by simp))) fun j hj _ => ?_
  obtain rfl : j = i := by
    by_contra hji
    exact Set.disjoint_left.1 (H.disjoint hji) hj ⟨_, rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The path in the spanning tree from `(0, +)` to a vertex of the octahedron. -/
def treePath (i : I) (a : V) (ha : a ∈ Set.range (rep i)) :
    (octahedraGraph K rep).EdgePathClass (rep i (0, false)) a :=
  if h : a ≠ rep i (0, true) then EdgePathClass.ofEdge (H.isEdge_root i ha h)
  else EdgePathClass.comp
    (EdgePathClass.ofEdge
      (H.isEdge_root i (a := rep i (1, false)) (Set.mem_range_self _) (by simp)))
    (EdgePathClass.ofEdge ((not_not.1 h) ▸ H.isEdge_last i))

theorem treePath_of_ne {i : I} {a : V} (ha : a ∈ Set.range (rep i)) (h : a ≠ rep i (0, true)) :
    H.treePath i a ha = EdgePathClass.ofEdge (H.isEdge_root i ha h) :=
  dite_eq_left h

theorem treePath_last (i : I) :
    H.treePath i (rep i (0, true)) (Set.mem_range_self _) = EdgePathClass.comp
    (EdgePathClass.ofEdge
      (H.isEdge_root i (a := rep i (1, false)) (Set.mem_range_self _) (by simp)))
    (EdgePathClass.ofEdge (H.isEdge_last i)) :=
  dite_eq_right (by simp)

/-- The path in the graph that replaces an edge of `K`. -/
def edgeReplacement {a b : V} (h : K.IsEdge a b) : (octahedraGraph K rep).EdgePathClass a b :=
  if hi : ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i) then
    EdgePathClass.comp (EdgePathClass.inv (H.treePath hi.choose a hi.choose_spec.1))
      (H.treePath hi.choose b hi.choose_spec.2)
  else EdgePathClass.ofEdge
    (octahedraGraph_isEdge h fun i ha hb => absurd ⟨i, ha, hb⟩ hi)

theorem edgeReplacement_eq {a b : V} (h : K.IsEdge a b) (i : I) (ha : a ∈ Set.range (rep i))
    (hb : b ∈ Set.range (rep i)) : H.edgeReplacement h =
      EdgePathClass.comp (EdgePathClass.inv (H.treePath i a ha)) (H.treePath i b hb) := by
  have hi : ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i) := ⟨i, ha, hb⟩
  have key : ∀ j (hj : a ∈ Set.range (rep j) ∧ b ∈ Set.range (rep j)),
      EdgePathClass.comp (EdgePathClass.inv (H.treePath j a hj.1)) (H.treePath j b hj.2) =
        EdgePathClass.comp (EdgePathClass.inv (H.treePath i a ha)) (H.treePath i b hb) := by
    intro j hj
    obtain rfl : j = i := by
      by_contra hji
      exact Set.disjoint_left.1 (H.disjoint hji) hj.1 ha
    rfl
  rw [edgeReplacement, dite_eq_left hi]
  exact key _ hi.choose_spec

theorem edgeReplacement_of_not {a b : V} (h : K.IsEdge a b)
    (hi : ¬ ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i)) : H.edgeReplacement h =
      EdgePathClass.ofEdge (octahedraGraph_isEdge h fun i ha hb => absurd ⟨i, ha, hb⟩ hi) :=
  dite_eq_right hi

theorem edgeReplacement_self {a : V} (h : K.IsEdge a a) :
    H.edgeReplacement h = EdgePathClass.id a := by
  by_cases hi : ∃ i, a ∈ Set.range (rep i) ∧ a ∈ Set.range (rep i)
  · obtain ⟨i, ha, -⟩ := hi
    rw [H.edgeReplacement_eq h i ha ha, EdgePathClass.inv_comp]
  · rw [H.edgeReplacement_of_not h hi]
    exact EdgePathClass.ofEdge_self a

theorem edgeReplacement_symm {a b : V} (h : K.IsEdge a b) :
    H.edgeReplacement h.symm = EdgePathClass.inv (H.edgeReplacement h) := by
  by_cases hi : ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i)
  · obtain ⟨i, ha, hb⟩ := hi
    rw [H.edgeReplacement_eq h i ha hb, H.edgeReplacement_eq h.symm i hb ha,
      EdgePathClass.inv_comp_distrib, EdgePathClass.inv_inv]
  · rw [H.edgeReplacement_of_not h hi,
      H.edgeReplacement_of_not h.symm fun ⟨i, hb, ha⟩ => hi ⟨i, ha, hb⟩, EdgePathClass.inv_ofEdge]

/-- The replacements are compatible with the triangles of `K`. -/
theorem edgeReplacement_triangle {a b c : V} (h : K.IsTriangle a b c) :
    EdgePathClass.comp (H.edgeReplacement h.isEdge₁₂) (H.edgeReplacement h.isEdge₂₃) =
      H.edgeReplacement h.isEdge₁₃ := by
  by_cases hab : a = b
  · subst hab
    rw [H.edgeReplacement_self, EdgePathClass.id_comp]
  by_cases hbc : b = c
  · subst hbc
    rw [H.edgeReplacement_self h.isEdge₂₃, EdgePathClass.comp_id]
  by_cases hac : a = c
  · subst hac
    rw [H.edgeReplacement_self h.isEdge₁₃, H.edgeReplacement_symm h.isEdge₁₂,
      EdgePathClass.comp_inv]
  obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.1 h
  have hsub : ({a, b, c} : Finset V) ⊆ σ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  obtain ⟨i, hi⟩ := H.exists_subset σ hσ (by have := Finset.card_le_card hsub; omega)
  rw [H.edgeReplacement_eq _ i (hi ha) (hi hb), H.edgeReplacement_eq _ i (hi hb) (hi hc),
    H.edgeReplacement_eq _ i (hi ha) (hi hc), EdgePathClass.comp_assoc,
    ← EdgePathClass.comp_assoc (H.treePath i b (hi hb)), EdgePathClass.comp_inv,
    EdgePathClass.id_comp]

/-- An edge of the graph is replaced by itself. -/
theorem edgeReplacement_of_isEdge {a b : V} (h : (octahedraGraph K rep).IsEdge a b)
    (hK : K.IsEdge a b) : H.edgeReplacement hK = EdgePathClass.ofEdge h := by
  by_cases hi : ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i)
  swap
  · exact H.edgeReplacement_of_not hK hi
  obtain ⟨i, ha, hb⟩ := hi
  have hroot : H.treePath i (rep i (0, false)) (Set.mem_range_self _) = EdgePathClass.id _ := by
    rw [H.treePath_of_ne _ (by simp)]
    exact EdgePathClass.ofEdge_self _
  -- the two cases in which the edge leaves the root or ends in the last vertex
  have h1 : ∀ {a b : V} (h : (octahedraGraph K rep).IsEdge a b) (hK : K.IsEdge a b)
      (_ : a ∈ Set.range (rep i)) (hb : b ∈ Set.range (rep i)),
      (a = rep i (0, false) ∧ b ≠ rep i (0, true)) ∨
        (a = rep i (1, false) ∧ b = rep i (0, true)) →
      H.edgeReplacement hK = EdgePathClass.ofEdge h := by
    rintro a b h hK ha hb (⟨rfl, hne⟩ | ⟨rfl, rfl⟩)
    · rw [H.edgeReplacement_eq hK i ha hb, hroot, EdgePathClass.inv_id, EdgePathClass.id_comp,
        H.treePath_of_ne hb hne]
    · rw [H.edgeReplacement_eq hK i ha hb, H.treePath_last, H.treePath_of_ne _ (by simp),
        ← EdgePathClass.comp_assoc, EdgePathClass.inv_comp, EdgePathClass.id_comp]
  rcases octaTree_of_isEdge h ha hb with rfl | h2 | h2 | h2 | h2
  · rw [H.edgeReplacement_self]
    exact (EdgePathClass.ofEdge_self a).symm
  · exact h1 h hK ha hb (Or.inl h2)
  · rw [← EdgePathClass.inv_inv (H.edgeReplacement hK), ← H.edgeReplacement_symm hK,
      h1 h.symm hK.symm hb ha (Or.inl h2), EdgePathClass.inv_ofEdge]
  · exact h1 h hK ha hb (Or.inr h2)
  · rw [← EdgePathClass.inv_inv (H.edgeReplacement hK), ← H.edgeReplacement_symm hK,
      h1 h.symm hK.symm hb ha (Or.inr h2.symm), EdgePathClass.inv_ofEdge]

/-- In the octahedron, all paths of length two from `(0, +)` to `(0, -)` are homotopic. -/
theorem comp_ofEdge_last (i : I) {x : CrossVertex 2} (hx : x.1 ≠ 0) :
    EdgePathClass.comp
      (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := (0, false)) (y := x) hx.symm)))
      (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := x) (y := (0, true)) hx))) =
    EdgePathClass.comp
      (EdgePathClass.ofEdge (H.isEdge i
        (compat_of_ne (x := (0, false)) (y := (1, false)) (by simp))))
      (EdgePathClass.ofEdge (H.isEdge i
        (compat_of_ne (x := (1, false)) (y := (0, true)) (by simp)))) := by
  -- two adjacent middle vertices give homotopic paths
  have key : ∀ {y z : CrossVertex 2} (hy : y.1 ≠ 0) (hz : z.1 ≠ 0) (_ : y.1 ≠ z.1),
      EdgePathClass.comp
        (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := (0, false)) (y := y) hy.symm)))
        (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := y) (y := (0, true)) hy))) =
      EdgePathClass.comp
        (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := (0, false)) (y := z) hz.symm)))
        (EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := z) (y := (0, true)) hz))) := by
    intro y z hy hz hyz
    rw [← EdgePathClass.ofEdge_comp_ofEdge
        (H.isEdge i (compat_of_ne (x := (0, false)) (y := z) hz.symm))
        (H.isEdge i (compat_of_ne hyz.symm)) (H.isEdge i (compat_of_ne hy.symm))
        (H.isTriangle i (compat_of_ne hz.symm) (compat_of_ne hyz.symm) (compat_of_ne hy.symm)),
      EdgePathClass.comp_assoc, EdgePathClass.ofEdge_comp_ofEdge
        (H.isEdge i (compat_of_ne hyz.symm)) (H.isEdge i (compat_of_ne hy))
        (H.isEdge i (compat_of_ne hz))
        (H.isTriangle i (compat_of_ne hyz.symm) (compat_of_ne hy) (compat_of_ne hz))]
  by_cases h1 : x.1 = 1
  · rw [key (y := x) (z := (2, false)) hx (by simp) (by simp [h1])]
    exact key (by simp) (by simp) (by simp)
  · exact key hx (by simp) h1

/-- In `K`, the tree path to `x` followed by the edge from `x` to `y` is homotopic to the tree
path to `y`. -/
theorem map_treePath_comp (i : I) {x y : CrossVertex 2} (hxy : Compat x y) :
    EdgePathClass.comp
      (octahedraGraph_le.edgePathClass (H.treePath i (rep i x) (Set.mem_range_self x)))
      (EdgePathClass.ofEdge (H.isEdge i hxy)) =
    octahedraGraph_le.edgePathClass (H.treePath i (rep i y) (Set.mem_range_self y)) := by
  have hne : ∀ {x : CrossVertex 2} (hx : x ≠ (0, true)),
      octahedraGraph_le.edgePathClass (H.treePath i (rep i x) (Set.mem_range_self x)) =
        EdgePathClass.ofEdge (H.isEdge i (compat_root hx)) := by
    intro x hx
    rw [H.treePath_of_ne _ fun h => hx ((rep i).injective h)]
    exact octahedraGraph_le.edgePathClass_ofEdge _
  have hlast : octahedraGraph_le.edgePathClass
      (H.treePath i (rep i (0, true)) (Set.mem_range_self _)) =
      EdgePathClass.comp
        (EdgePathClass.ofEdge (H.isEdge i
          (compat_of_ne (x := (0, false)) (y := (1, false)) (by simp))))
        (EdgePathClass.ofEdge (H.isEdge i
          (compat_of_ne (x := (1, false)) (y := (0, true)) (by simp)))) := by
    rw [H.treePath_last, octahedraGraph_le.edgePathClass_comp]
    exact congrArg₂ EdgePathClass.comp (octahedraGraph_le.edgePathClass_ofEdge _)
      (octahedraGraph_le.edgePathClass_ofEdge _)
  by_cases hx : x = (0, true)
  · subst hx
    by_cases hy : y = (0, true)
    · subst hy
      rw [show EdgePathClass.ofEdge (H.isEdge i hxy) = EdgePathClass.id _ from
        EdgePathClass.ofEdge_self _]
      exact EdgePathClass.comp_id _
    · have hy0 : y.1 ≠ 0 := (hxy.resolve_left (Ne.symm hy)).symm
      rw [hlast, hne hy, ← H.comp_ofEdge_last i hy0, EdgePathClass.comp_assoc]
      rw [show EdgePathClass.ofEdge (H.isEdge i hxy) =
        EdgePathClass.ofEdge (H.isEdge i (compat_of_ne (x := y) (y := (0, true)) hy0)).symm
        from rfl, EdgePathClass.ofEdge_comp_symm, EdgePathClass.comp_id]
  · by_cases hy : y = (0, true)
    · subst hy
      have hx0 : x.1 ≠ 0 := hxy.resolve_left hx
      rw [hlast, hne hx]
      exact H.comp_ofEdge_last i hx0
    · rw [hne hx, hne hy]
      exact EdgePathClass.ofEdge_comp_ofEdge _ _ _
        (H.isTriangle i (compat_root hx) hxy (compat_root hy))

/-- In `K`, every edge is homotopic to its replacement. -/
theorem map_edgeReplacement {a b : V} (h : K.IsEdge a b) :
    octahedraGraph_le.edgePathClass (H.edgeReplacement h) = EdgePathClass.ofEdge h := by
  by_cases hi : ∃ i, a ∈ Set.range (rep i) ∧ b ∈ Set.range (rep i)
  · obtain ⟨i, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hi
    rw [H.edgeReplacement_eq h i (Set.mem_range_self x) (Set.mem_range_self y),
      octahedraGraph_le.edgePathClass_comp,
      octahedraGraph_le.edgePathClass_inv, ← H.map_treePath_comp i (H.induced i x y h),
      ← EdgePathClass.comp_assoc, EdgePathClass.inv_comp, EdgePathClass.id_comp]
  · rw [H.edgeReplacement_of_not h hi]
    exact octahedraGraph_le.edgePathClass_ofEdge _

end TrianglesInOctahedra

/-- **Free edge-path groups.** If the triangles of a complex lie in vertex-disjoint induced
boundaries of octahedra, then its edge-path groups are free. -/
theorem TrianglesInOctahedra.isFreeGroup_edgePathGroup {V : Type} [LinearOrder V] {I : Type}
    {K : AbstractSimplicialComplex V} {rep : I → (CrossVertex 2 ↪ V)}
    (H : TrianglesInOctahedra K rep) (v₀ : V) : IsFreeGroup (K.EdgePathGroup v₀) := by
  have := isFreeGroup_edgePathGroup_of_card_le_two (octahedraGraph K rep) (fun s hs => hs.2.1) v₀
  obtain ⟨e⟩ := nonempty_edgePathGroupEquiv_of_retract (fun h => H.edgeReplacement h)
    (fun h => H.edgeReplacement_triangle h) octahedraGraph_le
    (fun h => H.edgeReplacement_of_isEdge h _) (fun h => H.map_edgeReplacement h) v₀
  exact IsFreeGroup.ofMulEquiv e

end TopComb.RandomGraph
