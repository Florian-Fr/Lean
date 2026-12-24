module

public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

/-!
# The wedge of two simplicial complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Definition 2.15, pp. 11–12.

* `TopComb.wedgeComplex K v L w`: the wedge of complexes `K` on `α` and `L` on `β` with respect to
  the vertices `v` and `w`, a complex on `α ⊕ β`. The common vertex is `Sum.inl v`; the other
  vertices of `L` are the `Sum.inr b` with `b ≠ w` (`TopComb.wedgeInr`).
* `TopComb.singleton_inl_mem_wedgeComplex`, `TopComb.singleton_inr_mem_wedgeComplex`: its vertices.
* `TopComb.map_inl_inf_map_wedgeInr`: the copies of `K` and `L` meet in the common vertex.
* `TopComb.map_wedgeComplex_comm`: exchanging the two complexes gives an isomorphic wedge.
* `TopComb.exists_isClosedEmbedding_wedgeComplex`: the polyhedron of the wedge is the union of
  closed copies of the polyhedra of `K` and `L` that meet in one point, the common vertex.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Nerve AbstractSimplicialComplex

namespace TopComb

variable {α β : Type*} [DecidableEq β]

/-- The inclusion of the vertices of the second complex into the wedge: `w` goes to the common
vertex `Sum.inl v`, every other `b` to `Sum.inr b`. -/
def wedgeInr (v : α) (w : β) : β ↪ α ⊕ β where
  toFun b := if b = w then Sum.inl v else Sum.inr b
  inj' b c h := by
    by_cases hb : b = w <;> by_cases hc : c = w <;> simp_all

theorem wedgeInr_self (v : α) (w : β) : wedgeInr v w w = Sum.inl v :=
  ite_eq_left rfl

theorem wedgeInr_of_ne (v : α) {w b : β} (h : b ≠ w) : wedgeInr v w b = Sum.inr b :=
  ite_eq_right h

theorem wedgeInr_eq_inl_iff {v a : α} {w b : β} : wedgeInr v w b = Sum.inl a ↔ b = w ∧ a = v := by
  by_cases h : b = w
  · subst h
    simp [wedgeInr_self, eq_comm]
  · simp [wedgeInr_of_ne v h, h]

variable [DecidableEq α]

/-- **The wedge of two complexes** `K` and `L` with respect to vertices `v` of `K` and `w` of `L`:
the vertices `v` and `w` are identified, and the simplices are those of `K` and those of `L`. -/
def wedgeComplex (K : PreAbstractSimplicialComplex α) (v : α) (L : PreAbstractSimplicialComplex β)
    (w : β) : PreAbstractSimplicialComplex (α ⊕ β) :=
  K.map Sum.inl ⊔ L.map (wedgeInr v w)

variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} {v : α} {w : β}

theorem mem_wedgeComplex_iff {s : Finset (α ⊕ β)} : s ∈ wedgeComplex K v L w ↔
    (∃ σ ∈ K, σ.image Sum.inl = s) ∨ ∃ ρ ∈ L, ρ.image (wedgeInr v w) = s :=
  or_congr mem_map_iff mem_map_iff

/-- The vertices of the wedge that come from `K`, including the common vertex. -/
theorem singleton_inl_mem_wedgeComplex (hv : ({v} : Finset α) ∈ K) {a : α} :
    ({Sum.inl a} : Finset (α ⊕ β)) ∈ wedgeComplex K v L w ↔ ({a} : Finset α) ∈ K := by
  constructor
  · rintro (h | h)
    · obtain ⟨x, hx, hxa⟩ := singleton_mem_map_iff.1 h
      exact Sum.inl_injective hxa ▸ hx
    · obtain ⟨b, -, hb⟩ := singleton_mem_map_iff.1 h
      exact (wedgeInr_eq_inl_iff.1 hb).2 ▸ hv
  · exact fun h => Or.inl (singleton_mem_map_iff.2 ⟨a, h, rfl⟩)

/-- The other vertices of the wedge are the vertices of `L` different from `w`. -/
theorem singleton_inr_mem_wedgeComplex {b : β} :
    ({Sum.inr b} : Finset (α ⊕ β)) ∈ wedgeComplex K v L w ↔ ({b} : Finset β) ∈ L ∧ b ≠ w := by
  constructor
  · rintro (h | h)
    · obtain ⟨x, -, hx⟩ := singleton_mem_map_iff.1 h
      exact (Sum.inl_ne_inr hx).elim
    · obtain ⟨c, hc, hcb⟩ := singleton_mem_map_iff.1 h
      by_cases hcw : c = w
      · subst hcw
        rw [wedgeInr_self] at hcb
        exact (Sum.inl_ne_inr hcb).elim
      · rw [wedgeInr_of_ne v hcw] at hcb
        exact Sum.inr_injective hcb ▸ ⟨hc, hcw⟩
  · rintro ⟨h, hne⟩
    exact Or.inr (singleton_mem_map_iff.2 ⟨b, h, wedgeInr_of_ne v hne⟩)

/-- The copies of `K` and `L` in the wedge have only the common vertex as a common simplex. -/
theorem map_inl_inf_map_wedgeInr (hv : ({v} : Finset α) ∈ K) (hw : ({w} : Finset β) ∈ L) :
    K.map (Sum.inl : α → α ⊕ β) ⊓ L.map (wedgeInr v w) = point (Sum.inl v) := by
  refine SetLike.ext fun s => ?_
  rw [mem_inf, mem_map_iff, mem_map_iff, mem_point]
  constructor
  · rintro ⟨⟨σ, hσ, rfl⟩, ρ, -, hρ⟩
    refine (Finset.Nonempty.image (K.isRelLowerSet_faces hσ).1 _).subset_singleton_iff.1 ?_
    intro x hx
    have hx' := hρ ▸ hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    rw [(wedgeInr_eq_inl_iff.1 hb).2]
    exact Finset.mem_singleton_self _
  · rintro rfl
    exact ⟨⟨{v}, hv, Finset.image_singleton _ _⟩, {w}, hw, by
      rw [Finset.image_singleton, wedgeInr_self]⟩

/-- **The wedge is commutative up to isomorphism**: the map that is `wedgeInr w v` on `α` and the
inclusion on `β`, which is injective on the vertices, carries the wedge of `K` and `L` to that of
`L` and `K`. -/
theorem map_wedgeComplex_comm :
    (wedgeComplex K v L w).map (Sum.elim (wedgeInr w v) Sum.inl) = wedgeComplex L w K v := by
  have hinr : (Sum.elim (wedgeInr w v) Sum.inl ∘ wedgeInr v w : β → β ⊕ α) = Sum.inl := by
    ext1 b
    by_cases hb : b = w
    · subst hb
      simp [wedgeInr_self]
    · simp [wedgeInr_of_ne v hb]
  refine SetLike.ext fun s => ?_
  rw [mem_map_iff, mem_wedgeComplex_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases mem_wedgeComplex_iff.1 ht with ⟨σ, hσ, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · exact Or.inr ⟨σ, hσ, by rw [Finset.image_image, Sum.elim_comp_inl]⟩
    · exact Or.inl ⟨ρ, hρ, by rw [Finset.image_image, hinr]⟩
  · rintro (⟨ρ, hρ, rfl⟩ | ⟨σ, hσ, rfl⟩)
    · exact ⟨_, mem_wedgeComplex_iff.2 (Or.inr ⟨ρ, hρ, rfl⟩), by rw [Finset.image_image, hinr]⟩
    · exact ⟨_, mem_wedgeComplex_iff.2 (Or.inl ⟨σ, hσ, rfl⟩), by
        rw [Finset.image_image, Sum.elim_comp_inl]⟩

/-- The map in `map_wedgeComplex_comm` is injective on the vertices of the wedge. -/
theorem injOn_wedgeComplex_comm :
    Set.InjOn (Sum.elim (wedgeInr w v) Sum.inl)
      {x | ({x} : Finset (α ⊕ β)) ∈ wedgeComplex K v L w} := by
  rintro (a | b) h (a' | b') h' heq
  · exact congrArg Sum.inl ((wedgeInr w v).injective heq)
  · exact ((singleton_inr_mem_wedgeComplex.1 h').2 (wedgeInr_eq_inl_iff.1 heq).2).elim
  · exact ((singleton_inr_mem_wedgeComplex.1 h).2 (wedgeInr_eq_inl_iff.1 heq.symm).2).elim
  · exact congrArg Sum.inr (Sum.inl_injective heq)

omit [DecidableEq α] [DecidableEq β] in
/-- The inclusion of polyhedra is a closed embedding. -/
theorem isClosedEmbedding_polyInclusion {ι : Type*} {P Q : PreAbstractSimplicialComplex ι}
    (h : P ≤ Q) : Topology.IsClosedEmbedding (polyInclusion h) := by
  have h₁ : Topology.IsClosedEmbedding (Subtype.val : Poly P → Realization ⊤) :=
    (isClosed_poly_top P).isClosedEmbedding_subtypeVal
  have h₂ : Topology.IsClosedEmbedding (Subtype.val : Poly Q → Realization ⊤) :=
    (isClosed_poly_top Q).isClosedEmbedding_subtypeVal
  exact h₂.of_comp_iff.1 h₁

omit [DecidableEq α] [DecidableEq β] in
/-- A point of a realization whose support is a single vertex is that vertex. -/
theorem eq_vertex_of_support_eq_singleton {ι : Type*} {K : AbstractSimplicialComplex ι}
    {x : Realization K} {a : ι} (h : x.1.support = {a}) : x = vertex K a := by
  rw [Realization.eq_vertex_iff]
  have hsum := Realization.sum_eq_one K x
  rwa [Finsupp.sum, h, Finset.sum_singleton] at hsum

/-- The point of the polyhedron of `P` at the vertex `a`. -/
noncomputable def polyVertex {ι : Type*} {P : PreAbstractSimplicialComplex ι} {a : ι}
    (ha : ({a} : Finset ι) ∈ P) : Poly P :=
  ⟨vertex ⊤ a, by
    change (vertex ⊤ a).1.support ∈ P
    rwa [support_vertex]⟩

/-- **The polyhedron of the wedge** is the topological wedge of the polyhedra: there are closed
embeddings of the polyhedra of `K` and `L` whose images cover it and which take a common value only
at the vertices `v` and `w`. -/
theorem exists_isClosedEmbedding_wedgeComplex (hv : ({v} : Finset α) ∈ K)
    (hw : ({w} : Finset β) ∈ L) :
    ∃ (i : C(Poly K, Poly (wedgeComplex K v L w))) (j : C(Poly L, Poly (wedgeComplex K v L w))),
      Topology.IsClosedEmbedding i ∧ Topology.IsClosedEmbedding j ∧
        Set.range i ∪ Set.range j = Set.univ ∧
          ∀ x y, i x = j y ↔ x = polyVertex hv ∧ y = polyVertex hw := by
  let e₁ : Poly K ≃ₜ Poly (K.map (Sum.inl : α → α ⊕ β)) :=
    relabelHomeomorph K Function.Embedding.inl
  let e₂ : Poly L ≃ₜ Poly (L.map (wedgeInr v w)) := relabelHomeomorph L (wedgeInr v w)
  let i : C(Poly K, Poly (wedgeComplex K v L w)) := (polyInclusion le_sup_left).comp e₁
  let j : C(Poly L, Poly (wedgeComplex K v L w)) := (polyInclusion le_sup_right).comp e₂
  have hi : Topology.IsClosedEmbedding i :=
    (isClosedEmbedding_polyInclusion (le_sup_left (a := K.map Sum.inl))).comp e₁.isClosedEmbedding
  have hj : Topology.IsClosedEmbedding j :=
    (isClosedEmbedding_polyInclusion (le_sup_right (b := L.map (wedgeInr v w)))).comp
      e₂.isClosedEmbedding
  have hiv : (i (polyVertex hv)).1 = vertex ⊤ (Sum.inl v) := by
    refine Subtype.ext ?_
    refine (relabelingHomeomorph_val _ _ _ _ (polyVertex hv)).trans ?_
    change Finsupp.mapDomain _ (vertex ⊤ v).1 = _
    rw [vertex_val, vertex_val, Finsupp.mapDomain_single]
    rfl
  have hjw : (j (polyVertex hw)).1 = vertex ⊤ (Sum.inl v) := by
    refine Subtype.ext ?_
    refine (relabelingHomeomorph_val _ _ _ _ (polyVertex hw)).trans ?_
    change Finsupp.mapDomain _ (vertex ⊤ w).1 = _
    rw [vertex_val, vertex_val, Finsupp.mapDomain_single, wedgeInr_self]
  refine ⟨i, j, hi, hj, Set.eq_univ_of_forall fun z => ?_, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · rcases z.2 with hz | hz
    · have h : (e₁ (e₁.symm ⟨z.1, hz⟩)).1 = z.1 := by rw [e₁.apply_symm_apply]
      exact Or.inl ⟨e₁.symm ⟨z.1, hz⟩, Subtype.ext h⟩
    · have h : (e₂ (e₂.symm ⟨z.1, hz⟩)).1 = z.1 := by rw [e₂.apply_symm_apply]
      exact Or.inr ⟨e₂.symm ⟨z.1, hz⟩, Subtype.ext h⟩
  · have hx : (i x).1.1.support ∈ K.map (Sum.inl : α → α ⊕ β) := (e₁ x).2
    have hy : (i x).1.1.support ∈ L.map (wedgeInr v w) := h ▸ (e₂ y).2
    have hmem : (i x).1.1.support ∈ point (Sum.inl v : α ⊕ β) :=
      map_inl_inf_map_wedgeInr hv hw ▸ mem_inf.2 ⟨hx, hy⟩
    have hvx := eq_vertex_of_support_eq_singleton (mem_point.1 hmem)
    exact ⟨hi.injective (Subtype.ext (hvx.trans hiv.symm)),
      hj.injective (h ▸ Subtype.ext (hvx.trans hjw.symm))⟩
  · rintro ⟨rfl, rfl⟩
    exact Subtype.ext (hiv.trans hjw.symm)

end TopComb
