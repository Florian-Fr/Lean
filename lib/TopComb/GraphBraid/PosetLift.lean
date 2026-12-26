module

public import TopComb.GraphBraid.Aspherical

/-!
# Quotients of cubical complexes with flag links

Let `f : P → Q` be a covering of posets such that the map of the order complexes is a covering map.
The universal covering of `Q` maps to `P` by lifting paths, and this map is a covering of posets.
Hence, if `P` is the poset of cells of a cubical complex with flag links, then the fundamental
group of the order complex of `Q` is torsion-free. This applies to the quotient `Q` of `P` by a
group that acts freely. The quotient itself need not be a cubical complex in the strict sense: the
vertices of a cube may be identified.

## Main results

* `TopComb.exists_isPosetCovering_lift`: the covering of posets from the universal covering of `Q`
  to `P`.
* `TopComb.CubeComplexes.CubicalComplex.HasFlagLinks.eq_one_of_isOfFinOrder_quotient`: **the
  fundamental group of a quotient of a cubical complex with flag links is torsion-free.**
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped Topology

namespace TopComb

section Lift

variable {P Q S : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder S] [DecidableEq Q]

/-- The homotopy class of paths that belongs to an element of the universal covering. -/
def UniversalPoset.pathClass {P : Type*} [PartialOrder P] {p : P} (a : UniversalPoset p) :
    Path.Homotopic.Quotient (vertex (orderComplex P) p) (vertex _ a.base) := a.hom

theorem UniversalPoset.pathClass_eq_trans {P : Type*} [PartialOrder P] {p : P}
    {a b : UniversalPoset p} (hab : a ≤ b) (h : (orderComplex P).IsEdge a.base b.base) :
    b.pathClass = a.pathClass.trans (Path.Homotopic.Quotient.mk (edgeSegmentPath h)) := by
  rw [← edgePathClassToHomotopicQuotient_ofEdge]
  exact hab.2.symm

theorem realizationMap_orderComplexMap_vertex (f : P →o Q) (p : P) :
    (orderComplexMap f).realizationMap (vertex _ p) = vertex _ (f p) :=
  (SimplicialMap.realizationMap_vertex _ p).trans
    (congrArg _ (congrFun (coe_orderComplexMap f) p))

/-- The map of order complexes sends straight paths to straight paths. -/
theorem realizationMap_edgeSegmentPath (f : P →o Q) {p q : P} (h : (orderComplex P).IsEdge p q)
    (h' : (orderComplex Q).IsEdge (f p) (f q)) (t : unitInterval) :
    (orderComplexMap f).realizationMap (edgeSegmentPath h t) = edgeSegmentPath h' t := by
  refine Subtype.ext ?_
  rw [SimplicialMap.realizationMap_val, edgeSegmentPath_val, edgeSegmentPath_val,
    Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, coe_orderComplexMap]

/-- The points over a vertex are vertices. -/
theorem exists_eq_vertex_of_realizationMap_eq {f : P →o Q} (hf : IsPosetCovering f) {q : Q}
    {x : (orderComplex P).Realization}
    (hx : (orderComplexMap f).realizationMap x = vertex _ q) : ∃ p, x = vertex _ p ∧ f p = q := by
  classical
  have h1 := support_realizationMap (orderComplexMap f) x
  rw [hx, vertex_val, coe_orderComplexMap] at h1
  have h2 : ∀ p ∈ x.1.support, f p = q := by
    intro p hp
    have h3 := Finset.mem_image_of_mem f hp
    rw [← h1] at h3
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset h3)
  obtain ⟨hne, hchain⟩ := mem_orderComplex_iff'.1 (support_mem _ x)
  obtain ⟨p, hp⟩ := hne
  have h3 : ∀ p' ∈ x.1.support, p' = p := by
    intro p' hp'
    rcases hchain p' hp' p hp with h | h
    · exact hf.eq_of_ge le_rfl h ((h2 p' hp').trans (h2 p hp).symm)
    · exact hf.eq_of_le le_rfl h ((h2 p' hp').trans (h2 p hp).symm)
  exact ⟨p, Realization.eq_vertex_of_support_eq _ x
    (Finset.eq_singleton_iff_unique_mem.2 ⟨hp, h3⟩), h2 p hp⟩

/-- **Lifts to coverings of posets.** Let `f : P → Q` be a covering of posets that induces a
covering map of the order complexes, and let `i : S → Q` be a covering of posets. The universal
covering of `S` maps to `P` by a covering of posets. -/
theorem exists_isPosetCovering_lift {f : P →o Q} (hf : IsPosetCovering f)
    (hcov : IsCoveringMap (orderComplexMap f).realizationMap) {i : S →o Q}
    (hi : IsPosetCovering i) {s : S} {p : P} (h : f p = i s) :
    ∃ L : UniversalPoset s → P, IsPosetCovering L := by
  let I := (orderComplexMap i).realizationMap
  let x₀ : (orderComplexMap f).realizationMap ⁻¹' {I (vertex _ s)} := ⟨vertex _ p, by
    rw [mem_preimage, mem_singleton_iff, realizationMap_orderComplexMap_vertex,
      realizationMap_orderComplexMap_vertex, h]⟩
  let m : ∀ a : UniversalPoset s, (orderComplexMap f).realizationMap ⁻¹' {I (vertex _ a.base)} :=
    fun a => hcov.monodromy (a.pathClass.map I) x₀
  have hm : ∀ a, ∃ p, (m a).1 = vertex _ p ∧ f p = i a.base := fun a =>
    exists_eq_vertex_of_realizationMap_eq hf
      ((m a).2.trans (realizationMap_orderComplexMap_vertex i _))
  choose L hL hL' using hm
  refine ⟨L, hf.of_comp (fun a b hab => ?_) ?_⟩
  · obtain ⟨p', hp', hfp'⟩ := hf.exists_ge (L a) (i b.base) (by
      rw [hL']; exact hi.monotone hab.1)
    have hedge := isEdge_orderComplex_of_le hab.1
    have h1 : m b = hcov.monodromy (Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk (edgeSegmentPath hedge)) I) (m a) := by
      rw [← hcov.monodromy_trans_apply]
      refine congrArg (fun z => hcov.monodromy z x₀) ?_
      rw [UniversalPoset.pathClass_eq_trans hab hedge]
      exact (FundamentalGroupoid.map I).map_comp (X := ⟨vertex _ s⟩) (Y := ⟨vertex _ a.base⟩)
        (Z := ⟨vertex _ b.base⟩) a.pathClass (Path.Homotopic.Quotient.mk (edgeSegmentPath hedge))
    have h3 : (m b).1 = vertex _ p' := by
      rw [h1, ← Path.Homotopic.Quotient.mk_map]
      refine (hcov.monodromy_eq_apply_one
        (Γ := (edgeSegmentPath (isEdge_orderComplex_of_le hp')).toContinuousMap) ?_ ?_).trans
          (edgeSegmentPath _).target
      · funext t
        have he : (orderComplex Q).IsEdge (f (L a)) (f p') :=
          isEdge_orderComplex_of_le (hf.monotone hp')
        have he' : (orderComplex Q).IsEdge (i a.base) (i b.base) :=
          isEdge_orderComplex_of_le (hi.monotone hab.1)
        refine (realizationMap_edgeSegmentPath f _ he t).trans
          (Eq.trans ?_ (realizationMap_edgeSegmentPath i hedge he' t).symm)
        refine Subtype.ext ?_
        rw [edgeSegmentPath_val, edgeSegmentPath_val, hL', hfp']
      · exact (edgeSegmentPath _).source.trans (hL a).symm
    have h4 : L b = p' := vertex_injective _ ((hL b).symm.trans h3)
    exact h4 ▸ hp'
  · have h5 : f ∘ L = i ∘ ArrowPoset.base := funext hL'
    rw [h5]
    exact hi.comp (isPosetCovering_universalPoset s)

end Lift

namespace CubeComplexes.CubicalComplex

variable {V P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q] {K : CubicalComplex V}

/-- **Quotients of cubical complexes with flag links.** Let `c : P → K.Cell` be a covering of the
poset of cells of a cubical complex with flag links, for instance an isomorphism, and let
`f : P → Q` be a surjective covering of posets that induces a covering map of the order complexes.
Then the fundamental groups of the order complex of `Q` are torsion-free. -/
theorem HasFlagLinks.eq_one_of_isOfFinOrder_quotient (hK : K.HasFlagLinks) {c : P → K.Cell}
    (hc : IsPosetCovering c) {f : P →o Q} (hf : IsPosetCovering f) (hsurj : Function.Surjective f)
    (hcov : IsCoveringMap (orderComplexMap f).realizationMap) {x : (orderComplex Q).Realization}
    {g : FundamentalGroup (orderComplex Q).Realization x} (hg : IsOfFinOrder g) : g = 1 := by
  obtain ⟨S, hl, hu, ⟨e⟩⟩ := TopComb.exists_homeomorph_pathComponent x
  have : PathConnectedSpace (pathComponent x) :=
    isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  have : PathConnectedSpace (orderComplex S).Realization :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨s, -⟩ := (mem_orderComplex_iff'.1
    (support_mem _ (e.symm ⟨x, mem_pathComponent_self x⟩))).1
  obtain ⟨p, hp⟩ := hsurj s
  obtain ⟨L, hL⟩ := exists_isPosetCovering_lift (i := ⟨Subtype.val, fun _ _ h => h⟩) hf hcov
    (isPosetCovering_subtypeVal hl hu) (s := s) hp
  exact eq_one_of_isOfFinOrder_of_pathComponent e.symm
    (fun _ h => hK.eq_one_of_isOfFinOrder_orderComplex (hc.comp hL) h) hg

end CubeComplexes.CubicalComplex

end TopComb
