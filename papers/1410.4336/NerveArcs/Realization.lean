module

public import NerveArcs.Reduction

/-!
# Realizations of arc-nerve isomorphisms and restrictions

Simplicial equivalences induce homeomorphisms of realizations and equivalences of flag closures.
Relabeling a vertex restriction identifies its polyhedron with the corresponding full subcomplex.
Inclusion homotopy equivalences of those polyhedra give the realized vertex inclusions.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TopComb.Nerve
open scoped Classical
open scoped ContinuousMap

namespace NerveArcs

variable {ι κ : Type*} {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- A simplicial equivalence induces a homeomorphism of weak realizations. -/
def simplicialEquivRealizationHomeomorph
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    Realization K ≃ₜ Realization L :=
  e.toSimplicialMap.realizationHomeomorph e.symm.toSimplicialMap
    (by
      apply DFunLike.ext
      intro x
      rw [SimplicialMap.comp_apply, SimplicialMap.coe_id]
      exact e.symm_apply_apply x)
    (by
      apply DFunLike.ext
      intro x
      rw [SimplicialMap.comp_apply, SimplicialMap.coe_id]
      exact e.apply_symm_apply x)

@[simp]
theorem simplicialEquivRealizationHomeomorph_apply
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (x : Realization K) :
    simplicialEquivRealizationHomeomorph e x = e.toSimplicialMap.realizationMap x := by
  simp only [simplicialEquivRealizationHomeomorph, SimplicialMap.realizationHomeomorph_apply]

/-- A simplicial equivalence gives an isomorphism of the one-skeletons. -/
def oneSkeletonEquiv
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    K.oneSkeleton ≃g L.oneSkeleton where
  toEquiv := e.toEquiv
  map_rel_iff' {i j} := by
    classical
    rw [AbstractSimplicialComplex.oneSkeleton_adj, AbstractSimplicialComplex.oneSkeleton_adj]
    refine and_congr e.toEquiv.injective.ne_iff ?_
    change ({e i, e j} : Finset κ) ∈ L.toPreAbstractSimplicialComplex ↔
      ({i, j} : Finset ι) ∈ K.toPreAbstractSimplicialComplex
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding,
      SimplicialEquiv.coe_toEquiv] using e.map_mem_iff ({i, j} : Finset ι)

/-- A simplicial equivalence induces an equivalence of the clique complexes of the
one-skeletons. -/
def flagClosureEquiv
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex) :
    SimplicialEquiv K.flagClosure.toPreAbstractSimplicialComplex
      L.flagClosure.toPreAbstractSimplicialComplex :=
  (oneSkeletonEquiv e).toCliqueComplexEquiv

@[simp]
theorem flagClosureEquiv_apply
    (e : SimplicialEquiv K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (i : ι) : flagClosureEquiv e i = e i := rfl

/-- Mapping a vertex restriction into the original vertex type gives the full subcomplex. -/
theorem map_restrict_eq_fullSub (K : AbstractSimplicialComplex ι) (S : Set ι) :
    (K.restrict S).toPreAbstractSimplicialComplex.map (Function.Embedding.subtype (· ∈ S)) =
      fullSub K.toPreAbstractSimplicialComplex S := by
  apply SetLike.ext
  intro s
  exact K.mem_map_restrict_iff S s

/-- The polyhedron of the restriction is homeomorphic to the polyhedron of the full subcomplex
on the original ambient vertex type. -/
def restrictPolyHomeomorph (K : AbstractSimplicialComplex ι) (S : Set ι) :
    Poly (K.restrict S).toPreAbstractSimplicialComplex ≃ₜ
      Poly (fullSub K.toPreAbstractSimplicialComplex S) :=
  (relabelHomeomorph _ (Function.Embedding.subtype (· ∈ S))).trans
    (congrHomeomorph (map_restrict_eq_fullSub K S))

@[simp]
theorem restrictPolyHomeomorph_val (K : AbstractSimplicialComplex ι) (S : Set ι)
    (x : Poly (K.restrict S).toPreAbstractSimplicialComplex) :
    (restrictPolyHomeomorph K S x).1.1 = Finsupp.mapDomain (Subtype.val : S → ι) x.1.1 := by
  exact (K.restrict S).toPreAbstractSimplicialComplex.relabelingHomeomorph_val
    (Function.Embedding.subtype (· ∈ S)) (PreAbstractSimplicialComplex.le_top _)
    (PreAbstractSimplicialComplex.le_top _) x

/-- The identification of a realization with its polyhedron preserves barycentric coordinates. -/
theorem realizationHomeomorph_val (K : AbstractSimplicialComplex ι) (x : Realization K) :
    (realizationHomeomorph K x).1.1 = x.1 := by
  apply Finsupp.ext
  intro i
  exact congrFun (K.toPreAbstractSimplicialComplex.topRealizationHomeomorph_symm_val le_rfl
    ⟨x, support_mem K x⟩) i

theorem realizationHomeomorph_symm_val (K : AbstractSimplicialComplex ι)
    (x : Poly K.toPreAbstractSimplicialComplex) :
    ((realizationHomeomorph K).symm x).1 = x.1.1 := by
  rw [← realizationHomeomorph_val K ((realizationHomeomorph K).symm x),
    (realizationHomeomorph K).apply_symm_apply]

/-- An inclusion homotopy equivalence for a full subcomplex gives a homotopy equivalence whose
forward map is exactly the simplicial realization of the vertex inclusion. -/
theorem exists_homotopyEquiv_restrictInclusion (K : AbstractSimplicialComplex ι) (S : Set ι)
    (h : InclusionHomotopyEquiv (fullSub K.toPreAbstractSimplicialComplex S)
      K.toPreAbstractSimplicialComplex) :
    ∃ e : Realization (K.restrict S) ≃ₕ Realization K,
      e.toFun = (K.restrictInclusion S).realizationMap := by
  obtain ⟨e, he⟩ := h
  let a := (realizationHomeomorph (K.restrict S)).trans (restrictPolyHomeomorph K S)
  refine ⟨a.toHomotopyEquiv.trans (e.trans (realizationHomeomorph K).symm.toHomotopyEquiv), ?_⟩
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change ((realizationHomeomorph K).symm (e (a x))).1 =
    ((K.restrictInclusion S).realizationMap x).1
  rw [realizationHomeomorph_symm_val]
  have he' := congrArg Subtype.val (he (a x))
  rw [he']
  change (restrictPolyHomeomorph K S (realizationHomeomorph (K.restrict S) x)).1.1 = _
  rw [restrictPolyHomeomorph_val, realizationHomeomorph_val,
    SimplicialMap.realizationMap_val, AbstractSimplicialComplex.coe_restrictInclusion]

end NerveArcs
