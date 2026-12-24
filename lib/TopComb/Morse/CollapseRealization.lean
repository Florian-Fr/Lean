module

public import TopComb.Nerve.Gluing
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence

/-!
# Collapses and simplicial maps

If a simplicial complex `K` collapses to `L`, the inclusion of the realization of `L` in that of `K`
is a homotopy equivalence. This file has two forms of this fact in which the map is named.

* `exists_homotopyEquiv_polyInclusion_of_collapsesTo`: for the polyhedra of precomplexes on one
  vertex type.
* `exists_homotopyEquiv_realizationMap_of_collapsesTo`: for a simplicial map `f` between two
  complexes that is injective on the vertices, if the target collapses to the image of `f`.
-/

@[expose] public section

open TauCeti.SetLike PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb

/-- If `K` collapses to `L`, the inclusion of the polyhedron of `L` in the polyhedron of `K` is a
homotopy equivalence. -/
theorem exists_homotopyEquiv_polyInclusion_of_collapsesTo {ι : Type*}
    {K L : PreAbstractSimplicialComplex ι} (h : CollapsesTo K L) :
    ∃ e : Nerve.Poly L ≃ₕ Nerve.Poly K, e.toFun = Nerve.polyInclusion h.le := by
  obtain ⟨r, hr, H⟩ := h.exists_strong_deformation_retraction (A := ⊤) (le_top _)
  have hr' : r.comp (Nerve.polyInclusion h.le) = .id _ := ContinuousMap.ext hr
  exact ⟨⟨Nerve.polyInclusion h.le, r, hr' ▸ .refl _, H.homotopic.symm⟩, rfl⟩

/-- Let `f` be a simplicial map from `K` to `L` that is injective on the vertices. If `L` collapses
to the image of `K`, the map of realizations induced by `f` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_realizationMap_of_collapsesTo {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hf : Function.Injective f)
    (h : CollapsesTo L.toPreAbstractSimplicialComplex (K.toPreAbstractSimplicialComplex.map f)) :
    ∃ e : K.Realization ≃ₕ L.Realization, e.toFun = f.realizationMap := by
  let e₁ : K.Realization ≃ₜ {y : L.Realization //
      y.1.support ∈ K.toPreAbstractSimplicialComplex.map f} :=
    K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph ⟨f, hf⟩ rfl rfl h.le
  have he₁ : ∀ x, (e₁ x).1.1 = Finsupp.mapDomain f x.1 := fun x =>
    realizationRelabelingHomeomorph_val _ _ rfl rfl h.le x
  obtain ⟨r, hr, H⟩ := h.exists_strong_deformation_retraction (A := L) le_rfl
  let X : Set L.Realization := {x | x.1.support ∈ L.toPreAbstractSimplicialComplex}
  let Y : Set L.Realization := {x | x.1.support ∈ K.toPreAbstractSimplicialComplex.map f}
  let i : C(Y, X) := ContinuousMap.inclusion fun _ hx => h.le hx
  have hr' : r.comp i = .id _ := ContinuousMap.ext hr
  let e₂ : Y ≃ₕ X := ⟨i, r, hr' ▸ .refl _, H.homotopic.symm⟩
  have hX : X = Set.univ := Set.eq_univ_of_forall fun x => support_mem L x
  let e₃ : X ≃ₜ L.Realization := (Homeomorph.setCongr hX).trans (Homeomorph.Set.univ _)
  refine ⟨(e₁.toHomotopyEquiv.trans e₂).trans e₃.toHomotopyEquiv, ?_⟩
  refine ContinuousMap.ext fun x => Subtype.ext ?_
  rw [SimplicialMap.realizationMap_val]
  exact he₁ x

end TopComb
