module

public import TopComb.SphereReconstruction.Complexes
public import TopComb.SphereReconstruction.LowDimension
public import TopComb.SphereReconstruction.Restrictions

/-!
# From the facet-ridge graph to the face poset

Theorem 1.2 of Y. Yang, *Reconstructing a shellable sphere from its facet-ridge graph*,
arXiv:2401.04220, in dimensions at most two and for spheres admitting the stated deletion
criterion. The conclusion specifies how the given graph isomorphism acts on incidences with
facets. Dimensions are independent parameters since the graph determines the dimension.
-/

@[expose] public section

open PreAbstractSimplicialComplex Metric

namespace TopComb.SphereReconstruction

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {n m : ℕ}

/-- A graph isomorphism lifts to an isomorphism of the face posets if the latter preserves
incidence with the corresponding facets. The empty face is included. -/
def Lifts (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) : Prop :=
  ∃ f : ↥(augFaces K) ≃o ↥(augFaces L), ∀ σ : ↥(augFaces K), ∀ v : Facet K n,
    σ.val ⊆ v.val ↔ (f σ).val ⊆ (e v).val

theorem finite_facet (hK : K.faces.Finite) (n : ℕ) : Finite (Facet K n) :=
  (hK.subset (t := {s : Finset ι | s ∈ K ∧ s.card = n + 1}) fun _ h => h.1).to_subtype

theorem nonempty_facet (hK : K.IsShellable n) (hne : K ≠ ⊥) : Nonempty (Facet K n) := by
  obtain ⟨σ, hσ⟩ := exists_mem_of_ne_bot hne
  obtain ⟨τ, hτ, -, hc⟩ := hK.isPure.exists_coface hσ
  exact ⟨⟨τ, hτ, hc⟩⟩

/-- Reconstruction from all stars, the last step of Theorem 1.2 of arXiv:2401.04220. -/
theorem lifts_of_stars (hK : K.IsShellable n) (hL : L.IsShellable m)
    (hk : K ≠ ⊥) (hl : L ≠ ⊥) (a : TwoFacets K n) (b : TwoFacets L m)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m)
    (he : stars (fun v : Facet K n => v.val) = stars (facetMap e)) : Lifts e := by
  let idK : facetRidgeGraph K n ≃g facetRidgeGraph K n := SimpleGraph.Iso.refl
  let fK := (Set.orderIsoOfEq _ _ (faces_eq_augFaces hK hk idK).symm).trans
    (a.isFacetGraph idK).starOrderIso
  let fL := (Set.orderIsoOfEq _ _ (faces_eq_augFaces hL hl e).symm).trans
    (b.isFacetGraph e).starOrderIso
  let j := (Set.orderIsoOfEq _ _ he).dual
  let f := (fK.trans j).trans fL.symm
  refine ⟨f, fun σ v => ?_⟩
  have h : fL (f σ) = j (fK σ) := fL.apply_symm_apply _
  have h' : star (facetMap e) (f σ).val = star (facetMap idK) σ.val :=
    congrArg (fun p => (OrderDual.ofDual p).val) h
  exact (Set.ext_iff.mp h' v).symm

/-- Theorem 1.2 of arXiv:2401.04220 for a shelling with the deletion criterion.
The criterion is required of only one of the spheres. -/
theorem lifts_of_prunable (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) {r : Facet K n → ℕ}
    (hs : Shells (facetRidgeGraph K n) (stars (fun v : Facet K n => v.val)) r)
    (hp : Prunable (facetRidgeGraph K n) (stars (fun v : Facet K n => v.val)) r) :
    Lifts e := by
  have := finite_facet hK.finite_faces n
  have a := twoFacets_of_homeomorph_sphere hK.finite_faces ek
  have b := twoFacets_of_homeomorph_sphere hL.finite_faces el
  obtain ⟨_, ht⟩ := exists_shells hL e
  exact lifts_of_stars hK hL (FaceNumbers.ne_bot_of_homeomorph_sphere ek)
    (FaceNumbers.ne_bot_of_homeomorph_sphere el) a b e (hp.unique
      (a.isFacetGraph SimpleGraph.Iso.refl).isStarSystem (b.isFacetGraph e).isStarSystem hs ht)

/-- Theorem 1.2 of arXiv:2401.04220 in dimensions zero, one and two, including
Examples 2.5 and 5.3. Every isomorphism of facet-ridge graphs lifts. -/
theorem lifts_of_dimension_le_two (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) (hn : n ≤ 2) : Lifts e := by
  have := finite_facet hK.finite_faces n
  have hk := FaceNumbers.ne_bot_of_homeomorph_sphere ek
  have := nonempty_facet hK hk
  have a := twoFacets_of_homeomorph_sphere hK.finite_faces ek
  have b := twoFacets_of_homeomorph_sphere hL.finite_faces el
  obtain ⟨_, hs⟩ := exists_shells hK SimpleGraph.Iso.refl
  obtain ⟨_, ht⟩ := exists_shells hL e
  exact lifts_of_stars hK hL hk (FaceNumbers.ne_bot_of_homeomorph_sphere el) a b e
    ((a.isFacetGraph SimpleGraph.Iso.refl).eq_stars_low (b.isFacetGraph e) (by omega) hs ht)

end TopComb.SphereReconstruction
