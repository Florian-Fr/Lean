module

public import TopComb.SphereReconstruction.Main
public import TopComb.SphereReconstruction.ShellingCuts

/-!
# Reconstructing shellable simplicial spheres in every dimension

Theorem 1.2 of Y. Yang, arXiv:2401.04220v2. The graph isomorphism lifts
uniquely to the augmented face posets. The comparison uses paired cuts
on the graph and requires only shellability and two facets per ridge.
-/

@[expose] public section

open PreAbstractSimplicialComplex Metric

namespace TopComb.SphereReconstruction

variable {ι κ : Type*} {K : PreAbstractSimplicialComplex ι} {L : PreAbstractSimplicialComplex κ}
  {n m : ℕ}

/-- A graph isomorphism of nonempty shellable complexes having two
facets through each ridge lifts to the augmented face posets. -/
theorem lifts_of_twoFacets (hK : K.IsShellable n) (hL : L.IsShellable m)
    (hk : K ≠ ⊥) (hl : L ≠ ⊥) (a : TwoFacets K n) (b : TwoFacets L m)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) : Lifts e := by
  have := finite_facet hK.finite_faces n
  obtain ⟨_,hs⟩ := exists_shells hK SimpleGraph.Iso.refl
  obtain ⟨_,ht⟩ := exists_shells hL e
  exact lifts_of_stars hK hL hk hl a b e
    ((a.isFacetGraph SimpleGraph.Iso.refl).eq_stars (b.isFacetGraph e) hs ht)

/-- **Theorem 1.2.** Every isomorphism of facet-ridge graphs of shellable
simplicial spheres lifts, without conditions on the shelling orders. -/
theorem lifts_of_shellable_spheres (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) : Lifts e :=
  lifts_of_twoFacets hK hL (FaceNumbers.ne_bot_of_homeomorph_sphere ek)
    (FaceNumbers.ne_bot_of_homeomorph_sphere el)
    (twoFacets_of_homeomorph_sphere hK.finite_faces ek)
    (twoFacets_of_homeomorph_sphere hL.finite_faces el) e

/-- The lift is uniquely specified by its action on the facets. -/
theorem unique_lift (hK : K.IsShellable n) (hL : L.IsShellable m)
    (ek : Nerve.Poly K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (el : Nerve.Poly L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (e : facetRidgeGraph K n ≃g facetRidgeGraph L m) :
    ∃! f : ↥(augFaces K) ≃o ↥(augFaces L), ∀ σ : ↥(augFaces K), ∀ v : Facet K n,
      σ.val ⊆ v.val ↔ (f σ).val ⊆ (e v).val := by
  obtain ⟨f,hf⟩ := lifts_of_shellable_spheres hK hL ek el e
  refine ⟨f,hf,fun g hg => ?_⟩
  have a := (twoFacets_of_homeomorph_sphere hL.finite_faces el).isFacetGraph e
  have h := faces_eq_augFaces hL (FaceNumbers.ne_bot_of_homeomorph_sphere el) e
  apply OrderIso.ext
  funext σ
  apply Subtype.ext
  have he : star (facetMap e) (g σ).val = star (facetMap e) (f σ).val :=
    Set.ext fun v => (hg σ v).symm.trans (hf σ v)
  have hs (τ : ↥(augFaces L)) : (star (facetMap e) τ.val).Nonempty := by
    exact h.ge τ.property
  exact Finset.Subset.antisymm
    ((a.star_subset_iff (hs (f σ)).choose_spec).mp he.ge)
    ((a.star_subset_iff (hs (g σ)).choose_spec).mp he.le)

end TopComb.SphereReconstruction
