module

public import TopComb.Polytopes.PolyhedronDiameter

/-!
# Extension complexity

An extension of a set `P` is a polyhedron `Q`, bounded or not, in some space `ℝ^k` together with an
affine map that maps `Q` onto `P`. The extension complexity of `P` is the smallest number of facets
of an extension.

* `TopComb.Polytopes.extensionComplexity`: the extension complexity.
* `TopComb.Polytopes.exists_extension`: a polytope has an extension with this number of facets.
* `TopComb.Polytopes.extensionComplexity_le`: every polyhedron in a finite-dimensional space that is
  mapped onto `P` by an affine map has at least `extensionComplexity P` facets.

## References

* V. Kaibel, S. Weltge, *A Short Proof that the Extension Complexity of the Correlation Polytope
  Grows Exponentially*, arXiv:1307.3543, Section 1.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- The numbers of facets of the polyhedra `Q ⊆ ℝ^k`, bounded or not, of which `P` is the image
under an affine map. -/
def extensionFacetNumbers (P : Set E) : Set ℕ :=
  {f | ∃ (k : ℕ) (Q : Set (EuclideanSpace ℝ (Fin k))) (p : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] E),
    TauCeti.IsConvexPolyhedron Q ∧ p '' Q = P ∧ {G | IsFacet Q G}.ncard = f}

/-- **The extension complexity** of `P`: the smallest number of facets of a polyhedron whose image
under an affine map is `P`. -/
noncomputable def extensionComplexity (P : Set E) : ℕ := sInf (extensionFacetNumbers P)

/-- A polyhedron in a finite-dimensional space can be replaced by one in some `ℝ^k` with the same
image and at most as many facets. -/
theorem exists_mem_extensionFacetNumbers_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Q : Set F} (hQ : TauCeti.IsConvexPolyhedron Q) (p : F →ᵃ[ℝ] E)
    (hp : p '' Q = P) : ∃ f ∈ extensionFacetNumbers P, f ≤ {G | IsFacet Q G}.ncard := by
  let L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →ᴬ[ℝ] F :=
    (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ F)) →L[ℝ] F).toContinuousAffineMap
  have hψ : Function.Injective ψ.toAffineMap := L.injective
  have hr : range ψ.toAffineMap = univ := L.surjective.range_eq
  refine ⟨_, ⟨_, ψ ⁻¹' Q, p.comp ψ.toAffineMap, hQ.preimage ψ, ?_, rfl⟩,
    ncard_facets_preimage_le hQ hψ (hr ▸ subset_univ Q)⟩
  rw [← hp, AffineMap.coe_comp, image_comp]
  exact congrArg _ (image_preimage_eq Q L.surjective)

/-- **Every extension has at least `extensionComplexity P` facets.** The polyhedron may lie in an
arbitrary finite-dimensional space. -/
theorem extensionComplexity_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Q : Set F} (hQ : TauCeti.IsConvexPolyhedron Q) (p : F →ᵃ[ℝ] E)
    (hp : p '' Q = P) : extensionComplexity P ≤ {G | IsFacet Q G}.ncard := by
  obtain ⟨f, hf, h⟩ := exists_mem_extensionFacetNumbers_le hQ p hp
  exact (Nat.sInf_le hf).trans h

/-- **The extension complexity of a polytope is attained.** -/
theorem exists_extension [FiniteDimensional ℝ E] (hP : IsPolytope P) :
    ∃ (k : ℕ) (Q : Set (EuclideanSpace ℝ (Fin k))) (p : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] E),
      TauCeti.IsConvexPolyhedron Q ∧ p '' Q = P ∧
        {G | IsFacet Q G}.ncard = extensionComplexity P := by
  obtain ⟨f, hf, -⟩ := exists_mem_extensionFacetNumbers_le (P := P)
    (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 hP).1 (AffineMap.id ℝ E) (by simp)
  exact Nat.sInf_mem ⟨f, hf⟩

/-- The extension complexity of a polytope is at most the number of its facets. -/
theorem extensionComplexity_le_ncard_facets [FiniteDimensional ℝ E] (hP : IsPolytope P) :
    extensionComplexity P ≤ {G | IsFacet P G}.ncard :=
  extensionComplexity_le (isPolytope_iff_isConvexPolyhedron_and_isBounded.1 hP).1
    (AffineMap.id ℝ E) (by simp)

/-- A lower bound for the facets of all extensions is a lower bound for the extension
complexity. -/
theorem le_extensionComplexity [FiniteDimensional ℝ E] (hP : IsPolytope P) {r : ℝ}
    (h : ∀ (k : ℕ) (Q : Set (EuclideanSpace ℝ (Fin k)))
      (p : EuclideanSpace ℝ (Fin k) →ᵃ[ℝ] E), TauCeti.IsConvexPolyhedron Q → p '' Q = P →
        r ≤ {G | IsFacet Q G}.ncard) : r ≤ extensionComplexity P := by
  obtain ⟨k, Q, p, hQ, hp, hf⟩ := exists_extension hP
  exact hf ▸ h k Q p hQ hp

end TopComb.Polytopes
