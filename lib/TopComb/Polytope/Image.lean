module

public import TopComb.Polytope.Skeleton

@[expose] public section

/-!
# Polytopes and skeleta under injective affine maps

For an affine map `g : E →ᵃ[ℝ] E'`:

* `isPolytope_image_affineMap`: the image of a polytope is a polytope;
* `affineDim_image_of_injective`: if `g` is injective, it preserves dimensions;
* `isFace_image_of_injective`, `isFace_inter_preimage`: if `g` is injective, it maps the faces
  of a polytope `P` to faces of `g '' P`, and every face of `g '' P` is the image of a face of `P`;
* `image_skeleton_of_injective`: if `g` is injective, `g '' P^{(k)} = (g '' P)^{(k)}`.

This extends `image_skeleton` of `Polytope/Skeleton.lean` from affine equivalences to injective
affine maps, for example the embedding of `ℝ^d` as an affine hyperplane of `ℝ^{d+1}`.
-/

noncomputable section

open Set

namespace TopComb.Polytope

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The image of a polytope under an affine map is a polytope. -/
theorem isPolytope_image_affineMap {P : Set E} (hP : Convex.IsPolytope P) (g : E →ᵃ[ℝ] E') :
    Convex.IsPolytope (g '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image g, by rw [Finset.coe_image, AffineMap.image_convexHull]⟩

/-- An injective affine map preserves the dimension of every set. -/
theorem affineDim_image_of_injective (g : E →ᵃ[ℝ] E') (hg : Function.Injective g) (s : Set E) :
    Convex.affineDim (g '' s) = Convex.affineDim s := by
  rw [Convex.affineDim_def, Convex.affineDim_def, ← AffineMap.map_vectorSpan]
  exact (Submodule.equivMapOfInjective _ ((g.linear_injective_iff).2 hg) _).finrank_eq.symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

omit [FiniteDimensional ℝ E] in
/-- An injective affine map sends faces of a polytope to faces of its image. -/
theorem isFace_image_of_injective {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (g : E →ᵃ[ℝ] E') (hg : Function.Injective g) :
    Convex.IsFace (g '' P) (g '' F) := by
  refine ((isPolytope_image_affineMap hP g).isFace_iff_isExtreme
    ((hF.convex hP.convex).affine_image g)).2 ⟨image_mono hF.subset, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  rw [← image_openSegment] at hseg
  obtain ⟨w, hw, hwz⟩ := hseg
  rw [hg hwz] at hw
  exact mem_image_of_mem g (hF.isExtreme.left_mem_of_mem_openSegment ha hb hz hw)

omit [FiniteDimensional ℝ E'] in
/-- The preimage in `P` of a face of `g '' P` is a face of `P`. -/
theorem isFace_inter_preimage {P : Set E} {G : Set E'} (hP : Convex.IsPolytope P)
    (g : E →ᵃ[ℝ] E') (hG : Convex.IsFace (g '' P) G) : Convex.IsFace P (P ∩ g ⁻¹' G) := by
  have hconv : Convex ℝ (P ∩ g ⁻¹' G) :=
    hP.convex.inter ((hG.convex (hP.convex.affine_image g)).affine_preimage g)
  refine (hP.isFace_iff_isExtreme hconv).2 ⟨inter_subset_left, ?_⟩
  rintro a ha b hb z ⟨-, hzG⟩ hseg
  refine ⟨ha, hG.isExtreme.left_mem_of_mem_openSegment (mem_image_of_mem g ha)
    (mem_image_of_mem g hb) hzG ?_⟩
  rw [← image_openSegment]
  exact mem_image_of_mem g hseg

/-- An injective affine map sends the `k`-skeleton of a polytope onto the `k`-skeleton of its
image. -/
theorem image_skeleton_of_injective {P : Set E} (hP : Convex.IsPolytope P) (g : E →ᵃ[ℝ] E')
    (hg : Function.Injective g) (k : ℕ) : g '' skeleton P k = skeleton (g '' P) k := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨F, hF, hne, hdim, hxF⟩ := mem_skeleton.1 hx
    exact mem_skeleton.2 ⟨g '' F, isFace_image_of_injective hP hF g hg, hne.image g,
      by rwa [affineDim_image_of_injective g hg], mem_image_of_mem g hxF⟩
  · intro hy
    obtain ⟨G, hG, hne, hdim, hyG⟩ := mem_skeleton.1 hy
    obtain ⟨x, hx, rfl⟩ := hG.subset hyG
    have himage : g '' (P ∩ g ⁻¹' G) = G := by
      rw [image_inter_preimage]
      exact inter_eq_right.2 hG.subset
    refine ⟨x, mem_skeleton.2 ⟨P ∩ g ⁻¹' G, isFace_inter_preimage hP g hG, ⟨x, hx, hyG⟩, ?_,
      ⟨hx, hyG⟩⟩, rfl⟩
    rwa [← affineDim_image_of_injective g hg, himage]

end TopComb.Polytope
