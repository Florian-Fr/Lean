module

public import TopComb.Convex.ProjectiveSubspace
public import TopComb.Convex.ProjectiveTransformation
public import TopComb.Polytopes.FacetInequalities

/-!
# Projective maps preserve the face lattice

Let `P` be a convex set on which the denominator of a projective map is positive, and let the map be
injective on `P`; the latter holds if the map is a projective transformation, that is, if it is
induced by a linear automorphism of `E × ℝ`. An affine function on the image of `P` becomes an
affine function on `P` after multiplication by the denominator. Hence:

* `TopComb.Polytopes.projectiveFaceOrderIso`: **the face lattices of `P` and of its image are
  isomorphic**, by `F ↦ f '' F`. The map may go to a space of another dimension, so that the
  statement covers the central projection of a polytope to a hyperplane.
* `TopComb.Polytopes.faceRank_image_projectiveMap`: the isomorphism preserves the dimensions of the
  faces; `isFacet_image_projectiveMap_iff`: it maps facets to facets;
  `image_extremePoints_projectiveMap`: it maps vertices to vertices.
* `TopComb.Polytopes.combinatoriallyEquivalent_image_projectiveMap`: a projective transformation
  that is admissible for `P` maps `P` to a combinatorially equivalent set.
* `TopComb.Polytopes.exists_projective_min_max`: two vertices of a polytope can be made the lowest
  and the highest point by a projective transformation.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Section 2.6 and Exercise 2.17.
-/

@[expose] public section

open Set Convex Module

namespace TopComb.Polytopes

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P G : Set E}

/-- The zeros in `P` of an affine function that is nonpositive on `P` form a face. This is
`isFace_setOf_eq_zero` for an affine map, which is continuous in finite dimension. -/
theorem isFace_setOf_affineMap_eq_zero [FiniteDimensional ℝ E] (g : E →ᵃ[ℝ] ℝ)
    (hg : ∀ x ∈ P, g x ≤ 0) : IsFace P {x ∈ P | g x = 0} :=
  isFace_setOf_eq_zero ⟨g, g.continuous_of_finiteDimensional⟩ hg

/-- Every face of `P` is the set of zeros in `P` of an affine function that is nonpositive on
`P`. -/
theorem exists_affineMap_of_isFace (hG : IsFace P G) :
    ∃ g : E →ᵃ[ℝ] ℝ, (∀ x ∈ P, g x ≤ 0) ∧ G = {x ∈ P | g x = 0} := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineMap.const ℝ E (-1), fun _ _ => by simp, by ext; simp⟩
  · obtain ⟨l, rfl⟩ := hG ⟨x₀, hx₀⟩
    refine ⟨l.toLinearMap.toAffineMap - AffineMap.const ℝ E (l x₀), fun x hx => ?_, ?_⟩
    · exact sub_nonpos.2 (hx₀.2 x hx)
    · ext x
      refine and_congr_right fun hx => ⟨fun h => ?_, fun h y hy => ?_⟩
      · exact sub_eq_zero.2 ((hx₀.2 x hx).antisymm (h x₀ hx₀.1))
      · exact (hx₀.2 y hy).trans_eq (sub_eq_zero.1 h).symm

end Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E × ℝ →ₗ[ℝ] F × ℝ} {P G : Set E}

/-- The points of `P` whose values lie in a face of the image of `P` form a face of `P`. -/
theorem isFace_inter_preimage_projectiveMap (hT : P ⊆ projectiveDomain T) {G : Set F}
    (hG : IsFace (projectiveMap T '' P) G) : IsFace P (P ∩ projectiveMap T ⁻¹' G) := by
  obtain ⟨g, hg, rfl⟩ := exists_affineMap_of_isFace hG
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_prod_one g
  obtain ⟨h, hh⟩ := exists_affineMap_eq_apply_prod_one (φ ∘ₗ T)
  have key : ∀ x ∈ P, h x = projectiveDenom T x * g (projectiveMap T x) := fun x hx => by
    rw [hh, LinearMap.comp_apply, map_prod_one (ne_of_gt (hT hx)), map_smul, hφ, smul_eq_mul]
  have h1 := isFace_setOf_affineMap_eq_zero h fun x hx => by
    rw [key x hx]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hT hx)) (hg _ ⟨x, hx, rfl⟩)
  convert h1 using 1
  ext x
  refine and_congr_right fun hx => ?_
  rw [key x hx, mul_eq_zero, or_iff_right (ne_of_gt (hT hx))]
  exact and_iff_right ⟨x, hx, rfl⟩

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- The image of a face of `P` is a face of the image of `P`. -/
theorem isFace_image_projectiveMap (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (hG : IsFace P G) :
    IsFace (projectiveMap T '' P) (projectiveMap T '' G) := by
  obtain ⟨g, hg, rfl⟩ := exists_affineMap_of_isFace hG
  obtain ⟨φ, hφ⟩ := exists_linearMap_apply_prod_one g
  set K := Submodule.span ℝ ((fun x : E => (x, (1 : ℝ))) '' P)
  -- a left inverse of `T` on the linear hull of `P × {1}`
  obtain ⟨r, hr⟩ := (T.domRestrict K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (LinearMap.injective_domRestrict_iff.2
      (disjoint_span_ker_of_injOn hP hT hinj)))
  obtain ⟨h, hh⟩ := exists_affineMap_eq_apply_prod_one (φ ∘ₗ K.subtype ∘ₗ r)
  have key : ∀ x ∈ P, projectiveDenom T x * h (projectiveMap T x) = g x := fun x hx => by
    have h1 : r (T (x, 1)) = ⟨(x, 1), Submodule.subset_span ⟨x, hx, rfl⟩⟩ :=
      LinearMap.congr_fun hr ⟨(x, 1), Submodule.subset_span ⟨x, hx, rfl⟩⟩
    rw [hh, ← smul_eq_mul, ← map_smul, ← map_prod_one (ne_of_gt (hT hx)), LinearMap.comp_apply,
      LinearMap.comp_apply, h1]
    exact hφ x
  have h1 := isFace_setOf_affineMap_eq_zero (P := projectiveMap T '' P) h (by
    rintro _ ⟨x, hx, rfl⟩
    by_contra! h0
    exact absurd (hg x hx) (not_le.2 (key x hx ▸ mul_pos (hT hx) h0)))
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rw [← key x hx, mul_eq_zero, or_iff_right (ne_of_gt (hT hx))] at h0
    exact h0
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, by rw [← key x hx, h0, mul_zero]⟩, rfl⟩

/-- **Projective maps preserve the face lattice** (G. M. Ziegler, *Lectures on Polytopes*, Section
2.6). If the denominator is positive on a convex set `P` and the map is injective on `P`, then
`F ↦ f '' F` is an isomorphism from the face lattice of `P` to that of its image. -/
noncomputable def projectiveFaceOrderIso (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) :
    FaceLattice P ≃o FaceLattice (projectiveMap T '' P) where
  toFun G := ⟨projectiveMap T '' G.1, isFace_image_projectiveMap hP hT hinj G.2⟩
  invFun G := ⟨P ∩ projectiveMap T ⁻¹' G.1, isFace_inter_preimage_projectiveMap hT G.2⟩
  left_inv G := Subtype.ext <|
    (inter_comm _ _).trans (hinj.preimage_image_inter G.2.subset)
  right_inv G := Subtype.ext <|
    (image_inter_preimage _ _ _).trans (inter_eq_right.2 G.2.subset)
  map_rel_iff' {G H} := hinj.image_subset_image_iff G.2.subset H.2.subset

@[simp] theorem coe_projectiveFaceOrderIso (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (G : FaceLattice P) :
    (projectiveFaceOrderIso hP hT hinj G).1 = projectiveMap T '' G.1 := rfl

/-- A subset of `P` is a face of `P` if and only if its image is a face of the image of `P`. -/
theorem isFace_image_projectiveMap_iff (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (hG : G ⊆ P) :
    IsFace (projectiveMap T '' P) (projectiveMap T '' G) ↔ IsFace P G := by
  refine ⟨fun h => ?_, isFace_image_projectiveMap hP hT hinj⟩
  have h1 := isFace_inter_preimage_projectiveMap hT h
  rwa [inter_comm, hinj.preimage_image_inter hG] at h1

/-- **Projective maps preserve the dimension** of a subset of `P`. -/
theorem affineDim_image_projectiveMap (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (hG : G ⊆ P) :
    affineDim (projectiveMap T '' G) = affineDim G :=
  finrank_vectorSpan_image_projectiveMap (fun _ hx => ne_of_gt (hT (hG hx)))
    ((disjoint_span_ker_of_injOn hP hT hinj).mono_left
      (Submodule.span_mono (image_mono hG)))

theorem faceRank_image_projectiveMap (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (hG : G ⊆ P) :
    faceRank (projectiveMap T '' G) = faceRank G := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [faceRank_of_nonempty hne, faceRank_of_nonempty (hne.image _),
      affineDim_image_projectiveMap hP hT hinj hG]

/-- Projective maps preserve the facets. -/
theorem isFacet_image_projectiveMap_iff (hP : Convex ℝ P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) (hG : G ⊆ P) :
    IsFacet (projectiveMap T '' P) (projectiveMap T '' G) ↔ IsFacet P G := by
  rw [isFacet_def, isFacet_def, isFace_image_projectiveMap_iff hP hT hinj hG, image_nonempty,
    affineDim_image_projectiveMap hP hT hinj hG,
    affineDim_image_projectiveMap hP hT hinj Subset.rfl, Ne,
    hinj.image_eq_image_iff hG Subset.rfl]

/-- **Projective maps send the vertices of a polytope to the vertices of the image.** -/
theorem image_extremePoints_projectiveMap (hP : IsPolytope P) (hT : P ⊆ projectiveDomain T)
    (hinj : InjOn (projectiveMap T) P) :
    projectiveMap T '' P.extremePoints ℝ = (projectiveMap T '' P).extremePoints ℝ := by
  have hP' := hP.image_projectiveMap hT
  have key : ∀ x ∈ P, projectiveMap T x ∈ (projectiveMap T '' P).extremePoints ℝ ↔
      x ∈ P.extremePoints ℝ := fun x hx => by
    rw [← isFace_singleton_iff hP', ← isFace_singleton_iff hP, ← image_singleton,
      isFace_image_projectiveMap_iff hP.convex hT hinj (singleton_subset_iff.2 hx)]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x hx.1).2 hx
  · intro hy
    obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, (key x hx).1 hy, rfl⟩

/-- **An admissible projective transformation maps `P` to a combinatorially equivalent set** (G. M.
Ziegler, *Lectures on Polytopes*, Section 2.6). -/
theorem combinatoriallyEquivalent_image_projectiveMap (hP : Convex ℝ P)
    (T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (hT : P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ)) :
    CombinatoriallyEquivalent P (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) '' P) :=
  ⟨projectiveFaceOrderIso hP hT ((injOn_projectiveMap T.injective).mono hT)⟩

omit [FiniteDimensional ℝ F] in
/-- **Two vertices can be made the lowest and the highest point** (G. M. Ziegler, *Lectures on
Polytopes*, Exercise 2.17). Let `u` and `v` be different vertices of a polytope `P` and let `l` be a
nonzero linear function. There is a projective transformation that is admissible for `P` such that
`l` has its minimum on the image of `P` only at the image of `u` and its maximum only at the image
of `v`. -/
theorem exists_projective_min_max (hP : IsPolytope P) {u v : E} (hu : u ∈ P.extremePoints ℝ)
    (hv : v ∈ P.extremePoints ℝ) (huv : u ≠ v) {l : Dual ℝ E} (hl : l ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) ∧
      (∀ x ∈ P, x ≠ u → l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) u) <
        l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x)) ∧
      ∀ x ∈ P, x ≠ v → l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x) <
        l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) v) := by
  obtain ⟨g, hg, hgu⟩ := exists_affineMap_of_isFace ((isFace_singleton_iff hP).2 hu)
  obtain ⟨f, hf, hfv⟩ := exists_affineMap_of_isFace ((isFace_singleton_iff hP).2 hv)
  have hgu0 : g u = 0 := (hgu ▸ mem_singleton u : u ∈ {x ∈ P | g x = 0}).2
  have hfv0 : f v = 0 := (hfv ▸ mem_singleton v : v ∈ {x ∈ P | f x = 0}).2
  have hgneg : ∀ x ∈ P, x ≠ u → 0 < -g x := fun x hx h => neg_pos.2 <|
    (hg x hx).lt_of_ne fun h0 => h ((Set.ext_iff.1 hgu x).2 ⟨hx, h0⟩)
  have hfneg : ∀ x ∈ P, x ≠ v → 0 < -f x := fun x hx h => neg_pos.2 <|
    (hf x hx).lt_of_ne fun h0 => h ((Set.ext_iff.1 hfv x).2 ⟨hx, h0⟩)
  obtain ⟨T, hT, hTl⟩ := exists_projective_two_functionals (-f) (-g) (p := u) (q := v)
    (hfneg u hu.1 huv).ne' (neg_eq_zero.2 hgu0) (hgneg v hv.1 huv.symm).ne' (neg_eq_zero.2 hfv0) hl
  have hpos : ∀ x ∈ P, 0 < (-f) x + (-g) x := fun x hx => by
    rcases eq_or_ne x u with rfl | h
    · exact add_pos_of_pos_of_nonneg (hfneg x hx huv) (neg_nonneg.2 (hg x hx))
    · exact add_pos_of_nonneg_of_pos (neg_nonneg.2 (hf x hx)) (hgneg x hx h)
  refine ⟨T, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_⟩
  · rw [mem_projectiveDomain, hT]
    exact hpos x hx
  · have h0 : (-g) u = 0 := neg_eq_zero.2 hgu0
    rw [hTl, hTl, h0, zero_div]
    exact div_pos (hgneg x hx h) (hpos x hx)
  · have h0 : (-f) v = 0 := neg_eq_zero.2 hfv0
    have h1 : (-g) v ≠ 0 := (hgneg v hv.1 huv.symm).ne'
    rw [hTl, hTl, h0, zero_add, div_self h1, div_lt_one (hpos x hx)]
    exact lt_add_of_pos_left _ (hfneg x hx h)

end TopComb.Polytopes
