module

public import TopComb.Polytopes.HomogenizationFaces

/-!
# Lecture 2: projective transformations

G. M. Ziegler, *Lectures on Polytopes*, Section 2.6, pp. 67–69, and Exercise 2.17.

A projective transformation is a map `x ↦ (B x + z) / (a x + α) + z'` such that the determinant of
the block matrix `(B z; a α)` is not zero. It is used on the open half-space `a x + α > 0`. Without
coordinates it is the map `TopComb.projectiveMap T` that is induced by a linear automorphism `T` of
`E × ℝ`: the point `x` is sent to the point `x'` such that `(x', 1)` is a multiple of `T (x, 1)`.
The denominator is `TopComb.projectiveDenom T x`, and `TopComb.projectiveDomain T` is the open
half-space on which it is positive. The transformation is admissible for a polytope `P` if `P` is
contained in this half-space.
-/

public section

open Set Convex Module Matrix TopComb TopComb.Polytopes

namespace LecturesOnPolytopes

section Formulas

variable {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (z z' a : Fin d → ℝ) (α : ℝ)

/-- **The map from the hyperplane to `ℝ^d`** (p. 68). The hyperplane
`K = {(x, t) | a x + α t = 1}` is mapped bijectively onto `ℝ^d` by the affine map
`(x, t) ↦ B x + t z + z'` if and only if the determinant of `(B z; a α)` is not zero. For `α ≠ 0`
this holds for `B = 1`, `z = 0`. -/
theorem page_68_determinant :
    (BijOn (fun w : (Fin d → ℝ) × ℝ => B *ᵥ w.1 + w.2 • z + z') {w | a ⬝ᵥ w.1 + α * w.2 = 1} univ ↔
      (fromBlocks B (replicateCol Unit z) (replicateRow Unit a) (of fun _ _ => α)).det ≠ 0) ∧
      (fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) (replicateCol Unit 0) (replicateRow Unit a)
        (of fun _ _ => α)).det = α := by
  refine ⟨?_, ?_⟩
  · rw [← bijective_projectiveBlock_iff_det]
    exact bijOn_hyperplane_iff_bijective_projectiveBlock (mulVecLin B) z z'
      (dotProductBilin ℝ ℝ a) α
  · rw [replicateCol_zero, det_fromBlocks_zero₁₂, det_one, one_mul, det_unique]
    rfl

/-- **Projective transformations** (pp. 67–68). Let `P` be a polytope in `ℝ^d` such that
`a v + α > 0` for all vertices `v` of `P`, and let the determinant of `(B z; a α)` be nonzero. The
image `P'` of `P` under the map `x ↦ (B x + z) / (a x + α) + z'` is a polytope that is
combinatorially equivalent to `P`: the faces of `P'` are the images of the faces of `P`. It is the
image of the section of the homogenization of `P` with the hyperplane `K = {(x, t) | a x + α t = 1}`
under the map `(x, t) ↦ B x + t z + z'`. -/
theorem page_68_projective {P : Set (Fin d → ℝ)} (hP : IsPolytope P)
    (hdet : (fromBlocks B (replicateCol Unit z) (replicateRow Unit a) (of fun _ _ => α)).det ≠ 0)
    (hpos : ∀ v ∈ P.extremePoints ℝ, 0 < a ⬝ᵥ v + α) :
    IsPolytope ((fun x => (a ⬝ᵥ x + α)⁻¹ • (B *ᵥ x + z) + z') '' P) ∧
      (∃ e : FaceLattice P ≃o
          FaceLattice ((fun x => (a ⬝ᵥ x + α)⁻¹ • (B *ᵥ x + z) + z') '' P),
        ∀ F, (e F).1 = (fun x => (a ⬝ᵥ x + α)⁻¹ • (B *ᵥ x + z) + z') '' F.1) ∧
      (fun w : (Fin d → ℝ) × ℝ => B *ᵥ w.1 + w.2 • z + z') ''
          {w | w ∈ homogenization P ∧ a ⬝ᵥ w.1 + α * w.2 = 1} =
        (fun x => (a ⬝ᵥ x + α)⁻¹ • (B *ᵥ x + z) + z') '' P := by
  let a' : Dual ℝ (Fin d → ℝ) := dotProductBilin ℝ ℝ a
  let T := projectiveBlock (mulVecLin B + a'.smulRight z') (z + α • z') a' α
  have hT : Function.Injective T := ((bijective_projectiveBlock_add_iff _ _ _ _ _).2
    ((bijective_projectiveBlock_iff_det B z a α).2 hdet)).1
  have hdenom : ∀ x, projectiveDenom T x = a ⬝ᵥ x + α := projectiveDenom_projectiveBlock _ _ _ _
  have hdom : P ⊆ projectiveDomain T := by
    have h := convexHull_subset_projectiveDomain_iff (T := T).2 fun v hv => by
      rw [hdenom]
      exact hpos v hv
    exact hP.convexHull_extremePoints.subset.trans h
  have hmap : EqOn (projectiveMap T) (fun x => (a ⬝ᵥ x + α)⁻¹ • (B *ᵥ x + z) + z') P :=
    fun x hx => projectiveMap_projectiveBlock_add (mulVecLin B) z a' α z'
      (by have := hdom hx; rw [mem_projectiveDomain, hdenom] at this; exact this.ne')
  have hinj := (injOn_projectiveMap hT).mono hdom
  rw [← hmap.image_eq]
  refine ⟨hP.image_projectiveMap hdom, ⟨projectiveFaceOrderIso hP.convex hdom hinj, fun F =>
    (hmap.mono F.2.subset).image_eq⟩, ?_⟩
  rw [← image_hyperplaneSection_homogenization hP hdom]
  have hset : {w : (Fin d → ℝ) × ℝ | w ∈ homogenization P ∧ a ⬝ᵥ w.1 + α * w.2 = 1} =
      hyperplaneSection (homogenization P) (LinearMap.snd ℝ (Fin d → ℝ) ℝ ∘ₗ T) := by
    ext w
    refine and_congr_right fun _ => ?_
    change _ ↔ a ⬝ᵥ w.1 + w.2 * α = 1
    rw [mul_comm]
  rw [hset]
  refine image_congr fun w hw => ?_
  have hw' : a ⬝ᵥ w.1 + w.2 * α = 1 := hw.2
  change _ = B *ᵥ w.1 + (a ⬝ᵥ w.1) • z' + w.2 • (z + α • z')
  have h : B *ᵥ w.1 + (a ⬝ᵥ w.1) • z' + w.2 • (z + α • z') =
      B *ᵥ w.1 + w.2 • z + (a ⬝ᵥ w.1 + w.2 * α) • z' := by module
  rw [h, hw', one_smul]

/-- **Admissibility** (p. 68). The denominator is positive on a polytope if and only if it is
positive at the vertices. -/
theorem page_68_vertices {P : Set (Fin d → ℝ)} (hP : IsPolytope P) :
    (∀ x ∈ P, 0 < a ⬝ᵥ x + α) ↔ ∀ v ∈ P.extremePoints ℝ, 0 < a ⬝ᵥ v + α := by
  refine ⟨fun h v hv => h v hv.1, fun h x hx => ?_⟩
  have h1 : Convex ℝ {x : Fin d → ℝ | 0 < a ⬝ᵥ x + α} := by
    have := convex_projectiveDomain
      (projectiveBlock (0 : (Fin d → ℝ) →ₗ[ℝ] ℝ) 0 (dotProductBilin ℝ ℝ a) α)
    convert this using 1
    ext x
    rw [mem_projectiveDomain, projectiveDenom_projectiveBlock]
    rfl
  have h2 : P.extremePoints ℝ ⊆ {x : Fin d → ℝ | 0 < a ⬝ᵥ x + α} := h
  exact convexHull_min h2 h1 (hP.convexHull_extremePoints.subset hx)

end Formulas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Projective transformations without coordinates** (pp. 67–68). The image of a polytope `P`
under the projective transformation of a linear automorphism `T` of `E × ℝ` with positive
denominator on `P` is a polytope that is combinatorially equivalent to `P`. -/
theorem page_67_projective {P : Set E} (hP : IsPolytope P) (T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ))
    (hT : P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ)) :
    IsPolytope (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) '' P) ∧
      CombinatoriallyEquivalent P (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) '' P) :=
  ⟨hP.image_projectiveMap hT, combinatoriallyEquivalent_image_projectiveMap hP.convex T hT⟩

omit [FiniteDimensional ℝ E] in
/-- **Composition and inverse** (p. 68). A projective transformation maps its open half-space
bijectively onto that of the inverse linear map, which induces the inverse map. The composition of
two projective transformations is induced by the composition of the linear maps. -/
theorem page_68_composition (T T' : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) :
    BijOn (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ)) (projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ))
        (projectiveDomain (T.symm : E × ℝ →ₗ[ℝ] E × ℝ)) ∧
      ∀ x ∈ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ),
        projectiveMap (T.symm : E × ℝ →ₗ[ℝ] E × ℝ) (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x) = x ∧
        projectiveMap ((T.trans T' : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) : E × ℝ →ₗ[ℝ] E × ℝ) x =
          projectiveMap (T' : E × ℝ →ₗ[ℝ] E × ℝ) (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x) :=
  ⟨bijOn_projectiveMap T, fun _ hx =>
    ⟨projectiveMap_symm T (ne_of_gt hx), projectiveMap_comp _ (ne_of_gt hx)⟩⟩

/-- **Images of subspaces** (pp. 68–69). An affine subspace `A` that meets the open half-space of a
projective transformation is mapped to an affine subspace `A'` of the same dimension: the image of
the part of `A` in the open half-space is the part of `A'` in the open half-space of the inverse. -/
theorem page_68_subspaces (T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (A : AffineSubspace ℝ E)
    (hA : (A ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) : Set E).Nonempty) :
    ∃ A' : AffineSubspace ℝ E, finrank ℝ A'.direction = finrank ℝ A.direction ∧
      projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) '' (A ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ)) =
        (A' : Set E) ∩ projectiveDomain (T.symm : E × ℝ →ₗ[ℝ] E × ℝ) :=
  ⟨projectiveSubspace (T : E × ℝ →ₗ[ℝ] E × ℝ) A,
    finrank_direction_projectiveSubspace T.injective hA, image_projectiveMap_inter T A⟩

omit [FiniteDimensional ℝ E] in
/-- **Moving a hyperplane to infinity** (p. 69). Let `P` be a nonempty polytope and let `H` be the
set of zeros of an affine function `g`, for instance a hyperplane. If `H` does not meet `P`, there
is a projective transformation that is admissible for `P` and whose denominator vanishes exactly on
`H`. -/
theorem page_69_hyperplane {P : Set E} (hP : IsPolytope P) (hne : P.Nonempty) (g : E →ᵃ[ℝ] ℝ)
    (h : Disjoint P {x | g x = 0}) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) ∧
      {x | projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) x = 0} = {x | g x = 0} := by
  obtain ⟨T, hT, h0⟩ := exists_projective_of_disjoint hP.convex hne g
    fun x hx hx0 => disjoint_left.1 h hx hx0
  exact ⟨T, hT, Set.ext h0⟩

/-- **Lines that meet** (p. 69). Let `A₁` and `A₂` be different lines through a point `p` that meet
the open half-space of a projective transformation, and let `A₁'` and `A₂'` be the lines that
contain their images. If `p` lies in the open half-space, `A₁'` and `A₂'` meet in the image of `p`.
If `p` lies on the boundary hyperplane, `A₁'` and `A₂'` are parallel. In both cases `A₁' ≠ A₂'`. -/
theorem page_69_lines (T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ)) (A₁ A₂ A₁' A₂' : AffineSubspace ℝ E)
    (h₁ : finrank ℝ A₁.direction = 1) (h₂ : finrank ℝ A₂.direction = 1) (hne : A₁ ≠ A₂)
    (hA₁ : (A₁ ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) : Set E).Nonempty)
    (hA₂ : (A₂ ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) : Set E).Nonempty)
    (hA₁' : A₁' = affineSpan ℝ (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) ''
      (A₁ ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ))))
    (hA₂' : A₂' = affineSpan ℝ (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) ''
      (A₂ ∩ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ))))
    (p : E) (hp₁ : p ∈ A₁) (hp₂ : p ∈ A₂) :
    A₁' ≠ A₂' ∧
      (0 < projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) p →
        projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) p ∈ A₁' ∧
          projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) p ∈ A₂') ∧
      (projectiveDenom (T : E × ℝ →ₗ[ℝ] E × ℝ) p = 0 → A₁'.Parallel A₂') := by
  subst hA₁' hA₂'
  exact ⟨fun h => hne (projectiveSubspace_injOn T hA₁ hA₂ h),
    fun hp => ⟨projectiveMap_mem_projectiveSubspace hp₁ hp,
      projectiveMap_mem_projectiveSubspace hp₂ hp⟩,
    projectiveSubspace_parallel T.injective hA₁ hA₂ h₁ h₂ hp₁ hp₂⟩

/-- **Exercise 2.17** (p. 74). For different vertices `u` and `v` of a polytope `P` and a nonzero
linear function `l`, for instance the last coordinate, there is a projective transformation that is
admissible for `P` such that among all points of the image of `P` the image of `u` is the only one
with the smallest, and the image of `v` the only one with the largest value of `l`. -/
theorem exercise_2_17 {P : Set E} (hP : IsPolytope P) {u v : E} (hu : u ∈ P.extremePoints ℝ)
    (hv : v ∈ P.extremePoints ℝ) (huv : u ≠ v) {l : Dual ℝ E} (hl : l ≠ 0) :
    ∃ T : (E × ℝ) ≃ₗ[ℝ] (E × ℝ), P ⊆ projectiveDomain (T : E × ℝ →ₗ[ℝ] E × ℝ) ∧
      (∀ x ∈ P, x ≠ u → l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) u) <
        l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x)) ∧
      ∀ x ∈ P, x ≠ v → l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) x) <
        l (projectiveMap (T : E × ℝ →ₗ[ℝ] E × ℝ) v) :=
  exists_projective_min_max hP hu hv huv hl

end LecturesOnPolytopes
