module

public import TopComb.TransformationGroups.SemifreeSpheres.HomotopySpheres

@[expose] public section

/-!
# Embedded spheres as fixed point sets

* `TopComb.SemifreeCorollaries.exists_isTwistedSphere_of_sphere`: if the fixed point set of a circle
  action is the image of a smooth embedding of `Sᵏ`, then it is the union of two disks of fixed
  points with a common boundary, namely of the images of the two hemispheres. They are parametrized
  by the inverse stereographic projections `y ↦ (‖y‖² + 1)⁻¹ (2y ± (‖y‖² - 1) v)`.
-/

noncomputable section

open Set Function Topology Module Metric Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace TopComb.SemifreeCorollaries

open SemifreeSpheres

variable {k : ℕ}

theorem fact_finrank_euclideanSpace (n : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_euclideanSpace

/-- The inverse stereographic projection from the point `v` of `Sᵏ`, in coordinates for which the
unit ball corresponds to the hemisphere opposite to `v`. -/
def hemisphereMap (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := (stereographic' k v).symm ((2 : ℝ) • y)

theorem inner_hemisphereMap (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), hemisphereMap v y⟫_ℝ =
      (‖y‖ ^ 2 + 1)⁻¹ * (‖y‖ ^ 2 - 1) := by
  let U : (ℝ ∙ (v : EuclideanSpace ℝ (Fin (k + 1))))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton k (ne_zero_of_mem_unit_sphere v)).repr
  have h1 : ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), (U.symm ((2 : ℝ) • y) :
      EuclideanSpace ℝ (Fin (k + 1)))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm ((2 : ℝ) • y)).2
  have h2 : ‖(U.symm ((2 : ℝ) • y) : EuclideanSpace ℝ (Fin (k + 1)))‖ = 2 * ‖y‖ := by
    have h := U.symm.norm_map ((2 : ℝ) • y)
    rw [norm_smul, Real.norm_two] at h
    exact h
  have h3 : ‖(v : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := norm_eq_of_mem_sphere v
  rw [hemisphereMap, stereographic'_symm_apply]
  change ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), (‖(U.symm ((2 : ℝ) • y) : EuclideanSpace ℝ (Fin
    (k + 1)))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm ((2 : ℝ) • y) : EuclideanSpace ℝ (Fin (k + 1))) +
      (‖(U.symm ((2 : ℝ) • y) : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 + 4)⁻¹ •
        (‖(U.symm ((2 : ℝ) • y) : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 - 4) • v.val⟫_ℝ = _
  rw [inner_add_right, inner_smul_right, inner_smul_right, h1, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, h3, h2]
  have h4 : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  have h5 : (2 * ‖y‖) ^ 2 + 4 ≠ 0 := by positivity
  field_simp
  ring

theorem inner_hemisphereMap_nonpos_iff (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), hemisphereMap v y⟫_ℝ ≤ 0 ↔ ‖y‖ ≤ 1 := by
  have h : 0 < (‖y‖ ^ 2 + 1)⁻¹ := by positivity
  rw [inner_hemisphereMap, ← mul_zero (‖y‖ ^ 2 + 1)⁻¹, mul_le_mul_iff_right₀ h, sub_nonpos,
    sq_le_one_iff₀ (norm_nonneg _)]

theorem inner_hemisphereMap_eq_zero_iff (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), hemisphereMap v y⟫_ℝ = 0 ↔ ‖y‖ = 1 := by
  have h : (‖y‖ ^ 2 + 1)⁻¹ ≠ 0 := by positivity
  rw [inner_hemisphereMap, mul_eq_zero, or_iff_right h, sub_eq_zero,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

theorem hemisphereMap_surjOn (v x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (h : ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), x⟫_ℝ ≤ 0) :
    ∃ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1, hemisphereMap v y = x := by
  have hx : x ∈ (stereographic' k v).source := by
    rw [stereographic'_source]
    rintro rfl
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h
    norm_num at h
  have h1 : hemisphereMap v ((2 : ℝ)⁻¹ • stereographic' k v x) = x := by
    rw [hemisphereMap, smul_inv_smul₀ two_ne_zero, (stereographic' k v).left_inv hx]
  refine ⟨_, ?_, h1⟩
  rw [mem_closedBall_zero_iff, ← inner_hemisphereMap_nonpos_iff v, h1]
  exact h

theorem hemisphereMap_injective (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    Injective (hemisphereMap v) := fun y y' h =>
  smul_right_injective _ (two_ne_zero (α := ℝ)) ((stereographic' k v).symm.injOn
    (by simp) (by simp) h)

theorem contMDiff_hemisphereMap (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (hemisphereMap v) := by
  have h : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (stereographic' k v).symm
      (stereographic' k v).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨v, rfl⟩)
  rw [stereographic'_target, contMDiffOn_univ] at h
  exact h.comp (contDiff_const_smul (2 : ℝ)).contMDiff

theorem mfderiv_hemisphereMap_injective (v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
    (y : EuclideanSpace ℝ (Fin k)) :
    Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) (hemisphereMap v) y) := by
  have hs : hemisphereMap v y ∈ (stereographic' k v).source :=
    (stereographic' k v).map_target (by simp)
  have h1 : ContMDiffAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun x => (2 : ℝ)⁻¹ • stereographic' k v x) (hemisphereMap v y) :=
    (contDiff_const_smul (2 : ℝ)⁻¹).contMDiff.contMDiffAt.comp _
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (show stereographic' k v ∈ atlas _ _ from ⟨v, rfl⟩))).contMDiffAt
          ((stereographic' k v).open_source.mem_nhds hs))
  have h2 : (fun x => (2 : ℝ)⁻¹ • stereographic' k v x) ∘ hemisphereMap v = id := by
    funext z
    change (2 : ℝ)⁻¹ • stereographic' k v ((stereographic' k v).symm ((2 : ℝ) • z)) = z
    rw [(stereographic' k v).right_inv (by simp), inv_smul_smul₀ two_ne_zero]
  have h3 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
    ((contMDiff_hemisphereMap v y).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h2] at h3
  have h4 := hasMFDerivAt_unique h3 (hasMFDerivAt_id y)
  refine LeftInverse.injective (g := mfderiv (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    (fun x => (2 : ℝ)⁻¹ • stereographic' k v x) (hemisphereMap v y)) fun w => ?_
  exact congrArg (fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) => L w) h4

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [MulAction Circle N]

/-- **Embedded spheres as fixed point sets**: if the fixed point set of a circle action on `N` is
the image of a smooth embedding of `Sᵏ`, then it is a twisted sphere, that is, the union of two
smoothly embedded disks whose intersection is the boundary of each of them. -/
theorem exists_isTwistedSphere_of_sphere {i : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → N}
    (hi : IsSmoothEmbedding (𝓡 k) J ∞ i) (hr : range i = MulAction.fixedPoints Circle N) :
    ∃ d₀ d₁ : EuclideanSpace ℝ (Fin k) → N, IsTwistedSphere J univ univ d₀ d₁ := by
  let v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hv (x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      ⟪((-v : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : EuclideanSpace ℝ (Fin (k + 1))),
        x⟫_ℝ = -⟪(v : EuclideanSpace ℝ (Fin (k + 1))), x⟫_ℝ := inner_neg_left _ _
  have hinj := hi.isEmbedding.injective
  have cell (w : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      FixedCell J univ (i ∘ hemisphereMap w) := by
    refine ⟨isOpen_univ, subset_univ _,
      (hi.contMDiff.comp (contMDiff_hemisphereMap w)).contMDiffOn,
      (hinj.comp (hemisphereMap_injective w)).injOn, fun y _ => ?_, fun y _ => ?_⟩
    · rw [mfderiv_comp y (hi.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_hemisphereMap w).mdifferentiableAt (by simp))]
      exact (hi.isImmersion.mfderiv_injective (by simp) _).comp
        (mfderiv_hemisphereMap_injective w y)
    · exact (hr ▸ mem_range_self (hemisphereMap w y) : i (hemisphereMap w y) ∈ _)
  -- the points of the two disks
  have key (w w' : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (hw : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        ⟪(w' : EuclideanSpace ℝ (Fin (k + 1))), x⟫_ℝ = -⟪(w : EuclideanSpace ℝ (Fin (k + 1))), x⟫_ℝ)
      (y) (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :
      (i ∘ hemisphereMap w) y ∈ (i ∘ hemisphereMap w') '' closedBall 0 1 ↔ ‖y‖ = 1 := by
    have h1 := (inner_hemisphereMap_nonpos_iff w y).2 (mem_closedBall_zero_iff.1 hy)
    rw [← inner_hemisphereMap_eq_zero_iff w]
    constructor
    · rintro ⟨z, hz, h⟩
      have h2 := (inner_hemisphereMap_nonpos_iff w' z).2 (mem_closedBall_zero_iff.1 hz)
      rw [hinj h, hw] at h2
      linarith
    · intro h
      obtain ⟨z, hz, h2⟩ := hemisphereMap_surjOn w' (hemisphereMap w y) (by rw [hw, h, neg_zero])
      exact ⟨z, hz, congrArg i h2⟩
  refine ⟨i ∘ hemisphereMap v, i ∘ hemisphereMap (-v), cell v, cell (-v), fun x hx => ?_,
    key v (-v) hv, key (-v) v fun x => by rw [hv, neg_neg]⟩
  obtain ⟨x, rfl⟩ : x ∈ range i := hr ▸ hx
  rcases le_total ⟪(v : EuclideanSpace ℝ (Fin (k + 1))), x⟫_ℝ 0 with h | h
  · obtain ⟨y, hy, h2⟩ := hemisphereMap_surjOn v x h
    exact .inl ⟨y, hy, congrArg i h2⟩
  · obtain ⟨y, hy, h2⟩ := hemisphereMap_surjOn (-v) x (by rw [hv]; linarith)
    exact .inr ⟨y, hy, congrArg i h2⟩

end TopComb.SemifreeCorollaries
