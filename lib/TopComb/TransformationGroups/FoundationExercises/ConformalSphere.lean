module

public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TopComb.TransformationGroups.FoundationExercises.LorentzSphere
public import TopComb.TransformationGroups.ProperActions

/-!
# Conformal automorphisms of the sphere

T. tom Dieck, *Transformation Groups*, Exercises I.(2.19).16 and I.(3.25).27.

* `TopComb.conformalGroup I M`: the group of the conformal automorphisms of a Riemannian manifold
  `M`, the diffeomorphisms which change the Riemannian metric by a positive scalar function.
* `TopComb.inner_mfderiv_lorentzSphere_smul`: the action of `O(n + 1, 1)` on the round sphere `Sⁿ`
  is conformal, `⟨dA u, dA v⟩ = t⁻² ⟨u, v⟩` at `x`, where `t` is the last coordinate of `A (x, 1)`.
* `TopComb.lorentzConformalHom`: the homomorphism from `O(n + 1, 1)⁺` to the group of conformal
  automorphisms of `Sⁿ`; `TopComb.lorentzConformalHom_injective`: it is injective for `n ≥ 1`.
* `TopComb.tendsto_lorentzDilation`: for `e ∈ Sⁿ` there are elements `A_k` of `O(n + 1, 1)⁺` with
  `A_k • x → e` for all `x ≠ -e`.
* `TopComb.not_properSMul_of_dilations`, `TopComb.not_properSMul_conformalGroup`: for `n ≥ 1` the
  action of the conformal automorphisms on `Sⁿ` is not proper, whatever topology the group carries.
-/

@[expose] public section

noncomputable section

open Bundle Matrix MulAction Metric Set Topology Filter Module
open scoped ContDiff Manifold

namespace TopComb

/-! ### Conformal automorphisms of a Riemannian manifold -/

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle fun x : M => TangentSpace I x]

/-- **The group of the conformal automorphisms** of a Riemannian manifold `M`: the diffeomorphisms
`f` for which there is a positive function `c` with `⟨df u, df v⟩ = c(x) ⟨u, v⟩` for tangent vectors
`u`, `v` at `x`. -/
def conformalGroup : Subgroup (M ≃ₘ^∞⟮I, I⟯ M) where
  carrier := {f | ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (u v : TangentSpace I x),
    inner ℝ (mfderiv I I f x u) (mfderiv I I f x v) = c x * inner ℝ u v}
  one_mem' := ⟨fun _ => 1, fun _ => one_pos, fun x u v => by
    rw [one_mul, Diffeomorph.coe_one, mfderiv_id]
    rfl⟩
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨d, hd, hg⟩
    refine ⟨fun x => c (g x) * d x, fun x => mul_pos (hc _) (hd x), fun x u v => ?_⟩
    have h : mfderiv I I (f * g : M ≃ₘ^∞⟮I, I⟯ M) x =
        (mfderiv I I f (g x)).comp (mfderiv I I g x) :=
      mfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
        (g.contMDiff.mdifferentiableAt (by simp))
    rw [h]
    exact (hf (g x) _ _).trans
      ((congrArg (c (g x) * ·) (hg x u v)).trans (mul_assoc _ _ _).symm)
  inv_mem' := by
    rintro f ⟨c, hc, hf⟩
    refine ⟨fun x => (c (f.symm x))⁻¹, fun x => inv_pos.2 (hc _), fun x u v => ?_⟩
    have h : ∀ w : TangentSpace I x, mfderiv I I f (f.symm x) (mfderiv I I f.symm x w) =
        (f.apply_symm_apply x).symm ▸ w := fun w => by
      have h1 : HEq (((mfderiv I I f (f.symm x)).comp (mfderiv I I f.symm x)) w) w := by
        rw [← mfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
          (f.symm.contMDiff.mdifferentiableAt (by simp))]
        have h2 : (f ∘ f.symm : M → M) = id := funext f.apply_symm_apply
        rw [h2, mfderiv_id]
        rfl
      exact eq_of_heq (h1.trans (by simp))
    have h1 := hf (f.symm x) (mfderiv I I f.symm x u) (mfderiv I I f.symm x v)
    have h2 : ∀ (y : M) (e : y = x), (inner ℝ (e ▸ u : TangentSpace I y) (e ▸ v) : ℝ) =
        inner ℝ u v := by
      rintro _ rfl
      rfl
    rw [h, h, h2 _ (f.apply_symm_apply x)] at h1
    rw [h1, inv_mul_cancel_left₀ (hc _).ne']
    rfl

variable {I M}

theorem mem_conformalGroup_iff {f : M ≃ₘ^∞⟮I, I⟯ M} :
    f ∈ conformalGroup I M ↔ ∃ c : M → ℝ, (∀ x, 0 < c x) ∧ ∀ (x : M) (u v : TangentSpace I x),
      inner ℝ (mfderiv I I f x u) (mfderiv I I f x v) = c x * inner ℝ u v := Iff.rfl

end Riemannian

/-! ### Dilations and proper actions -/

/-- If a group acts properly on a nonempty compact space, it is compact. -/
theorem compactSpace_of_properSMul (G X : Type*) [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ProperSMul G X] [CompactSpace X] [Nonempty X] :
    CompactSpace G := by
  have h1 : IsCompact (univ : Set (G × X)) :=
    ProperSMul.isProperMap_smul_pair.isCompact_preimage (isCompact_univ (X := X × X))
  have h2 := h1.image continuous_fst
  rw [image_univ, Prod.range_fst] at h2
  exact ⟨h2⟩

/-- Suppose that a compact Hausdorff space contains points `e` and `a` and at least two other points
different from `a`, and that a group contains elements `g_k` with `g_k x → e` for all `x ≠ a`. Then
the action is not proper, for any topology on the group. -/
theorem not_properSMul_of_dilations {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X] {a e : X} (g : ℕ → G)
    (hg : ∀ x, x ≠ a → Tendsto (fun k => g k • x) atTop (𝓝 e)) {x y : X} (hx : x ≠ a)
    (hy : y ≠ a) (hxy : x ≠ y) : ¬ ProperSMul G X := by
  intro _
  have : Nonempty X := ⟨e⟩
  have : CompactSpace G := compactSpace_of_properSMul G X
  obtain ⟨h, -, hh⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := g) (by simp)
  have key : ∀ z, z ≠ a → h • z = e := fun z hz => by
    have h1 : MapClusterPt (h • z) atTop fun k => g k • z :=
      hh.continuousAt_comp (f := fun k : G => k • z)
        (continuous_id.smul continuous_const).continuousAt
    exact eq_of_nhds_neBot (NeBot.mono h1 (inf_le_inf_left _ (hg z hz)))
  exact hxy (smul_left_cancel h ((key x hx).trans (key y hy).symm))

/-- The point `(k e, √(1 + k²))` of the sheet `Q`, for a unit vector `e`. -/
theorem lorentzVector_mem_sheet {n : ℕ} (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (k : ℝ) :
    lorentzVector (k • e.1) (√(1 + k ^ 2)) ∈ lorentzSheet n := by
  have h : 0 ≤ 1 + k ^ 2 := by positivity
  refine ⟨?_, Real.one_le_sqrt.2 (by nlinarith [sq_nonneg k])⟩
  rw [lorentzSq_lorentzVector, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h]
  ring

/-- The element `A_k` of `O(n, 1)⁺` which moves `(0, 1)` to `(k e, √(1 + k²))`, without rotating the
hyperplane orthogonal to `e`. -/
def lorentzDilation {n : ℕ} (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (k : ℝ) :
    orthochronousGroup n :=
  ⟨lorentzBoost (lorentzVector_mem_sheet e k), (lorentzBoost_mem _).2⟩

/-- The value of `A_k` at `(y, 1)`. -/
theorem lorentzDilation_mulVec {n : ℕ} (e y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (k : ℝ) :
    (lorentzDilation e k).1.1 *ᵥ lorentzVector y.1 1 =
      lorentzVector (y.1 + (((1 + √(1 + k ^ 2))⁻¹ * (k * inner ℝ y.1 e.1) + 1) * k) • e.1)
        (√(1 + k ^ 2) + k * inner ℝ y.1 e.1) := by
  have h : 0 ≤ 1 + k ^ 2 := by positivity
  set c := √(1 + k ^ 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 + k ^ 2 := Real.sq_sqrt h
  have hbase : lorentzBasePoint n = lorentzVector 0 1 := by
    ext (i | ⟨⟩) <;> simp [lorentzBasePoint, lorentzVector]
  have hw : lorentzVector (k • e.1) c + (1 : ℝ) • lorentzBasePoint n =
      lorentzVector (k • e.1) (c + 1) := by
    rw [hbase, smul_lorentzVector, ← lorentzVector_add, smul_zero, add_zero, mul_one]
  have h1 : lorentzReflectionMatrix (lorentzBasePoint n) *ᵥ lorentzVector y.1 1 =
      lorentzVector y.1 (-1) := by
    rw [lorentzReflectionMatrix_mulVec, lorentzForm_basePoint, hbase, lorentzSq_lorentzVector,
      smul_lorentzVector, ← lorentzVector_add]
    norm_num
  have h2 : lorentzSq (lorentzVector (k • e.1) (c + 1)) = -2 * (1 + c) := by
    rw [lorentzSq_lorentzVector, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      sq_abs]
    linear_combination -hc2
  have h3 : lorentzForm (lorentzVector y.1 (-1)) (lorentzVector (k • e.1) (c + 1)) =
      k * inner ℝ y.1 e.1 + (c + 1) := by
    rw [lorentzForm_eq_inner]
    simp only [lorentzSpatialPart_lorentzVector, lorentzVector_time, inner_smul_right]
    ring
  change (lorentzBoost (lorentzVector_mem_sheet e k)).1 *ᵥ _ = _
  rw [lorentzBoost, Units.val_mul, ← mulVec_mulVec, coe_lorentzReflection, coe_lorentzReflection,
    h1, hw, lorentzReflectionMatrix_mulVec, h2, h3, smul_lorentzVector, ← lorentzVector_add,
    smul_smul]
  have h4 : 1 + c ≠ 0 := by positivity
  congr 1
  · congr 2
    field_simp
    ring
  · field_simp
    ring

/-- **Dilations of the sphere.** The points `A_k • y` converge to `e` for `k → ∞`, if `y ≠ -e`. -/
theorem tendsto_lorentzDilation {n : ℕ} (e y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hy : y.1 ≠ -e.1) :
    Tendsto (fun k : ℕ => lorentzDilation e k • y) atTop (𝓝 e) := by
  have he : ∀ k : ℕ, lorentzDilation e k • e = e := fun k => by
    refine lorentzSphere_smul_eq_iff.2 ⟨√(1 + (k : ℝ) ^ 2) + k, ?_⟩
    have h1 : √(1 + (k : ℝ) ^ 2) ^ 2 = 1 + (k : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
    have h2 : 1 + √(1 + (k : ℝ) ^ 2) ≠ 0 := by positivity
    refine (lorentzDilation_mulVec e e k).trans ?_
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, smul_lorentzVector]
    nth_rewrite 1 [← one_smul ℝ e.1]
    rw [← add_smul]
    congr 2
    · field_simp
      linear_combination -h1
    · ring
  have hpos : 0 < 1 + inner ℝ y.1 e.1 := by
    have h1 : 0 < ‖y.1 + e.1‖ ^ 2 := by
      have : y.1 + e.1 ≠ 0 := fun h => hy (eq_neg_of_add_eq_zero_left h)
      positivity
    rw [norm_add_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h1
    linarith
  have hc : ∀ k : ℕ, (k : ℝ) ≤ √(1 + (k : ℝ) ^ 2) := fun k =>
    Real.le_sqrt_of_sq_le (by linarith)
  have key : ∀ k : ℕ, 1 ≤ k → dist (lorentzDilation e k • y) e ^ 2 ≤
      (‖y.1 - e.1‖ ^ 2 * (1 + inner ℝ y.1 e.1)⁻¹) * (k : ℝ)⁻¹ := fun k hk => by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := norm_sub_lorentzSphere_sq (orthochronousInclusion n (lorentzDilation e k)) y e
    have h2 : ((orthochronousInclusion n (lorentzDilation e k)).1.1 *ᵥ lorentzVector y.1 1)
        (.inr ()) = √(1 + (k : ℝ) ^ 2) + k * inner ℝ y.1 e.1 := by
      rw [show (orthochronousInclusion n (lorentzDilation e k)).1.1 =
        (lorentzDilation e k).1.1 from rfl, lorentzDilation_mulVec, lorentzVector_time]
    have h3 : ((orthochronousInclusion n (lorentzDilation e k)).1.1 *ᵥ lorentzVector e.1 1)
        (.inr ()) = √(1 + (k : ℝ) ^ 2) + k := by
      rw [show (orthochronousInclusion n (lorentzDilation e k)).1.1 =
        (lorentzDilation e k).1.1 from rfl, lorentzDilation_mulVec, lorentzVector_time,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
    rw [h2, h3, ← orthochronousSphere_smul_def, ← orthochronousSphere_smul_def, he k] at h1
    have h4 : k * (1 + inner ℝ y.1 e.1) ≤ √(1 + (k : ℝ) ^ 2) + k * inner ℝ y.1 e.1 := by
      linarith [hc k]
    have h5 : 1 ≤ √(1 + (k : ℝ) ^ 2) + k := by linarith [hc k]
    have h6 : (k : ℝ) * (1 + inner ℝ y.1 e.1) ≤
        (√(1 + (k : ℝ) ^ 2) + k * inner ℝ y.1 e.1) * (√(1 + (k : ℝ) ^ 2) + k) :=
      h4.trans (le_mul_of_one_le_right ((mul_nonneg k.cast_nonneg hpos.le).trans h4) h5)
    rw [Subtype.dist_eq, dist_eq_norm, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), ← h1, mul_comm (1 + _)]
    exact mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun k : ℕ => dist (lorentzDilation e k • y) e ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop 1).mono key) ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (‖y.1 - e.1‖ ^ 2 * (1 + inner ℝ y.1 e.1)⁻¹)
  have h2 := h1.sqrt
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using h2

/-! ### The action of the Lorentz group is conformal -/

section Conformal

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

variable {n : ℕ}

/-- The continuous linear map `v ↦ A v`. -/
def lorentzCLM (A : GL (Fin n ⊕ Unit) ℝ) : (Fin n ⊕ Unit → ℝ) →L[ℝ] (Fin n ⊕ Unit → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A.1)

/-- The inclusion `x ↦ (x, 0)` of `ℝⁿ` as a continuous linear map. -/
def lorentzInclusion (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n ⊕ Unit → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => lorentzVector x 0
      map_add' := fun x y => by rw [← lorentzVector_add, add_zero]
      map_smul' := fun c x => by rw [RingHom.id_apply, smul_lorentzVector, mul_zero] }

/-- The inverse `p ↦ (1 - |p|²)⁻¹ (2 p, 1 + |p|²)` of the Poincaré model, as a map defined on
`ℝⁿ`. -/
def poincareInverse (p : EuclideanSpace ℝ (Fin n)) : Fin n ⊕ Unit → ℝ :=
  (1 - ‖p‖ ^ 2)⁻¹ • poincareVector p

theorem fderiv_poincareInverse_apply {p : EuclideanSpace ℝ (Fin n)} (hp : 1 - ‖p‖ ^ 2 ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ poincareInverse p u =
      (1 - ‖p‖ ^ 2)⁻¹ • lorentzVector ((2 : ℝ) • u) (2 * inner ℝ p u) +
        (2 * inner ℝ p u * ((1 - ‖p‖ ^ 2) ^ 2)⁻¹) • poincareVector p := by
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) => ‖q‖ ^ 2) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) => (1 - ‖q‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((1 - ‖p‖ ^ 2) ^ 2)⁻¹)).comp
        (-(2 • innerSL ℝ p))) p := (hasFDerivAt_inv hp).comp p (h0.const_sub 1)
  have h2 : HasFDerivAt (poincareVector : EuclideanSpace ℝ (Fin n) → _)
      ((2 : ℝ) • lorentzInclusion n + (2 • innerSL ℝ p).smulRight (lorentzBasePoint n)) p := by
    have h : (poincareVector : EuclideanSpace ℝ (Fin n) → _) = fun q =>
        ((2 : ℝ) • lorentzInclusion n) q + (1 + ‖q‖ ^ 2) • lorentzBasePoint n := by
      funext q
      change _ = (2 : ℝ) • lorentzVector q 0 + _
      ext (i | ⟨⟩) <;> simp [poincareVector, lorentzVector, lorentzBasePoint]
    rw [h]
    exact ((2 : ℝ) • lorentzInclusion n).hasFDerivAt.add ((h0.const_add 1).smul_const _)
  have h3 : fderiv ℝ poincareInverse p = _ := (h1.smul h2).fderiv
  rw [h3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  have h4 : (2 : ℝ) • lorentzInclusion n u + (2 • (innerSL ℝ p) u) • lorentzBasePoint n =
      lorentzVector ((2 : ℝ) • u) (2 * inner ℝ p u) := by
    change (2 : ℝ) • lorentzVector u 0 + (2 • inner ℝ p u) • _ = _
    ext (i | ⟨⟩) <;> simp [lorentzVector, lorentzBasePoint]
  rw [h4]
  congr 2
  change -(2 • inner ℝ p u) * -((1 - ‖p‖ ^ 2) ^ 2)⁻¹ = _
  rw [nsmul_eq_mul]
  push_cast
  ring

/-- **The metric of the Poincaré model.** The Riemannian metric of the sheet `Q`, the restriction of
the Lorentz form, corresponds to the metric `4 ⟨u, v⟩ / (1 - |p|²)²` of the open unit ball. -/
theorem lorentzForm_fderiv_poincareInverse {p : EuclideanSpace ℝ (Fin n)} (hp : 1 - ‖p‖ ^ 2 ≠ 0)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lorentzForm (fderiv ℝ poincareInverse p u) (fderiv ℝ poincareInverse p v) =
      4 * inner ℝ u v / (1 - ‖p‖ ^ 2) ^ 2 := by
  rw [fderiv_poincareInverse_apply hp, fderiv_poincareInverse_apply hp, lorentzForm_eq_inner]
  simp only [map_add, map_smul, poincareVector, lorentzSpatialPart_lorentzVector, Pi.add_apply,
    Pi.smul_apply, lorentzVector_time, smul_eq_mul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm p u]
  field_simp
  ring

theorem hasFDerivAt_lorentzVector_one (A : GL (Fin n ⊕ Unit) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y => A.1 *ᵥ lorentzVector y 1) ((lorentzCLM A).comp (lorentzInclusion n))
      x := by
  have h : (fun y => A.1 *ᵥ lorentzVector y 1) = fun y =>
      ((lorentzCLM A).comp (lorentzInclusion n)) y + A.1 *ᵥ lorentzVector 0 1 := by
    funext y
    change _ = A.1 *ᵥ lorentzVector y 0 + _
    rw [← mulVec_add, ← lorentzVector_add, add_zero, zero_add]
  rw [h]
  exact ((lorentzCLM A).comp (lorentzInclusion n)).hasFDerivAt.add_const _

/-- The extension `y ↦ t⁻¹ v'`, for `A (y, 1) = (v', t)`, of the action of `A` on the sphere. -/
def lorentzAmbient (A : GL (Fin n ⊕ Unit) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ((A.1 *ᵥ lorentzVector y 1) (.inr ()))⁻¹ • lorentzSpatialPart n (A.1 *ᵥ lorentzVector y 1)

/-- The derivative of `y ↦ t⁻¹ v'` in the direction `u` is `t⁻¹ w' - t⁻² s v'`, where
`A (u, 0) = (w', s)`. -/
theorem fderiv_lorentzAmbient_apply (A : GL (Fin n ⊕ Unit) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : (A.1 *ᵥ lorentzVector x 1) (.inr ()) ≠ 0) (u : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (lorentzAmbient A) x ∧
    fderiv ℝ (lorentzAmbient A) x u =
      ((A.1 *ᵥ lorentzVector x 1) (.inr ()))⁻¹ •
          lorentzSpatialPart n (A.1 *ᵥ lorentzVector u 0) +
        (-((A.1 *ᵥ lorentzVector x 1) (.inr ()) ^ 2)⁻¹ * (A.1 *ᵥ lorentzVector u 0) (.inr ())) •
          lorentzSpatialPart n (A.1 *ᵥ lorentzVector x 1) := by
  have h := hasFDerivAt_lorentzVector_one A x
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Unit => ℝ)
    (.inr ())).hasFDerivAt.comp x h
  have h2 := (lorentzSpatialPart n).hasFDerivAt.comp x h
  have h3 := ((hasFDerivAt_inv hx).comp x h1).smul h2
  refine ⟨h3.differentiableAt, ?_⟩
  have h4 : fderiv ℝ (lorentzAmbient A) x = _ := h3.fderiv
  rw [h4]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  congr 2
  exact mul_comm _ _

/-- **The action of `A` changes the inner products of tangent vectors by the factor `t⁻²`**, in the
ambient space. -/
theorem inner_fderiv_lorentzAmbient {A : GL (Fin n ⊕ Unit) ℝ} (hA : A ∈ lorentzGroup n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {u v : EuclideanSpace ℝ (Fin n)}
    (hu : inner ℝ x.1 u = 0) (hv : inner ℝ x.1 v = 0) :
    inner ℝ (fderiv ℝ (lorentzAmbient A) x.1 u) (fderiv ℝ (lorentzAmbient A) x.1 v) =
      ((A.1 *ᵥ lorentzVector x.1 1) (.inr ()) ^ 2)⁻¹ * inner ℝ u v := by
  have hx := lorentz_mulVec_time_ne_zero hA x
  rw [(fderiv_lorentzAmbient_apply A hx u).2, (fderiv_lorentzAmbient_apply A hx v).2]
  have h1 := lorentzForm_mulVec hA (lorentzVector u 0) (lorentzVector v 0)
  have h2 := lorentzForm_mulVec hA (lorentzVector x.1 1) (lorentzVector u 0)
  have h3 := lorentzForm_mulVec hA (lorentzVector x.1 1) (lorentzVector v 0)
  have h4 := lorentzForm_mulVec hA (lorentzVector x.1 1) (lorentzVector x.1 1)
  simp only [lorentzForm_eq_inner] at h1 h2 h3 h4
  simp only [lorentzSpatialPart_lorentzVector, lorentzVector_time, hu, hv,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h1 h2 h3 h4
  rw [← real_inner_self_eq_norm_sq] at h4
  generalize A.1 *ᵥ lorentzVector x.1 1 = w at *
  generalize A.1 *ᵥ lorentzVector u 0 = a at *
  generalize A.1 *ᵥ lorentzVector v 0 = b at *
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (lorentzSpatialPart n w) (lorentzSpatialPart n a)]
  have h1' : inner ℝ (lorentzSpatialPart n a) (lorentzSpatialPart n b) =
    inner ℝ u v + a (.inr ()) * b (.inr ()) := by linarith
  have h2' : inner ℝ (lorentzSpatialPart n w) (lorentzSpatialPart n a) =
    w (.inr ()) * a (.inr ()) := by linarith
  have h3' : inner ℝ (lorentzSpatialPart n w) (lorentzSpatialPart n b) =
    w (.inr ()) * b (.inr ()) := by linarith
  have h4' : inner ℝ (lorentzSpatialPart n w) (lorentzSpatialPart n w) =
    w (.inr ()) * w (.inr ()) := by linarith
  rw [h1', h2', h3', h4']
  field_simp
  ring

/-- The group `O(n + 1, 1)` acts on `Sⁿ` by smooth maps. -/
instance contMDiffConstSMul_lorentzSphere (m : ℕ∞ω) :
    ContMDiffConstSMul (𝓡 n) m (lorentzGroup (n + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  contMDiff_const_smul A := by
    have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, Fin (n + 1) ⊕ Unit → ℝ) m
        fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          A.1.1 *ᵥ lorentzVector x.1 1 := by
      have h : ContDiff ℝ m fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          A.1.1 *ᵥ lorentzVector y 1 := by
        have h : (fun y => A.1.1 *ᵥ lorentzVector y 1) = fun y =>
            ((lorentzCLM A.1).comp (lorentzInclusion (n + 1))) y + A.1.1 *ᵥ lorentzVector 0 1 := by
          funext y
          change _ = A.1.1 *ᵥ lorentzVector y 0 + _
          rw [← mulVec_add, ← lorentzVector_add, add_zero, zero_add]
        rw [h]
        exact (ContinuousLinearMap.contDiff _).add contDiff_const
      exact h.contMDiff.comp contMDiff_coe_sphere
    have h2 : ContMDiff (𝓡 n) 𝓘(ℝ) m fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        (A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ⊕ Unit => ℝ)
        (.inr ())).contMDiff.comp h1
    have h3 : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) m
        fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
          lorentzSpatialPart (n + 1) (A.1.1 *ᵥ lorentzVector x.1 1) :=
      (lorentzSpatialPart (n + 1)).contMDiff.comp h1
    exact ((h2.inv₀ fun x => lorentz_mulVec_time_ne_zero A.2 x).smul h3).codRestrict_sphere
      fun x => (A • x).2

/-- The group `O(n + 1, 1)⁺` acts on `Sⁿ` by smooth maps. -/
instance contMDiffConstSMul_orthochronousSphere (m : ℕ∞ω) :
    ContMDiffConstSMul (𝓡 n) m (orthochronousGroup (n + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  contMDiff_const_smul A := contMDiff_const_smul (orthochronousInclusion (n + 1) A)

/-- **The group `O(n + 1, 1)` acts on the round sphere `Sⁿ` by conformal maps**: at the point `x`
the inner products of the tangent vectors are multiplied by `t⁻²`, where `t` is the last coordinate
of `A (x, 1)`. -/
theorem inner_mfderiv_lorentzSphere_smul (A : lorentzGroup (n + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (u v : TangentSpace (𝓡 n) x) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (A • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (A • ·) x v) =
      ((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) ^ 2)⁻¹ * inner ℝ u v := by
  have hd : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (Subtype.val : _ → _) y :=
    fun y => (contMDiff_coe_sphere (n := n) (m := 1)).mdifferentiableAt one_ne_zero
  have hsm := (contMDiff_const_smul (I := 𝓡 n) (n := 1) A).mdifferentiableAt (x := x) one_ne_zero
  have key : ∀ w : TangentSpace (𝓡 n) x,
      mvfderiv (𝓡 n) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) (A • x)
          (mfderiv (𝓡 n) (𝓡 n) (A • ·) x w) =
        fderiv ℝ (lorentzAmbient A.1) x.1 (mvfderiv (𝓡 n)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → _) x w) := fun w => by
    have h1 := mvfderiv_comp_apply x (hd (A • x)) hsm w
    have h2 := TauCeti.mvfderiv_comp_apply_of_differentiableAt (fderiv_lorentzAmbient_apply A.1
      (lorentz_mulVec_time_ne_zero A.2 x) 0).1 (hd x) w
    exact h1.symm.trans h2
  refine (TauCeti.inner_tangentSpace_sphere (A • x) _ _).trans ?_
  rw [key u, key v, inner_fderiv_lorentzAmbient A.2 x
    (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x u)
    (TauCeti.inner_coe_mvfderiv_subtypeVal_sphere x v), TauCeti.inner_tangentSpace_sphere]

/-- The diffeomorphism `x ↦ A • x` of `Sⁿ`. -/
def lorentzDiffeomorph (A : lorentzGroup (n + 1)) :
    sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 where
  toEquiv := MulAction.toPerm A
  contMDiff_toFun := contMDiff_const_smul A
  contMDiff_invFun := contMDiff_const_smul A⁻¹

/-- The conformal automorphism `x ↦ A • x` of `Sⁿ`. -/
def lorentzConformal (A : lorentzGroup (n + 1)) :
    conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨lorentzDiffeomorph A,
    fun x => ((A.1.1 *ᵥ lorentzVector x.1 1) (.inr ()) ^ 2)⁻¹, fun x => inv_pos.2 (by
      have := lorentz_mulVec_time_ne_zero A.2 x
      positivity), inner_mfderiv_lorentzSphere_smul A⟩

/-- The homomorphism from `O(n + 1, 1)` to the group of the conformal automorphisms of `Sⁿ`. -/
def fullLorentzConformalHom (n : ℕ) : lorentzGroup (n + 1) →*
    conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun := lorentzConformal
  map_one' := Subtype.ext (Diffeomorph.ext fun x => one_smul (lorentzGroup (n + 1)) x)
  map_mul' A B := Subtype.ext (Diffeomorph.ext fun x => mul_smul A B x)

@[simp]
theorem fullLorentzConformalHom_apply (A : lorentzGroup (n + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (fullLorentzConformalHom n A).1 x = A • x :=
  rfl

/-- **The homomorphism from `O(n + 1, 1)⁺` to the group of the conformal automorphisms of `Sⁿ`.** -/
def lorentzConformalHom (n : ℕ) : orthochronousGroup (n + 1) →*
    conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (fullLorentzConformalHom n).comp (orthochronousInclusion (n + 1))

@[simp]
theorem lorentzConformalHom_apply (A : orthochronousGroup (n + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : (lorentzConformalHom n A).1 x = A • x :=
  rfl

/-- Antipodal points of a unit sphere are different. -/
theorem coe_sphere_ne_neg {m : ℕ} (x : sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    x.1 ≠ -x.1 := fun h => by
  have h1 : (2 : ℝ) • x.1 = 0 := by rw [two_smul, eq_neg_iff_add_eq_zero.1 h]
  exact ne_zero_of_mem_unit_sphere x ((smul_eq_zero_iff_right two_ne_zero).1 h1)

/-- For `n ≥ 1` and a point `x` of `Sⁿ` there is a point `y ≠ x, -x`. -/
theorem exists_sphere_ne_ne_neg (hn : 1 ≤ n) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, y.1 ≠ x.1 ∧ y.1 ≠ -x.1 := by
  let e (i : Fin (n + 1)) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  have h01 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  by_contra hcon
  push Not at hcon
  have h1 : ∀ i, (e i).1 = x.1 ∨ (e i).1 = -x.1 := fun i => or_iff_not_imp_left.2 (hcon (e i))
  have h2 : ∀ i, x.1.ofLp i ≠ 0 := fun i h => by
    rcases h1 i with h3 | h3
    · have := congrFun (congrArg WithLp.ofLp h3) i
      simp [e, h] at this
    · have := congrFun (congrArg WithLp.ofLp h3) i
      simp [e, h] at this
  rcases h1 0 with h3 | h3
  · have := congrFun (congrArg WithLp.ofLp h3) (Fin.last n)
    simp only [e, PiLp.single_apply, ite_eq_right h01.symm] at this
    exact h2 _ this.symm
  · have := congrFun (congrArg WithLp.ofLp h3) (Fin.last n)
    simp only [e, PiLp.single_apply, ite_eq_right h01.symm] at this
    exact h2 (Fin.last n) (neg_eq_zero.1 this.symm)

/-- **For `n ≥ 1` the group `O(n + 1, 1)⁺` acts effectively on `Sⁿ`**, hence is a group of conformal
automorphisms of `Sⁿ`. -/
theorem lorentzConformalHom_injective (hn : 1 ≤ n) :
    Function.Injective (lorentzConformalHom n) := by
  refine (injective_iff_map_eq_one _).2 fun A hA => ?_
  have hfix : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, A • x = x := fun x =>
    congrArg (fun f : conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) =>
      f.1 x) hA
  let t (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : ℝ :=
    (A.1.1 *ᵥ lorentzVector x.1 1) (.inr ())
  have hpos : ∀ x, 0 < t x := fun x => orthochronous_time_pos A.2
    (by rw [lorentzSq_lorentzVector, norm_eq_of_mem_sphere]; norm_num) one_pos
  have hmul : ∀ x y, x ≠ y → t x * t y = 1 := fun x y hxy => by
    have h1 := norm_sub_lorentzSphere_sq (orthochronousInclusion (n + 1) A) x y
    rw [← orthochronousSphere_smul_def, ← orthochronousSphere_smul_def, hfix, hfix] at h1
    have h2 : ‖x.1 - y.1‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hxy (Subtype.ext h)))
    exact mul_left_cancel₀ h2 (h1.trans (mul_one _).symm)
  have ht : ∀ x, t x = 1 := fun x => by
    obtain ⟨y, hy1, hy2⟩ := exists_sphere_ne_ne_neg hn x
    have hx : x ≠ -x := fun h => coe_sphere_ne_neg x (congrArg Subtype.val h)
    have h1 := hmul x (-x) hx
    have h2 := hmul x y fun h => hy1 (congrArg Subtype.val h).symm
    have h3 := hmul (-x) y fun h => hy2 (congrArg Subtype.val h).symm
    have h4 : t x ^ 2 = 1 := by
      have h5 : t (-x) = t x :=
        mul_right_cancel₀ (hpos y).ne' (h3.trans h2.symm)
      rw [sq]
      rwa [h5] at h1
    exact (pow_eq_one_iff_of_nonneg (hpos x).le two_ne_zero).1 h4
  have hv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      A.1.1 *ᵥ lorentzVector x.1 1 = lorentzVector x.1 1 := fun x => by
    have h1 := mulVec_lorentzVector_smul (orthochronousInclusion (n + 1) A) x
    rw [← orthochronousSphere_smul_def, hfix] at h1
    exact h1.trans ((congrArg (· • _) (ht x)).trans (one_smul _ _))
  have hbase : A.1.1 *ᵥ lorentzVector (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =
      lorentzVector 0 1 := by
    let x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have h1 : lorentzVector (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =
        (2⁻¹ : ℝ) • (lorentzVector x.1 1 + lorentzVector (-x).1 1) := by
      rw [← lorentzVector_add, smul_lorentzVector]
      change _ = lorentzVector ((2⁻¹ : ℝ) • (x.1 + -x.1)) _
      rw [add_neg_cancel, smul_zero]
      norm_num
    rw [h1, mulVec_smul, mulVec_add, hv, hv]
  refine Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun j => ?_))
  change A.1.1 *ᵥ _ = (1 : Matrix _ _ ℝ) *ᵥ _
  rw [one_mulVec]
  rcases j with i | ⟨⟩
  · have h1 : (Pi.single (.inl i) 1 : Fin (n + 1) ⊕ Unit → ℝ) =
        lorentzVector (EuclideanSpace.single i 1) 1 - lorentzVector 0 1 := by
      ext (j | ⟨⟩)
      · simp [lorentzVector, Pi.single_apply]
      · simp
    rw [h1, mulVec_sub, hbase, hv ⟨EuclideanSpace.single i 1, by simp⟩]
  · have h1 : (Pi.single (.inr ()) 1 : Fin (n + 1) ⊕ Unit → ℝ) = lorentzVector 0 1 := by
      ext (j | ⟨⟩) <;> simp [lorentzVector]
    rw [h1, hbase]

/-- **The conformal automorphisms of `Sⁿ` do not act properly**, for `n ≥ 1`: if a group `G` with
some topology acts on `Sⁿ`, and all elements of `O(n + 1, 1)⁺` act as elements of `G`, then the
action of `G` is not proper. -/
theorem not_properSMul_of_lorentz (hn : 1 ≤ n) {G : Type*} [Group G] [TopologicalSpace G]
    [MulAction G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
    (h : ∀ A : orthochronousGroup (n + 1), ∃ g : G,
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g • x = A • x) :
    ¬ ProperSMul G (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  choose g hg using h
  let e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨y, hy1, hy2⟩ := exists_sphere_ne_ne_neg hn e
  have he : e ≠ -e := fun h => coe_sphere_ne_neg e (congrArg Subtype.val h)
  refine not_properSMul_of_dilations (a := -e) (e := e) (fun k => g (lorentzDilation e k))
    (fun x hx => ?_) he (fun h => hy2 (congrArg Subtype.val h))
    fun h => hy1 (congrArg Subtype.val h).symm
  simp only [hg]
  exact tendsto_lorentzDilation e x fun h => hx (Subtype.ext h)

/-- **Exercise I.(3.25).27**: for `n ≥ 1` the action of the group of the conformal automorphisms of
`Sⁿ` on `Sⁿ` is not proper, whatever topology the group carries. -/
theorem not_properSMul_conformalGroup (hn : 1 ≤ n)
    [TopologicalSpace (conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))] :
    ¬ ProperSMul (conformalGroup (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  not_properSMul_of_lorentz hn fun A => ⟨lorentzConformalHom n A, fun _ => rfl⟩

/-- For `n ≥ 1` some element of `O(n + 1, 1)⁺` does not act on `Sⁿ` as an isometry for the distance
of `ℝⁿ⁺¹`. -/
theorem exists_not_isometry_orthochronousSphere (hn : 1 ≤ n) :
    ∃ A : orthochronousGroup (n + 1),
      ¬ Isometry fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 => A • x := by
  by_contra hcon
  push Not at hcon
  let e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨y, hy1, hy2⟩ := exists_sphere_ne_ne_neg hn e
  have h1 := (tendsto_lorentzDilation e e (coe_sphere_ne_neg e)).dist
    (tendsto_lorentzDilation e y hy2)
  have h2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun k : ℕ =>
    ((hcon (lorentzDilation e k)).dist_eq e y).symm) h1
  rw [dist_self] at h2
  exact hy1 (congrArg Subtype.val (dist_eq_zero.1 h2)).symm

end Conformal

end TopComb
