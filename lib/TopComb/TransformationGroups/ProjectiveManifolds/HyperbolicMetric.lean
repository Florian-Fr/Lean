module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import TopComb.TransformationGroups.HomogeneousExamples.HyperbolicQuadric
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Ext
public import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The Riemannian metric on the hyperbolic quadric and its isometry group

T. tom Dieck, *Transformation Groups*, I(2.13), p. 17. The sheet
`Q = {x ∈ ℝⁿ⁺¹ | q(x) = -1, xₙ₊₁ ≥ 1}` of the quadric is an analytic manifold, by the global chart
`x ↦ (x₁, …, xₙ)`. The form `q`, restricted to the tangent spaces of `Q`, is positive definite and
gives an analytic Riemannian metric on `Q`.

* `TopComb.contMDiff_lorentzSheet_iff`: a map into `Q` is smooth exactly if it is smooth as a map
  into `ℝⁿ⁺¹`.
* `TopComb.range_lorentzSheetTangentMap`: the tangent space of `Q` at `x` is the space of the
  vectors `v` with `B(x, v) = 0`, where `B` is the bilinear form of `q`.
* `TopComb.lorentzSheetMetric`, `TopComb.inner_lorentzSheet`: the Riemannian metric.
* `TopComb.orthochronousIsometryEquiv`: the group `O(n, 1)⁺` is the full isometry group of `Q`.

For the last statement let `f` be an isometry of `Q`. The images of the coordinate vectors under
the differential of `f` at `(0, …, 0, 1)`, together with the point `f(0, …, 0, 1)`, are the columns
of a matrix of `O(n, 1)⁺`, which has the same value and the same differential as `f` at
`(0, …, 0, 1)`, and an isometry of a connected manifold is determined by these.
-/

@[expose] public section

noncomputable section

open Matrix MulAction Module Set Topology Bundle

open scoped Manifold ContDiff

namespace TopComb

variable {n : ℕ}

/-! ### The manifold structure -/

variable (n) in
/-- The global chart `x ↦ (x₁, …, xₙ)` of the sheet `Q`, with inverse
`y ↦ (y, √(1 + y₁² + ⋯ + yₙ²))`. -/
def lorentzSheetHomeomorph : lorentzSheet n ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i => x.1 (.inl i)
  invFun y := ⟨Sum.elim y.ofLp fun _ => √(1 + ∑ i, y.ofLp i ^ 2), by
    have h : 0 ≤ 1 + ∑ i, y.ofLp i ^ 2 := by positivity
    constructor
    · simp [lorentzSq, Real.sq_sqrt h]
    · exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))⟩
  left_inv x := by
    refine Subtype.ext (funext ?_)
    rintro (i | ⟨⟩)
    · rfl
    · change √(1 + ∑ i, x.1 (.inl i) ^ 2) = x.1 (.inr ())
      rw [← time_sq_of_mem_lorentzQuadric x.2.1, Real.sqrt_sq (zero_le_one.trans x.2.2)]
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).comp
    (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (i | ⟨⟩)
    · change Continuous fun y : EuclideanSpace ℝ (Fin n) => y.ofLp i
      fun_prop
    · change Continuous fun y : EuclideanSpace ℝ (Fin n) => √(1 + ∑ i, y.ofLp i ^ 2)
      fun_prop

/-- The sheet `Q` is a manifold with the single chart `x ↦ (x₁, …, xₙ)`. -/
instance lorentzSheetChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (lorentzSheet n) :=
  (lorentzSheetHomeomorph n).toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- The sheet `Q` is an analytic manifold. -/
instance isManifold_lorentzSheet (m : ℕ∞ω) : IsManifold (𝓡 n) m (lorentzSheet n) :=
  (lorentzSheetHomeomorph n).toOpenPartialHomeomorph.isManifold_singleton rfl

variable (n) in
/-- The chart `x ↦ (x₁, …, xₙ)` is an analytic diffeomorphism of `Q` with `ℝⁿ`. -/
def lorentzSheetDiffeomorph :
    Diffeomorph (𝓡 n) (𝓡 n) (lorentzSheet n) (EuclideanSpace ℝ (Fin n)) ω where
  toEquiv := (lorentzSheetHomeomorph n).toEquiv
  contMDiff_toFun := contMDiffOn_univ.1
    (contMDiffOn_chart (x := (⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩ : lorentzSheet n)))
  contMDiff_invFun := contMDiffOn_univ.1
    (contMDiffOn_chart_symm
      (x := (⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩ : lorentzSheet n)))

variable (n) in
/-- The projection `(x₁, …, xₙ₊₁) ↦ (x₁, …, xₙ)` as a continuous linear map. -/
def lorentzSpatialPart : (Fin n ⊕ Unit → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i))

/-- The components of the projection to `ℝⁿ`. -/
theorem lorentzSpatialPart_apply (v : Fin n ⊕ Unit → ℝ) (i : Fin n) :
    (lorentzSpatialPart n v).ofLp i = v (.inl i) :=
  rfl

/-- The inclusion of the sheet `Q` into `ℝⁿ⁺¹` is analytic. -/
theorem contMDiff_coe_lorentzSheet (m : ℕ∞ω) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin n ⊕ Unit → ℝ) m (Subtype.val : lorentzSheet n → _) := by
  have h : ContDiff ℝ ω fun y : EuclideanSpace ℝ (Fin n) =>
      ((lorentzSheetHomeomorph n).symm y : Fin n ⊕ Unit → ℝ) := by
    refine contDiff_pi.2 ?_
    have hc (i : Fin n) : ContDiff ℝ ω fun y : EuclideanSpace ℝ (Fin n) => y.ofLp i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    rintro (i | ⟨⟩)
    · exact hc i
    · have h1 : ContDiff ℝ ω fun y : EuclideanSpace ℝ (Fin n) => 1 + ∑ i, y.ofLp i ^ 2 :=
        contDiff_const.add (ContDiff.sum fun i _ => (hc i).pow 2)
      exact h1.sqrt fun y => by positivity
  have h2 : (Subtype.val : lorentzSheet n → _) =
      (fun y => ((lorentzSheetHomeomorph n).symm y : Fin n ⊕ Unit → ℝ)) ∘
        lorentzSheetDiffeomorph n :=
    funext fun x => congrArg Subtype.val ((lorentzSheetHomeomorph n).symm_apply_apply x).symm
  rw [h2]
  exact (h.contMDiff.comp (lorentzSheetDiffeomorph n).contMDiff).of_le le_top

section MapsInto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map into the sheet `Q` is of class `C^m` exactly if it is so as a map into `ℝⁿ⁺¹`. -/
theorem contMDiff_lorentzSheet_iff {m : ℕ∞ω} {f : M → lorentzSheet n} :
    ContMDiff I (𝓡 n) m f ↔ ContMDiff I 𝓘(ℝ, Fin n ⊕ Unit → ℝ) m fun p => (f p).1 := by
  refine ⟨fun h => (contMDiff_coe_lorentzSheet m).comp h, fun h => ?_⟩
  have h1 : f = (lorentzSheetDiffeomorph n).symm ∘ lorentzSpatialPart n ∘ fun p => (f p).1 :=
    funext fun p => ((lorentzSheetHomeomorph n).symm_apply_apply (f p)).symm
  rw [h1]
  exact ((lorentzSheetDiffeomorph n).symm.contMDiff.of_le le_top).comp
    ((lorentzSpatialPart n).contMDiff.comp h)

end MapsInto

/-! ### The tangent spaces -/

variable (n) in
/-- The bilinear form `B(x, y) = x₁ y₁ + ⋯ + xₙ yₙ - xₙ₊₁ yₙ₊₁` as a continuous bilinear map. -/
def lorentzBilin : (Fin n ⊕ Unit → ℝ) →L[ℝ] (Fin n ⊕ Unit → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Unit => ℝ)
      (.inl i)).smulRight (ContinuousLinearMap.proj (.inl i)) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Unit => ℝ)
      (.inr ())).smulRight (ContinuousLinearMap.proj (.inr ()))

/-- The continuous bilinear map `lorentzBilin` is the form `B`. -/
theorem lorentzBilin_apply (x y : Fin n ⊕ Unit → ℝ) : lorentzBilin n x y = lorentzForm x y := by
  simp [lorentzBilin, lorentzForm]

/-- The derivative of `q` at `x` is `v ↦ 2 B(x, v)`. -/
theorem hasFDerivAt_lorentzSq (x : Fin n ⊕ Unit → ℝ) :
    HasFDerivAt (lorentzSq : (Fin n ⊕ Unit → ℝ) → ℝ) ((2 : ℝ) • lorentzBilin n x) x := by
  have h := (lorentzBilin n).hasFDerivAt (x := x) |>.clm_apply (hasFDerivAt_id x)
  have h1 : (lorentzSq : (Fin n ⊕ Unit → ℝ) → ℝ) = fun y => lorentzBilin n y (id y) :=
    funext fun y => by rw [lorentzBilin_apply, id, lorentzForm_self]
  rw [h1]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [lorentzBilin_apply, lorentzForm_comm v x, two_mul]

/-- The differential of the inclusion of `Q` at `x`, a linear map from the tangent space of `Q` at
`x` to `ℝⁿ⁺¹`. -/
def lorentzSheetTangentMap (x : lorentzSheet n) :
    TangentSpace (𝓡 n) x →L[ℝ] (Fin n ⊕ Unit → ℝ) :=
  mvfderiv (𝓡 n) (Subtype.val : lorentzSheet n → Fin n ⊕ Unit → ℝ) x

/-- The inclusion of `Q` is differentiable. -/
theorem mdifferentiableAt_coe_lorentzSheet (x : lorentzSheet n) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin n ⊕ Unit → ℝ) (Subtype.val : lorentzSheet n → _) x :=
  (contMDiff_coe_lorentzSheet 1).mdifferentiableAt one_ne_zero

/-- The first `n` components of the differential of the inclusion are the differential of the
chart. -/
theorem lorentzSpatialPart_tangentMap (x : lorentzSheet n) (u : TangentSpace (𝓡 n) x) :
    lorentzSpatialPart n (lorentzSheetTangentMap x u) =
      mvfderiv (𝓡 n) (lorentzSheetDiffeomorph n) x u := by
  have h := mvfderiv_comp_apply x (lorentzSpatialPart n).mdifferentiableAt
    (mdifferentiableAt_coe_lorentzSheet x) u
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h.symm

/-- The differential of the chart of `Q` is bijective. -/
theorem bijective_mvfderiv_lorentzSheetDiffeomorph (x : lorentzSheet n) :
    Function.Bijective (mvfderiv (𝓡 n) (lorentzSheetDiffeomorph n) x) := by
  have h := ((lorentzSheetDiffeomorph n).mfderivToContinuousLinearEquiv (by simp) x).bijective
  rw [← ContinuousLinearEquiv.coe_coe, Diffeomorph.mfderivToContinuousLinearEquiv_coe] at h
  exact h

/-- The differential of the inclusion of `Q` is injective. -/
theorem lorentzSheetTangentMap_injective (x : lorentzSheet n) :
    Function.Injective (lorentzSheetTangentMap x) := fun u v h =>
  (bijective_mvfderiv_lorentzSheetDiffeomorph x).1 <| by
    rw [← lorentzSpatialPart_tangentMap, ← lorentzSpatialPart_tangentMap, h]

/-- The tangent vectors of `Q` at `x` satisfy `B(x, v) = 0`. -/
theorem lorentzForm_tangentMap (x : lorentzSheet n) (u : TangentSpace (𝓡 n) x) :
    lorentzForm x.1 (lorentzSheetTangentMap x u) = 0 := by
  have h := mvfderiv_comp_apply x (hasFDerivAt_lorentzSq x.1).differentiableAt.mdifferentiableAt
    (mdifferentiableAt_coe_lorentzSheet x) u
  have hc : (lorentzSq ∘ Subtype.val : lorentzSheet n → ℝ) = fun _ => -1 :=
    funext fun y => y.2.1
  rw [hc, mvfderiv_const, mvfderiv_eq_fderiv, (hasFDerivAt_lorentzSq x.1).fderiv] at h
  have h1 : (0 : ℝ) = 2 * lorentzBilin n x.1 (lorentzSheetTangentMap x u) := h
  rw [lorentzBilin_apply] at h1
  linarith

/-- **The tangent space of `Q`** at the point `x` is the space of the vectors `v` of `ℝⁿ⁺¹` with
`B(x, v) = 0`. -/
theorem range_lorentzSheetTangentMap (x : lorentzSheet n) :
    range (lorentzSheetTangentMap x) = {v | lorentzForm x.1 v = 0} := by
  refine Subset.antisymm (range_subset_iff.2 (lorentzForm_tangentMap x)) fun v hv => ?_
  obtain ⟨u, hu⟩ := (bijective_mvfderiv_lorentzSheetDiffeomorph x).2 (lorentzSpatialPart n v)
  rw [← lorentzSpatialPart_tangentMap] at hu
  have h1 (i : Fin n) : lorentzSheetTangentMap x u (.inl i) = v (.inl i) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin n) => w.ofLp i) hu
  refine ⟨u, funext ?_⟩
  rintro (i | ⟨⟩)
  · exact h1 i
  · have h2 := lorentzForm_tangentMap x u
    have h3 : lorentzForm x.1 v = 0 := hv
    simp only [lorentzForm, h1] at h2 h3
    exact mul_left_cancel₀ (time_ne_zero x.2.1) (by linarith)

/-! ### The Riemannian metric -/

/-- The form `q` is positive on the nonzero tangent vectors of `Q`. -/
theorem lorentzForm_tangentMap_self_pos (x : lorentzSheet n) {u : TangentSpace (𝓡 n) x}
    (hu : u ≠ 0) :
    0 < lorentzForm (lorentzSheetTangentMap x u) (lorentzSheetTangentMap x u) := by
  rw [lorentzForm_self]
  exact lorentzSq_pos_of_tangent x.2.1 (lorentzForm_tangentMap x u)
    ((map_ne_zero_iff _ (lorentzSheetTangentMap_injective x)).2 hu)

variable (n) in
/-- **The Riemannian metric of `Q`**, the restriction of the form `q` to the tangent spaces. It is
analytic. -/
def lorentzSheetMetric :
    ContMDiffRiemannianMetric (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
      (fun x : lorentzSheet n => TangentSpace (𝓡 n) x) where
  inner x := (ContinuousLinearMap.precomp ℝ (lorentzSheetTangentMap x)).comp
    ((lorentzBilin n).comp (lorentzSheetTangentMap x))
  symm x u v := (lorentzBilin_apply _ _).trans
    ((lorentzForm_comm _ _).trans (lorentzBilin_apply _ _).symm)
  pos x _ hu := (lorentzForm_tangentMap_self_pos x hu).trans_eq (lorentzBilin_apply _ _).symm
  isVonNBounded x :=
    ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos (E := EuclideanSpace ℝ (Fin n))
      ((ContinuousLinearMap.precomp ℝ (lorentzSheetTangentMap x)).comp
        ((lorentzBilin n).comp (lorentzSheetTangentMap x))) fun _ hu =>
      (lorentzForm_tangentMap_self_pos x hu).trans_eq (lorentzBilin_apply _ _).symm
  contMDiff x := by
    refine contMDiffAt_bilinearForm_pullback (J := 𝓘(ℝ, Fin n ⊕ Unit → ℝ))
      (b := fun _ => lorentzBilin n) (f := Subtype.val) ?_ (contMDiff_coe_lorentzSheet _ x)
    refine (contMDiffAt_section_iff _).2 ?_
    refine contMDiffAt_const (c := lorentzBilin n) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have h (v : Fin n ⊕ Unit → ℝ) :
        tangentCoordChange 𝓘(ℝ, Fin n ⊕ Unit → ℝ) x.1 y y v = v :=
      tangentCoordChange_self (x := y) (I := 𝓘(ℝ, Fin n ⊕ Unit → ℝ)) (by simp)
    exact (trivializationAt_bilinearForm_apply (I := 𝓘(ℝ, Fin n ⊕ Unit → ℝ)) (x₀ := x.1)
      (by simp) (lorentzBilin n) v w).trans
        (congrArg₂ (fun a b => lorentzBilin n a b) (h v) (h w))

/-- The sheet `Q` carries the Riemannian metric given by `q`. -/
instance : RiemannianBundle (fun x : lorentzSheet n => TangentSpace (𝓡 n) x) :=
  ⟨(lorentzSheetMetric n).toRiemannianMetric⟩

/-- The Riemannian metric of `Q` is analytic. -/
instance isContMDiffRiemannianBundle_lorentzSheet :
    IsContMDiffRiemannianBundle (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
      (fun x : lorentzSheet n => TangentSpace (𝓡 n) x) :=
  Bundle.instIsContMDiffRiemannianBundle (lorentzSheetMetric n)

/-- The scalar product of two tangent vectors of `Q` is the value of the form `B` at their images
in `ℝⁿ⁺¹`. -/
theorem inner_lorentzSheet (x : lorentzSheet n) (u v : TangentSpace (𝓡 n) x) :
    inner ℝ u v = lorentzForm (lorentzSheetTangentMap x u) (lorentzSheetTangentMap x v) :=
  lorentzBilin_apply _ _

/-! ### The isometry group -/

/-- The action `(A, x) ↦ A x` of `O(n, 1)⁺` on the sheet `Q`. -/
instance orthochronousSheetMulAction : MulAction (orthochronousGroup n) (lorentzSheet n) where
  smul A x := ⟨A.1.1 *ᵥ x.1, (mem_orthochronousGroup_iff A.2.1).1 A.2 x.1 x.2⟩
  one_smul x := Subtype.ext (one_mulVec x.1)
  mul_smul A B x := Subtype.ext (mulVec_mulVec x.1 A.1.1 B.1.1).symm

/-- The action of `O(n, 1)⁺` on the sheet `Q` is the matrix product. -/
theorem coe_orthochronousSheet_smul (A : orthochronousGroup n) (x : lorentzSheet n) :
    (A • x).1 = A.1.1 *ᵥ x.1 :=
  rfl

/-- The group `O(n, 1)⁺` acts on `Q` by analytic maps. -/
instance contMDiffConstSMul_orthochronousSheet (m : ℕ∞ω) :
    ContMDiffConstSMul (𝓡 n) m (orthochronousGroup n) (lorentzSheet n) where
  contMDiff_const_smul A := contMDiff_lorentzSheet_iff.2 <|
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A.1.1)).contMDiff.comp
      (contMDiff_coe_lorentzSheet m)

/-- The differential of the map `x ↦ A x` of `Q` is `v ↦ A v`. -/
theorem lorentzSheetTangentMap_smul (A : orthochronousGroup n) (x : lorentzSheet n)
    (u : TangentSpace (𝓡 n) x) :
    lorentzSheetTangentMap (A • x) (mfderiv (𝓡 n) (𝓡 n) (A • ·) x u) =
      A.1.1 *ᵥ lorentzSheetTangentMap x u := by
  have h1 := mvfderiv_comp_apply x (mdifferentiableAt_coe_lorentzSheet (A • x))
    ((contMDiff_const_smul (I := 𝓡 n) (n := 1) A).mdifferentiableAt one_ne_zero) u
  have h2 := mvfderiv_comp_apply x
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A.1.1)).mdifferentiableAt
    (mdifferentiableAt_coe_lorentzSheet x) u
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
  exact h1.symm.trans h2

/-- The group `O(n, 1)⁺` acts on `Q` by isometries. -/
theorem inner_mfderiv_orthochronousSheet_smul (A : orthochronousGroup n) (x : lorentzSheet n)
    (u v : TangentSpace (𝓡 n) x) :
    inner ℝ (mfderiv (𝓡 n) (𝓡 n) (A • ·) x u) (mfderiv (𝓡 n) (𝓡 n) (A • ·) x v) =
      inner ℝ u v := by
  refine (inner_lorentzSheet (A • x) _ _).trans ?_
  rw [lorentzSheetTangentMap_smul, lorentzSheetTangentMap_smul, lorentzForm_mulVec A.2.1,
    inner_lorentzSheet]

variable (n) in
/-- The homomorphism from `O(n, 1)⁺` to the isometry group of `Q` which sends `A` to the isometry
`x ↦ A x`. -/
def orthochronousIsometryHom :
    orthochronousGroup n →* TauCeti.Isom (𝓡 n) (lorentzSheet n) :=
  TauCeti.RiemannianIsometry.constSMulHom inner_mfderiv_orthochronousSheet_smul

/-- The isometry given by `A` sends `x` to `A x`. -/
theorem orthochronousIsometryHom_apply (A : orthochronousGroup n) (x : lorentzSheet n) :
    orthochronousIsometryHom n A x = A • x := by
  rw [orthochronousIsometryHom, TauCeti.RiemannianIsometry.constSMulHom_apply,
    TauCeti.RiemannianIsometry.constSMul_apply]

variable (n) in
/-- The point `(0, …, 0, 1)` of the sheet `Q`. -/
def lorentzSheetBasePoint : lorentzSheet n := ⟨lorentzBasePoint n, lorentzBasePoint_mem_sheet⟩

/-- The coordinate vectors `e₁, …, eₙ` are tangent to `Q` at the point `(0, …, 0, 1)`. -/
theorem exists_tangentMap_basePoint_eq_single (i : Fin n) :
    ∃ u, lorentzSheetTangentMap (lorentzSheetBasePoint n) u = Pi.single (.inl i) 1 := by
  have h : (Pi.single (.inl i) 1 : Fin n ⊕ Unit → ℝ) ∈
      range (lorentzSheetTangentMap (lorentzSheetBasePoint n)) := by
    rw [range_lorentzSheetTangentMap]
    change lorentzForm (lorentzBasePoint n) _ = 0
    rw [lorentzForm_comm, lorentzForm_basePoint]
    simp
  exact h

/-- A tangent vector of `Q` at `(0, …, 0, 1)` is a combination of the coordinate vectors
`e₁, …, eₙ`. -/
theorem tangentMap_basePoint_eq_sum (u : TangentSpace (𝓡 n) (lorentzSheetBasePoint n)) :
    lorentzSheetTangentMap (lorentzSheetBasePoint n) u =
      ∑ i, lorentzSheetTangentMap (lorentzSheetBasePoint n) u (.inl i) •
        (Pi.single (.inl i) 1 : Fin n ⊕ Unit → ℝ) := by
  have h : lorentzSheetTangentMap (lorentzSheetBasePoint n) u (.inr ()) = 0 := by
    have h1 := lorentzForm_tangentMap (lorentzSheetBasePoint n) u
    rw [lorentzForm_comm] at h1
    change lorentzForm _ (lorentzBasePoint n) = 0 at h1
    rw [lorentzForm_basePoint] at h1
    linarith
  refine funext ?_
  rintro (i | ⟨⟩)
  · simp [Finset.sum_apply, Pi.single_apply]
  · simp [Finset.sum_apply, h]

/-- If `B(x, y) = 0` for all `y`, then `x = 0`. -/
theorem eq_zero_of_lorentzForm_eq_zero {x : Fin n ⊕ Unit → ℝ} (h : ∀ y, lorentzForm x y = 0) :
    x = 0 := by
  refine funext ?_
  rintro (i | ⟨⟩)
  · simpa [lorentzForm, Pi.single_apply] using h (Pi.single (.inl i) 1)
  · simpa [lorentzForm] using h (Pi.single (.inr ()) 1)

/-- A matrix whose columns have the same products with respect to `B` as the coordinate vectors, and
whose last diagonal entry is positive, belongs to `O(n, 1)⁺`. -/
theorem exists_orthochronousGroup_of_columns (A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ)
    (h : ∀ k l, lorentzForm (A *ᵥ Pi.single k 1) (A *ᵥ Pi.single l 1) =
      lorentzForm (Pi.single k 1 : Fin n ⊕ Unit → ℝ) (Pi.single l 1))
    (hA : 0 < A (.inr ()) (.inr ())) : ∃ C : orthochronousGroup n, C.1.1 = A := by
  let T : (Fin n ⊕ Unit → ℝ) →L[ℝ] (Fin n ⊕ Unit → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  have hT : ((ContinuousLinearMap.precomp ℝ T).comp ((lorentzBilin n).comp T)) =
      lorentzBilin n := by
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ _).ext fun k => ?_)
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℝ _).ext fun l => ?_)
    rw [Pi.basisFun_apply, Pi.basisFun_apply]
    change lorentzBilin n (A *ᵥ Pi.single k 1) (A *ᵥ Pi.single l 1) = lorentzBilin n _ _
    rw [lorentzBilin_apply, lorentzBilin_apply, h]
  have hB (x y : Fin n ⊕ Unit → ℝ) : lorentzForm (A *ᵥ x) (A *ᵥ y) = lorentzForm x y := by
    rw [← lorentzBilin_apply, ← lorentzBilin_apply]
    exact congrArg (fun S : (Fin n ⊕ Unit → ℝ) →L[ℝ] (Fin n ⊕ Unit → ℝ) →L[ℝ] ℝ => S x y) hT
  have hdet : A.det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hv (eq_zero_of_lorentzForm_eq_zero fun y => ?_)
    rw [← hB, hv0]
    simp [lorentzForm]
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero A hdet, fun x => ?_, hA⟩, rfl⟩
  change lorentzSq (A *ᵥ x) = lorentzSq x
  rw [← lorentzForm_self, ← lorentzForm_self, hB]

/-- The homomorphism from `O(n, 1)⁺` to the isometry group of `Q` is injective. -/
theorem orthochronousIsometryHom_injective : Function.Injective (orthochronousIsometryHom n) := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have hx (x : lorentzSheet n) : A • x = x := by
    rw [← orthochronousIsometryHom_apply, hA, TauCeti.RiemannianIsometry.one_apply]
  have h0 : A.1.1 *ᵥ lorentzBasePoint n = lorentzBasePoint n :=
    congrArg Subtype.val (hx (lorentzSheetBasePoint n))
  have hd (u : TangentSpace (𝓡 n) (lorentzSheetBasePoint n)) :
      A.1.1 *ᵥ lorentzSheetTangentMap (lorentzSheetBasePoint n) u =
        lorentzSheetTangentMap (lorentzSheetBasePoint n) u := by
    have h1 := mvfderiv_comp_apply (lorentzSheetBasePoint n)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A.1.1)).mdifferentiableAt
      (mdifferentiableAt_coe_lorentzSheet (lorentzSheetBasePoint n)) u
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
    have h2 : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A.1.1) ∘ Subtype.val :
        lorentzSheet n → Fin n ⊕ Unit → ℝ) = Subtype.val :=
      funext fun x => congrArg Subtype.val (hx x)
    rw [h2] at h1
    exact h1.symm
  refine Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun k => ?_))
  change A.1.1 *ᵥ _ = (1 : Matrix _ _ ℝ) *ᵥ _
  rw [one_mulVec]
  rcases k with i | ⟨⟩
  · obtain ⟨u, hu⟩ := exists_tangentMap_basePoint_eq_single i
    rw [← hu, hd]
  · exact h0

/-- Every isometry of `Q` is given by a matrix of `O(n, 1)⁺`. -/
theorem orthochronousIsometryHom_surjective :
    Function.Surjective (orthochronousIsometryHom n) := by
  intro f
  choose u hu using exists_tangentMap_basePoint_eq_single (n := n)
  let c (i : Fin n) : Fin n ⊕ Unit → ℝ := lorentzSheetTangentMap (f (lorentzSheetBasePoint n))
    (mfderiv (𝓡 n) (𝓡 n) f (lorentzSheetBasePoint n) (u i))
  let A : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
    Matrix.of fun k => Sum.elim (fun i => c i k) fun _ => (f (lorentzSheetBasePoint n)).1 k
  have hl (i : Fin n) : A *ᵥ Pi.single (.inl i) 1 = c i := by
    rw [mulVec_single_one]
    rfl
  have hr : A *ᵥ Pi.single (.inr ()) 1 = (f (lorentzSheetBasePoint n)).1 := by
    rw [mulVec_single_one]
    rfl
  have h0 (i : Fin n) : lorentzForm (f (lorentzSheetBasePoint n)).1 (c i) = 0 :=
    lorentzForm_tangentMap _ _
  have h0' (i : Fin n) : lorentzForm (Pi.single (.inr ()) 1 : Fin n ⊕ Unit → ℝ)
      (Pi.single (.inl i) 1) = 0 := by
    simp [lorentzForm]
  obtain ⟨C, hC⟩ := exists_orthochronousGroup_of_columns A (by
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · rw [hl, hl, ← hu i, ← hu j, ← inner_lorentzSheet, ← inner_lorentzSheet]
      exact f.inner_mfderiv _ _ _
    · rw [hl, hr, lorentzForm_comm, h0, lorentzForm_comm, h0']
    · rw [hl, hr, h0, h0']
    · rw [hr, lorentzForm_self, lorentzForm_self]
      exact (f (lorentzSheetBasePoint n)).2.1.trans
        (lorentzBasePoint_mem_quadric (n := n)).symm)
    (zero_lt_one.trans_le (f (lorentzSheetBasePoint n)).2.2)
  have hv : orthochronousIsometryHom n C (lorentzSheetBasePoint n) =
      f (lorentzSheetBasePoint n) := by
    rw [orthochronousIsometryHom_apply]
    refine Subtype.ext ?_
    rw [coe_orthochronousSheet_smul, hC]
    exact hr
  have hcast (y : lorentzSheet n) (hy : y = f (lorentzSheetBasePoint n))
      (w : EuclideanSpace ℝ (Fin n)) : lorentzSheetTangentMap y w =
        lorentzSheetTangentMap (f (lorentzSheetBasePoint n)) w := by
    subst hy
    rfl
  refine ⟨C, TauCeti.RiemannianIsometry.ext_of_mfderiv_eq _ _ hv ?_⟩
  refine ContinuousLinearMap.ext fun w => ?_
  apply lorentzSheetTangentMap_injective (f (lorentzSheetBasePoint n))
  have hfun : ⇑(orthochronousIsometryHom n C) = (C • ·) :=
    funext (orthochronousIsometryHom_apply C)
  have h1 : lorentzSheetTangentMap (orthochronousIsometryHom n C (lorentzSheetBasePoint n))
      (mfderiv (𝓡 n) (𝓡 n) (orthochronousIsometryHom n C) (lorentzSheetBasePoint n) w) =
        A *ᵥ lorentzSheetTangentMap (lorentzSheetBasePoint n) w := by
    rw [hfun, ← hC]
    exact lorentzSheetTangentMap_smul C _ w
  suffices h2 : A *ᵥ lorentzSheetTangentMap (lorentzSheetBasePoint n) w =
      lorentzSheetTangentMap (f (lorentzSheetBasePoint n))
        (mfderiv (𝓡 n) (𝓡 n) f (lorentzSheetBasePoint n) w) from
    (hcast _ hv _).symm.trans (h1.trans h2)
  have hw : w = ∑ i, lorentzSheetTangentMap (lorentzSheetBasePoint n) w (.inl i) • u i := by
    apply lorentzSheetTangentMap_injective
    rw [map_sum]
    refine (tangentMap_basePoint_eq_sum w).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, hu]
  conv_rhs => rw [hw, map_sum, map_sum]
  conv_lhs => rw [tangentMap_basePoint_eq_sum, mulVec_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, hl, map_smul, map_smul]

variable (n) in
/-- **The group `O(n, 1)⁺` is the full isometry group of the Riemannian manifold `Q`**: the
homomorphism which sends the matrix `A` to the isometry `x ↦ A x` is an isomorphism.
T. tom Dieck, *Transformation Groups*, I(2.13). -/
def orthochronousIsometryEquiv :
    orthochronousGroup n ≃* TauCeti.Isom (𝓡 n) (lorentzSheet n) :=
  MulEquiv.ofBijective (orthochronousIsometryHom n)
    ⟨orthochronousIsometryHom_injective, orthochronousIsometryHom_surjective⟩

/-- The isometry which corresponds to `A` is `x ↦ A x`. -/
theorem coe_orthochronousIsometryEquiv_apply (A : orthochronousGroup n) (x : lorentzSheet n) :
    (orthochronousIsometryEquiv n A x).1 = A.1.1 *ᵥ x.1 :=
  congrArg Subtype.val (orthochronousIsometryHom_apply A x)

end TopComb
