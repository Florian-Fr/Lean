module

public import TopComb.TransformationGroups.SmoothTubes.Isotopy
public import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# The vertical derivative along the zero section

Let `V` be a smooth vector bundle over the manifold `A`, and let `φ : E(V) → M` be a smooth map of
the total space. The vertical derivative of `φ` at a vector `v ∈ V_x` is the derivative at `t = 0`
of the curve `t ↦ φ(t v)`. It is a tangent vector of `M` at `φ(0_x)`, and it is linear in `v`.

* `TopComb.StageTangent.verticalDerivative`: the vertical derivative;
* `TopComb.StageTangent.continuous_verticalDerivative`: it is continuous on the total space;
* `TopComb.StageTangent.verticalDerivative_eq`: it is given by a linear map on each fibre;
* `TopComb.StageTangent.verticalDerivative_smul`: it is equivariant;
* `TopComb.StageTangent.verticalMap_injective`: it is injective on the fibres if `φ` is a local
  diffeomorphism;
* `TopComb.StageTangent.exists_add_verticalMap`: a tangent vector of `M` at a point of the zero
  section is the sum of a tangent vector of `A` and a vertical derivative.
-/

@[expose] public section

noncomputable section

open Set Function Manifold TauCeti Bundle Topology

open scoped ContDiff Manifold

namespace TopComb.StageTangent

variable {EA : Type} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type} [TopologicalSpace A] [ChartedSpace HA A]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : A → Type}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]

/-- **The vertical derivative** of a map `φ : E(V) → M` at the vector `p`: the derivative of the
curve `t ↦ φ(t p)` at `t = 0`. -/
def verticalDerivative (φ : TotalSpace F V → M) (p : TotalSpace F V) : TangentBundle IM M :=
  tangentMap 𝓘(ℝ, ℝ) IM (fun t : ℝ ↦ φ (fiberScale t p)) ⟨0, (1 : ℝ)⟩

variable {IM}

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- The inclusion of a fibre, in the coordinate of the preferred trivialization, has the derivative
`w ↦ (0, w)` at the point `0`. -/
theorem hasMFDerivAt_fiberIncl (x : A) :
    HasMFDerivAt 𝓘(ℝ, F) (IA.prod 𝓘(ℝ, F))
      (fun w : F ↦ (⟨x, (trivializationAt F V x).symm x w⟩ : TotalSpace F V)) 0
        (ContinuousLinearMap.inr ℝ EA F) := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  refine ⟨?_, ?_⟩
  · exact (e.continuousOn_symm.comp_continuous (f := fun w : F ↦ (x, w))
      (continuous_const.prodMk continuous_id) fun w ↦ ⟨hx, mem_univ w⟩).continuousAt
  · have h (w : F) : writtenInExtChartAt 𝓘(ℝ, F) (IA.prod 𝓘(ℝ, F)) (0 : F)
        (fun w : F ↦ (⟨x, e.symm x w⟩ : TotalSpace F V)) w =
          (extChartAt IA x x, 0) + ContinuousLinearMap.inr ℝ EA F w := by
      rw [writtenInExtChartAt, comp_apply, comp_apply, FiberBundle.extChartAt]
      change (extChartAt IA x (e ⟨x, e.symm x w⟩).1, (e ⟨x, e.symm x w⟩).2) = _
      rw [e.apply_mk_symm hx]
      simp
    exact (((ContinuousLinearMap.inr ℝ EA F).hasFDerivAt.const_add _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h)).hasFDerivWithinAt

/-- The vertical derivative on the fibre over `x` as a linear map. -/
def verticalMap (φ : TotalSpace F V → M) (x : A) :
    V x →ₗ[ℝ] TangentSpace IM (φ ⟨x, 0⟩) :=
  ((mfderiv (IA.prod 𝓘(ℝ, F)) IM φ ⟨x, 0⟩ : EA × F →L[ℝ] EM).comp
    (ContinuousLinearMap.inr ℝ EA F)).toLinearMap.comp
      ((trivializationAt F V x).linearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearMap

theorem verticalMap_apply (φ : TotalSpace F V → M) (x : A) (v : V x) :
    verticalMap (IA := IA) (IM := IM) φ x v =
      (mfderiv (IA.prod 𝓘(ℝ, F)) IM φ ⟨x, 0⟩ : EA × F →L[ℝ] EM)
        (0, ((trivializationAt F V x) ⟨x, v⟩).2) := rfl

/-- **The vertical derivative is linear on the fibres.** -/
theorem verticalDerivative_eq {φ : TotalSpace F V → M}
    (hφ : ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ φ) (x : A) (v : V x) :
    verticalDerivative IM φ ⟨x, v⟩ = ⟨φ ⟨x, 0⟩, verticalMap (IA := IA) φ x v⟩ := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let w : F := (e ⟨x, v⟩).2
  let ι : F → TotalSpace F V := fun w ↦ ⟨x, e.symm x w⟩
  let c : ℝ →L[ℝ] F := ContinuousLinearMap.toSpanSingleton ℝ w
  have hι := hasMFDerivAt_fiberIncl (IA := IA) (F := F) (V := V) x
  have hv (t : ℝ) : e.symm x (t • w) = t • v := by
    rw [← e.symmₗ_apply (R := ℝ) hx, _root_.map_smul, e.symmₗ_apply (R := ℝ) hx]
    exact congrArg (t • ·) (e.symm_apply_apply_mk hx v)
  have h₀ : ι 0 = ⟨x, 0⟩ := by
    have h := hv 0
    rw [zero_smul, zero_smul] at h
    exact congrArg _ h
  have h₁ : (fun t : ℝ ↦ φ (fiberScale t ⟨x, v⟩)) = φ ∘ (ι ∘ c) :=
    funext fun t ↦ congrArg (fun v ↦ φ ⟨x, v⟩) (hv t).symm
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c 0 := c.mdifferentiableAt
  have hι' : MDifferentiableAt 𝓘(ℝ, F) (IA.prod 𝓘(ℝ, F)) ι (c 0) := by
    rw [map_zero]
    exact hι.mdifferentiableAt
  have hφ' := hφ.mdifferentiable (by simp)
  have h₂ : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c ⟨0, (1 : ℝ)⟩ = ⟨0, w⟩ := by
    have h : tangentMap 𝓘(ℝ, ℝ) 𝓘(ℝ, F) c ⟨0, (1 : ℝ)⟩ = ⟨c 0, c 1⟩ :=
      congrArg (fun A : ℝ →L[ℝ] F ↦ (⟨c 0, A 1⟩ : TangentBundle 𝓘(ℝ, F) F)) c.mfderiv_eq
    rw [h, map_zero]
    exact congrArg _ (one_smul ℝ w)
  have h₃ : tangentMap 𝓘(ℝ, F) (IA.prod 𝓘(ℝ, F)) ι ⟨0, w⟩ = ⟨⟨x, 0⟩, ((0 : EA), w)⟩ :=
    (congrArg (fun A : F →L[ℝ] EA × F ↦ (⟨ι 0, A w⟩ : TangentBundle (IA.prod 𝓘(ℝ, F))
      (TotalSpace F V))) hι.mfderiv).trans
        (congrArg (fun q ↦ (⟨q, ((0 : EA), w)⟩ : TangentBundle (IA.prod 𝓘(ℝ, F))
          (TotalSpace F V))) h₀)
  rw [verticalDerivative, h₁, tangentMap_comp_at _ (hφ' _) (hι'.comp 0 hc),
    tangentMap_comp_at _ hι' hc, h₂, h₃]
  rfl

/-- **The vertical derivative is continuous.** -/
theorem continuous_verticalDerivative [IsManifold IA ∞ A] [ContMDiffVectorBundle ∞ F V IA]
    [IsManifold IM ∞ M] {φ : TotalSpace F V → M}
    (hφ : ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ φ) : Continuous (verticalDerivative IM φ) := by
  let h : ℝ × TotalSpace F V → M := fun z ↦ φ (fiberScale z.1 z.2)
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) IM ∞ h := hφ.comp (contMDiff_fiberScale IA)
  let s : TotalSpace F V → TangentBundle (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F))) (ℝ × TotalSpace F V) :=
    fun p ↦ (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (IA.prod 𝓘(ℝ, F)) (TotalSpace F V)).symm
      (⟨0, (1 : ℝ)⟩, ⟨p, 0⟩)
  have hs : Continuous s :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (continuous_const.prodMk (Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (IA.prod 𝓘(ℝ, F)) : TotalSpace F V → Type)
        (IB := IA.prod 𝓘(ℝ, F)) (n := 0)).continuous)
  refine ((hh.continuous_tangentMap (by simp)).comp hs).congr fun p ↦ ?_
  have h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F)))
      (fun t : ℝ ↦ (t, p)) 0 :=
    (contMDiff_id.prodMk contMDiff_const (n := 1)).mdifferentiable one_ne_zero 0
  refine Eq.trans ?_ (tangentMap_comp_at (I' := 𝓘(ℝ, ℝ).prod (IA.prod 𝓘(ℝ, F)))
    (f := fun t : ℝ ↦ (t, p)) ⟨0, (1 : ℝ)⟩
    (hh.mdifferentiable (by simp) (0, p)) h₁).symm
  rw [tangentMap_prod_left]
  rfl

/-- **The vertical derivative is equivariant.** -/
theorem verticalDerivative_smul {G : Type} [Group G] [MulAction G (TotalSpace F V)]
    [MulAction G M] {φ : TotalSpace F V → M} (hφ : ContMDiff (IA.prod 𝓘(ℝ, F)) IM ∞ φ) (g : G)
    (hg : MDifferentiable IM IM (g • · : M → M)) (hgφ : ∀ p : TotalSpace F V, φ (g • p) = g • φ p)
    (hs : ∀ (t : ℝ) (p : TotalSpace F V), fiberScale t (g • p) = g • fiberScale t p)
    (p : TotalSpace F V) :
    verticalDerivative IM φ (g • p) = tangentMap IM IM (g • ·) (verticalDerivative IM φ p) := by
  have h₁ : MDifferentiable 𝓘(ℝ, ℝ) IM fun t : ℝ ↦ φ (fiberScale t p) :=
    (hφ.comp ((contMDiff_fiberScale IA).comp
      (contMDiff_id.prodMk contMDiff_const))).mdifferentiable (by simp)
  refine Eq.trans ?_ (tangentMap_comp_at _ (hg _) (h₁ 0))
  refine congrArg (fun f : ℝ → M ↦ tangentMap 𝓘(ℝ, ℝ) IM f ⟨0, (1 : ℝ)⟩) (funext fun t ↦ ?_)
  rw [hs, hgφ, comp_apply]

/-- **The vertical derivative of a local diffeomorphism is injective on the fibres.** -/
theorem verticalMap_injective {φ : TotalSpace F V → M}
    (hφ : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, F)) IM ∞ φ) (x : A) :
    Injective (verticalMap (IA := IA) (IM := IM) φ x) := by
  have h : Injective (mfderiv (IA.prod 𝓘(ℝ, F)) IM φ ⟨x, 0⟩ : EA × F →L[ℝ] EM) :=
    ((hφ ⟨x, 0⟩).mfderivToContinuousLinearEquiv (by simp)).injective
  exact (h.comp (Prod.mk_right_injective (0 : EA))).comp
    ((trivializationAt F V x).linearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).injective

/-- **The tangent space of a tube.** Let `φ` be a local diffeomorphism, and let `f = φ ∘ 0`. A
tangent vector of `M` at the point `φ(0_x)` is the sum of a vertical derivative and of the
derivative of `f` along a tangent vector of `A`. -/
theorem exists_add_verticalMap {φ : TotalSpace F V → M}
    (hφ : IsLocalDiffeomorph (IA.prod 𝓘(ℝ, F)) IM ∞ φ) (x : A) (a : TangentSpace IM (φ ⟨x, 0⟩)) :
    ∃ (u : TangentSpace IA x) (v : V x),
      mfderiv IA IM (fun y ↦ φ ⟨y, 0⟩) x u + verticalMap (IA := IA) φ x v = a := by
  let e := trivializationAt F V x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let D : EA × F →L[ℝ] EM := mfderiv (IA.prod 𝓘(ℝ, F)) IM φ ⟨x, 0⟩
  obtain ⟨y, hy⟩ : ∃ y : EA × F, D y = a :=
    ((hφ ⟨x, 0⟩).mfderivToContinuousLinearEquiv (by simp)).surjective a
  have hs : MDifferentiable IA (IA.prod 𝓘(ℝ, F)) (zeroSection F V) :=
    (Bundle.contMDiff_zeroSection ℝ V (n := ∞)).mdifferentiable (by simp)
  let S : EA →L[ℝ] EA × F := mfderiv IA (IA.prod 𝓘(ℝ, F)) (zeroSection F V) x
  have hS : (S y.1).1 = y.1 := by
    have h := mfderiv_proj_comp_mfderiv_of_proj_comp_eq_id (hs x) rfl
    rw [mfderiv_proj] at h
    exact congrArg (fun A : EA →L[ℝ] EA ↦ A y.1) h
  refine ⟨y.1, e.symm x (y - S y.1).2, ?_⟩
  have h₁ : verticalMap (IA := IA) (IM := IM) φ x (e.symm x (y - S y.1).2) = D (y - S y.1) := by
    refine (verticalMap_apply (IA := IA) (IM := IM) φ x _).trans (congrArg D ?_)
    refine Prod.ext (sub_eq_zero.2 hS.symm).symm ?_
    exact (congrArg Prod.snd (e.apply_mk_symm hx (y - S y.1).2) :)
  have h₂ : mfderiv IA IM (fun y ↦ φ ⟨y, 0⟩) x y.1 = D (S y.1) :=
    mfderiv_comp_apply x (hφ.contMDiff.mdifferentiable (by simp) _) (hs x) y.1
  refine (congrArg₂ (fun u v : EM ↦ u + v) h₂ h₁).trans ?_
  rw [← map_add, add_sub_cancel, hy]

end TopComb.StageTangent
