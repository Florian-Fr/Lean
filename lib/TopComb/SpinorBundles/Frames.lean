module

public import TopComb.SpinorBundles.SignCocycles
public import TopComb.StiefelWhitney.Family
public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Isometric frames of vector bundles and Clifford modules

Let `ξ` be a real vector bundle of rank `r` over `X`, given as a family of projections of `V`.

* `TopComb.ProjectionBundle.IsFrame ξ x φ`: `φ : ℝʳ → V` is an isometry onto the fibre of `ξ`
  over `x`;
* `ProjectionBundle.HasRank.exists_isFrame`: each fibre has a frame;
* `ProjectionBundle.HasRank.exists_continuousOn_isFrame`: there are continuous frames near each
  point;
* `ProjectionBundle.exists_continuous_isFrame`: a trivialization of the bundle, given by injective
  linear maps `ℝʳ → V` into the fibres, gives a continuous isometric frame;
* `TopComb.CliffordRep.frameMul M φ : V → A`, `w ↦ γ(φ^* w)`, the Clifford multiplication by the
  vectors of the fibre in the coordinates of the frame `φ`;
* `CliffordRep.exists_lift_frame`: for two frames `f`, `φ` of the same fibre there is a unitary
  element `B`, even or odd, with `B γ(f^* w) = γ(φ^* w) B`.
-/

@[expose] public section

noncomputable section

open Topology Module Filter InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

namespace TopComb

namespace ProjectionBundle

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ξ : ProjectionBundle X V} {r : ℕ} {x : X}

variable (ξ) in
/-- **Isometric frames.** The linear map `φ` is an isometry of `ℝʳ` onto the fibre over `x`. -/
def IsFrame (x : X) (φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V) : Prop :=
  adjoint φ ∘L φ = .id ℝ _ ∧ φ ∘L adjoint φ = ξ.pr x

theorem IsFrame.adjoint_apply {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ)
    (v : EuclideanSpace ℝ (Fin r)) : adjoint φ (φ v) = v := DFunLike.congr_fun h.1 v

theorem IsFrame.apply_adjoint {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ) (w : V) :
    φ (adjoint φ w) = ξ.pr x w := DFunLike.congr_fun h.2 w

theorem IsFrame.norm_apply {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ)
    (v : EuclideanSpace ℝ (Fin r)) : ‖φ v‖ = ‖v‖ := by
  have h1 : ⟪φ v, φ v⟫ = ⟪v, v⟫ := by rw [← adjoint_inner_right, h.adjoint_apply]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem IsFrame.norm_adjoint {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ) (w : V) :
    ‖adjoint φ w‖ = ‖ξ.pr x w‖ := by rw [← h.norm_apply, h.apply_adjoint]

/-- The adjoint of a frame depends only on the component in the fibre. -/
theorem IsFrame.adjoint_pr {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ) (w : V) :
    adjoint φ (ξ.pr x w) = adjoint φ w := by rw [← h.apply_adjoint, h.adjoint_apply]

omit [FiniteDimensional ℝ V] in
/-- The linear map `ℝʳ → V` with the values `u i` on the basis vectors. -/
def ofVectors (u : Fin r → V) : EuclideanSpace ℝ (Fin r) →L[ℝ] V :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).smulRight (u i)

omit [FiniteDimensional ℝ V] in
theorem ofVectors_apply (u : Fin r → V) (v : EuclideanSpace ℝ (Fin r)) :
    ofVectors u v = ∑ i, v i • u i := by
  rw [ofVectors, sum_apply]
  rfl

omit [FiniteDimensional ℝ V] in
theorem continuousAt_ofVectors {u : X → Fin r → V} (h : ∀ i, ContinuousAt (fun y ↦ u y i) x) :
    ContinuousAt (fun y ↦ ofVectors (u y)) x :=
  tendsto_finsetSum _ fun i _ ↦ ((smulRightL ℝ (EuclideanSpace ℝ (Fin r)) V
    (EuclideanSpace.proj i)).continuous.continuousAt.comp (h i))

/-- An orthonormal family of `r` vectors in a fibre of dimension `r` is a frame. -/
theorem isFrame_ofVectors {u : Fin r → V} (hu : Orthonormal ℝ u) (hmem : ∀ i, u i ∈ ξ.fiber x)
    (hr : finrank ℝ (ξ.fiber x) = r) : ξ.IsFrame x (ofVectors u) := by
  have h1 : adjoint (ofVectors u) ∘L ofVectors u = .id ℝ _ := by
    refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
    rw [comp_apply, adjoint_inner_left, ofVectors_apply, ofVectors_apply, hu.inner_sum,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h1' (v) : adjoint (ofVectors u) (ofVectors u v) = v := DFunLike.congr_fun h1 v
  have h2 (v) : ofVectors u v ∈ ξ.fiber x := by
    rw [ofVectors_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hmem i)
  have h3 : (ofVectors u).range = ξ.fiber x := by
    refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact h2 v) ?_
    rw [hr, LinearMap.finrank_range_of_inj (Function.LeftInverse.injective h1'),
      finrank_euclideanSpace_fin]
  refine ⟨h1, ContinuousLinearMap.ext fun w ↦ ?_⟩
  obtain ⟨v, hv⟩ : ξ.pr x w ∈ (ofVectors u).range := h3 ▸ ξ.pr_mem x w
  have h4 : adjoint (ofVectors u) w = adjoint (ofVectors u) (ξ.pr x w) :=
    ext_inner_right ℝ fun e ↦ by
      rw [adjoint_inner_left, adjoint_inner_left, ξ.symm, ξ.mem_fiber.1 (h2 e)]
  rw [comp_apply, h4, ← hv]
  exact congrArg _ (h1' v)

/-- Each fibre has an orthonormal basis. -/
theorem HasRank.exists_orthonormal (hr : ξ.HasRank r) (x : X) :
    ∃ u : Fin r → V, Orthonormal ℝ u ∧ ∀ i, u i ∈ ξ.fiber x := by
  let b := (stdOrthonormalBasis ℝ (ξ.fiber x)).reindex (finCongr (hr x))
  exact ⟨fun i ↦ (b i : V), b.orthonormal.comp_linearIsometry (ξ.fiber x).subtypeₗᵢ,
    fun i ↦ (b i).2⟩

/-- **Each fibre has an isometric frame.** -/
theorem HasRank.exists_isFrame (hr : ξ.HasRank r) (x : X) :
    ∃ φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V, ξ.IsFrame x φ := by
  obtain ⟨u, hu, hmem⟩ := hr.exists_orthonormal x
  exact ⟨_, isFrame_ofVectors hu hmem (hr x)⟩

/-- The Gram–Schmidt process gives frames from linearly independent vectors of a fibre. -/
theorem isFrame_gramSchmidt {u : Fin r → V} (hu : LinearIndependent ℝ u)
    (hmem : ∀ i, u i ∈ ξ.fiber x) (hr : finrank ℝ (ξ.fiber x) = r) :
    ξ.IsFrame x (ofVectors (gramSchmidtNormed ℝ u)) := by
  refine isFrame_ofVectors (gramSchmidtNormed_orthonormal hu) (fun i ↦ ?_) hr
  have h1 : gramSchmidtNormed ℝ u i ∈ Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ u)) :=
    Submodule.subset_span ⟨i, rfl⟩
  rw [span_gramSchmidtNormed_range, span_gramSchmidt] at h1
  exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hmem j) h1

omit [FiniteDimensional ℝ V] in
theorem continuousAt_ofVectors_gramSchmidt {u : X → Fin r → V}
    (h : ∀ i, ContinuousAt (fun y ↦ u y i) x) (hu : LinearIndependent ℝ (u x)) :
    ContinuousAt (fun y ↦ ofVectors (gramSchmidtNormed ℝ (u y))) x :=
  continuousAt_ofVectors fun i ↦
    ContinuousAt.gramSchmidtNormed (v := fun j y ↦ u y j) i (fun j _ ↦ h j) (hu.linearIndepOn _)

/-- **There are continuous isometric frames near each point.** -/
theorem HasRank.exists_continuousOn_isFrame (hr : ξ.HasRank r) (x : X) :
    ∃ (U : Set X) (φ : X → EuclideanSpace ℝ (Fin r) →L[ℝ] V), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ContinuousAt φ y) ∧ ∀ y ∈ U, ξ.IsFrame y (φ y) := by
  obtain ⟨u, hu, hmem⟩ := hr.exists_orthonormal x
  let w : X → Fin r → V := fun y i ↦ ξ.pr y (u i)
  have hw (i) : Continuous fun y ↦ w y i := ξ.pr.continuous.clm_apply continuous_const
  have hwx : w x = u := funext fun i ↦ ξ.mem_fiber.1 (hmem i)
  refine ⟨{y | LinearIndependent ℝ (w y)}, fun y ↦ ofVectors (gramSchmidtNormed ℝ (w y)),
    isOpen_setOfPred_linearIndependent.preimage (continuous_pi hw), ?_, fun y hy ↦ ?_,
    fun y hy ↦ ?_⟩
  · change LinearIndependent ℝ (w x)
    rw [hwx]
    exact hu.linearIndependent
  · exact continuousAt_ofVectors_gramSchmidt (fun i ↦ (hw i).continuousAt) hy
  · exact isFrame_gramSchmidt hy (fun i ↦ ξ.pr_mem _ _) (hr y)

/-- **Trivializations give continuous isometric frames.** -/
theorem exists_continuous_isFrame (hr : ξ.HasRank r)
    {T : X → EuclideanSpace ℝ (Fin r) →L[ℝ] V} (hT : Continuous T)
    (hmem : ∀ x v, T x v ∈ ξ.fiber x) (hinj : ∀ x, Function.Injective (T x)) :
    ∃ φ : X → EuclideanSpace ℝ (Fin r) →L[ℝ] V, Continuous φ ∧ ∀ x, ξ.IsFrame x (φ x) := by
  let u : X → Fin r → V := fun y i ↦ T y (EuclideanSpace.single i 1)
  have hu (y) : LinearIndependent ℝ (u y) := by
    have h := (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.linearIndependent.map'
      (T y : _ →ₗ[ℝ] V) (LinearMap.ker_eq_bot.2 (hinj y))
    rwa [OrthonormalBasis.coe_toBasis, funext (EuclideanSpace.basisFun_apply (Fin r) ℝ)] at h
  refine ⟨fun y ↦ ofVectors (gramSchmidtNormed ℝ (u y)), continuous_iff_continuousAt.2 fun y ↦
    continuousAt_ofVectors_gramSchmidt
      (fun i ↦ (hT.clm_apply continuous_const).continuousAt) (hu y),
    fun y ↦ isFrame_gramSchmidt (hu y) (fun i ↦ hmem _ _) (hr y)⟩

end ProjectionBundle

namespace CliffordRep

open ProjectionBundle

variable {A X V : Type*} {r : ℕ} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CStarRing A] [Nontrivial A] (M : CliffordRep (EuclideanSpace ℝ (Fin r)) A)
  [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ξ : ProjectionBundle X V} {x : X}

/-- **The Clifford multiplication in the coordinates of a frame**, `w ↦ γ(φ^* w)`. -/
def frameMul (φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V) : V →L[ℝ] A := M.gamL ∘L adjoint φ

theorem frameMul_apply (φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V) (w : V) :
    M.frameMul φ w = M.gam (adjoint φ w) := rfl

theorem continuous_frameMul : Continuous (M.frameMul (V := V)) :=
  (continuous_const.clm_comp continuous_id).comp
    (adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r)) (F := V)).continuous

theorem spans_frameMul {φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (h : ξ.IsFrame x φ) :
    M.Spans (M.frameMul φ) := fun v ↦
  ⟨φ v, h.norm_apply v, by rw [frameMul_apply, h.adjoint_apply]⟩

/-- **Lifts of a change of frames.** -/
theorem exists_lift_frame {f φ : EuclideanSpace ℝ (Fin r) →L[ℝ] V} (hf : ξ.IsFrame x f)
    (hφ : ξ.IsFrame x φ) : ∃ B ∈ unitary A, (∀ w, B * M.frameMul f w = M.frameMul φ w * B) ∧
      ∃ d, M.IsDeg d B := by
  have h1 (v) : ‖adjoint φ (f v)‖ = ‖v‖ := by
    rw [hφ.norm_adjoint, ← hf.apply_adjoint, hf.adjoint_apply, hf.norm_apply]
  let l : EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    ⟨(adjoint φ ∘L f : _ →L[ℝ] _), h1⟩
  let g : EuclideanSpace ℝ (Fin r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) :=
    l.toLinearIsometryEquiv rfl
  obtain ⟨B, hB⟩ := M.exists_lift g
  refine ⟨B, hB.1, fun w ↦ ?_, M.exists_deg hB⟩
  rw [frameMul_apply, hB.2, frameMul_apply]
  change M.gam (adjoint φ (f (adjoint f w))) * B = _
  rw [hf.apply_adjoint, hφ.adjoint_pr]

end CliffordRep

end TopComb
