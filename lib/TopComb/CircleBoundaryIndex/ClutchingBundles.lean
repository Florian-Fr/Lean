module

public import TopComb.ChernClasses.Complexification
public import TopComb.CircleBoundaryIndex.LinearFamilies
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

/-!
# Vector bundles over a sphere with a given clutching map

Let `α : E ∖ 0 → GL(Z)` be a map, `E` and `Z` finite dimensional real inner product spaces. They
define a real vector bundle over the one-point compactification of `E` in `Z ⊕ Z`: with a function
`c` which is `0` for `‖v‖ ≤ 1/2` and `1` for `‖v‖ ≥ 1`, the fibre over `v` consists of the vectors
`((1 - c) z, c α(v) z)`, `z ∈ Z`, and the fibre over `∞` is `0 ⊕ Z`
(`TopComb.exists_clutchingBundle`).

If the complexification of this bundle is stably trivial, then `α ⊕ α ⊕ 1` is homotopic to a
constant map on the unit sphere (`TopComb.homotopic_const_of_fiberMap`).
-/

noncomputable section

open Set Function Module Topology Metric Filter

open scoped RealInnerProductSpace OnePoint

namespace TopComb

section Projections

variable {X W V : Type} [TopologicalSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Real vector bundles from frames.** Let `U_x`, `x ∈ X`, be subspaces of `V`. Suppose that every
`x₀ ∈ X` has a neighbourhood on which `U_x` is the image of an injective linear map `A_x : W → V`,
continuous in `x` at `x₀`. Then the `U_x` are the fibres of a continuous family of orthogonal
projections. -/
theorem exists_projectionBundle_of_frames (U : X → Submodule ℝ V)
    (h : ∀ x₀, ∃ A : X → W →L[ℝ] V, ContinuousAt A x₀ ∧
      ∀ᶠ x in 𝓝 x₀, Injective (A x) ∧ ∀ w, w ∈ U x ↔ ∃ v, A x v = w) :
    ∃ E : ProjectionBundle X V, ∀ x, E.fiber x = U x := by
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ W
  let ad : (W →L[ℝ] V) ≃ₗᵢ⋆[ℝ] (V →L[ℝ] W) := ContinuousLinearMap.adjoint (𝕜 := ℝ)
  have had : ∀ (A : W →L[ℝ] V) v w, ⟪ad A v, w⟫ = ⟪v, A w⟫ := fun A v w ↦
    ContinuousLinearMap.adjoint_inner_left (𝕜 := ℝ) A w v
  have hu : ∀ A : W →L[ℝ] V, Injective A → IsUnit (ad A ∘L A) := fun A hA ↦ by
    have h : Injective (ad A ∘L A) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ hA ?_
      have h₁ : ⟪A w, A w⟫ = 0 := by
        rw [← had]
        exact (congrArg (⟪·, w⟫) hw).trans (inner_zero_left _)
      rw [map_zero]
      exact inner_self_eq_zero.1 h₁
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨h, LinearMap.surjective_of_injective (f := (ad A ∘L A).toLinearMap) h⟩
  have hc : Continuous fun x ↦ (U x).starProjection := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ continuousAt_clm_apply.2 fun w ↦ ?_
    obtain ⟨A, hA, hev⟩ := h x₀
    have h₁ : ContinuousAt (fun x ↦ ad (A x)) x₀ := ad.continuous.continuousAt.comp hA
    have h₂ : ContinuousAt (fun x ↦ Ring.inverse (ad (A x) ∘L A x)) x₀ := by
      obtain ⟨B, hB⟩ := hu (A x₀) hev.self_of_nhds.1
      have h₃ := NormedRing.inverse_continuousAt B
      rw [hB] at h₃
      exact ContinuousAt.comp (f := fun x ↦ ad (A x) ∘L A x) h₃ (h₁.clm_comp hA)
    refine (hA.clm_apply (h₂.clm_apply (h₁.clm_apply (continuousAt_const (y := w))))).congr ?_
    filter_upwards [hev] with x hx
    set z := Ring.inverse (ad (A x) ∘L A x) (ad (A x) w)
    have hz : ad (A x) (A x z) = ad (A x) w :=
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu _ hx.1)) (ad (A x) w)
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((hx.2 _).2 ⟨z, rfl⟩)
      fun u hu ↦ ?_).symm
    obtain ⟨v, rfl⟩ := (hx.2 u).1 hu
    rw [← had, map_sub, hz, sub_self, inner_zero_left]
  refine ⟨⟨⟨_, hc⟩, fun x v ↦ ?_, fun x v w ↦ ?_⟩, fun x ↦ ?_⟩
  · exact Submodule.starProjection_eq_self_iff.2 ((U x).starProjection_apply_mem v)
  · exact (U x).inner_starProjection_left_eq_right v w
  · exact Submodule.range_starProjection _

end Projections

section Clutching

variable {E Z : Type} [NormedAddCommGroup E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The function `c`: it is `0` for `‖v‖ ≤ 1/2` and `1` for `‖v‖ ≥ 1`. -/
def cutoff (v : E) : ℝ := max 0 (min 1 (2 * ‖v‖ - 1))

theorem continuous_cutoff : Continuous (cutoff (E := E)) := by unfold cutoff; fun_prop

theorem cutoff_nonneg (v : E) : 0 ≤ cutoff v := le_max_left _ _

theorem cutoff_le_one (v : E) : cutoff v ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {v : E} (h : 1 ≤ ‖v‖) : cutoff v = 1 := by
  rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutoff_eq_zero {v : E} (h : ‖v‖ ≤ 1 / 2) : cutoff v = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The operators `c(v) α(v)`, extended by `0` at `v = 0`. -/
def cutoffClutching (α : C({v : E // v ≠ 0}, (Z →L[ℝ] Z)ˣ)) (v : E) : Z →L[ℝ] Z :=
  open scoped Classical in
  if h : v ≠ 0 then cutoff v • (α ⟨v, h⟩ : Z →L[ℝ] Z) else 0

variable (α : C({v : E // v ≠ 0}, (Z →L[ℝ] Z)ˣ))

theorem cutoffClutching_apply {v : E} (h : v ≠ 0) :
    cutoffClutching α v = cutoff v • (α ⟨v, h⟩ : Z →L[ℝ] Z) := dite_eq_left h

theorem cutoffClutching_eq_zero {v : E} (h : ‖v‖ ≤ 1 / 2) : cutoffClutching α v = 0 := by
  by_cases hv : v ≠ 0
  · rw [cutoffClutching_apply α hv, cutoff_eq_zero h, zero_smul]
  · exact dite_eq_right hv

theorem continuous_cutoffClutching : Continuous (cutoffClutching α) := by
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  by_cases hv : v = 0
  · refine (continuousAt_const (y := (0 : Z →L[ℝ] Z))).congr ?_
    have h1 : ∀ᶠ w : E in 𝓝 v, ‖w‖ < 1 / 2 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [hv])
    filter_upwards [h1] with w hw using (cutoffClutching_eq_zero α hw.le).symm
  · refine ContinuousOn.continuousAt (s := {v | v ≠ 0}) ?_ (isOpen_ne.mem_nhds hv)
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine Continuous.congr (f := fun w : {v : E // v ≠ 0} ↦
      cutoff (w : E) • (α w : Z →L[ℝ] Z)) ?_ fun w ↦ (cutoffClutching_apply α w.2).symm
    exact (continuous_cutoff.comp continuous_subtype_val).smul
      (Units.continuous_val.comp α.continuous)

/-- The frame `z ↦ ((1 - c) z, c α(v) z)`. -/
def clutchingFrame (v : E) : Z →L[ℝ] WithLp 2 (Z × Z) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ Z Z).symm.toContinuousLinearMap ∘L
    ((1 - cutoff v) • ContinuousLinearMap.id ℝ Z).prod (cutoffClutching α v)

theorem clutchingFrame_apply (v : E) (z : Z) :
    clutchingFrame α v z = WithLp.toLp 2 ((1 - cutoff v) • z, cutoffClutching α v z) := rfl

theorem continuous_clutchingFrame : Continuous (clutchingFrame α) := by
  have h1 : Continuous fun v : E ↦ (1 - cutoff v) • ContinuousLinearMap.id ℝ Z :=
    (continuous_const.sub continuous_cutoff).smul continuous_const
  have h2 : ∀ v, clutchingFrame α v =
      (WithLp.prodContinuousLinearEquiv 2 ℝ Z Z).symm.toContinuousLinearMap ∘L
        (.inl ℝ Z Z ∘L ((1 - cutoff v) • ContinuousLinearMap.id ℝ Z) +
          .inr ℝ Z Z ∘L cutoffClutching α v) := fun v ↦ by
    refine congrArg _ (ContinuousLinearMap.ext fun z ↦ Prod.ext ?_ ?_) <;> simp
  rw [funext h2]
  exact continuous_const.clm_comp ((continuous_const.clm_comp h1).add
    (continuous_const.clm_comp (continuous_cutoffClutching α)))

theorem injective_clutchingFrame (v : E) : Injective (clutchingFrame α v) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  rw [clutchingFrame_apply] at hz
  have h1 : (1 - cutoff v) • z = 0 := congrArg (fun p : WithLp 2 (Z × Z) ↦ p.fst) hz
  have h2 : cutoffClutching α v z = 0 := congrArg (fun p : WithLp 2 (Z × Z) ↦ p.snd) hz
  by_cases hv : ‖v‖ ≤ 1 / 2
  · rwa [cutoff_eq_zero hv, sub_zero, one_smul] at h1
  · have hv₀ : v ≠ 0 := by rintro rfl; exact hv (by simp)
    rcases smul_eq_zero.1 h1 with h | h
    · rw [cutoffClutching_apply α hv₀, ← sub_eq_zero.1 h, one_smul] at h2
      exact (injective_iff_map_eq_zero _).1
        (ContinuousLinearEquiv.ofUnit (α ⟨v, hv₀⟩)).injective z h2
    · exact h

/-- For `‖v‖ ≥ 1` the image of the frame is `0 ⊕ Z`. -/
theorem exists_clutchingFrame_eq_iff {v : E} (hv : 1 ≤ ‖v‖) (w : WithLp 2 (Z × Z)) :
    (∃ z, clutchingFrame α v z = w) ↔ w.fst = 0 := by
  have hv₀ : v ≠ 0 := by rintro rfl; simp at hv; linarith
  constructor
  · rintro ⟨z, rfl⟩
    change (1 - cutoff v) • z = 0
    rw [cutoff_eq_one hv, sub_self, zero_smul]
  · intro h
    refine ⟨(ContinuousLinearEquiv.ofUnit (α ⟨v, hv₀⟩)).symm w.snd, ?_⟩
    rw [clutchingFrame_apply, cutoff_eq_one hv, cutoffClutching_apply α hv₀, cutoff_eq_one hv,
      one_smul, sub_self, zero_smul]
    refine (WithLp.equiv 2 (Z × Z)).injective (Prod.ext h.symm ?_)
    exact (ContinuousLinearEquiv.ofUnit (α ⟨v, hv₀⟩)).apply_symm_apply w.snd

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]

/-- **The bundle over the one-point compactification of `E` with clutching map** `α`. -/
theorem exists_clutchingBundle : ∃ R : ProjectionBundle (OnePoint E) (WithLp 2 (Z × Z)),
    (∀ (v : E) w, w ∈ R.fiber v ↔ ∃ z, clutchingFrame α v z = w) ∧
      ∀ w, w ∈ R.fiber ∞ ↔ w.fst = 0 := by
  let U : OnePoint E → Submodule ℝ (WithLp 2 (Z × Z)) := fun x ↦
    x.elim (LinearMap.ker (WithLp.fstL 2 ℝ Z Z).toLinearMap)
      fun v ↦ LinearMap.range (clutchingFrame α v).toLinearMap
  have hU : ∀ w, w ∈ U ∞ ↔ w.fst = 0 := fun w ↦ Iff.rfl
  let j : Z →L[ℝ] WithLp 2 (Z × Z) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Z Z).symm.toContinuousLinearMap ∘L .inr ℝ Z Z
  have hj : Injective j := fun a b h ↦ congrArg (fun p : WithLp 2 (Z × Z) ↦ p.snd) h
  have hj' : ∀ w, w.fst = 0 ↔ ∃ z, j z = w := fun w ↦
    ⟨fun h ↦ ⟨w.snd, (WithLp.equiv 2 (Z × Z)).injective (Prod.ext h.symm rfl)⟩, by
      rintro ⟨z, rfl⟩; rfl⟩
  obtain ⟨R, hR⟩ := exists_projectionBundle_of_frames (W := Z) U fun x₀ ↦ by
    induction x₀ using OnePoint.rec with
    | infty =>
      refine ⟨fun _ ↦ j, continuousAt_const, ?_⟩
      have h1 : ∀ᶠ x : OnePoint E in 𝓝 ∞, x ∉ ((↑) : E → OnePoint E) '' closedBall 0 1 :=
        (OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_closedBall,
          isCompact_closedBall _ _⟩).mem_nhds (by simp)
      filter_upwards [h1] with x hx
      refine ⟨hj, fun w ↦ ?_⟩
      induction x using OnePoint.rec with
      | infty => exact (hU w).trans (hj' w)
      | coe v =>
        have hv : 1 ≤ ‖v‖ := by
          by_contra h
          exact hx ⟨v, mem_closedBall_zero_iff.2 (not_le.1 h).le, rfl⟩
        exact (exists_clutchingFrame_eq_iff α hv w).trans (hj' w)
    | coe v =>
      refine ⟨fun x ↦ x.elim j (clutchingFrame α), ?_, ?_⟩
      · exact OnePoint.continuousAt_coe.2 (continuous_clutchingFrame α).continuousAt
      · filter_upwards [OnePoint.isOpen_range_coe.mem_nhds ⟨v, rfl⟩]
        rintro _ ⟨v, rfl⟩
        exact ⟨injective_clutchingFrame α v, fun w ↦ Iff.rfl⟩
  exact ⟨R, fun v w ↦ by rw [hR]; rfl, fun w ↦ by rw [hR]; exact hU w⟩

end Clutching

end TopComb
