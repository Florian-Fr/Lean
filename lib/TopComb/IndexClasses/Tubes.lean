module

public import TopComb.IndexClasses.EulerClasses

@[expose] public section

/-!
# Tubes

Let `r : O → Y` be a smooth retraction of an open set `O` of a vector space onto a compact set `Y`.
The operators `1 - Dr(y)`, `y ∈ Y`, are projections, their ranges form the normal bundle of `Y`, and
`x ↦ (1 - Dr(r x))(x - r x)` is a section near `Y` that is transverse to zero and has the zero set
`Y` (`TopComb.IndexClasses.IsSmoothRetraction.exists_isTransverseZeroSet`). So a space `K`
with an embedding onto `Y` is the zero set of a cycle of its normal bundle.
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism
open scoped ContDiff

namespace TopComb.IndexClasses

variable {X K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace K] {O : Set X}
  {r : X → X} {φ : C(K, X)} {g : C(O, K)}

/-- A **smooth retraction** `r` of the open set `O` onto the image of `φ`, with the map `g` to
`K`. -/
structure IsSmoothRetraction (O : Set X) (r : X → X) (φ : C(K, X)) (g : C(O, K)) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ r O
  mem : ∀ y, φ y ∈ O
  apply_eq : ∀ x : O, φ (g x) = r x
  map_eq : ∀ y, g ⟨φ y, mem y⟩ = y

namespace IsSmoothRetraction

variable (H : IsSmoothRetraction O r φ g)
include H

theorem retr_mem {x : X} (hx : x ∈ O) : r x ∈ O := H.apply_eq ⟨x, hx⟩ ▸ H.mem _

theorem retr_coe (y : K) : r (φ y) = φ y := by
  rw [← H.apply_eq ⟨φ y, H.mem y⟩, H.map_eq]

theorem retr_retr {x : X} (hx : x ∈ O) : r (r x) = r x := by
  rw [← H.apply_eq ⟨x, hx⟩, H.retr_coe]

theorem contDiffAt {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ r x :=
  H.contDiffOn.contDiffAt (H.isOpen.mem_nhds hx)

theorem fderiv_fderiv (y : K) (v : X) :
    fderiv ℝ r (φ y) (fderiv ℝ r (φ y) v) = fderiv ℝ r (φ y) v := by
  have h := ((H.contDiffAt (H.mem y)).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt (r ∘ r) ((fderiv ℝ r (φ y)).comp (fderiv ℝ r (φ y))) (φ y) :=
    HasFDerivAt.comp _ (by rwa [H.retr_coe]) h
  have h₂ : HasFDerivAt (r ∘ r) (fderiv ℝ r (φ y)) (φ y) :=
    h.congr_of_eventuallyEq (by
      filter_upwards [H.isOpen.mem_nhds (H.mem y)] with x hx using H.retr_retr hx)
  exact congrArg (fun T : X →L[ℝ] X ↦ T v) (h₁.unique h₂)

/-- The derivative of the retraction along the retraction is smooth. -/
theorem contDiffAt_fderiv {x : X} (hx : x ∈ O) : ContDiffAt ℝ ∞ (fun x ↦ fderiv ℝ r (r x)) x :=
  ((H.contDiffAt (H.retr_mem hx)).fderiv_right (m := ∞) (by simp)).comp x (H.contDiffAt hx)

omit H in
variable (r φ) in
/-- The projections to the normal spaces. -/
def normalOp (y : K) : X →L[ℝ] X := 1 - fderiv ℝ r (φ y)

theorem isIdempotentElem_normalOp (y : K) : IsIdempotentElem (normalOp r φ y) := by
  have h : IsIdempotentElem (fderiv ℝ r (φ y)) := ContinuousLinearMap.ext (H.fderiv_fderiv y)
  exact h.one_sub

theorem continuous_normalOp : Continuous (normalOp r φ) := by
  refine continuous_const.sub (continuous_iff_continuousAt.2 fun y ↦ ?_)
  have h : ContinuousAt (fderiv ℝ r) (φ y) :=
    ((H.contDiffAt (H.mem y)).fderiv_right (m := ∞) (by simp)).continuousAt
  exact h.comp φ.continuous.continuousAt

omit H in
/-- The section. -/
def tubeSec (r : X → X) (x : X) : X := (1 - fderiv ℝ r (r x)) (x - r x)

theorem eventually_norm_le (y : K) : ∀ᶠ x in 𝓝 (φ y),
    x ∈ O ∧ ‖fderiv ℝ r (r x) (x - r x)‖ ≤ 1 / 2 * ‖x - r x‖ := by
  have hy := H.mem y
  have h₁ : HasStrictFDerivAt r (fderiv ℝ r (φ y)) (φ y) :=
    (H.contDiffAt hy).hasStrictFDerivAt
      ((H.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt (by simp)
  have h₂ : Tendsto (fun x ↦ (x, r x)) (𝓝 (φ y)) (𝓝 (φ y, φ y)) := by
    have h := (H.contDiffAt hy).continuousAt.tendsto
    rw [H.retr_coe] at h
    exact tendsto_id.prodMk_nhds h
  have h₃ := h₂.eventually (h₁.isLittleO.def (c := 1 / 4) (by norm_num))
  have h₄ := (H.contDiffAt_fderiv hy).continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [H.isOpen.mem_nhds hy, h₃, h₄] with x hx h₅ h₆
  refine ⟨hx, ?_⟩
  rw [H.retr_retr hx, sub_self, zero_sub, norm_neg] at h₅
  rw [H.retr_coe, dist_eq_norm] at h₆
  have h₇ := (fderiv ℝ r (r x) - fderiv ℝ r (φ y)).le_of_opNorm_le h₆.le (x - r x)
  have h₈ := norm_le_norm_add_norm_sub' (fderiv ℝ r (r x) (x - r x)) (fderiv ℝ r (φ y) (x - r x))
  rw [sub_apply] at h₇
  linarith

/-- The derivative of the section at a zero. -/
theorem normalOp_fderiv_tubeSec (y : K) (z : X) :
    normalOp r φ y (fderiv ℝ (tubeSec r) (φ y) z) = normalOp r φ y z := by
  have h₁ := (((contDiffAt_const (c := (1 : X →L[ℝ] X))).sub
    (H.contDiffAt_fderiv (H.mem y))).differentiableAt (by simp)).hasFDerivAt
  have h₂ := (hasFDerivAt_id (φ y)).sub
    ((H.contDiffAt (H.mem y)).differentiableAt (by simp)).hasFDerivAt
  have h₃ : HasFDerivAt (tubeSec r) _ (φ y) := h₁.clm_apply h₂
  have h₄ (v : X) : normalOp r φ y (normalOp r φ y v) = normalOp r φ y v :=
    congrArg (fun T : X →L[ℝ] X ↦ T v) (H.isIdempotentElem_normalOp y)
  rw [h₃.fderiv, H.retr_coe]
  simp only [sub_self]
  refine Eq.trans ?_ ((h₄ (normalOp r φ y z)).trans (h₄ z))
  simp [normalOp]

/-- **The section of the normal bundle** near the image of `φ`. -/
theorem exists_isTransverseZeroSet [CompactSpace K] (P : C(K, X →L[ℝ] X))
    (hP : ∀ y, P y = normalOp r φ y) : ∃ (O' : Set X) (hO : O' ⊆ O),
      (∀ y, φ y ∈ O') ∧ IsTransverseZeroSet P O' (g.comp (inclusionMap hO))
        (fun x ↦ 1 - fderiv ℝ r (r x)) (tubeSec r) (range φ) := by
  let G : Set X := {x | x ∈ O ∧ ‖fderiv ℝ r (r x) (x - r x)‖ ≤ 1 / 2 * ‖x - r x‖}
  have hG : interior G ⊆ O := fun x hx ↦ (interior_subset hx).1
  have hφ (y) : φ y ∈ interior G := mem_interior_iff_mem_nhds.2 (H.eventually_norm_le y)
  have hQ (x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (fun x ↦ 1 - fderiv ℝ r (r x)) x :=
    contDiffAt_const.sub (H.contDiffAt_fderiv hx)
  have hS (x) (hx : x ∈ O) : ContDiffAt ℝ ∞ (tubeSec r) x :=
    (hQ x hx).clm_apply (contDiffAt_id.sub (H.contDiffAt hx))
  have hzero (y) : tubeSec r (φ y) = 0 := by
    rw [tubeSec, H.retr_coe, sub_self, map_zero]
  have hmem (x) (hx : x ∈ interior G) (h₀ : tubeSec r x = 0) : x ∈ range φ := by
    obtain ⟨hxO, h₁⟩ := interior_subset hx
    have h₂ : x - r x = fderiv ℝ r (r x) (x - r x) := sub_eq_zero.1 h₀
    rw [← h₂] at h₁
    have h₃ : ‖x - r x‖ = 0 := by linarith [norm_nonneg (x - r x)]
    exact ⟨g ⟨x, hxO⟩, (H.apply_eq _).trans (sub_eq_zero.1 (norm_eq_zero.1 h₃)).symm⟩
  refine ⟨interior G, hG, hφ,
    { isOpen := isOpen_interior
      contDiffOn_proj := fun x hx ↦ (hQ x (hG hx)).contDiffWithinAt
      proj_eq := fun p ↦ ?_
      contDiffOn := fun x hx ↦ (hS x (hG hx)).contDiffWithinAt
      apply_eq := fun x hx ↦ ?_
      transverse := fun x hx h₀ z ↦ ?_
      mem_iff := fun x ↦ ⟨?_, fun h ↦ ?_⟩
      isCompact := isCompact_range φ.continuous }⟩
  · rw [hP, normalOp]
    exact congrArg (fun z ↦ 1 - fderiv ℝ r z) (H.apply_eq ⟨p, hG p.2⟩).symm
  · have h := H.isIdempotentElem_normalOp (g ⟨x, hG hx⟩)
    rw [normalOp, H.apply_eq] at h
    exact congrArg (fun T : X →L[ℝ] X ↦ T (x - r x)) h
  · obtain ⟨y, rfl⟩ := hmem x hx h₀
    refine ⟨z, ?_⟩
    rw [H.retr_coe]
    exact H.normalOp_fderiv_tubeSec y z
  · rintro ⟨y, rfl⟩
    exact ⟨hφ y, hzero y⟩
  · exact hmem x h.1 h.2

end IsSmoothRetraction

end TopComb.IndexClasses
