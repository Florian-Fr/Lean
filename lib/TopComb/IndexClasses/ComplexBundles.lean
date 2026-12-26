module

public import TauCeti.LinearAlgebra.Complex.Determinant
public import TopComb.IndexClasses.StableClasses
public import TopComb.InvolutionInvariant.FrameClasses

@[expose] public section

/-!
# Complex bundles

A family of projections with an orientation by positive frames has a Thom class that restricts to
unit classes (`TopComb.IndexClasses.OrBundle.ofFrames`). In particular a family of complex linear
projections of constant positive rank is a normalized bundle
(`TopComb.IndexClasses.OrBundle.ofComplex`).
-/

noncomputable section

open Set Function Topology Module Filter
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.InvolutionInvariant

namespace TopComb.IndexClasses

variable {K : Type} [TopologicalSpace K]

section Frames

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {P : C(K, E →L[ℝ] E)}
  {Pos : K → Set (F →L[ℝ] E)}

/-- The Thom class of a family of projections with positive frames. -/
theorem exists_unit_of_frames (hP : ∀ x, IsIdempotentElem (P x)) (H : IsFrameOrientation P Pos)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = finrank ℝ F) {k r : ℕ} (hk : 2 * (k + 1) = r)
    (hF : finrank ℝ F = r) :
    ∃ Θ : PairH ℝ (Tot P) {z | z.vec ≠ 0} r, ∀ x, IsUnitClass (fibreClass hP Θ x) := by
  subst hF
  obtain ⟨u, hu⟩ := exists_isUnitClass (V := F) hk rfl
  obtain ⟨Θ, hΘ⟩ := H.exists_class hP hr u
  refine ⟨Θ, fun x ↦ ?_⟩
  obtain ⟨κ, hκ⟩ := H.nonempty x
  have h₁ : linPull (H.equiv hr hκ) _ (fibreClass hP Θ x) = u :=
    (pairPull_pairPull _ _ _ _ _ _).trans (hΘ x κ hκ)
  have h₂ := hu.linPull (H.equiv hr hκ).symm
  rwa [← h₁, linPull_symm_linPull] at h₂

/-- **The normalized bundle** given by a family of projections with positive frames. -/
def OrBundle.ofFrames (P : C(K, E →L[ℝ] E)) (hP : ∀ x, IsIdempotentElem (P x))
    (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C) (H : IsFrameOrientation P Pos)
    (hr : ∀ x, finrank ℝ (P x : E →ₗ[ℝ] E).range = finrank ℝ F) {k : ℕ}
    (hF : 2 * (k + 1) = finrank ℝ F) : OrBundle K where
  E := E
  P := P
  idem := hP
  exists_bound := hb
  rk := 2 * (k + 1)
  Θ := (exists_unit_of_frames hP H hr rfl hF.symm).choose
  unit := (exists_unit_of_frames hP H hr rfl hF.symm).choose_spec

end Frames

section Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The family of real operators given by a family of complex operators. -/
def realFam (P : C(K, E →L[ℂ] E)) : C(K, E →L[ℝ] E) :=
  ⟨fun x ↦ (P x).restrictScalars ℝ,
    (ContinuousLinearMap.continuous_restrictScalars ℝ).comp P.continuous⟩

/-- The complex linear frames. -/
def complexFrames (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (P : C(K, E →L[ℂ] E))
    (x : K) : Set (F →L[ℝ] E) :=
  {κ | ∃ κ' : F →L[ℂ] E, κ'.restrictScalars ℝ = κ ∧ Injective κ' ∧ ∀ v, P x (κ' v) = κ' v}

variable [FiniteDimensional ℂ E]

theorem isFrameOrientation_complexFrames {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {P : C(K, E →L[ℂ] E)} (hP : ∀ x, IsIdempotentElem (P x))
    (hr : ∀ x, finrank ℂ (P x : E →ₗ[ℂ] E).range = finrank ℂ F) :
    IsFrameOrientation (realFam P) (complexFrames F P) where
  nonempty x := by
    let e : F ≃L[ℂ] (P x : E →ₗ[ℂ] E).range := ContinuousLinearEquiv.ofFinrankEq (hr x).symm
    refine ⟨_, (Submodule.subtypeL _).comp (e : F →L[ℂ] (P x : E →ₗ[ℂ] E).range), rfl,
      fun v w h ↦ e.injective (Subtype.ext h), fun v ↦ ?_⟩
    obtain ⟨w, hw⟩ := (e v).2
    change P x (e v : E) = (e v : E)
    rw [← hw]
    exact congrArg (fun φ : E →L[ℂ] E ↦ φ w) (hP x)
  apply_eq := by
    rintro x _ ⟨κ, rfl, -, h⟩ v
    exact h v
  injective := by
    rintro x _ ⟨κ, rfl, h, -⟩
    exact h
  det_pos := by
    rintro x _ ⟨κ, rfl, h, h'⟩ _ ⟨κ₁, rfl, h₁, h₁'⟩ L hL
    have hL' (v) : κ₁ v = κ (L v) := congrArg (fun φ : F →L[ℝ] E ↦ φ v) hL
    let L' : F →ₗ[ℂ] F :=
      { toFun := L
        map_add' := map_add L
        map_smul' := fun c v ↦ h (by rw [← hL', RingHom.id_apply, map_smul, map_smul, hL']) }
    have hi : Injective L' := fun v w hvw ↦ h₁ (by rw [hL', hL']; exact congrArg κ hvw)
    exact LinearMap.det_restrictScalars_pos (f := L')
      (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo L' hi)).ne_zero
  eventually := by
    rintro x₀ _ ⟨κ, rfl, h, h'⟩ U hU
    let g (x : K) : F →L[ℂ] E := (P x).comp κ
    have hg : Continuous g := by fun_prop
    have hg₀ : g x₀ = κ := ContinuousLinearMap.ext h'
    have h₁ : ∀ᶠ x in 𝓝 x₀, Injective (g x) :=
      hg.continuousAt.eventually_mem ((ContinuousLinearMap.isOpen_injective).mem_nhds
        (hg₀.symm ▸ h))
    have h₂ : ∀ᶠ x in 𝓝 x₀, (g x).restrictScalars ℝ ∈ U :=
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp hg).continuousAt.eventually_mem
        (by rw [comp_apply, hg₀]; exact hU)
    filter_upwards [h₁, h₂] with x h₃ h₄
    exact ⟨_, ⟨g x, rfl, h₃, fun v ↦ congrArg (fun φ : E →L[ℂ] E ↦ φ (κ v)) (hP x)⟩, h₄⟩

/-- **The normalized bundle of a family of complex projections** of constant positive rank. -/
def OrBundle.ofComplex (P : C(K, E →L[ℂ] E)) (hP : ∀ x, IsIdempotentElem (P x))
    (hb : ∃ C : ℝ, ∀ x, ‖P x‖ ≤ C) {k : ℕ}
    (hr : ∀ x, finrank ℂ (P x : E →ₗ[ℂ] E).range = k + 1) : OrBundle K :=
  have hF : finrank ℂ (EuclideanSpace ℂ (Fin (k + 1))) = k + 1 := finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  .ofFrames (F := EuclideanSpace ℂ (Fin (k + 1))) (k := k) (realFam P)
    (fun x ↦ ContinuousLinearMap.ext fun v ↦ congrArg (fun φ : E →L[ℂ] E ↦ φ v) (hP x)) hb
    (isFrameOrientation_complexFrames hP fun x ↦ (hr x).trans hF.symm)
    (fun x ↦ by
      rw [finrank_real_of_complex, hF, ← hr x, ← finrank_real_of_complex]
      rfl)
    (by rw [finrank_real_of_complex, hF])

end Complex

end TopComb.IndexClasses
