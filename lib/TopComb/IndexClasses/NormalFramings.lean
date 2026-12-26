module

public import TopComb.IndexClasses.ProjectiveTubes
public import TopComb.KTheory.FixedPointRepresentationExamples.StableFramings

@[expose] public section

/-!
# Framings from trivializations of a normal bundle

An immersed manifold `j : M → X` in a normed space has a stable framing if the images of a
continuous family of operators `Aₓ` with `Aₓ ∘ dj = 0` are trivialized by a continuous family of
isomorphisms (`TopComb.IndexClasses.hasFraming_of_family`). Maps that are near to a map into a
projective space can be pushed into the projective space (`TopComb.IndexClasses.exists_near`).
-/

noncomputable section

open Set Function Topology Module Filter Manifold
open TopComb.FramedManifolds TopComb.BaseBordism TopComb.Geometry

open scoped ContDiff Manifold

namespace TopComb.IndexClasses

/-- **A continuous family of right inverses**, up to isomorphisms of the ranges. -/
theorem exists_transpose (X E : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ τ : (X →L[ℝ] E) → (E →L[ℝ] X), Continuous τ ∧
      ∀ (A : X →L[ℝ] E) (w), w ∈ (A : X →ₗ[ℝ] E).range → A (τ A w) = 0 → w = 0 := by
  let e : EuclideanSpace ℝ (Fin (finrank ℝ X)) ≃L[ℝ] X := .ofFinrankEq (by simp)
  let f : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := .ofFinrankEq (by simp)
  let B (A : X →L[ℝ] E) := (f : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).comp
    (A.comp (e : EuclideanSpace ℝ (Fin (finrank ℝ X)) →L[ℝ] X))
  refine ⟨fun A ↦
    (e : EuclideanSpace ℝ (Fin (finrank ℝ X)) →L[ℝ] X).comp
      ((ContinuousLinearMap.adjoint (B A)).comp (f : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))),
    ?_, ?_⟩
  · have : Continuous B := by fun_prop
    have h : Continuous fun A ↦ ContinuousLinearMap.adjoint (B A) :=
      ContinuousLinearMap.adjoint.continuous.comp this
    fun_prop
  · rintro A _ ⟨x, rfl⟩ h
    have h₁ : B A (ContinuousLinearMap.adjoint (B A) (f (A x))) = 0 :=
      (congrArg f h).trans (map_zero f)
    have h₂ : ContinuousLinearMap.adjoint (B A) (f (A x)) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ), ContinuousLinearMap.adjoint_inner_left, h₁,
        inner_zero_right]
    have h₃ : B A (e.symm x) = f (A x) := by
      change f (A (e (e.symm x))) = _
      rw [e.apply_symm_apply]
    have h₄ : f (A x) = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      nth_rw 2 [← h₃]
      rw [← ContinuousLinearMap.adjoint_inner_left, h₂, inner_zero_left]
    exact f.map_eq_zero_iff.1 h₄

section Framing

variable {X E F H M V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Framings from trivialized normal bundles.** Let `j : M → X` be an immersion, `Aₓ : X → E` a
continuous family of operators that vanish on the tangent spaces, and `Φₓ : V → E` a continuous
family of injective operators whose images are in the images of the `Aₓ`. If
`dim M + dim V = dim X`, then `TM ⊕ V` is trivial. -/
theorem hasFraming_of_family {j : M → X} (hj : ContMDiff I 𝓘(ℝ, X) ∞ j)
    (hi : ∀ a, Injective (mfderiv I 𝓘(ℝ, X) j a)) {A : M → X →L[ℝ] E} (hA : Continuous A)
    (hA₀ : ∀ a (v : TangentSpace I a), A a (mfderiv I 𝓘(ℝ, X) j a v) = 0) {Φ : M → V →L[ℝ] E}
    (hΦ : Continuous Φ) (hΦi : ∀ a, Injective (Φ a))
    (hΦA : ∀ a v, Φ a v ∈ (A a : X →ₗ[ℝ] E).range)
    (hd : finrank ℝ F + finrank ℝ V = finrank ℝ X) : HasFraming I M V X := by
  obtain ⟨τ, hτ, hτ'⟩ := exists_transpose X E
  let D (a : M) : TangentSpace I a →L[ℝ] X := mfderiv I 𝓘(ℝ, X) j a
  let θ (a : M) : TangentSpace I a × V →ₗ[ℝ] X :=
    LinearMap.coprod (D a).toLinearMap ((τ (A a)).comp (Φ a)).toLinearMap
  have hθ (a) (z : TangentSpace I a × V) :
      θ a z = D a z.1 + τ (A a) (Φ a z.2) := rfl
  have hinj (a) : Injective (θ a) := (injective_iff_map_eq_zero _).2 fun z hz ↦ by
    rw [hθ] at hz
    have h₁ : A a (τ (A a) (Φ a z.2)) = 0 := by
      have := congrArg (A a) hz
      rwa [map_add, show A a (D a z.1) = 0 from hA₀ a z.1, zero_add, map_zero] at this
    have h₂ : z.2 = 0 := hΦi a ((hτ' _ _ (hΦA a z.2) h₁).trans (map_zero _).symm)
    rw [h₂, map_zero, map_zero, add_zero] at hz
    exact Prod.ext (hi a (hz.trans (map_zero _).symm)) h₂
  refine ⟨θ, fun a ↦ ⟨hinj a, ?_⟩, ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace I a) := inferInstanceAs (FiniteDimensional ℝ F)
    have h : finrank ℝ (TangentSpace I a × V) = finrank ℝ X := by
      rw [finrank_prod, ← hd]
      rfl
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 (hinj a)
  · have h₁ : Continuous fun q : TangentBundle I M ↦ D q.1 q.2 :=
      (contMDiff_snd_tangentBundle_modelSpace X 𝓘(ℝ, X) (n := 0)).continuous.comp
        (hj.continuous_tangentMap (by simp))
    have h₂ : Continuous fun q : TangentBundle I M ↦ q.1 := FiberBundle.continuous_proj F _
    exact (h₁.comp continuous_fst).add (((hτ.comp (hA.comp (h₂.comp continuous_fst))).clm_apply
      ((hΦ.comp (h₂.comp continuous_fst)).clm_apply continuous_snd)))

end Framing

/-- **Points near a projective space.** For a neighbourhood with a retraction onto the space of
lines and a continuous function `f` on the space of lines there is a `δ > 0` such that the
retraction is defined on the `δ`-neighbourhood, and changes the values of `f` by less than `ε`. -/
theorem exists_near {m : ℕ} {O : Set (Op m)} {r : Op m → Op m} {g : C(O, ComplexLines m)}
    (H : IsSmoothRetraction O r (lineProj m) g) {Y : Type} [PseudoMetricSpace Y]
    (f : C(ComplexLines m, Y)) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ L A, dist A (lineProj m L) < δ →
      ∃ h : A ∈ O, dist (f (g ⟨A, h⟩)) (f L) < ε := by
  have h₀ (L : ComplexLines m) : ∀ᶠ z : Op m × ComplexLines m in 𝓝 (0, L),
      ∃ h : lineProj m z.2 + z.1 ∈ O, dist (f (g ⟨lineProj m z.2 + z.1, h⟩)) (f z.2) < ε := by
    let φ : C(Op m × ComplexLines m, Op m) := ⟨fun z ↦ lineProj m z.2 + z.1, by fun_prop⟩
    have h₁ : IsOpen (φ ⁻¹' O) := H.isOpen.preimage φ.continuous
    have h₂ : Continuous fun z : φ ⁻¹' O ↦ dist (f (g ⟨φ z.1, z.2⟩)) (f z.1.2) := by fun_prop
    have h₃ : φ (0, L) = lineProj m L := add_zero _
    have h₄ : (0, L) ∈ φ ⁻¹' O := by
      rw [mem_preimage, h₃]
      exact H.mem L
    have h₅ : dist (f (g ⟨φ (0, L), h₄⟩)) (f L) < ε := by
      have : g ⟨φ (0, L), h₄⟩ = L := by simp only [h₃, H.map_eq]
      rw [this, dist_self]
      exact hε
    have h₆ := h₁.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_Iio.preimage h₂ : IsOpen
      ((fun z : φ ⁻¹' O ↦ dist (f (g ⟨φ z.1, z.2⟩)) (f z.1.2)) ⁻¹' Iio ε))
    filter_upwards [h₆.mem_nhds ⟨⟨(0, L), h₄⟩, h₅, rfl⟩]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.2, hz⟩
  have h₁ := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : Op m))
    (P := fun A L ↦ ∃ h : lineProj m L + A ∈ O,
      dist (f (g ⟨lineProj m L + A, h⟩)) (f L) < ε) fun L _ ↦ h₀ L
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h₁
  refine ⟨δ, hδ, fun L A hA ↦ ?_⟩
  have := h (y := A - lineProj m L) (by rwa [dist_zero_right, ← dist_eq_norm]) L (mem_univ L)
  simpa only [add_sub_cancel] using this

end TopComb.IndexClasses
