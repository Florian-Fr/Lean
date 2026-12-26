module

public import TopComb.InvolutionInvariant.SectionDerivatives
public import TopComb.InvolutionInvariant.InducedOrientations

@[expose] public section

/-!
# The section of a normal field and normal coordinates

Near a zero `y` the section of `ν ⊕ ν ⊕ η` given by a normal field, in a frame `(k, k, l)` of the
fibre, and the map `(c ∘ r, q)`, for normal coordinates `c` at `y` and the coordinate `q` in the
normal space of the embedding, have the same derivative at `θ(y)`. So near `θ(y)` no map of the
segment between them has further zeros
(`TopComb.InvolutionInvariant.eventually_segment_section`).
-/

noncomputable section

open Set Topology Filter Function TauCeti Module Manifold ContDiff
open TopComb.NormalFieldCuts TopComb.OddFunctionTubes

namespace TopComb.InvolutionInvariant

variable {E X V F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {T : X → X} {σ : V →L[ℝ] V} {θ : X → V} {O : Set V} {r : V → X}
  {η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {Y : Set X} {q : ℕ} {y : Y}

/-- **The section in the frame** `(k, k, l)`: `p` and `s` are left inverses of `k` and `l`. -/
def frameSection (σ : V →L[ℝ] V) (θ : X → V) (r : V → X) (η : ∀ x : X, TangentSpace 𝓘(ℝ, E) x)
    {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] (p : V →L[ℝ] R) (s : V →L[ℝ] F) (v : V) :
    (R × R) × F :=
  ((p (normalSection 𝓘(ℝ, E) σ θ r η v).1, p (normalSection 𝓘(ℝ, E) σ θ r η v).2.1),
    s (normalSection 𝓘(ℝ, E) σ θ r η v).2.2)

/-- **The normal coordinates** at `y`, composed with the retraction, and the normal coordinate of
the embedding. -/
def tubeCoord (θ : X → V) (r : V → X) (D : NormalCoordinates 𝓘(ℝ, E) T η q y) (s : V →L[ℝ] F)
    (v : V) : (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F :=
  (D.coord (r v), s (v - θ (r v)))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- The derivative of the map `(c ∘ r, q)`. -/
theorem hasFDerivAt_tubeCoord (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (D : NormalCoordinates 𝓘(ℝ, E) T η q y) (s : V →L[ℝ] F) :
    ContDiffAt ℝ 1 (tubeCoord θ r D s) (θ y) ∧ ∀ a, fderiv ℝ (tubeCoord θ r D s) (θ y) a =
      (mvfderiv 𝓘(ℝ, E) D.coord y (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) r (θ y) a : E),
        s (a - fderiv ℝ (θ ∘ r) (θ y) a)) := by
  have hrx := hr.retr_apply y.1
  have hr₁ : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) 1 r (θ y) :=
    (hr.contMDiffAt (hr.apply_mem _)).of_le (by simp)
  have h₁ : ContDiffAt ℝ 1 (fun v ↦ D.coord (r v)) (θ y) :=
    contMDiffAt_iff_contDiffAt.1 (D.contMDiffAt.comp_of_eq hr₁ hrx)
  have h₂ : ContDiffAt ℝ 1 (fun v ↦ s (v - θ (r v))) (θ y) :=
    s.contDiff.contDiffAt.comp _ (contDiffAt_id.sub
      ((hr.contDiffAt_retr hθ (hr.apply_mem _)).of_le (by simp)))
  refine ⟨h₁.prodMk h₂, fun a ↦ ?_⟩
  have h₃ : HasFDerivAt (tubeCoord θ r D s) _ (θ y) :=
    (h₁.differentiableAt one_ne_zero).hasFDerivAt.prodMk
      (h₂.differentiableAt one_ne_zero).hasFDerivAt
  rw [h₃.fderiv]
  refine Prod.ext ?_ ?_
  · have h := mfderiv_comp_apply_of_eq (θ y) (D.contMDiffAt.mdifferentiableAt one_ne_zero)
      (hr₁.mdifferentiableAt one_ne_zero) hrx a
    rw [mfderiv_eq_fderiv] at h
    exact h
  · have h : HasFDerivAt (fun v ↦ s (v - θ (r v))) _ (θ y) :=
      s.hasFDerivAt.comp (θ y) ((hasFDerivAt_id (θ y)).sub ((hr.contDiffAt_retr hθ
        (hr.apply_mem _)).differentiableAt (by simp)).hasFDerivAt)
    exact congrArg (fun L : V →L[ℝ] F ↦ L a) h.fderiv

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- The derivative of the section in a frame is the derivative of the coordinates. -/
theorem hasFDerivAt_frameSection (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T)
    (hη : IsNormalField 𝓘(ℝ, E) T η) (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y)
    (D : NormalCoordinates 𝓘(ℝ, E) T η q y)
    (hS : ContDiffAt ℝ 1 (normalSection 𝓘(ℝ, E) σ θ r η) (θ y))
    {k : EuclideanSpace ℝ (Fin q) →L[ℝ] V} (hk : Injective k) {p : V →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hp : ∀ v, k (p v) = normalProj σ (θ ∘ r) (θ y) v)
    (hkj : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T y v : E) = -v →
      k (D.frame v) = mvfderiv 𝓘(ℝ, E) θ y v) (s : V →L[ℝ] F) :
    ContDiffAt ℝ 1 (frameSection σ θ r η p s) (θ y) ∧
      fderiv ℝ (frameSection σ θ r η p s) (θ y) = fderiv ℝ (tubeCoord θ r D s) (θ y) := by
  let P : V × V × V →L[ℝ] (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin q)) × F :=
    ((p ∘L .fst ℝ V (V × V)).prod (p ∘L .fst ℝ V V ∘L .snd ℝ V (V × V))).prod
      (s ∘L .snd ℝ V V ∘L .snd ℝ V (V × V))
  have h₁ : HasFDerivAt (frameSection σ θ r η p s)
      (P ∘L fderiv ℝ (normalSection 𝓘(ℝ, E) σ θ r η) (θ y)) (θ y) :=
    P.hasFDerivAt.comp (θ y) (hS.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨P.contDiff.contDiffAt.comp _ hS, ?_⟩
  rw [h₁.fderiv]
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [(hasFDerivAt_tubeCoord hr hθ D s).2]
  have hy := hY.subset y.2
  refine Prod.ext ?_ ?_
  · exact fderiv_normalSection_coord hr hθ hθi hθT hσ hsm hη hy hk hp hkj D.deriv_fixed
      D.deriv_normal (hY.mfderiv_fieldDeriv y y.2) a
  · change s (fderiv ℝ (normalSection 𝓘(ℝ, E) σ θ r η) (θ y) a).2.2 = _
    rw [fderiv_normalSection hr hθ hθT hη hy.1]

/-- **Comparison of the section with the normal coordinates**: near `θ(y)` the maps of the segment
have no further zeros. -/
theorem eventually_segment_section (hr : IsOrthogonalRetraction 𝓘(ℝ, E) T σ θ O r)
    (hθ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ θ) (hθi : ∀ x, Injective (mvfderiv 𝓘(ℝ, E) θ x))
    (hθT : ∀ x, θ (T x) = σ (θ x)) (hσ : ∀ v, σ (σ v) = v) (hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T)
    (hη : IsNormalField 𝓘(ℝ, E) T η) (hY : IsRegularZeroSet 𝓘(ℝ, E) T η Y)
    (D : NormalCoordinates 𝓘(ℝ, E) T η q y)
    (hS : ContDiffAt ℝ 1 (normalSection 𝓘(ℝ, E) σ θ r η) (θ y))
    {k : EuclideanSpace ℝ (Fin q) →L[ℝ] V} (hk : Injective k) {p : V →L[ℝ] EuclideanSpace ℝ (Fin q)}
    (hp : ∀ v, k (p v) = normalProj σ (θ ∘ r) (θ y) v)
    (hkj : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T y v : E) = -v →
      k (D.frame v) = mvfderiv 𝓘(ℝ, E) θ y v) {l : F →L[ℝ] V} (hl : Injective l)
    (hl₀ : ∀ f, fderiv ℝ (θ ∘ r) (θ y) (l f) = 0) {s : V →L[ℝ] F}
    (hs : ∀ v, l (s v) = v - fderiv ℝ (θ ∘ r) (θ y) v)
    (hz : ∀ᶠ v in 𝓝 (θ y), frameSection σ θ r η p s v = 0 ↔ v ∈ θ '' Y) :
    ∀ᶠ v in 𝓝 (θ y), ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • frameSection σ θ r η p s v + t • tubeCoord θ r D s v = 0 → v ∈ θ '' Y := by
  obtain ⟨h₁, h₂⟩ := hasFDerivAt_frameSection hr hθ hθi hθT hσ hsm hη hY D hS hk hp hkj s
  obtain ⟨h₃, h₄⟩ := hasFDerivAt_tubeCoord hr hθ D s
  have hsurj : Surjective (fderiv ℝ (frameSection σ θ r η p s) (θ y)) := by
    rintro ⟨c, f⟩
    obtain ⟨u, rfl⟩ := D.surjective_mvfderiv hY.isTransverse (hY.subset y.2) c
    have h₅ : fderiv ℝ (θ ∘ r) (θ y) (mvfderiv 𝓘(ℝ, E) θ y u + l f) = mvfderiv 𝓘(ℝ, E) θ y u := by
      rw [map_add, hl₀, add_zero, hr.fderiv_retr_mvfderiv hθ]
    refine ⟨mvfderiv 𝓘(ℝ, E) θ y u + l f, ?_⟩
    rw [h₂, h₄, h₅, add_sub_cancel_left]
    refine Prod.ext (congrArg (mvfderiv 𝓘(ℝ, E) D.coord y) (hθi y ?_)) (hl ?_)
    · exact (mvfderiv_mfderiv_retr hr hθ _ _).trans h₅
    · rw [hs, hl₀, sub_zero]
  have hcoord : ∀ x ∈ Y, tubeCoord θ r D s (θ x) = 0 ∨ x ∉ D.dom := fun x hx ↦ by
    by_cases hxD : x ∈ D.dom
    · refine Or.inl (Prod.ext ?_ ?_)
      · change D.coord (r (θ x)) = 0
        rw [hr.retr_apply]
        exact (D.coord_eq_zero x hxD).2 hx
      · change s (θ x - θ (r (θ x))) = 0
        rw [hr.retr_apply, sub_self, map_zero]
    · exact Or.inr hxD
  have hrc : ContinuousAt r (θ y) := (hr.contMDiffAt (hr.apply_mem _)).continuousAt
  have hdom : ∀ᶠ v in 𝓝 (θ y), r v ∈ D.dom :=
    hrc (by rw [hr.retr_apply]; exact D.isOpen_dom.mem_nhds D.mem_dom)
  have h₆ := eventually_segment_of_mvfderiv (I := 𝓘(ℝ, V)) (A := .id ℝ _)
    BoundarylessManifold.isInteriorPoint h₁.contMDiffAt h₃.contMDiffAt
    (by
      change 0 < LinearMap.det LinearMap.id
      rw [LinearMap.det_id]
      exact one_pos)
    (by rw [mvfderiv_eq_fderiv, mvfderiv_eq_fderiv, h₂]; rfl)
    (by rwa [mvfderiv_eq_fderiv]) (hz.self_of_nhds.2 ⟨y, y.2, rfl⟩) (by
      filter_upwards [hz, hdom] with v hv hvd h
      obtain ⟨x, hx, rfl⟩ := hv.1 h
      rw [hr.retr_apply] at hvd
      exact (hcoord x hx).resolve_right (not_not.2 hvd))
  filter_upwards [h₆, hz] with v hv hvz t ht h
  exact hvz.1 (hv t ht h)

end TopComb.InvolutionInvariant
