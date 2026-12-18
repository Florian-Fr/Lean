module

public import TauCeti.Analysis.Normed.Operator.Surjective
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

@[expose] public section

/-!
# Regular zero sets of homotopies

A regular level in a real parameter times a finite-dimensional space is a smooth curve when
the spatial dimension equals the target dimension. If each endpoint slice is regular, then
the time interval cuts this curve along two regular levels of its time coordinate.
-/

noncomputable section

open Function Module Set
open scoped ContDiff Manifold

namespace TopComb.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem surjective_fst_on_ker (D : (ℝ × E) →L[ℝ] F)
    (hD : Surjective (fun v : E ↦ D (0, v))) (t : ℝ) :
    ∃ v ∈ D.ker, v.1 = t := by
  obtain ⟨v, hv⟩ := hD (D (t, 0))
  refine ⟨(t, 0) - (0, v), ?_, sub_zero t⟩
  change D ((t, 0) - (0, v)) = 0
  rw [map_sub, show D (0, v) = D (t, 0) from hv, sub_self]

/-- The zeros of `Φ` over `[a, b]` form a smooth one-manifold with boundary, provided `Φ` is smooth
near those zeros, its derivative is onto there, and its spatial derivative is onto at both end
levels. The inclusion is smooth and the manifold boundary is precisely the zeros at the two
ends of the interval. -/
theorem exists_manifold_regularZeroBand (Φ : ℝ × E → F) {a b : ℝ} (hab : a < b)
    (hdim : finrank ℝ E = finrank ℝ F) {U : Set (ℝ × E)} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hreg : ∀ p : ℝ × E, p.1 ∈ Icc a b → Φ p = 0 → p ∈ U ∧ Surjective (fderiv ℝ Φ p))
    (hface : ∀ p : ℝ × E, (p.1 = a ∨ p.1 = b) → Φ p = 0 →
      Surjective (fun v : E ↦ fderiv ℝ Φ p (0, v))) :
    let Z := {p : ℝ × E | p.1 ∈ Icc a b ∧ Φ p = 0}
    ∃ A : ChartedSpace (EuclideanHalfSpace 1) Z,
      letI := A
      IsManifold (𝓡∂ 1) ∞ Z ∧
        ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × E) ∞ (Subtype.val : Z → ℝ × E) ∧
        (𝓡∂ 1).boundary Z = {p : Z | p.1.1 = a ∨ p.1.1 = b} := by
  dsimp only
  let Z := {p : ℝ × E | p.1 ∈ Icc a b ∧ Φ p = 0}
  -- Remove the nonregular points outside the band as well as the nonsmooth locus.
  let R : TopologicalSpace.Opens (ℝ × E) :=
    ⟨U ∩ fderiv ℝ Φ ⁻¹' {D | Surjective D},
      (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
        TauCeti.isOpen_setOf_surjective⟩
  let g : R → F := Φ ∘ Subtype.val
  have hg : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) ∞ g :=
    hΦ.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun x ↦ x.2.1
  have hdg (x : R) (v : TangentSpace 𝓘(ℝ, ℝ × E) x) :
      mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) g x v = fderiv ℝ Φ x.1 v := by
    change mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) (Φ ∘ (Subtype.val : R → ℝ × E)) x v = _
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := R) (f := Φ), mfderiv_eq_fderiv]
    rfl
  have hrg : TauCeti.IsRegularValue 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) g 0 := by
    refine TauCeti.isRegularValue_iff.2 fun x _ ↦ TauCeti.isRegularPoint_iff.2 ?_
    intro y
    obtain ⟨v, hv⟩ := x.2.2 y
    exact ⟨v, (hdg x v).trans hv⟩
  have hdim' : finrank ℝ (ℝ × E) - finrank ℝ F = 1 := by
    rw [finrank_prod, finrank_self, hdim]
    omega
  let N := {x : R // g x = 0}
  let _ : ChartedSpace (Fin 1 → ℝ) N :=
    TauCeti.regularLevelChartedSpace (fun x _ ↦ (hg x).of_le (by simp)) hrg hdim'
  have : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ N :=
    TauCeti.isManifold_regularLevel (by simp) (fun x _ ↦ hg x) hrg hdim'
  let s : N → R := Subtype.val
  have hs : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × E) ∞ s :=
    (TauCeti.isSmoothEmbedding_coe_regularLevel (by simp) (fun x _ ↦ hg x) hrg hdim').contMDiff
  let r : R → ℝ := Prod.fst ∘ Subtype.val
  have hr : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ r :=
    (ContinuousLinearMap.fst ℝ ℝ E).contDiff.contMDiff.comp contMDiff_subtype_val
  have hdr (x : R) (v : TangentSpace 𝓘(ℝ, ℝ × E) x) :
      mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ) r x v = (v : ℝ × E).1 := by
    change mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ) (Prod.fst ∘ (Subtype.val : R → ℝ × E)) x v = _
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := R) (f := Prod.fst), mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (ContinuousLinearMap.fst ℝ ℝ E).fderiv v
  let τ : N → ℝ := r ∘ s
  have hτ : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) ∞ τ := hr.comp hs
  have hτreg {t : ℝ} (ht : t = a ∨ t = b) :
      TauCeti.IsRegularValue 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) τ t := by
    refine TauCeti.isRegularValue_iff.2 fun x hx ↦ TauCeti.isRegularPoint_iff.2 ?_
    intro u
    have hx' : x.1.1.1 = a ∨ x.1.1.1 = b := by
      change x.1.1.1 = t at hx
      rwa [hx]
    obtain ⟨v, hv, hfst⟩ := surjective_fst_on_ker (fderiv ℝ Φ x.1.1)
      (hface x.1.1 hx' x.2) u
    have hrange : (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × E) s x).range =
        (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) g x.1).ker :=
      TauCeti.range_mfderiv_coe_regularLevel (fun y _ ↦ (hg y).of_le (by simp)) hrg hdim' x
    have hv' : v ∈ (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × E) s x).range := by
      rw [hrange]
      change mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, F) g x.1 v = 0
      exact (hdg x.1 v).trans hv
    obtain ⟨w, hw⟩ := hv'
    have hw' : mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ × E) s x w =
        (v : TangentSpace 𝓘(ℝ, ℝ × E) (s x)) := hw
    refine ⟨w, ?_⟩
    change mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ) (r ∘ s) x w = u
    rw [mfderiv_comp x (hr.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, hw']
    exact (hdr (s x) v).trans hfst
  have hdimτ : finrank ℝ (Fin 1 → ℝ) = 0 + 1 := by simp
  have ha := hτreg (Or.inl rfl)
  have hb := hτreg (Or.inr rfl)
  let B := τ ⁻¹' Icc a b
  let _ : ChartedSpace (EuclideanHalfSpace 1) B :=
    TauCeti.scalarRegularBandChartedSpace (hτ.of_le (by simp)) hdimτ ha hb hab
  have : IsManifold (𝓡∂ 1) ∞ B :=
    TauCeti.isManifold_scalarRegularBand hdimτ ha hb (by simp) hτ hab
  let e : Z ≃ₜ B :=
    { toFun p := ⟨⟨⟨p.1, hreg p.1 p.2.1 p.2.2⟩, p.2.2⟩, p.2.1⟩
      invFun x := ⟨x.1.1.1, x.2, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  let _ := e.pullbackChartedSpace (H := EuclideanHalfSpace 1)
  have hB : ContMDiff (𝓡∂ 1) 𝓘(ℝ, Fin 1 → ℝ) ∞ (Subtype.val : B → N) :=
    TauCeti.contMDiff_subtypeVal_scalarRegularBand hdimτ ha hb (by simp) hτ hab
  have hBbd : (𝓡∂ 1).boundary B = {x : B | τ x.1 = a ∨ τ x.1 = b} :=
    TauCeti.boundary_scalarRegularBand hdimτ ha hb (by simp) hτ hab
  let d := e.pullbackDiffeomorph (𝓡∂ 1) ∞
  have hd : (d : Z → B) = (e : Z → B) := e.coe_pullbackDiffeomorph (𝓡∂ 1) ∞
  refine ⟨e.pullbackChartedSpace (H := EuclideanHalfSpace 1), e.pullback_isManifold (𝓡∂ 1) ∞, ?_, ?_⟩
  · have hsmooth := contMDiff_subtype_val.comp (hs.comp (hB.comp d.contMDiff))
    rw [hd] at hsmooth
    exact hsmooth
  · change (𝓡∂ 1).boundary Z = e ⁻¹' {x : B | τ x.1 = a ∨ τ x.1 = b}
    rw [← hBbd, ← hd]
    exact (d.preimage_boundary (by simp)).symm

end TopComb.Manifold
