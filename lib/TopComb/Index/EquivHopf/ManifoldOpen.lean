module

public import TauCeti.Geometry.Manifold.Sard.Basic
public import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Regular zeros of slices of a smooth family

For the perturbation argument of Kushkuley and Balanov, Chapter 2, keep the parameter
as a component of the map. Regularity of the enlarged map is exactly regularity of
the slice. This gives joint openness without choosing coordinates on the manifold.
-/

@[expose] public section

open Function TauCeti
open scoped ContDiff Manifold

namespace TopComb.EquivHopf

variable {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace E X]

private theorem onto_iff {U W Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : U × W →L[ℝ] Y) :
    Surjective (fun p : U × W => (p.1, D p)) ↔ Surjective (fun w => D (0, w)) := by
  constructor
  · intro h y
    obtain ⟨⟨u, w⟩, h⟩ := h (0, y)
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    exact ⟨w, he⟩
  · rintro h ⟨u, y⟩
    obtain ⟨w, hw⟩ := h (y - D (u, 0))
    refine ⟨(u, w), Prod.ext rfl ?_⟩
    change D (u, w) = y
    change D (0, w) = y - D (u, 0) at hw
    rw [show (u, w) = (0, w) + (u, 0) by simp, map_add, hw, sub_add_cancel]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Appending the parameter to the output turns slice regularity into ordinary regularity. -/
theorem regularPoint_slice_iff {F : V → X → W}
    (hF : ContMDiff ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞ (uncurry F)) (v : V) (x : X) :
    IsRegularPoint ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) ((𝓘(ℝ, V)).prod 𝓘(ℝ, W))
      (fun p : V × X => (p.1, uncurry F p)) (v, x) ↔
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (F v) x := by
  have hi : MDifferentiableAt 𝓘(ℝ, E) ((𝓘(ℝ, V)).prod 𝓘(ℝ, E))
      (fun y : X => (v, y)) x := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hf := hF.mdifferentiable (by simp) (v, x)
  have h := mfderiv_comp x hf hi
  erw [mfderiv_prodMk (mdifferentiableAt_const (c := v)) mdifferentiableAt_id,
    mfderiv_const, mfderiv_id] at h
  rw [isRegularPoint_iff, isRegularPoint_iff, mfderiv_prodMk mdifferentiableAt_fst hf, mfderiv_fst]
  erw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, W) (F v) x = _ from h]
  exact onto_iff (U := V) (W := E) (Y := W)
    (mfderiv ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) (uncurry F) (v, x))

/-- In a smooth family the condition that every zero be regular is open at each point
of the product of the parameter space and the source. -/
theorem isOpen_regular_slices [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : V → X → W}
    (hF : ContMDiff ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) 𝓘(ℝ, W) ∞ (uncurry F)) :
    IsOpen {p : V × X | F p.1 p.2 = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (F p.1) p.2} := by
  have h := (isOpen_ne_fun hF.continuous (continuous_const (y := 0))).union
    (isOpen_setOf_isRegularPoint (contMDiff_fst.prodMk hF) (by simp))
  change IsOpen {p : V × X | uncurry F p = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, W) (F p.1) p.2}
  simpa only [ne_eq, Set.ofPred_or, imp_iff_not_or, regularPoint_slice_iff hF] using h

/-- Appending the parameter to the output turns slice regularity into ordinary regularity. -/
theorem regularPoint_uncurry_iff {F : V → X → V}
    (hF : ContMDiff ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ (uncurry F)) (v : V) (x : X) :
    IsRegularPoint ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) ((𝓘(ℝ, V)).prod 𝓘(ℝ, V))
      (fun p : V × X => (p.1, uncurry F p)) (v, x) ↔
      IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) (F v) x :=
  regularPoint_slice_iff hF v x

/-- In a smooth family the condition that every zero be regular is open at each point
of the product of the parameter space and the source. -/
theorem isOpen_manifold_regular [FiniteDimensional ℝ V] [IsManifold 𝓘(ℝ, E) ∞ X]
    {F : V → X → V}
    (hF : ContMDiff ((𝓘(ℝ, V)).prod 𝓘(ℝ, E)) 𝓘(ℝ, V) ∞ (uncurry F)) :
    IsOpen {p : V × X | F p.1 p.2 = 0 → IsRegularPoint 𝓘(ℝ, E) 𝓘(ℝ, V) (F p.1) p.2} :=
  isOpen_regular_slices hF

end TopComb.EquivHopf
