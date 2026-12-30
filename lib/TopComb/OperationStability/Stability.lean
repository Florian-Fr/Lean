module

public import TopComb.OperationStability.Geometry
public import TopComb.OperationStability.Modules

/-!
# Stability of persistent cohomology operations

Theorem C and §3.6 of A. Medina-Mardones and L. Zhou, arXiv:2503.17130.
Weak equivalences are objectwise. The homotopy interleaving estimate uses the extension
of the operation across CW approximation. The metric estimate follows directly from
correspondences and the homotopy invariance of the two functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory PaperLib.CategoryTheory
open TopComb.Persistence Metric
open scoped Classical ENNReal NNReal

universe u v w

namespace TopComb.OperationStability

/-- A morphism of real-indexed spaces that is a weak equivalence at every parameter. -/
def ObjectwiseWeak {X Y : ℝ ⥤ TopCat.{u}} (f : X ⟶ Y) : Prop :=
  ∀ t, (f.app t).hom.IsWeakHomotopyEquivalence

/-- Weak equivalence of diagrams in the span description of §2.2.1. -/
def WeakSpan (X Y : ℝ ⥤ TopCat.{u}) : Prop :=
  ∃ (Z : ℝ ⥤ TopCat.{u}) (f : Z ⟶ X) (g : Z ⟶ Y), ObjectwiseWeak f ∧ ObjectwiseWeak g

/-- The homotopy interleaving distance, taking the infimum of the interleaving
distances between weakly equivalent replacements, as in §2.2.2. -/
def dHI (X Y : ℝ ⥤ TopCat.{u}) : ℝ≥0∞ :=
  ⨅ (X' : ℝ ⥤ TopCat.{u}) (_ : WeakSpan X X')
    (Y' : ℝ ⥤ TopCat.{u}) (_ : WeakSpan Y Y'), dI X' Y'

section

variable {C : Type v} [Category.{w} C] (F : TopCat.{u} ⥤ C)

/-- Condition for a functor to invert weak homotopy equivalences. -/
def InvertsWeak : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y), f.hom.IsWeakHomotopyEquivalence → IsIso (F.map f)

theorem ObjectwiseWeak.isIso (hF : InvertsWeak F) {X Y : ℝ ⥤ TopCat.{u}} {f : X ⟶ Y}
    (hf : ObjectwiseWeak f) : IsIso (Functor.whiskerRight f F) := by
  have : ∀ t, IsIso ((Functor.whiskerRight f F).app t) := fun t => hF _ (hf t)
  exact NatIso.isIso_of_isIso_app _

theorem WeakSpan.iso (hF : InvertsWeak F) {X Y : ℝ ⥤ TopCat.{u}} (h : WeakSpan X Y) :
    Nonempty ((X ⋙ F) ≅ (Y ⋙ F)) := by
  obtain ⟨Z, f, g, hf, hg⟩ := h
  have := hf.isIso F hF
  have := hg.isIso F hF
  exact ⟨(asIso (Functor.whiskerRight f F)).symm ≪≫ asIso (Functor.whiskerRight g F)⟩

/-- Homotopy interleaving bounds for any weak-equivalence-inverting functor. -/
theorem dI_le_dHI (hF : InvertsWeak F) (X Y : ℝ ⥤ TopCat.{u}) :
    dI (X ⋙ F) (Y ⋙ F) ≤ dHI X Y := by
  refine le_iInf fun X' => le_iInf fun hx => le_iInf fun Y' => le_iInf fun hy => ?_
  obtain ⟨ex⟩ := hx.iso F hF
  obtain ⟨ey⟩ := hy.iso F hF
  have h₁ : dI (X ⋙ F) (X' ⋙ F) = 0 := interleavingDist_eq_zero_of_iso _ _ ex
  have h₂ : dI (Y' ⋙ F) (Y ⋙ F) = 0 := interleavingDist_eq_zero_of_iso _ _ ey.symm
  calc
    _ ≤ dI (X ⋙ F) (X' ⋙ F) + dI (X' ⋙ F) (Y ⋙ F) := interleavingDist_triangle _ _ _ _ _
    _ ≤ dI (X ⋙ F) (X' ⋙ F) + (dI (X' ⋙ F) (Y' ⋙ F) + dI (Y' ⋙ F) (Y ⋙ F)) :=
      add_le_add le_rfl (interleavingDist_triangle _ _ _ _ _)
    _ ≤ dI X' Y' := by
      rw [h₁, h₂, zero_add, add_zero]
      exact interleavingDist_whiskerRight_le _ _ _ _ F

end

namespace Operation

variable {k : Type u} [Field k] {l m : ℕ} (θ : Operation k l m)

theorem invertsWeak_image : InvertsWeak θ.image := by
  intro X Y f hf
  have := θ.arrows_iso hf
  exact (takeImage k).op.map_isIso (θ.arrows.map f)

theorem invertsWeak_kernel : InvertsWeak θ.kernel := by
  intro X Y f hf
  have := θ.arrows_iso hf
  exact (takeKernel k).op.map_isIso (θ.arrows.map f)

/-- Lemma 3.6.1. Both persistence modules respect weak equivalences of diagrams. -/
theorem weak_equivalence {X Y : ℝ ⥤ TopCat.{u}} (h : WeakSpan X Y) :
    Nonempty ((X ⋙ θ.image) ≅ (Y ⋙ θ.image)) ∧ Nonempty ((X ⋙ θ.kernel) ≅ (Y ⋙ θ.kernel)) :=
  ⟨h.iso _ θ.invertsWeak_image, h.iso _ θ.invertsWeak_kernel⟩

/-- Lemma 3.6.2. The extension makes the inequalities valid for arbitrary diagrams. -/
theorem homotopy_stability (X Y : ℝ ⥤ TopCat.{u}) :
    dI (X ⋙ θ.image) (Y ⋙ θ.image) ≤ dHI X Y ∧
      dI (X ⋙ θ.kernel) (Y ⋙ θ.kernel) ≤ dHI X Y :=
  ⟨dI_le_dHI _ θ.invertsWeak_image X Y, dI_le_dHI _ θ.invertsWeak_kernel X Y⟩

variable (X Y : Type u) [MetricSpace X] [MetricSpace Y]

theorem cellular_openRips (t : ℝ) : Cellular ((openRips X).obj t) :=
  cellular_realization (onVertices (strictRips X t))

/-- Theorem C and §3.6.3, image estimate for all metric spaces. -/
theorem image_stability :
    dI (openRips X ⋙ θ.image) (openRips Y ⋙ θ.image) ≤ 2 * correspondenceEGHDist X Y :=
  openRips_le _ θ.invariant_image X Y

/-- Theorem of §3.6.3, kernel estimate for all metric spaces. -/
theorem kernel_stability :
    dI (openRips X ⋙ θ.kernel) (openRips Y ⋙ θ.kernel) ≤ 2 * correspondenceEGHDist X Y :=
  openRips_le _ θ.invariant_kernel X Y

end Operation
end TopComb.OperationStability
