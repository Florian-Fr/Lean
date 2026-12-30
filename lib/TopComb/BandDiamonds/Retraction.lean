module

public import TopComb.BandDiamonds.Chart
public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# Retractions of height neighborhoods

A modification of height inside a product chart gives a homotopy
equivalence by interpolating the new and original heights. Retaining
the ambient closed slab throughout allows the two sides of a cut and
their common neighborhood to use the same construction.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicTopology
open scoped Classical ContinuousMap

universe u

namespace TopComb.BandDiamonds

open Filter Topology

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ} {a d l r : ℝ}

/-- A part of the ambient closed band specified by its allowed heights. -/
abbrev part (f : X → ℝ) (a d : ℝ) (S : Set ℝ) : Set (space f a d) :=
  {x | f x.val ∈ S}

/-- A homotopy equivalence with underlying map the inclusion. -/
def Equivalent {Y : Type u} [TopologicalSpace Y] (A B : Set Y) : Prop :=
  ∃ e : A ≃ₕ B, ∀ x, (e x).val = x.val

theorem Equivalent.trans {Y : Type u} [TopologicalSpace Y] {A B D : Set Y}
    (h : Equivalent A B) (i : Equivalent B D) : Equivalent A D := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := i
  exact ⟨e.trans f,fun x => (hf (e x)).trans (he x)⟩

theorem Chart.retract (C : Chart f l r) (hf : Continuous f)
    {S U : Set ℝ} (hsu : S ⊆ U) (hu : Convex ℝ U)
    (g : ℝ → ℝ) (hg : Continuous g) (ht : MapsTo g (Ioo l r) (Ioo l r))
    (hfix : ∀ z ∈ S, g z = z) (ho : ∀ z ∈ U, z ∉ Ioo l r → g =ᶠ[𝓝 z] id)
    (hS : MapsTo g U S) (hw : MapsTo g (Icc a d) (Icc a d)) :
    Equivalent (part f a d S) (part f a d U) := by
  let V := part f a d U
  let A := part f a d S
  let D := unitInterval × V
  let x (z : D) := z.2.val.val
  let y (z : D) := f (x z)
  let w (z : D) := (1 - z.1.val) * g (y z) + z.1.val * y z
  have hx : Continuous x := continuous_snd.subtype_val.subtype_val
  have hy : Continuous y := hf.comp hx
  have hc : Continuous w :=
    ((continuous_const.sub continuous_fst.subtype_val).mul (hg.comp hy)).add
      (continuous_fst.subtype_val.mul hy)
  have hconv {I : Set ℝ} (hI : Convex ℝ I) (z : D) (h₁ : g (y z) ∈ I) (h₂ : y z ∈ I) :
      w z ∈ I :=
    hI h₁ h₂ (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel _ _)
  have hi (z : D) (hz : y z ∈ Ioo l r) : w z ∈ Ioo l r :=
    hconv (convex_Ioo _ _) z (ht hz) hz
  have hlocal (z : D) (hz : y z ∉ Ioo l r) : w =ᶠ[𝓝 z] f ∘ x := by
    filter_upwards [hy.continuousAt.eventually (ho (y z) z.2.property hz)] with b hb
    change g (y b) = y b at hb
    change (1 - b.1.val) * g (y b) + b.1.val * y b = y b
    rw [hb]
    ring
  obtain ⟨hcont,hval⟩ := C.motion x w hi hf hx hc hlocal
  have h₁ (z : D) : C.move x w hi z ∈ space f a d := by
    change f _ ∈ Icc a d
    rw [hval]
    exact hconv (convex_Icc _ _) z (hw z.2.val.property) z.2.val.property
  have h₂ (z : D) : (⟨C.move x w hi z,h₁ z⟩ : space f a d) ∈ V := by
    change f (C.move x w hi z) ∈ U
    rw [hval]
    exact hconv hu z (hsu (hS z.2.property)) z.2.property
  let H : C(unitInterval × V, V) :=
    ⟨fun z => ⟨⟨_,h₁ z⟩,h₂ z⟩,(hcont.subtype_mk h₁).subtype_mk h₂⟩
  have hz (b : V) : w (0,b) = g (y (0,b)) := by simp [w]
  have h₀ (b : V) : (H (0,b)).val ∈ A := by
    change f (C.move x w hi (0,b)) ∈ S
    rw [hval,hz]
    exact hS b.property
  let R : C(V,A) :=
    ⟨fun b => ⟨_,h₀ b⟩,(H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_val
      |>.subtype_mk h₀⟩
  have hAV : A ⊆ V := fun _ h => hsu h
  have hr (b : A) : R (ContinuousMap.inclusion hAV b) = b := by
    apply Subtype.ext
    apply Subtype.ext
    exact C.fixed x w hi (0,ContinuousMap.inclusion hAV b) ((hz _).trans (hfix _ b.property))
  have he (b : V) : H (1,b) = b := by
    apply Subtype.ext
    apply Subtype.ext
    exact C.fixed x w hi (1,b) (by simp [w,y])
  let G : ((ContinuousMap.inclusion hAV).comp R).Homotopy (ContinuousMap.id V) :=
    ⟨H,fun _ => rfl,he⟩
  exact ⟨ContinuousMap.HomotopyEquiv.ofRetraction hAV R hr G,
    ContinuousMap.HomotopyEquiv.coe_ofRetraction_apply hAV R hr G⟩

end TopComb.BandDiamonds
