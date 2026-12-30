module

public import TopComb.ThinBands.Glue

/-!
# Retraction of an elementary slab onto its central fiber

The homotopy fixes every point of the central fiber at all times.
Thus inclusion of the fiber is itself a homotopy equivalence.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TauCeti AlgebraicTopology CategoryTheory
open scoped ContinuousMap Classical

universe u

namespace TopComb.ThinBands

variable {X : Type u} [TopologicalSpace X] {f : X → ℝ}
variable {a b c : ℝ}

namespace Split

variable (S : Split f a b c)

/-- Inclusion of the central fiber. -/
def embed : C(Level f c, Slab f a b) :=
  ⟨fun x => ⟨x.val, x.property.symm ▸ S.middle⟩, continuous_subtype_val.subtype_mk _⟩

variable [T2Space X]

/-- The height-zero end of the slide lands in the middle fiber. -/
def retract : C(Slab f a b, Level f c) where
  toFun x := ⟨S.slide (0,x),by rw [S.slide_height]; simp [move]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact S.continuous_slide.comp
      ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)

theorem retract_embed : S.retract.comp S.embed = ContinuousMap.id (Level f c) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact S.slide_eq (0,S.embed x) x.property

/-- Homotopy from the retraction followed by inclusion to the identity. -/
def deform : (S.embed.comp S.retract).Homotopy (ContinuousMap.id (Slab f a b)) where
  toFun p := ⟨S.slide p,by rw [S.slide_height]; exact move_mem S.middle p.2.property p.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact S.continuous_slide
  map_zero_left _ := rfl
  map_one_left x := Subtype.ext (S.slide_one x)

theorem fixed (x : Level f c) (t : unitInterval) : S.deform (t,S.embed x) = S.embed x :=
  Subtype.ext (S.slide_eq (t,S.embed x) x.property)

/-- A homotopy equivalence with the prescribed inclusion as forward map. -/
def equivalence : Level f c ≃ₕ Slab f a b where
  toFun := S.embed
  invFun := S.retract
  left_inv := by rw [S.retract_embed]
  right_inv := ⟨S.deform⟩

end Split

end TopComb.ThinBands
