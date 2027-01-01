module

public import TopComb.StripWidth.Plane

/-!
# Stable height of a disk strip

For a strip of height at least the number of disks, the inclusion into
the configuration space of points in the plane is a homotopy equivalence.
Compare both spaces with the square board of the same height and width.
-/

@[expose] public section

noncomputable section

open TopComb.PuzzleStability TopComb.SquareSnap ContinuousMap

namespace TopComb.StripWidth

variable {n h : ℕ}

/-- Cancel a homotopy equivalence from a commuting triangle. -/
def cancel {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₕ Y) (d : X ≃ₕ Z) (f : C(Y,Z)) (hf : f.comp e.toFun = d.toFun) :
    Y ≃ₕ Z := by
  let c := e.symm.trans d
  have he : c.toFun.Homotopic f := by
    change (d.toFun.comp e.invFun).Homotopic f
    rw [← hf]
    exact Homotopic.comp (.refl f) e.right_inv
  exact {
    toFun := f
    invFun := c.invFun
    left_inv := (Homotopic.comp (.refl _) he.symm).trans c.left_inv
    right_inv := (Homotopic.comp he.symm (.refl _)).trans c.right_inv }

/-- Forget the unit diameter, keeping all centers unchanged. -/
def centers (n h : ℕ) : C(DiskStrip n h, Points n) where
  toFun p := ⟨p.val,by
    intro i j he
    by_contra hij
    have hs := p.property.2 i j hij
    simp [Round,he] at hs
    exact one_pos.not_ge hs⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The second equivalence of (2) in arXiv:2504.12201 with labels. -/
def orderedInfinite (hh : n ≤ h+1) : DiskStrip n h ≃ₕ Points n :=
  cancel (orderedDisks h hh) (boardPlane hh hh) (centers n h) (by
    apply ContinuousMap.ext
    exact fun p => Subtype.ext (boardPlane_val hh hh p).symm)

/-- The second equivalence of (2) in arXiv:2504.12201 without labels. -/
def infinite (hh : n ≤ h+1) : UDiskStrip n h ≃ₕ UPoints n :=
  cancel (disks h hh) (plane hh hh) (descend (centers n h) (fun _ _ he => he)) (by
    apply ContinuousMap.ext
    rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (show centers n h (orderedDisks h hh p) =
      boardPlane hh hh p from Subtype.ext (boardPlane_val hh hh p).symm))

theorem orderedInfinite_val (hh : n ≤ h+1) (p : DiskStrip n h) :
    (orderedInfinite hh p).val = p.val := rfl

theorem infinite_val (hh : n ≤ h+1) (p : DiskStrip n h) :
    infinite hh (Quotient.mk _ p) = Quotient.mk _ (orderedInfinite hh p) := rfl

/-- The classical pure braid group from a strip of sufficient height. -/
def pureInfinite (hh : n ≤ h+1) (x : DiskStrip n h) :
    FundamentalGroup (DiskStrip n h) x ≃* FundamentalGroup (Points n) (orderedInfinite hh x) :=
  Vacancy.induced (orderedInfinite hh) x

/-- The classical braid group from a strip of sufficient height. -/
def braidInfinite (hh : n ≤ h+1) (x : UDiskStrip n h) :
    FundamentalGroup (UDiskStrip n h) x ≃* FundamentalGroup (UPoints n) (infinite hh x) :=
  Vacancy.induced (infinite hh) x

/-- The rectangle braid group agrees with the classical braid group
whenever both sides are at least the number of squares. -/
def braidPlane {w : ℕ} (hw : n ≤ w+1) (hh : n ≤ h+1) (x : UC n w h) :
    FundamentalGroup (UC n w h) x ≃* FundamentalGroup (UPoints n) (plane hw hh x) :=
  Vacancy.induced (plane hw hh) x

end TopComb.StripWidth
