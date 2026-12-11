module

public import TopComb.MW.LML.TubeEquatorCancellation
public import TopComb.MW.LML.TubeEquatorGermExtension
public import TopComb.MW.LML.TubeEquatorRay

@[expose] public section

/-! # Filling the marked annular transition from a stable filling of its germ -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric

/-- A stable compact filling may have any outer boundary behavior. Agreement
with the stabilized physical change on one positive-radius neighborhood of
the seam suffices. The resulting filling has the original rank and preserves
the prescribed side of the annulus through every angular point. -/
theorem exists_markedFilling_of_stableGerm {k m r : ℕ} (dim : k+3 ≤ m) (codim : 4 ≤ m)
    (f : PLEquiv (diskRim k m) (diskRim k m)) (u : CubeBd m)
    (mark : ∀ z : diskRim k m, z.val.2 ∈ poleRay u.val → f.toHomeomorph z = z)
    (g : PLEquiv (diskRim k (m+r)) (diskRim k (m+r))) (stable : RimExtends g)
    {ρ : ℝ} (hρ : 0 < ρ) (agree : ∀ z : diskRim k (m+r), ‖z.val.2‖ ≤ ρ →
      (stabilizeMany f r).toHomeomorph z = g.toHomeomorph z) :
    ∃ H : PLEquiv (Cube (k+1) ×ˢ Cube m) (Cube (k+1) ×ˢ Cube m),
      (∀ z : diskRim k m, (H.toHomeomorph ⟨z.val,diskRim_subset z.2⟩).val = (f.toHomeomorph z).val) ∧
      ∀ z : Cube (k+1) ×ˢ Cube m, z.val.2 ∈ poleRay u.val → H.toHomeomorph z = z := by
  have zero (x : CubeBd (k+1)) : f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m :=
    mark _ ⟨0,le_rfl,(zero_smul _ _).symm⟩
  have fills := RimExtends.of_stabilizeMany (by omega) (by omega) zero r (stable.congr_normal_germ hρ agree)
  exact fills.fixing_poleRay dim codim u mark

end TopComb.MW.LinearFrame.LML
