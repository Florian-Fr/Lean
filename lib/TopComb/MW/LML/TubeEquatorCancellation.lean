module

public import TopComb.MW.LML.TubeEquatorShell
public import TopComb.MW.LML.TubeEquatorExtension

@[expose] public section

/-! # Injectivity of stabilization for the equatorial obstruction

A compact clutching map which fixes its whole zero section already extends in
its original rank when some stabilization extends in the stated range. The
extension realizes the original map pointwise on the entire closed rim.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {k m : ℕ} {f : PLEquiv (diskRim k m) (diskRim k m)}

/-- Remove one stabilizing coordinate from a null extension in the stable range. -/
theorem RimExtends.of_stabilizeLast (dim : k+2 ≤ m) (codim : 3 ≤ m)
    (zero : ∀ x : CubeBd (k+1), f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m)
    (stable : RimExtends (LML.stabilizeLast f)) : RimExtends f := by
  obtain ⟨r,hr,h1,G,gm,ge⟩ := TubeEquator.exists_cup_motion dim codim zero stable
  obtain ⟨e,edge⟩ := TubeEquator.exists_cup_chart k m hr h1
  exact TubeEquator.rimExtends_of_cup_motion h1 e edge G gm ge

private theorem stabilizeLast_zero (zero : ∀ x : CubeBd (k+1), f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m)
    (x : CubeBd (k+1)) : (LML.stabilizeLast f).toHomeomorph (zeroOfRim x (m+1)) = zeroOfRim x (m+1) := by
  apply Subtype.ext
  rw [stabilizeLast_apply,show rimInit (zeroOfRim x (m+1))=zeroOfRim x m from rfl,zero]
  exact Prod.ext rfl (Fin.snoc_init_self (0 : Fin (m+1) → ℝ))

/-- Remove arbitrarily many added normal coordinates without changing the given
compact rim map, even when it moves the angular coordinate away from zero. -/
theorem RimExtends.of_stabilizeMany (dim : k+2 ≤ m) (codim : 3 ≤ m)
    (zero : ∀ x : CubeBd (k+1), f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m)
    (r : ℕ) (stable : RimExtends (LML.stabilizeMany f r)) : RimExtends f := by
  have z (s : ℕ) : ∀ x : CubeBd (k+1), (LML.stabilizeMany f s).toHomeomorph (zeroOfRim x (m+s)) = zeroOfRim x (m+s) := by
    induction s with
    | zero => exact zero
    | succ s ih => exact stabilizeLast_zero ih
  induction r with
  | zero => exact stable
  | succ r ih => exact ih (RimExtends.of_stabilizeLast (by omega) (by omega) (z r) stable)

end TopComb.MW.LinearFrame.LML
