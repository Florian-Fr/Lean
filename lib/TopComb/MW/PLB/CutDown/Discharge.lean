module

public import TopComb.MW.PLB.CutDown.Bridge
public import TopComb.Unknot.SublevelBall
public import TopComb.Unknot.CornerC2

@[expose] public section

/-!
# `CollapsibleSublevelBallStmt` from the codimension-0 input S0

* `collapsibleSublevelBallStmt_of`: `CollapsibleSublevelBallStmt` from `SupportedC2Stmt`
  (S0, supported codimension-0 expansion invariance for corner prisms), by
  `TopComb.collapsibleSublevelBall` (the cone images are set-level collapsible).
* `cutDownStmt_of''`: the cut-down from Lemma X and S0.
* `collapsibleSublevelBallStmt`: unconditional, with S0 = `TopComb.supportedC2Stmt`.
* `cutDownStmt_of'''`: the cut-down from Lemma X alone.
-/

noncomputable section

open Set Metric TopComb

namespace TopComb.MW.L4

/-- **`CollapsibleSublevelBallStmt` from the supported codimension-0 C2.** -/
theorem collapsibleSublevelBallStmt_of (hS0 : SupportedC2Stmt) :
    CollapsibleSublevelBallStmt :=
  fun _ _ _ _ _ hM hX hXM hint hψ hψ0 hψX =>
    collapsibleSublevelBall hS0 hM hX hXM hint hψ hψ0 hψX

/-- **The cut-down from Lemma X and S0.** -/
theorem cutDownStmt_of'' (hX : CutDown.SliceManifoldNewStmt) (hS0 : SupportedC2Stmt)
    (w : ℕ) :
    ∀ (q s c : ℕ) (n m : Fin q → ℕ), 0 < q → (∀ i, m i + c = n i) →
    ∀ (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      (∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S.M i ∧ C i ⊆ ball 0 1 ∧
        DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S.M j ⊆ S.Z) →
      (∀ i, n i + w + 3 ≤ s + c) →
      ∃ (V : Set (Fin s → ℝ)) (φ φ' : (Fin s → ℝ) → Fin s → ℝ)
        (a : ∀ i, (Fin (m i) → ℝ) → Fin s → ℝ),
        V ⊆ ball 0 1 ∧ S.Z ⊆ interior V ∧ MapsTo φ S.Z (ball 0 1) ∧
        TauCeti.IsPiecewiseAffineOn φ V ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
        MapsTo φ V (Cube s) ∧ MapsTo φ' (Cube s) V ∧ LeftInvOn φ' φ V ∧ LeftInvOn φ φ' (Cube s) ∧
        (∀ i, TauCeti.IsPiecewiseAffineOn (a i) (Cube (m i)) ∧ InjOn (a i) (Cube (m i)) ∧
          a i '' Cube (m i) = V ∩ S.M i) ∧
        IsProperFamily (fun i => φ ∘ a i) ∧
        MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s)) :=
  cutDownStmt_of' hX (collapsibleSublevelBallStmt_of hS0) w

/-- **`CollapsibleSublevelBallStmt`**, unconditionally. -/
theorem collapsibleSublevelBallStmt : CollapsibleSublevelBallStmt :=
  collapsibleSublevelBallStmt_of supportedC2Stmt

/-- **The cut-down from Lemma X alone.** -/
theorem cutDownStmt_of''' (hX : CutDown.SliceManifoldNewStmt) (w : ℕ) :
    ∀ (q s c : ℕ) (n m : Fin q → ℕ), 0 < q → (∀ i, m i + c = n i) →
    ∀ (S : SlicedConfig q s c n) (C : Fin q → Set (Fin s → ℝ)),
      (∀ i, (∃ x₀ ∈ C i, Collapses (C i) {x₀}) ∧ S.Z ⊆ C i ∧ C i ⊆ S.M i ∧ C i ⊆ ball 0 1 ∧
        DimLE (C i) (w + 1) ∧ ∀ j, j ≠ i → C i ∩ S.M j ⊆ S.Z) →
      (∀ i, n i + w + 3 ≤ s + c) →
      ∃ (V : Set (Fin s → ℝ)) (φ φ' : (Fin s → ℝ) → Fin s → ℝ)
        (a : ∀ i, (Fin (m i) → ℝ) → Fin s → ℝ),
        V ⊆ ball 0 1 ∧ S.Z ⊆ interior V ∧ MapsTo φ S.Z (ball 0 1) ∧
        TauCeti.IsPiecewiseAffineOn φ V ∧ TauCeti.IsPiecewiseAffineOn φ' (Cube s) ∧
        MapsTo φ V (Cube s) ∧ MapsTo φ' (Cube s) V ∧ LeftInvOn φ' φ V ∧ LeftInvOn φ φ' (Cube s) ∧
        (∀ i, TauCeti.IsPiecewiseAffineOn (a i) (Cube (m i)) ∧ InjOn (a i) (Cube (m i)) ∧
          a i '' Cube (m i) = V ∩ S.M i) ∧
        IsProperFamily (fun i => φ ∘ a i) ∧
        MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s)) :=
  cutDownStmt_of'' hX supportedC2Stmt w

end TopComb.MW.L4
