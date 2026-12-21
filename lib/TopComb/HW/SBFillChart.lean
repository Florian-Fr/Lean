module

public import TopComb.HW.SBFill
public import TopComb.MW.Main.Unknotting
public import TopComb.Unknot.CubeForms

@[expose] public section

/-!
# The cube chart of a proper ball pair (single-ball proof of Step B)

`TopComb.HW.exists_wDiskChart`: a proper `(d, q)` ball pair `(D, D_Q)` of codimension `≥ 3` has
a PL chart `Ψ : D → [-1,1]^d`, with PL inverse `Ψ'`, carrying `D_Q` onto the straight disk
`wDisk d q = [-1,1]^d ∩ (ℝ^q × 0)` and `∂D` onto `∂[-1,1]^d`. This is Zeeman's straightening of
the pair (`TopComb.MW.unknotBallStmt_all'`) in the cube model (`TopComb.isStdBallPair_iff_cube`),
the chart in which `JoinFillStmt` (`HW/SBFill.lean`) is stated.

## References

* E. C. Zeeman, *Seminar on combinatorial topology*, IHES (1963), Ch. IV, Theorem 9.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

open MW.R2 (Cube CubeBd)

/-- **The cube chart of a proper ball pair** of codimension `≥ 3`: a PL homeomorphism
`Ψ : D → [-1,1]^d` (inverse `Ψ'`) with `Ψ⁻¹(wDisk d q) = D_Q` and `Ψ⁻¹(∂[-1,1]^d) = ∂D`. -/
theorem exists_wDiskChart {d q : ℕ} (hqd : q + 3 ≤ d) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D DQ : Set E} (h : IsProperBallPair d q D DQ) :
    ∃ (Ψ : E → Fin d → ℝ) (Ψ' : (Fin d → ℝ) → E), TauCeti.IsPLOn Ψ D ∧
      TauCeti.IsPLOn Ψ' (Cube d) ∧ MapsTo Ψ D (Cube d) ∧ MapsTo Ψ' (Cube d) D ∧
      LeftInvOn Ψ' Ψ D ∧ LeftInvOn Ψ Ψ' (Cube d) ∧
      (∀ x ∈ D, Ψ x ∈ wDisk d q ↔ x ∈ DQ) ∧ ∀ x ∈ D, Ψ x ∈ CubeBd d ↔ x ∈ plBoundary d D := by
  have hstd := MW.unknotBallStmt_all' q d hqd E D DQ h
  obtain ⟨-, -, e, he⟩ := isStdBallPair_iff_cube.1 hstd
  obtain ⟨f, g, hf, hg, hfe, hge⟩ := e.exists_maps
  have hgC : ∀ x ∈ D, g x ∈ Cube d := fun x hx => by
    rw [hge ⟨x, hx⟩]; exact (e.toHomeomorph.symm ⟨x, hx⟩).2
  have hfD : ∀ y ∈ Cube d, f y ∈ D := fun y hy => by
    rw [hfe ⟨y, hy⟩]; exact (e.toHomeomorph ⟨y, hy⟩).2
  have hfg : ∀ x ∈ D, f (g x) = x := fun x hx => by
    rw [hge ⟨x, hx⟩, hfe ⟨_, (e.toHomeomorph.symm ⟨x, hx⟩).2⟩]
    simp
  have hgf : ∀ y ∈ Cube d, g (f y) = y := fun y hy => by
    rw [hfe ⟨y, hy⟩, hge ⟨_, (e.toHomeomorph ⟨y, hy⟩).2⟩]
    simp
  refine ⟨g, f, hg, hf, hgC, hfD, hfg, hgf, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := he (e.toHomeomorph.symm ⟨x, hx⟩)
    rw [Homeomorph.apply_symm_apply] at h1
    rw [hge ⟨x, hx⟩]
    exact ⟨fun h2 => h1.2 h2.2, fun h2 => ⟨(e.toHomeomorph.symm ⟨x, hx⟩).2, h1.1 h2⟩⟩
  · have h1 := e.image_plBoundary (isPLBall_closedBall d) (e.toHomeomorph.symm ⟨x, hx⟩)
    rw [Homeomorph.apply_symm_apply, plBoundary_closedBall] at h1
    rw [hge ⟨x, hx⟩]
    exact h1.symm

end TopComb.HW
