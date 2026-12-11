module

public import TopComb.MW.LML.UpperTrace
public import TopComb.MW.LML.UpperDisk
public import TopComb.MW.LML.GeneralPositionMovingExpansion
public import TopComb.MW.Main.Unknotting

@[expose] public section

/-!
# The upper ambient and moving-sheet neighborhoods

Starting with the prescribed fixed-sheet chart, choose a closed obstacle-free
upper ball. Its trace on the moving sheet is a proper ball, and that ball
collapses onto the marked moving disk. The entire original lower face lies on
the boundary of the ambient ball.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.LML

open LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
variable {C : CutCoordinates D} {Q : FixedChart T}

/-- Both members of the *same* neighborhood of the chosen upper spine are balls. -/
theorem UpperSpine.exists_both_balls (S : UpperSpine Q C) (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    ∃ B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) D.othersᶜ,
      IsPLBallE d B.upper ∧ IsPLBallE ni B.trace :=
  S.exists_both_balls_of_movingExpansion hend (fun _ _ _ hcut hb hc => S.exists_movingExpansion hcut hb hc)

/-- A prescribed fixed-sheet chart in the LML dimension range has a compatible
geometric upper region, both nested proper ball pairs, and the required collapse
onto the marked disk. -/
theorem exists_proper_upper_neighborhood (Q : FixedChart T) (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hm : 2*k + 3 ≤ ni + nr - d) :
    ∃ (C : CutCoordinates D) (S : UpperSpine Q C)
      (B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) D.othersᶜ),
      IsProperBallPair d ni B.toUpperRegion.carrier B.trace ∧
      IsProperBallPair ni (k+1) B.trace S.moving ∧
      lowerMap Q C.toVerticalCut '' upperFace k D.q' D.ca D.β ⊆ plBoundary d B.toUpperRegion.carrier ∧
      Collapses B.trace S.moving := by
  obtain ⟨C,⟨S⟩⟩ := exists_upperSpine Q hend hm
  obtain ⟨B,hN,hP⟩ := S.exists_both_balls hend
  exact ⟨C,S,B,B.proper_of_balls hN hP,S.proper_moving_of_balls B hN hP,
    B.seam_subset_boundary subset_union_left hN,S.collapses_trace_of_balls B hN hP hm (unknotBallStmt_all' _)⟩

end TopComb.MW.LML
