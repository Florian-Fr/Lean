module

public import TopComb.MW.LML.RibbonBoundary
public import TopComb.Unknot.LMLHudsonProductCut

@[expose] public section

/-!
# Cutting the base sphere of a ribbon into two balls

The thickened first ball and the zero section of the remaining ball meet
precisely on the common boundary of the two base balls. This identifies
the second core as a proper disk in the complement of the first thickening.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

/-- Two closed balls covering the base sphere, with their whole common boundary. -/
structure RibbonBaseCut (k : ℕ) where
  main : Set (V (k+1))
  cap : Set (V (k+1))
  main_ball : IsPLBallE k main
  cap_ball : IsPLBallE k cap
  cover : main ∪ cap = CubeBd (k+1)
  meet_main : main ∩ cap = plBoundary k main
  meet_cap : main ∩ cap = plBoundary k cap

namespace RibbonBaseCut

variable {k p : ℕ} (B : RibbonBaseCut k)

theorem main_sub : B.main ⊆ CubeBd (k+1) := subset_union_left.trans B.cover.le
theorem cap_sub : B.cap ⊆ CubeBd (k+1) := subset_union_right.trans B.cover.le

end RibbonBaseCut

end TopComb.MW.LinearFrame.LML
