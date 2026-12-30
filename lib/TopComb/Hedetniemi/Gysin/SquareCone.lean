module

public import TopComb.Hedetniemi.Gysin.DiagonalSquaring
public import TopComb.Hedetniemi.Gysin.FourthCone

/-!
# Vanishing of the squaring map on the cone pairs

If all positive cup squares in degrees up to `N` vanish, squaring annihilates cohomology below
`2N`; this gives vanishing of the ordinary relative cone maps of the squaring family
(`squareCone_zero_of_cup_squares`, `squareCone_zero_twelve_of_cup_squares`).
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicTopology TauCeti Topology
open TopComb TopComb.Hedetniemi.Height
open TopComb.BorelDimension (conePairTop)
open TopComb.Volovikov.Periodicity (Fp)
open TopComb.Height (H R cup)
open TopComb.Postnikov (pull)

namespace TopComb.Hedetniemi.SquareCone

/-- If all positive cup squares in midpoint degrees up to N vanish in the
native double loop space, the square-precomposition map kills all positive
ordinary cohomology through N. -/
theorem doubleLoopSquare_pull_zero_below (k N : ℕ)
    (hsq : ∀ p, 0<p → p+p≤N → ∀ a : H (DoubleLoop k) p, cup rfl a a=0)
    (n : ℕ) (hn : 0<n) (hb : n≤N) (a : H (DoubleLoop k) n) :
    pull (doubleLoopSquare k) R n a=0 := by
  apply doubleLoopSquare_pull_zero_of_cup_squares k n hn _ a
  intro p hp he v h
  subst n
  exact hsq p hp hb v

/-- The actual relative ordinary cone map of the nullhomotopy family with
circle-square transition is zero through one degree above the corresponding
ordinary cohomology bound. -/
theorem squareCone_zero_of_cup_squares (d : ℕ) (hd : 1≤d)
    (z : TopComb.Examples.Sphere d) (j N n : ℕ) (hn : n≤N+1)
    (hsq : ∀ p, 0<p → p+p≤N → ∀ a : H (DoubleLoop (d+1)) p, cup rfl a a=0)
    (a : (conePairTop C2 (Pj circlePt circleSquare (d+1) (j+1))).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap
      (TopComb.Hedetniemi.FourthCone.ordinaryConePairMap
        (nextEquiv circlePt circleSquare circleSquare_fixed (d+1) j)) n a=0 := by
  have : PathConnectedSpace (DoubleLoop (d+1)) := doubleLoop_pathConnected _ (by omega)
  have : PathConnectedSpace (Pj circlePt circleSquare (d+1) j) :=
    (nullDoubleLoop d z j).symm.pathConnectedSpace
  apply TopComb.Hedetniemi.FourthCone.ordinaryConePull_zero_low _ (N+1) n hn _ a
  intro i hi hb x
  exact TopComb.Hedetniemi.FourthCone.transport_zero
    (nullDoubleLoop d z j) (nullDoubleLoop d z (j+1))
    (nextEquiv circlePt circleSquare circleSquare_fixed (d+1) j).toContinuousMap
    (doubleLoopSquare (d+1)) (nullDoubleLoop_natural d z j) i
    (fun v => doubleLoopSquare_pull_zero_below _ N hsq i hi (by omega) v) x

/-- For the double loop space `Ω²S⁵` and degrees up to 12, only midpoint degrees one through
five occur. -/
theorem squareCone_zero_twelve_of_cup_squares
    (z : TopComb.Examples.Sphere 3) (j n : ℕ) (hn : n≤12)
    (hsq : ∀ p, 0<p → p≤5 → ∀ a : H (DoubleLoop 4) p, cup rfl a a=0)
    (a : (conePairTop C2 (Pj circlePt circleSquare 4 (j+1))).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap
      (TopComb.Hedetniemi.FourthCone.ordinaryConePairMap
        (nextEquiv circlePt circleSquare circleSquare_fixed 4 j)) n a=0 := by
  apply squareCone_zero_of_cup_squares 3 (by decide) z j 11 n (by omega) _ a
  intro p hp hb v
  exact hsq p hp (by omega) v

end TopComb.Hedetniemi.SquareCone
