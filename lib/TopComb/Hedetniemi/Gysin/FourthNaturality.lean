module

public import TopComb.Hedetniemi.Gysin.FourthCone
public import TopComb.Hedetniemi.Height.PathComparison

/-!
# Naturality of the fourth power under precomposition

Precomposition with the fourth-power map of the circle corresponds to the fourth power in the
double loop space (`nullDoubleLoopFourth_natural`), so the ordinary cone maps of the iterated
family vanish in the required range (`fourthCone_zero`).
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicTopology Topology
open TopComb TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.FourthCone
open TopComb.BorelDimension (conePairTop)
open TopComb.Volovikov.Periodicity (Fp)

namespace TopComb.Hedetniemi.FourthCone

lemma square_conj (k : ℕ) (γ : Path (basedEnd circlePt k) (basedEnd circlePt k)) :
    doubleLoopSquare k (basedFamilyDoubleLoop k γ) =
    basedFamilyDoubleLoop k (loopPrecomp circleSquare circleSquare_fixed γ) := by
  change basedFamilyDoubleLoop k (loopPrecomp circleSquare circleSquare_fixed
    ((basedFamilyDoubleLoop k).symm (basedFamilyDoubleLoop k γ)))=_
  rw [Homeomorph.symm_apply_apply]

lemma fourth_eval (k : ℕ) (γ : DoubleLoop k) :
    doubleLoopFourth k γ = doubleLoopSquare k (doubleLoopSquare k γ) := rfl

lemma fourth_conj_aux (k : ℕ) (γ : Path (basedEnd circlePt k) (basedEnd circlePt k)) :
    doubleLoopSquare k (doubleLoopSquare k (basedFamilyDoubleLoop k γ)) =
    basedFamilyDoubleLoop k (loopPrecomp circleSquare circleSquare_fixed
      (loopPrecomp circleSquare circleSquare_fixed γ)) :=
  (congrArg (doubleLoopSquare k) (square_conj k γ)).trans (square_conj k _)

lemma fourth_conj (k : ℕ) (γ : Path (basedEnd circlePt k) (basedEnd circlePt k)) :
    doubleLoopFourth k (basedFamilyDoubleLoop k γ) =
    basedFamilyDoubleLoop k (loopPrecomp circleFourth circleFourth_fixed γ) :=
  (fourth_eval k _).trans ((fourth_conj_aux k γ).trans
    (congrArg (basedFamilyDoubleLoop k) (loopPrecomp_fourth γ).symm))

lemma nullDoubleLoopFor_eval (u : C(FixedCircle,FixedCircle)) (hu : u circlePt=circlePt)
    (d : ℕ) (z : TopComb.Examples.Sphere d) (j : ℕ) (H : Pj circlePt u (d+1) j) :
    nullDoubleLoopFor u hu d z j H =
      basedFamilyDoubleLoop (d+1) (nullToLoop u hu d z j H) := rfl

set_option maxHeartbeats 2000000 in
theorem nullDoubleLoopFourth_natural (d : ℕ) (z : TopComb.Examples.Sphere d) (j : ℕ)
    (H : Pj circlePt circleFourth (d+1) j) :
    nullDoubleLoopFor circleFourth circleFourth_fixed d z (j+1)
        (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j H) =
      doubleLoopFourth (d+1) (nullDoubleLoopFor circleFourth circleFourth_fixed d z j H) := by
  let γ := nullToLoop circleFourth circleFourth_fixed d z j H
  let e := basedFamilyDoubleLoop (d+1)
  have h1 := nullDoubleLoopFor_eval circleFourth circleFourth_fixed d z (j+1)
    (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j H)
  have h2 := congrArg e (nullToLoop_natural circleFourth circleFourth_fixed d z j H)
  have h3 := (fourth_conj (d+1) γ).symm
  have h4 := congrArg (doubleLoopFourth (d+1))
    (nullDoubleLoopFor_eval circleFourth circleFourth_fixed d z j H).symm
  exact h1.trans (h2.trans (h3.trans h4))

theorem fourthCone_zero (d : ℕ) (hd : 1≤d) (z : TopComb.Examples.Sphere d)
    (j n : ℕ) (hn : n≤4*d)
    (a : (conePairTop C2 (Pj circlePt circleFourth (d+1) (j+1))).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap
      (ordinaryConePairMap (nextEquiv circlePt circleFourth circleFourth_fixed (d+1) j)) n a=0 :=
  fourthCone_zero_from_naturality d hd z j n hn (nullDoubleLoopFourth_natural d z j) a

end TopComb.Hedetniemi.FourthCone
