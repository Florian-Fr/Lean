module

public import TopComb.Hedetniemi.Interfaces
public import TopComb.Hedetniemi.Height.SignConeTransfer
public import TopComb.Hedetniemi.Gysin.SignGysin
public import TopComb.Hedetniemi.Gysin.SquareCone
public import TopComb.Hedetniemi.Endgame.NullFamilyDetector
public import TopComb.Hedetniemi.Endgame.NullCompact

/-!
# The height of the nullhomotopy family for all parameters

Suppose that the `k`-fold sum of the tautological line bundle over `ℝP^{b-1}` is trivial and that
the squaring map of `Ω² S^{k+1}` is zero in positive mod-two cohomology. Then every step of the
sequence `P_0 → P_1 → ...` raises the degree of the nonzero power of the characteristic class by
`b`, so that `w ^ (k - 1 + r * b)` is nonzero on `P_r` (`sign_baseClass_injective`), and a finite
free simplicial complex over `P_r` has height at least `k - 1 + r * b`
(`heightInput_of_squaringVanishes`).
-/

@[expose] public section

noncomputable section
open CategoryTheory TauCeti AlgebraicTopology
open TopComb.Hedetniemi.Height
open TopComb.Volovikov.Periodicity (Fp)
open TopComb.CyclicCohomologyRing (Coh sPow sPow_ne_zero)
open TopComb.BorelEuler (baseClass)
open TopComb.BorelDimension (conePairTop)

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  TopComb.Hedetniemi.Endgame.nullUnitsAction

namespace TopComb.Hedetniemi

/-- The maps of ordinary cone pairs of the squaring family are zero in relative cohomology if the
squaring map of the double loop space is zero in positive degrees. -/
theorem squareCone_zero_of_squaringVanishes (d : ℕ) (hd : 1 ≤ d) (hsq : SquaringVanishes (d + 1))
    (j n : ℕ)
    (a : (conePairTop C2 (Pj circlePt circleSquare (d + 1) (j + 1))).singularCohomology
      (Fp 2) (ZMod 2) (Fp 2) n) :
    TopPair.singularCohomologyMap
      (TopComb.Hedetniemi.FourthCone.ordinaryConePairMap
        (nextEquiv circlePt circleSquare circleSquare_fixed (d + 1) j)) n a = 0 := by
  let z : TopComb.Examples.Sphere d := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : PathConnectedSpace (DoubleLoop (d + 1)) := doubleLoop_pathConnected _ (by omega)
  have : PathConnectedSpace (Pj circlePt circleSquare (d + 1) j) :=
    (nullDoubleLoop d z j).symm.pathConnectedSpace
  apply TopComb.Hedetniemi.FourthCone.ordinaryConePull_zero_low _ (n + 1) n (by omega) _ a
  intro i hi _ x
  exact TopComb.Hedetniemi.FourthCone.transport_zero
    (nullDoubleLoop d z j) (nullDoubleLoop d z (j + 1))
    (nextEquiv circlePt circleSquare circleSquare_fixed (d + 1) j).toContinuousMap
    (doubleLoopSquare (d + 1)) (nullDoubleLoop_natural d z j) i (hsq i hi) x

/-- Under the hypotheses of Lemma 7 of *Counterexamples to the topological Hedetniemi conjecture*,
the pullback of a relative class along `P_j → P_{j+1}` is divisible by `w^{d+1}`. -/
theorem sign_actualDrop {m d : ℕ} (hm : 1 ≤ m) (F : SignLines.OrthogonalFamily (m + 1) d)
    (hsq : SquaringVanishes (m + 1)) (s : Coh 2 1) (hs : s ≠ 0) (j : ℕ) :
    ActualDrop (nextEquiv circlePt circleSquare circleSquare_fixed (m + 1) j) (d + 1)
      (sPow 2 s (d + 1)) := by
  refine actualDrop_of_restriction (TopComb.Examples.Sphere d) _ _ _
    (fun i z hz => SignGysin.sign_cone_gysin d _ s hs i z hz) fun i z => ?_
  exact SignLines.restrictedPull_zero_of_ordinaryConePull_zero_at F circleSquare circleSquare_fixed
    j i (fun n _ a => squareCone_zero_of_squaringVanishes m hm hsq j n a) z

/-- The cohomology of the classifying space injects into the equivariant cohomology of `P_r` in
degree `m + r * (d + 1)`. -/
theorem sign_baseClass_injective {m d : ℕ} (hm : 1 ≤ m) (F : SignLines.OrthogonalFamily (m + 1) d)
    (hsq : SquaringVanishes (m + 1)) (r : ℕ) :
    Function.Injective (baseClass 2 (Pj circlePt circleSquare (m + 1) r) (m + r * (d + 1))) := by
  have hdim : Module.finrank (ZMod 2) (Coh 2 1) = 1 := TopComb.CyclicCohomologyRing.finrank_coh 2 1
  have hnt : Nontrivial (Coh 2 1) := (Module.finrank_pos_iff (R := ZMod 2)).mp (by omega)
  obtain ⟨s, hs⟩ := exists_ne (0 : Coh 2 1)
  exact actual_height_under_drop circlePt circleSquare circleSquare_fixed m (d + 1) r _
    fun j _ => sign_actualDrop hm F hsq s hs j

/-- **Proposition 5 of *Counterexamples to the topological Hedetniemi conjecture*.** Let `k ≥ 3` and
`b ≥ 1`, suppose that the `k`-fold sum of the tautological line bundle over `ℝP^{b-1}` is trivial,
and that the squaring map of `Ω² S^{k+1}` is zero in positive mod-two cohomology (Lemma 6). Then for
every `r` there is a finite free simplicial `ℤ/2`-complex of height at least `k - 1 + r * b` with an
equivariant map to the space `P_r` of nullhomotopies. -/
theorem heightInput_of_squaringVanishes {k b : ℕ} (hk : 3 ≤ k) (hb : 1 ≤ b)
    (hF : TrivialSignBundle k b) (hsq : SquaringVanishes k) (r : ℕ) : HeightInput k b r := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  obtain ⟨F, hF, hn⟩ := hF
  have hinj := sign_baseClass_injective (by omega) ⟨F, hF, hn⟩ hsq r
  have hdim := TopComb.CyclicCohomologyRing.finrank_coh 2 (m + r * (d + 1))
  have hnt : Nontrivial (Coh 2 (m + r * (d + 1))) :=
    (Module.finrank_pos_iff (R := ZMod 2)).mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : Coh 2 (m + r * (d + 1)))
  have hfree := Endgame.Pj_square_flip_free (m + 1) r
  have hpos : 0 < m + r * (d + 1) := by omega
  have hh := Endgame.null_height_of_baseClass circlePt (iterateCircle circleSquare r) (m + 1)
    (m + r * (d + 1)) hpos hfree u fun h => hu (hinj (h.trans (map_zero _).symm))
  obtain ⟨T, iT, aT, K, hK, hKf, hKh, ⟨f⟩⟩ :=
    Endgame.finite_null_detector circlePt (iterateCircle circleSquare r) (m + 1)
      (m + r * (d + 1)) hpos hfree hh
  refine ⟨T, iT, aT, K, hK, hKf, hKh, f.toContinuousMap, fun x => ?_⟩
  exact (f.map_smul (-1) x).trans (Endgame.nullUnits_neg _ _ _ _)

end TopComb.Hedetniemi
