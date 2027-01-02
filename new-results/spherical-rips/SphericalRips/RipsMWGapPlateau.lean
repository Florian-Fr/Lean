import SphericalRips.RipsJoinPlateau
import SphericalRips.RipsMWGapMain

/-!
# Theorem `thm:firstplateau` without cited inputs

The gap criterion `MWCriterion n` is a theorem (`mwCriterion`, module `RipsMWGapMain`), so the
inclusion and homotopy-type parts of Theorem `thm:firstplateau` (first line of Theorem
`thm:main-drop`) hold unconditionally. The statements are those of `first_plateau_inclusion`
(`RipsFinal`), `firstPlateau_inclusion` (`RipsGapPlateau`),
`first_plateau_homotopyEquiv_simplexJoin` and `first_plateau_homotopyEquiv` (`RipsJoinPlateau`)
with the hypothesis `MWCriterion n` removed.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open scoped ContinuousMap

namespace SphericalRips

/-- **Theorem `thm:firstplateau`, inclusion part** (no cited input): for `n ≥ 2` and
`ζ_n < r ≤ s ≤ r*_n`, the inclusion of strict Vietoris–Rips complexes
`VR(S^n; r) ↪ VR(S^n; s)` (weak realizations) is a homotopy equivalence. -/
theorem first_plateau_inclusion_uncond {n : ℕ} (hn : 2 ≤ n) {r s : ℝ}
    (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  first_plateau_inclusion hn (mwCriterion n) hr hrs hs

/-- **Theorem `thm:firstplateau`, inclusion part, from the stationary gap** (no cited input): the
statement of `firstPlateau_inclusion` (`RipsGapPlateau`) without the hypothesis `MWCriterion n`.
For `n ≥ 2`, the pentagon threshold `PentagonBound n` and `ζ_n < r ≤ s ≤ r*_n`, the inclusion of
strict Vietoris–Rips complexes `VR(S^n; r) ↪ VR(S^n; s)` is a homotopy equivalence. -/
theorem firstPlateau_inclusion_uncond {n : ℕ} (hn : 2 ≤ n)
    (hP : PentagonBound n) {r s : ℝ} (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) :=
  firstPlateau_inclusion hn (mwCriterion n) hP hr hrs hs

/-- **Theorem `thm:firstplateau`, homotopy type, join form** (no cited input): for `n ≥ 2` and
`ζ_n < r ≤ r*_n`, `VR(S^n; r)` is homotopy equivalent to the join `S^n ∗ F_n`. -/
theorem first_plateau_homotopyEquiv_simplexJoin_uncond {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : zeta n < r) (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r h0).Realization ≃ₕ SimplexJoin n) :=
  first_plateau_homotopyEquiv_simplexJoin hn (mwCriterion n) hr hrs h0

/-- **Theorem `thm:firstplateau`** (and the first line of Theorem `thm:main-drop`), with no cited
input: for `n ≥ 2` and `ζ_n < r ≤ r*_n`, `VR(S^n; r) ≃ S^n ∗ SO(n+1)/A_{n+2}` (weak realization
of the strict complex; the closed endpoint `r = r*_n` is included). -/
theorem first_plateau_homotopyEquiv_uncond {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : zeta n < r) (hrs : r ≤ rStar n) (h0 : 0 < r) :
    Nonempty ((vietorisRipsComplex (GeoSphere n) r h0).Realization ≃ₕ
      QuotientJoin (TopComb.Examples.Sphere n) (RegularFrame.SimplexRotationQuotient n)) :=
  first_plateau_homotopyEquiv hn (mwCriterion n) hr hrs h0

end SphericalRips
