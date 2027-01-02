import SphericalRips.RipsGap
import SphericalRips.RipsVR

/-!
# The first plateau from the stationary gap (Theorem `thm:firstplateau`, inclusion part)

Manuscript, Theorem `thm:firstplateau`: for `n ≥ 2` and `ζ_n < r < s ≤ r*_n` the inclusion
`VR(S^n; r) ↪ VR(S^n; s)` is a homotopy equivalence. The manuscript derives this from the gap
criterion (MW1) and Theorem `thm:gap`. Here both inputs are explicit hypotheses: the gap
criterion is `MWCriterion n` (Mémoli–Wang, Cor. 3.19(i) with Prop. 4.2), which is proved as
`mwCriterion` (`RipsMWGapMain`; hypothesis-free forms `_uncond` in `RipsMWGapPlateau`), and the
pentagon threshold is `PentagonBound n` (Theorem `thm:pent`), which is a theorem
(`pentagonBound`); `first_plateau_inclusion` in `RipsFinal` depends on `MWCriterion n` only.
The identification `VR(S^n; r) ≃ S^n * Q_d` is proved as `first_plateau_homotopyEquiv_uncond`
(`RipsMWGapPlateau`); the identification `Z_r ≃ Q_d` of Theorem `thm:initial` is not
formalized.
-/

noncomputable section

open Real TopComb.Rips AbstractSimplicialComplex

namespace SphericalRips

/-- **Theorem `thm:firstplateau`, inclusion part** (given the gap criterion and the pentagon
threshold; the latter is discharged in `first_plateau_inclusion`): for `n ≥ 2` and
`ζ_n < r ≤ s ≤ r*_n`, the inclusion of strict Vietoris–Rips complexes
`VR(S^n; r) ↪ VR(S^n; s)` is a homotopy equivalence. -/
theorem firstPlateau_inclusion {n : ℕ} (hn : 2 ≤ n) (hMW : MWCriterion n)
    (hP : PentagonBound n) {r s : ℝ} (hr : zeta n < r) (hrs : r ≤ s) (hs : s ≤ rStar n) :
    ∃ (h0 : 0 < r),
      ∃ e : ContinuousMap.HomotopyEquiv (vietorisRipsComplex (GeoSphere n) r h0).Realization
          (vietorisRipsComplex (GeoSphere n) s (h0.trans_le hrs)).Realization,
        ⇑e.toFun = realizationMap (vietorisRipsComplex_mono _ h0 (h0.trans_le hrs) hrs) := by
  have h0 : 0 < r := lt_of_le_of_lt (arccos_nonneg _) hr
  exact ⟨h0, hMW r s h0 hrs (hs.trans (rStar_lt_pi (by omega)).le) fun D hD1 hD2 =>
    not_stationaryDiam_of_lt_rStar hn hP (hr.trans_le hD1) (hD2.trans_le hs)⟩

end SphericalRips
