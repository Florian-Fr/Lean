import SphericalRips.RipsMarkedNine
import SphericalRips.RipsRightMultiNine

/-!
# The homotopy types of `VR(S²; r)` up to `r₉ + η₉` with the attachment models

Manuscript, Theorem `thm:s2types` with `Y^{(5)} = Y_3`, `Y^{(7)} = Y^{(5)} ∪_{f₇} D₇` and
`Y^{(9)} = Y^{(7)} ∪_{f_s} D_s ∪_{f₉} D₉` (Propositions `prop:third` and `prop:fourth`).

* `s2LevelData_nine`: the level data of Corollary `cor:rightplateau` at `r₉` for `Y^{(9)}`
  (Proposition `prop:right` at `r₉`, where the rigid configurations are `Σ` and the nonagon
  pyramid, and the padding equivalences of Proposition `prop:fourth`);
* `s2RightModel_nine`: `VR(S²; r) ≃ S² ∗ Y^{(9)}` just to the right of `r₉`, for `Y^{(9)}` of CW
  homotopy type;
* `thm_s2types_marked`: **Theorem `thm:s2types`** for the spaces `Y_3`, `Y^{(7)}`, `Y^{(9)}`,
  assuming that they have CW homotopy type.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open scoped ContinuousMap

namespace SphericalRips.Marked

open SphericalRips.Attach SphericalRips.Law

/-- **The level data at `r₉`**: `S2LevelData (rP 9) Y^{(9)}`. -/
theorem s2LevelData_nine : S2LevelData (rP 9) Y9 := s2LevelData_rP_nine s2LawModel_nine

/-- **Right model at `r₉`**: if `Y^{(9)}` has CW homotopy type, then `VR(S²; r) ≃ S² ∗ Y^{(9)}`
just to the right of `r₉`. -/
theorem s2RightModel_nine (hY : TauCeti.CWType Y9) : S2RightModel (rP 9) Y9 :=
  s2RightModel_of_levelData s2LevelData_nine

/-- **Theorem `thm:s2types`** with the attachment models: if `Y_3`, `Y^{(7)}` and `Y^{(9)}` have
CW homotopy type, there is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no stationary diameter in
`(r₉, r₉ + η₉)` such that `VR(S²; r) ≃ S² ∗ Q₃` for `r₃ < r ≤ r₅`, `≃ S² ∗ Y_3` for
`r₅ < r ≤ r₇`, `≃ S² ∗ Y^{(7)}` for `r₇ < r ≤ r₉` and `≃ S² ∗ Y^{(9)}` for `r₉ < r < r₉ + η₉`,
and the inclusions between scales in each of these intervals are homotopy equivalences. -/
theorem thm_s2types_marked (h₃ : TauCeti.CWType (Yd (k := 1) le_rfl))
    (h₇ : TauCeti.CWType Y7) (h₉ : TauCeti.CWType Y9) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (Yd (k := 1) le_rfl))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y7)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y9)) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) :=
  thm_s2types_of_levels s2LevelData_rP_five s2LevelData_seven s2LevelData_nine

end SphericalRips.Marked
