import SphericalRips.RipsS2TypesThm
import SphericalRips.RipsRightStar

/-!
# Theorem `thm:s2types`: the right models level by level

Corollary `cor:rightplateau` is proved in this package one level at a time, under the hypotheses
`RightPlateauHyp 2 t ε m` (module `RipsRightPlateau`). Among them, the level inclusions
`B'_N(t) ↪ B'_N(b)`, `b ∈ (t, t + ε)`, are homotopy equivalences (Proposition `prop:right`);
`bLaw_right_rigid` (module `RipsRightLevel`) provides this at a level with a single rigid
configuration. This module restates the law-space input of Theorem `thm:s2types` in that
per-level form. The statement for every level at once is `RightPlateauS2` (module
`RipsS2TypesThm`), which the package does not prove.

* `S2LevelData t Y`: for some `ε > 0` and `m`, `RightPlateauHyp 2 t ε m` holds and
  `B'_m(t) ≃ Y`.
* `s2RightModel_of_rightPlateauHyp`, `s2RightModel_of_levelData`: Corollary `cor:rightplateau` at
  one level gives `S2RightModel t Y` when `Y` has CW homotopy type.
* `thm_s2types_of_levels`: Theorem `thm:s2types` from the level data at `r₅`, `r₇`, `r₉`.
* At `r₅ = r*_2`: `s2LevelData_rP_five` and `s2LawModel_rP_five` hold with `Y = Y_3`, and
  `s2RightModel_rP_five` follows when `Y_3` has CW homotopy type (as in Theorem `thm:second`).

The level data at `r₇` and `r₉` are hypotheses of `thm_s2types_of_levels`. They are proved in
later modules: at `r₇` by `Marked.s2LevelData_seven`, and at `r₉`, where two rigid configurations
occur (`Σ` and the nonagon pyramid, `not_condNine_iff`), the level data reduce to the law-space
model `S2LawModel (rP 9)` (`s2LevelData_rP_nine`, module `RipsRightMultiNine`), which is proved by
`Marked.s2LawModel_nine`.
-/

noncomputable section

open Real TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open scoped ContinuousMap

namespace SphericalRips.Law

open Attach

/-- The law-space input of Corollary `cor:rightplateau` on `S²` at one level `t`: for some
`ε > 0` and `m`, the hypotheses `RightPlateauHyp 2 t ε m` hold and `B'_m(t) ≃ Y`. -/
def S2LevelData (t : ℝ) (Y : Type) [TopologicalSpace Y] : Prop :=
  ∃ ε > 0, ∃ m, RightPlateauHyp 2 t ε m ∧
    Nonempty ((BLaw 3 m (-cos t) fun _ => True) ≃ₕ Y)

/-- **Corollary `cor:rightplateau` on `S²` at one level**: under `RightPlateauHyp 2 t ε m` with
`ε > 0`, if `B'_m(t) ≃ Y` and `Y` has CW homotopy type, then `VR(S²; r) ≃ S² ∗ Y` for
`r ∈ (t, t + ε)`. -/
theorem s2RightModel_of_rightPlateauHyp {t ε : ℝ} {m : ℕ} (H : RightPlateauHyp 2 t ε m)
    (hε : 0 < ε) {Y : Type} [TopologicalSpace Y] [TauCeti.CWType Y]
    (e : (BLaw 3 m (-cos t) fun _ => True) ≃ₕ Y) : S2RightModel t Y := by
  have : TauCeti.CWType (BLaw 3 m (-cos t) fun _ => True) := e.cwType
  refine ⟨ε, hε, fun r h0 htr hr => ?_⟩
  obtain ⟨f⟩ := right_plateau H h0 htr hr
  exact ⟨f.trans (joinHomotopyEquivRight _ e)⟩

/-- The level data give the right model, for `Y` of CW homotopy type. -/
theorem s2RightModel_of_levelData {t : ℝ} {Y : Type} [TopologicalSpace Y] [TauCeti.CWType Y]
    (h : S2LevelData t Y) : S2RightModel t Y := by
  obtain ⟨ε, hε, m, H, ⟨e⟩⟩ := h
  exact s2RightModel_of_rightPlateauHyp H hε e

/-- **Theorem `thm:s2types` from the level data** at `r₅`, `r₇`, `r₉` (`S2LevelData`), for
spaces `Y₅`, `Y₇`, `Y₉` of CW homotopy type: there is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no
stationary diameter in `(r₉, r₉ + η₉)` such that
`VR(S²; r) ≃ S² ∗ Q₃` for `r₃ < r ≤ r₅`, `≃ S² ∗ Y₅` for `r₅ < r ≤ r₇`, `≃ S² ∗ Y₇` for
`r₇ < r ≤ r₉` and `≃ S² ∗ Y₉` for `r₉ < r < r₉ + η₉`, and the inclusions between scales in each
of these intervals are homotopy equivalences. At `r₅` the level data hold with `Y₅ = Y_3`
(`s2LevelData_rP_five`). -/
theorem thm_s2types_of_levels {Y₅ Y₇ Y₉ : Type} [TopologicalSpace Y₅]
    [TopologicalSpace Y₇] [TopologicalSpace Y₉]
    [TauCeti.CWType Y₅] [TauCeti.CWType Y₇] [TauCeti.CWType Y₉]
    (h₅ : S2LevelData (rP 5) Y₅) (h₇ : S2LevelData (rP 7) Y₇) (h₉ : S2LevelData (rP 9) Y₉) :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) (RegularFrame.SimplexRotationQuotient 2))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₅)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₇)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty ((vietorisRipsComplex (GeoSphere 2) r h0).Realization ≃ₕ
          QuotientJoin (TopComb.Examples.Sphere 2) Y₉)) ∧
      (∀ r s, rP 3 < r → r ≤ s → s ≤ rP 5 → S2InclHE r s) ∧
      (∀ r s, rP 5 < r → r ≤ s → s ≤ rP 7 → S2InclHE r s) ∧
      (∀ r s, rP 7 < r → r ≤ s → s ≤ rP 9 → S2InclHE r s) ∧
      (∀ r s, rP 9 < r → r ≤ s → s < rP 9 + η₉ → S2InclHE r s) :=
  thm_s2types_uncond (s2RightModel_of_levelData h₅) (s2RightModel_of_levelData h₇)
    (s2RightModel_of_levelData h₉)

/-! ## The level `r₅` -/

/-- **Level data at `r₅`**: `RightPlateauHyp 2 r₅ ε 6` for some `ε > 0` and `B'_6(r₅) ≃ Y_3`
(`rightPlateauHyp_rStar`, `exists_homotopyEquiv_Yd`, `r₅ = r*_2`). -/
theorem s2LevelData_rP_five : S2LevelData (rP 5) (Yd (k := 1) le_rfl) := by
  obtain ⟨ε, hε, -, H⟩ := rightPlateauHyp_rStar (k := 1) le_rfl
  obtain ⟨e, -⟩ := exists_homotopyEquiv_Yd (k := 1) le_rfl (N := 6) le_rfl
  rw [rP_five]
  exact ⟨ε, hε, 6, H, ⟨e⟩⟩

/-- The law-space model at `r*_2`, for any name `a` of that level. -/
theorem s2LawModel_rStar_two (a : ℝ) (ha : a = rStar 2) (hα : BandParam 3 (-cos a)) :
    S2LawModel a hα (Yd (k := 1) le_rfl) := by
  subst ha
  refine ⟨6, by norm_num, fun N hN => ?_, ?_⟩
  · exact exists_homotopyEquiv_pad_rStar (k := 1) le_rfl (N := N) hN
  · obtain ⟨e, -⟩ := exists_homotopyEquiv_Yd (k := 1) le_rfl (N := 6) le_rfl
    exact ⟨e⟩

/-- **Law-space model at `r₅`**: `S2LawModel (rP 5) _ Y_3` holds (padding at `r*_2` and
`B'_6(r*_2) ≃ Y_3`). -/
theorem s2LawModel_rP_five :
    S2LawModel (rP 5) (bandParam_rP (by norm_num)) (Yd (k := 1) le_rfl) :=
  s2LawModel_rStar_two _ rP_five _

/-- **Right model at `r₅`** (Theorem `thm:second` on `S²`): if `Y_3` has CW homotopy type, then
`VR(S²; r) ≃ S² ∗ Y_3` just to the right of `r₅`. -/
theorem s2RightModel_rP_five (hY : TauCeti.CWType (Yd (k := 1) le_rfl)) :
    S2RightModel (rP 5) (Yd (k := 1) le_rfl) :=
  s2RightModel_of_levelData s2LevelData_rP_five

end SphericalRips.Law
