import SphericalRips.RipsS2HomChange
import SphericalRips.RipsMarkLadderTetGeo
import SphericalRips.RipsStackRelMain

/-!
# The homotopy types and the homology table of `VR(S²; r)` (`thm:main-s2`, `tab:homology`)

Manuscript, Theorem `thm:main-s2` and Table `tab:homology`. The results of `RipsS2HomModels`,
`RipsS2HomNine`, `RipsS2HomTable` and `RipsS2HomChange` are stated there from named inputs. Here
the proved inputs are substituted:

* `MarkLadder.s2WIdent : S2WIdent` and `MarkLadder.s2WIdentFive : S2WIdentFive` (the homology form
  of `thm:marked`, module `RipsMarkLadderTetGeo`);
* `StackRel.stackRelFour : StackRelFour` and `StackRel.stackRelHigh : StackRelHigh` (the relative
  groups of the stack bundle, `eq:stackrel`, module `RipsStackRelMain`);
* `Small.sphereTypeUpTo_r3 : Small.SphereTypeUpTo 2 (rP 3)` (`VR(S²; r) ≃ S²` for `0 < r ≤ r₃`,
  module `RipsSmallType`).

Each `*_uncond` theorem is the corresponding statement of `SphericalRips.S2Hom` with these
hypotheses removed.

* `thm_main_s2_changes_uncond`: the homotopy type of `VR(S²; r)` changes exactly at
  `r₃ < r₅ < r₇ < r₉` in the range `0 < r < r₉ + η₉`, and the inclusions are homotopy
  equivalences between these scales.
* `Y5_homology_uncond`, `Y5_homology_three_uncond`, `Y7_homology_uncond`,
  `Y9zero_homology_uncond` (`prop:Wpmodels`), `Y9_homology_high_uncond` (`prop:Y9hom` in degrees
  at least five).
* `thm_main_s2_table_uncond`: rows 1 to 3 of `tab:homology` and row 4 in degrees at least eight.
* `thm_main_s2`: Theorem `thm:main-s2` as stated in the manuscript, together with the sphere type
  on `(0, r₃]`, the types on the four intervals after `r₃, r₅, r₇, r₉` and the table.

The statements here keep two propositions as explicit premises: `StackSphereBoundary`
(`prop:stacksphere`) and `RotationSweepOrderTwo` (`prop:sweep`). They are used only for the groups
`H₂`, `H₃`, `H₄` of `Y^{(9)}` (`Y9_homology_of_sweep`), hence for row 4 of the table in degrees
`5`, `6`, `7` and its connectivity `5`; the statement that the type changes exactly at
`r₃ < r₅ < r₇ < r₉` does not use them. Both are proved, as `StackTrans.stackSphereBoundary` and
`SweepLaw.rotationSweepOrderTwo`, and the module `RipsMainS2` substitutes them: `prop:Y9hom`, the
full table and Theorem `thm:main-s2` with no hypothesis are `S2Hom.Y9_homology_uncond`,
`S2Hom.thm_main_s2_table_full` and `S2Hom.thm_main_s2_full`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti Real
open TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open SphericalRips.Attach SphericalRips.Conn SphericalRips.Marked SphericalRips.Law

namespace SphericalRips.S2Hom

/-! ### The homology of the models (`prop:Wpmodels`, `prop:Y9hom`) -/

/-- **`prop:Wpmodels`, first row, degree three**: `H₃(Y^{(5)}) ≅ ℤ ⊕ ℤ/2`. -/
theorem Y5_homology_three_uncond : Nonempty (Hz Y5 3 ≃+ ℤ × ZMod 2) :=
  Y5_homology_three MarkLadder.s2WIdentFive

/-- **`prop:Wpmodels`, first row**: `H₁(Y^{(5)}) = 0`, `H₂ ≅ ℤ`, `H₄ = 0`, `H₅ ≅ ℤ`, `Hₖ = 0` for
`k ≥ 6` (and `H₃ ≅ ℤ ⊕ ℤ/2`, `Y5_homology_three_uncond`). -/
theorem Y5_homology_uncond :
    IsZero (Hz Y5 1) ∧ Nonempty (Hz Y5 2 ≃+ ℤ) ∧ IsZero (Hz Y5 4) ∧
      Nonempty (Hz Y5 5 ≃+ ℤ) ∧ ∀ k, 6 ≤ k → IsZero (Hz Y5 k) :=
  Y5_homology MarkLadder.s2WIdent

/-- **`prop:Wpmodels`, second row**: `H₁(Y^{(7)}) = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ/4`, `H₄ = 0`, `H₅ ≅ ℤ`,
`H₆ = 0`, `H₇ ≅ ℤ`, `Hₖ = 0` for `k ≥ 8`. -/
theorem Y7_homology_uncond :
    IsZero (Hz Y7 1) ∧ Nonempty (Hz Y7 2 ≃+ ℤ) ∧ Nonempty (Hz Y7 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y7 4) ∧ Nonempty (Hz Y7 5 ≃+ ℤ) ∧ IsZero (Hz Y7 6) ∧
      Nonempty (Hz Y7 7 ≃+ ℤ) ∧ ∀ k, 8 ≤ k → IsZero (Hz Y7 k) :=
  Y7_homology MarkLadder.s2WIdent

/-- **`prop:Wpmodels`, third row**: `H₁(Y^{(9)}_0) = 0`, `H₂ ≅ ℤ`, `H₃ ≅ ℤ/4`,
`H₄ = H₅ = H₆ = 0`, `H₇ ≅ ℤ`, `H₈ = 0`, `H₉ ≅ ℤ`, `Hₖ = 0` for `k ≥ 10`. -/
theorem Y9zero_homology_uncond :
    IsZero (Hz Y9zero 1) ∧ Nonempty (Hz Y9zero 2 ≃+ ℤ) ∧ Nonempty (Hz Y9zero 3 ≃+ ZMod 4) ∧
      IsZero (Hz Y9zero 4) ∧ IsZero (Hz Y9zero 5) ∧ IsZero (Hz Y9zero 6) ∧
      Nonempty (Hz Y9zero 7 ≃+ ℤ) ∧ IsZero (Hz Y9zero 8) ∧ Nonempty (Hz Y9zero 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9zero k) :=
  Y9zero_homology MarkLadder.s2WIdent

/-- **`prop:Y9hom` in degrees at least five**: `H₅(Y^{(9)}) = 0`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₈ = 0`,
`H₉ ≅ ℤ` and `Hₖ = 0` for `k ≥ 10`. -/
theorem Y9_homology_high_uncond :
    IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧ Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧
      Nonempty (Hz Y9 9 ≃+ ℤ) ∧ ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology_high MarkLadder.s2WIdent StackRel.stackRelHigh

/-- **Proposition `prop:Y9hom`**: the nonzero reduced integral homology groups of `Y^{(9)}` are
`H₃ ≅ ℤ/2`, `H₄ ≅ ℤ/3`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₉ ≅ ℤ`. Stated from `StackSphereBoundary`
(`prop:stacksphere`) and `RotationSweepOrderTwo` (`prop:sweep`), which enter only in degrees `2`,
`3`, `4`; both are proved (`StackTrans.stackSphereBoundary`, `SweepLaw.rotationSweepOrderTwo`),
and the form with no hypothesis is `Y9_homology_uncond` (module `RipsMainS2`). -/
theorem Y9_homology_of_sweep (hB : StackSphereBoundary) (hS : RotationSweepOrderTwo) :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology MarkLadder.s2WIdent StackRel.stackRelFour StackRel.stackRelHigh hB hS

/-! ### The table and the changes of type -/

/-- **Theorem `thm:main-s2`, Table `tab:homology`.** There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and
no stationary diameter in `(r₉, r₉ + η₉)` such that rows 1, 2 and 3 of the table hold on
`(r₃, r₅]`, `(r₅, r₇]` and `(r₇, r₉]`, the connectivity is `4` on `(r₅, r₉]`, and row 4 holds on
`(r₉, r₉ + η₉)` in degrees at least eight. Row 4 in full (degrees `5` to `7` and connectivity `5`)
is stated here from `StackSphereBoundary` (`prop:stacksphere`) and `RotationSweepOrderTwo`
(`prop:sweep`); both are proved, and the table with no hypothesis is `thm_main_s2_table_full`
(module `RipsMainS2`). -/
theorem thm_main_s2_table_uncond :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 → RowOne (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 9 → conn (VRs r h0) = (((4 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 → RowTwo (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 → RowThree (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFourHigh (VRs r h0)) ∧
      (StackSphereBoundary → RotationSweepOrderTwo →
        ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) := by
  obtain ⟨η, hη, hη2, hst, h1, hc, h2, h3, h4h, h4⟩ := thm_main_s2_table
  exact ⟨η, hη, hη2, hst, h1, hc, h2 MarkLadder.s2WIdent MarkLadder.s2WIdentFive,
    h3 MarkLadder.s2WIdent, h4h MarkLadder.s2WIdent StackRel.stackRelHigh,
    h4 MarkLadder.s2WIdent StackRel.stackRelFour StackRel.stackRelHigh⟩

/-- **Theorem `thm:main-s2`: the homotopy type of `VR(S²; r)` changes exactly at
`r₃ < r₅ < r₇ < r₉`**, each of which belongs to the interval on its left. There is `η₉ > 0` with
`r₉ + η₉ < 2π/3` and no stationary diameter in `(r₉, r₉ + η₉)` such that, for
`0 < r ≤ s < r₉ + η₉`, `VR(S²; r) ≃ VR(S²; s)` if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`,
satisfies `r ≤ r_p < s`; in that case the inclusion `VR(S²; r) ⊆ VR(S²; s)` is a homotopy
equivalence. -/
theorem thm_main_s2_changes_uncond :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty (ContinuousMap.HomotopyEquiv (VRs r hr) (VRs s hs)) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) :=
  thm_main_s2_changes MarkLadder.s2WIdent StackRel.stackRelHigh

/-- **Theorem `thm:main-s2`** (with Table `tab:homology`). There is `η₉ > 0` with
`r₉ + η₉ < 2π/3` and no stationary diameter in `(r₉, r₉ + η₉)` such that:

* `VR(S²; r) ≃ S²` for `0 < r ≤ r₃`;
* `VR(S²; r) ≃ S² ∗ Q₃` on `(r₃, r₅]`, `≃ S² ∗ Y^{(5)}` on `(r₅, r₇]`, `≃ S² ∗ Y^{(7)}` on
  `(r₇, r₉]` and `≃ S² ∗ Y^{(9)}` on `(r₉, r₉ + η₉)`;
* in the range `0 < r ≤ s < r₉ + η₉` the homotopy type changes exactly at `r₃ < r₅ < r₇ < r₉`:
  `VR(S²; r) ≃ VR(S²; s)` if and only if no `r_p`, `p ∈ {3, 5, 7, 9}`, satisfies `r ≤ r_p < s`,
  and then the inclusion is a homotopy equivalence;
* rows 1, 2 and 3 of the table hold on `(r₃, r₅]`, `(r₅, r₇]`, `(r₇, r₉]`, and row 4 holds on
  `(r₉, r₉ + η₉)` in degrees at least eight;
* row 4 holds in full (degrees `5` to `7` and connectivity `5`) given `StackSphereBoundary`
  (`prop:stacksphere`) and `RotationSweepOrderTwo` (`prop:sweep`).

Both propositions are proved (`StackTrans.stackSphereBoundary`, `SweepLaw.rotationSweepOrderTwo`);
the theorem with no hypothesis is `thm_main_s2_full` (module `RipsMainS2`). -/
theorem thm_main_s2 :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      Small.SphereTypeUpTo 2 (rP 3) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 →
        Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Q3))) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 →
        Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y5))) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 →
        Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y7))) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        Nonempty (ContinuousMap.HomotopyEquiv (VRs r h0) (QuotientJoin (Examples.Sphere 2) Y9))) ∧
      (∀ r s (hr : 0 < r) (hs : 0 < s), r ≤ s → s < rP 9 + η₉ →
        (Nonempty (ContinuousMap.HomotopyEquiv (VRs r hr) (VRs s hs)) ↔
          ∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s))) ∧
      (∀ r s, 0 < r → r ≤ s → s < rP 9 + η₉ →
        (∀ p ∈ ({3, 5, 7, 9} : Finset ℕ), ¬ (r ≤ rP p ∧ rP p < s)) → S2InclHE r s) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 → RowOne (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 → RowTwo (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 → RowThree (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFourHigh (VRs r h0)) ∧
      (StackSphereBoundary → RotationSweepOrderTwo →
        ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) := by
  obtain ⟨a, ha, -, hsa, t1, t2, t3, t4, -⟩ := thm_s2types_models
  obtain ⟨b, hb, -, -, hch, hin⟩ := thm_main_s2_changes_uncond
  obtain ⟨c, hc, hc2, -, r1, -, r2, r3, r4h, r4⟩ := thm_main_s2_table_uncond
  have hηa : min a (min b c) ≤ a := min_le_left _ _
  have hηb : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hηc : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), by linarith,
    fun D h1 h2 => hsa D h1 (by linarith), Small.sphereTypeUpTo_r3, t1, t2, t3,
    fun r h0 h1 h2 => t4 r h0 h1 (by linarith),
    fun r s hr hs hrs h => hch r s hr hs hrs (by linarith),
    fun r s hr hrs h => hin r s hr hrs (by linarith), r1, r2, r3,
    fun r h0 h1 h2 => r4h r h0 h1 (by linarith),
    fun hB hS r h0 h1 h2 => r4 hB hS r h0 h1 (by linarith)⟩

end SphericalRips.S2Hom
