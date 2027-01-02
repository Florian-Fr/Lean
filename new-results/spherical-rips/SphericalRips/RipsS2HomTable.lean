import SphericalRips.RipsS2HomNine

/-!
# The homology table of `VR(S²; r)` (`thm:main-s2`, `tab:homology`)

Manuscript, Theorem `thm:main-s2` and Table `tab:homology`. By `thm:s2types`
(`Marked.thm_s2types_models`), `VR(S²; r) ≃ S² ∗ Y` on the four intervals after `r₃, r₅, r₇, r₉`,
with `Y = Q₃, Y^{(5)} = Y₃, Y^{(7)}, Y^{(9)}`. The join with `S²` is `3`-connected for a
path-connected `Y` and shifts reduced integral homology by three (`join_shift`). With the homology
of `Q₃` (`lem:Qhom`) and of the models (`prop:Wpmodels`, `prop:Y9hom`) this gives the rows of the
table, each with the connectivity (Hurewicz):

| interval | conn | nonzero reduced integral homology |
|---|---|---|
| `r₃ < r ≤ r₅` | 3 | `H₄ ≅ ℤ/3`, `H₆ ≅ ℤ` |
| `r₅ < r ≤ r₇` | 4 | `H₅ ≅ ℤ`, `H₆ ≅ ℤ ⊕ ℤ/2`, `H₈ ≅ ℤ` |
| `r₇ < r ≤ r₉` | 4 | `H₅ ≅ ℤ`, `H₆ ≅ ℤ/4`, `H₈ ≅ ℤ`, `H₁₀ ≅ ℤ` |
| `r₉ < r < r₉ + η₉` | 5 | `H₆ ≅ ℤ/2`, `H₇ ≅ ℤ/3`, `H₉ ≅ ℤ`, `H₁₀ ≅ ℤ`, `H₁₂ ≅ ℤ` |

* `row_one_of`: the first row, with no further input.
* `row_two_of`, `row_three_of`: from the identification with the marked-apex models (`S2WIdent`,
  `S2WIdentFive` for the group `H₆ ≅ ℤ ⊕ ℤ/2`); the connectivity `4` needs no input.
* `row_four_of`: from `S2WIdent` and the stack inputs of `RipsS2HomNine`; `row_four_high_of`: the
  groups in degrees `≥ 8` from `S2WIdent` and `StackRelHigh` alone.
* `thm_main_s2_table`: the table, packaged with the scale `η₉` of `thm:s2types`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti Real
open TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open SphericalRips.Attach SphericalRips.Conn SphericalRips.Marked

namespace SphericalRips.S2Hom

/-- The realization of the strict Rips complex `VR(S²; r)`. -/
abbrev VRs (r : ℝ) (h0 : 0 < r) : Type := (vietorisRipsComplex (GeoSphere 2) r h0).Realization

/-- The space `Q₃ = SO(3)/A₄`. -/
abbrev Q3 : Type := RegularFrame.SimplexRotationQuotient 2

/-! ### The join with `S²` -/

section Join

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
  [Nonempty Z] [PathConnectedSpace Z]

/-- **The homology of a space `X ≃ S² ∗ Z`**: `Hⱼ(X) = 0` for `1 ≤ j ≤ 3` and
`H_{k+4}(X) ≅ H_{k+1}(Z)`. -/
theorem join_shift (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Z)) :
    (∀ j, 1 ≤ j → j ≤ 3 → IsZero (Hz X j)) ∧ ∀ k, Nonempty (Hz X (k + 4) ≃+ Hz Z (k + 1)) :=
  ⟨fun j h1 h3 => (isZero_sphereJoin_homology_of_le 2 Z h1 h3).of_iso (hzIsoOfHomotopyEquiv e j),
    fun k => ⟨addEquivOfIso (homologyIsoOfHomotopyEquiv Z e k)⟩⟩

/-- `Hⱼ(X) ≅ H_{j-3}(Z)` for `j ≥ 4`. -/
theorem shift_equiv (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Z))
    (j : ℕ) (hj : 4 ≤ j) : Nonempty (Hz X j ≃+ Hz Z (j - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j - 4, by omega⟩
  rw [show k + 4 - 3 = k + 1 by omega]
  exact (join_shift e).2 k

/-- Vanishing of `Hⱼ(X)`, `j ≥ 1`, from the vanishing of `H_{j-3}(Z)` when `j ≥ 4`. -/
theorem isZero_of_shift (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Z))
    (j : ℕ) (hj : 1 ≤ j) (hZ : 4 ≤ j → IsZero (Hz Z (j - 3))) : IsZero (Hz X j) := by
  by_cases h : j ≤ 3
  · exact (join_shift e).1 j hj h
  · obtain ⟨f⟩ := shift_equiv e j (by omega)
    exact isZero_of_addEquiv f.symm (hZ (by omega))

/-- Transport of an additive equivalence along the shift. -/
theorem equiv_of_shift {G : Type*} [AddCommGroup G]
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Z)) (j : ℕ) (hj : 4 ≤ j)
    (hZ : Nonempty (Hz Z (j - 3) ≃+ G)) : Nonempty (Hz X j ≃+ G) := by
  obtain ⟨f⟩ := shift_equiv e j hj
  obtain ⟨g⟩ := hZ
  exact ⟨f.trans g⟩

end Join

/-! ### The rows of the table -/

/-- **First row of `tab:homology`** (`S² ∗ Q₃`): connectivity `3`; `H₄ ≅ ℤ/3`, `H₆ ≅ ℤ`, and all
other reduced integral homology groups vanish. -/
structure RowOne (X : Type) [TopologicalSpace X] : Prop where
  conn : conn X = (((3 : ℕ) : ℤ) : WithTop ℤ)
  four : Nonempty (Hz X 4 ≃+ ZMod 3)
  six : Nonempty (Hz X 6 ≃+ ℤ)
  zero : ∀ j, 1 ≤ j → j ≠ 4 → j ≠ 6 → IsZero (Hz X j)

/-- **Second row of `tab:homology`** (`S² ∗ Y^{(5)}`): connectivity `4`; `H₅ ≅ ℤ`,
`H₆ ≅ ℤ ⊕ ℤ/2`, `H₈ ≅ ℤ`, and all other reduced groups vanish. -/
structure RowTwo (X : Type) [TopologicalSpace X] : Prop where
  conn : conn X = (((4 : ℕ) : ℤ) : WithTop ℤ)
  five : Nonempty (Hz X 5 ≃+ ℤ)
  six : Nonempty (Hz X 6 ≃+ ℤ × ZMod 2)
  eight : Nonempty (Hz X 8 ≃+ ℤ)
  zero : ∀ j, 1 ≤ j → j ≠ 5 → j ≠ 6 → j ≠ 8 → IsZero (Hz X j)

/-- **Third row of `tab:homology`** (`S² ∗ Y^{(7)}`): connectivity `4`; `H₅ ≅ ℤ`, `H₆ ≅ ℤ/4`,
`H₈ ≅ ℤ`, `H₁₀ ≅ ℤ`, and all other reduced groups vanish. -/
structure RowThree (X : Type) [TopologicalSpace X] : Prop where
  conn : conn X = (((4 : ℕ) : ℤ) : WithTop ℤ)
  five : Nonempty (Hz X 5 ≃+ ℤ)
  six : Nonempty (Hz X 6 ≃+ ZMod 4)
  eight : Nonempty (Hz X 8 ≃+ ℤ)
  ten : Nonempty (Hz X 10 ≃+ ℤ)
  zero : ∀ j, 1 ≤ j → j ≠ 5 → j ≠ 6 → j ≠ 8 → j ≠ 10 → IsZero (Hz X j)

/-- **Fourth row of `tab:homology`** (`S² ∗ Y^{(9)}`): connectivity `5`; `H₆ ≅ ℤ/2`, `H₇ ≅ ℤ/3`,
`H₉ ≅ ℤ`, `H₁₀ ≅ ℤ`, `H₁₂ ≅ ℤ`, and all other reduced groups vanish. -/
structure RowFour (X : Type) [TopologicalSpace X] : Prop where
  conn : conn X = (((5 : ℕ) : ℤ) : WithTop ℤ)
  six : Nonempty (Hz X 6 ≃+ ZMod 2)
  seven : Nonempty (Hz X 7 ≃+ ZMod 3)
  nine : Nonempty (Hz X 9 ≃+ ℤ)
  ten : Nonempty (Hz X 10 ≃+ ℤ)
  twelve : Nonempty (Hz X 12 ≃+ ℤ)
  zero : ∀ j, 1 ≤ j → j ≠ 6 → j ≠ 7 → j ≠ 9 → j ≠ 10 → j ≠ 12 → IsZero (Hz X j)

/-- The part of the fourth row in degrees at least eight: `H₉ ≅ ℤ`, `H₁₀ ≅ ℤ`, `H₁₂ ≅ ℤ`, and
`Hⱼ = 0` for `j = 8, 11` and `j ≥ 13`. -/
structure RowFourHigh (X : Type) [TopologicalSpace X] : Prop where
  nine : Nonempty (Hz X 9 ≃+ ℤ)
  ten : Nonempty (Hz X 10 ≃+ ℤ)
  twelve : Nonempty (Hz X 12 ≃+ ℤ)
  zero : ∀ j, 8 ≤ j → j ≠ 9 → j ≠ 10 → j ≠ 12 → IsZero (Hz X j)

/-! ### The homology of `Q₃` -/

theorem Q3_one : Nonempty (Hz Q3 1 ≃+ ZMod 3) :=
  ⟨tetrahedralRotationQuotientFirstHomologyAddEquiv⟩

theorem Q3_three : Nonempty (Hz Q3 3 ≃+ ℤ) := ⟨ModelHom.HThreeQIso.toAddEquiv⟩

theorem Q3_zero (i : ℕ) (hi : 1 ≤ i) (h1 : i ≠ 1) (h3 : i ≠ 3) : IsZero (Hz Q3 i) := by
  rcases (show i = 2 ∨ 3 < i by omega) with rfl | h
  · exact isZero_qd_two (Or.inl rfl)
  · exact ModelHom.isZero_Q_of_three_lt h

/-! ### Rows from the homology of `Y` -/

section Rows

variable {X : Type} [TopologicalSpace X]

theorem row_one_of (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Q3)) :
    RowOne X where
  conn := conn_of_homotopyEquiv_sphereJoin (j := 0) (by norm_num) Q3 e (fun i hi hi' => by omega)
    not_isZero_qd_one_two
  four := equiv_of_shift e 4 le_rfl Q3_one
  six := equiv_of_shift e 6 (by norm_num) Q3_three
  zero j hj h4 h6 := isZero_of_shift e j hj fun h => Q3_zero _ (by omega) (by omega) (by omega)

theorem row_two_of (hW : S2WIdent) (h5 : S2WIdentFive)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y5)) : RowTwo X := by
  obtain ⟨hz1, ⟨e2⟩, hz4, he5, hz6⟩ := Y5_homology hW
  refine ⟨?_, equiv_of_shift e 5 (by norm_num) ⟨e2⟩, equiv_of_shift e 6 (by norm_num)
    (Y5_homology_three h5), equiv_of_shift e 8 (by norm_num) he5, fun j hj h5' h6 h8 => ?_⟩
  · exact conn_of_homotopyEquiv_sphereJoin (j := 1) (by norm_num) Y5 e
      (fun i hi hi' => by obtain rfl : i = 1 := (by omega); exact hz1)
      (not_isZero_of_addEquiv e2)
  · refine isZero_of_shift e j hj fun h => ?_
    rcases (show j - 3 = 1 ∨ j - 3 = 4 ∨ 6 ≤ j - 3 by omega) with h' | h' | h'
    · rw [h']; exact hz1
    · rw [h']; exact hz4
    · exact hz6 _ h'

theorem row_three_of (hW : S2WIdent)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y7)) : RowThree X := by
  obtain ⟨hz1, ⟨e2⟩, he3, hz4, he5, hz6, he7, hz8⟩ := Y7_homology hW
  refine ⟨?_, equiv_of_shift e 5 (by norm_num) ⟨e2⟩, equiv_of_shift e 6 (by norm_num) he3,
    equiv_of_shift e 8 (by norm_num) he5, equiv_of_shift e 10 (by norm_num) he7,
    fun j hj h5 h6 h8 h10 => ?_⟩
  · exact conn_of_homotopyEquiv_sphereJoin (j := 1) (by norm_num) Y7 e
      (fun i hi hi' => by obtain rfl : i = 1 := (by omega); exact hz1)
      (not_isZero_of_addEquiv e2)
  · refine isZero_of_shift e j hj fun h => ?_
    rcases (show j - 3 = 1 ∨ j - 3 = 4 ∨ j - 3 = 6 ∨ 8 ≤ j - 3 by omega) with h' | h' | h' | h'
    · rw [h']; exact hz1
    · rw [h']; exact hz4
    · rw [h']; exact hz6
    · exact hz8 _ h'

theorem row_four_high_of (hW : S2WIdent) (hR : StackRelHigh)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y9)) :
    RowFourHigh X := by
  obtain ⟨hz5, he6, he7, hz8, he9, hz10⟩ := Y9_homology_high hW hR
  refine ⟨equiv_of_shift e 9 (by norm_num) he6, equiv_of_shift e 10 (by norm_num) he7,
    equiv_of_shift e 12 (by norm_num) he9, fun j hj h9 h10 h12 => ?_⟩
  refine isZero_of_shift e j (by omega) fun h => ?_
  rcases (show j - 3 = 5 ∨ j - 3 = 8 ∨ 10 ≤ j - 3 by omega) with h' | h' | h'
  · rw [h']; exact hz5
  · rw [h']; exact hz8
  · exact hz10 _ h'

theorem row_four_of (hW : S2WIdent) (h4 : StackRelFour) (hR : StackRelHigh)
    (hB : StackSphereBoundary) (hS : RotationSweepOrderTwo)
    (e : ContinuousMap.HomotopyEquiv X (QuotientJoin (Examples.Sphere 2) Y9)) : RowFour X := by
  obtain ⟨hz1, hz2, he3, he4, hz5, he6, he7, hz8, he9, hz10⟩ := Y9_homology hW h4 hR hB hS
  refine ⟨?_, equiv_of_shift e 6 (by norm_num) he3, equiv_of_shift e 7 (by norm_num) he4,
    equiv_of_shift e 9 (by norm_num) he6, equiv_of_shift e 10 (by norm_num) he7,
    equiv_of_shift e 12 (by norm_num) he9, fun j hj h6 h7 h9 h10 h12 => ?_⟩
  · obtain ⟨f⟩ := he3
    exact conn_of_homotopyEquiv_sphereJoin (j := 2) (by norm_num) Y9 e
      (fun i hi hi' => by
        rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
        · exact hz1
        · exact hz2)
      (not_isZero_of_addEquiv f)
  · refine isZero_of_shift e j hj fun h => ?_
    rcases (show j - 3 = 1 ∨ j - 3 = 2 ∨ j - 3 = 5 ∨ j - 3 = 8 ∨ 10 ≤ j - 3 by omega) with
      h' | h' | h' | h' | h'
    · rw [h']; exact hz1
    · rw [h']; exact hz2
    · rw [h']; exact hz5
    · rw [h']; exact hz8
    · exact hz10 _ h'

end Rows

/-! ### `thm:main-s2`: the table -/

/-- **Theorem `thm:main-s2`, Table `tab:homology`.** There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and
no stationary diameter in `(r₉, r₉ + η₉)` such that the first row of the table holds on
`(r₃, r₅]` (unconditionally), the connectivity is `4` on `(r₅, r₉]` (unconditionally), and, given
the identification with the marked-apex models and the inputs on the stack attachment, the second,
third and fourth rows hold on `(r₅, r₇]`, `(r₇, r₉]` and `(r₉, r₉ + η₉)`. -/
theorem thm_main_s2_table :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 → RowOne (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 9 → conn (VRs r h0) = (((4 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (S2WIdent → S2WIdentFive → ∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 → RowTwo (VRs r h0)) ∧
      (S2WIdent → ∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 → RowThree (VRs r h0)) ∧
      (S2WIdent → StackRelHigh → ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ →
        RowFourHigh (VRs r h0)) ∧
      (S2WIdent → StackRelFour → StackRelHigh → StackSphereBoundary → RotationSweepOrderTwo →
        ∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) := by
  obtain ⟨η, hη, hη2, hst, h1, h2, h3, h4, -⟩ := thm_s2types_models
  refine ⟨η, hη, hη2, hst, fun r h0 hr hr' => row_one_of (h1 r h0 hr hr').some,
    fun r h0 hr hr' => ?_, fun hW h5 r h0 hr hr' => row_two_of hW h5 (h2 r h0 hr hr').some,
    fun hW r h0 hr hr' => row_three_of hW (h3 r h0 hr hr').some,
    fun hW hR r h0 hr hr' => row_four_high_of hW hR (h4 r h0 hr hr').some,
    fun hW h4' hR hB hS r h0 hr hr' => row_four_of hW h4' hR hB hS (h4 r h0 hr hr').some⟩
  rcases le_or_gt r (rP 7) with h | h
  · obtain ⟨e2, -⟩ := Yd.exists_Yd_two_int
    exact conn_of_homotopyEquiv_sphereJoin (j := 1) (by norm_num) Y5 (h2 r h0 hr h).some
      (fun i hi hi' => by obtain rfl : i = 1 := (by omega); exact isZero_Y5_one)
      (not_isZero_of_addEquiv e2)
  · obtain ⟨e2⟩ := Y7_two_equiv
    exact conn_of_homotopyEquiv_sphereJoin (j := 1) (by norm_num) Y7 (h3 r h0 h hr').some
      (fun i hi hi' => by obtain rfl : i = 1 := (by omega); exact isZero_Y7_one)
      (not_isZero_of_addEquiv e2)

end SphericalRips.S2Hom
