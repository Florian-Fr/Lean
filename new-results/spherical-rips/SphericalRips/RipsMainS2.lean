import SphericalRips.RipsS2Final
import SphericalRips.RipsStackTransHom
import SphericalRips.RipsSweepLawMain

/-!
# The theorem on `S²` with no hypothesis (`thm:main-s2`, `tab:homology`)

Manuscript, Theorem `thm:main-s2` (Theorem 5 of the introduction), Table `tab:homology`,
Propositions `prop:stacksphere`, `prop:sweep` and `prop:Y9hom`. The module `RipsS2Final` proves
the homotopy types of `VR(S²; r)` up to a scale beyond `r₉`, the fact that the type changes
exactly at `r₃ < r₅ < r₇ < r₉`, and the table except for the groups of the last row in degrees
`1` to `7` and its connectivity, which are stated there from the propositions
`S2Hom.StackSphereBoundary` (`prop:stacksphere`) and `S2Hom.RotationSweepOrderTwo`
(`prop:sweep`). Both are proved:

* `StackTrans.stackSphereBoundary` (modules `RipsStackTransY` to `RipsStackTransHom`);
* `SweepLaw.rotationSweepOrderTwo` (modules `RipsSweepLawPole` to `RipsSweepLawMain`).

This module substitutes them. Each theorem below is the statement of the theorem named in its
docstring with the discharged hypotheses removed.

* `S2Hom.prop_stacksphere`: **Proposition `prop:stacksphere`**.
* `S2Hom.prop_sweep`: **Proposition `prop:sweep`**, in the form used for `prop:Y9hom`.
* `S2Hom.Y9_homology_uncond`: **Proposition `prop:Y9hom`** (from `S2Hom.Y9_homology`).
* `S2Hom.thm_main_s2_table_full`: **Table `tab:homology`**, all four rows in all degrees, with
  the connectivities (from `S2Hom.thm_main_s2_table`).
* `S2Hom.thm_main_s2_full` and `theorem5`: **Theorem `thm:main-s2`** in full (from
  `S2Hom.thm_main_s2`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology Set TauCeti Real
open TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open SphericalRips.Attach SphericalRips.Conn SphericalRips.Marked SphericalRips.Law

namespace SphericalRips.S2Hom

/-! ### The two propositions on the stack attachment -/

/-- **Proposition `prop:stacksphere`.** The boundary sphere `∂P_s` of a fibre of the stack bundle
`D_s` represents a generator of `H₂(Y^{(9)}_0) ≅ ℤ`: its class generates
`H₂(𝓑) ≅ H₂(Y^{(7)})` for `𝓑 = B^{(9)}_{10}(r₉)`, and its image, the boundary class of the fibre
generator, generates `H₂(Y^{(9)}_0) ≅ ℤ`. Hence the boundary homomorphism
`H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)` is an isomorphism. -/
theorem prop_stacksphere :
    (∀ x : Hz StackTrans.BB 2, ∃ k : ℤ, x = k • StackTrans.stackSphereClass) ∧
      Nonempty (Hz Y9zero 2 ≃+ ℤ) ∧
      (∀ y : Hz Y9zero 2, ∃ k : ℤ, y = k • (subEquiv 2).symm StackTrans.bdryClassS) ∧
      StackSphereBoundary := by
  refine ⟨StackTrans.stackSphere_generator, Y9zero_homology_uncond.2.1, fun y => ?_,
    StackTrans.stackSphereBoundary⟩
  obtain ⟨x, hx⟩ := StackTrans.toSub_bijective.2 (subEquiv 2 y)
  obtain ⟨k, rfl⟩ := StackTrans.stackSphere_generator x
  refine ⟨k, (subEquiv 2).injective ?_⟩
  rw [← hx, map_zsmul, StackTrans.bdryClassS_eq, map_zsmul, AddEquiv.apply_symm_apply]

/-- **Proposition `prop:sweep`, in the form used in the proof of `prop:Y9hom`.** The boundary
homomorphism `H₄(Y^{(9)}, Y^{(9)}_0) ≅ ℤ/6 → H₃(Y^{(9)}_0) ≅ ℤ/4` has image of order two (the statement
`RotationSweepOrderTwo`). The manuscript's form (the rotation sweep of the generator `[∂P_s]` of
`H₂(Y^{(7)})` is the element of order two of `H₃(Y^{(7)}) ≅ ℤ/4`) follows from
`SweepLaw.δMap_three_swept` and `SweepLaw.toSub_injective_three`, but is not stated separately. -/
theorem prop_sweep : RotationSweepOrderTwo :=
  SweepLaw.rotationSweepOrderTwo

/-! ### The homology of `Y^{(9)}` -/

/-- **Proposition `prop:Y9hom`**, with no hypothesis: the nonzero reduced integral homology groups
of `Y^{(9)}` are `H₃ ≅ ℤ/2`, `H₄ ≅ ℤ/3`, `H₆ ≅ ℤ`, `H₇ ≅ ℤ`, `H₉ ≅ ℤ`. The statement of
`Y9_homology` without its hypotheses. -/
theorem Y9_homology_uncond :
    IsZero (Hz Y9 1) ∧ IsZero (Hz Y9 2) ∧ Nonempty (Hz Y9 3 ≃+ ZMod 2) ∧
      Nonempty (Hz Y9 4 ≃+ ZMod 3) ∧ IsZero (Hz Y9 5) ∧ Nonempty (Hz Y9 6 ≃+ ℤ) ∧
      Nonempty (Hz Y9 7 ≃+ ℤ) ∧ IsZero (Hz Y9 8) ∧ Nonempty (Hz Y9 9 ≃+ ℤ) ∧
      ∀ k, 10 ≤ k → IsZero (Hz Y9 k) :=
  Y9_homology MarkLadder.s2WIdent StackRel.stackRelFour StackRel.stackRelHigh
    StackTrans.stackSphereBoundary SweepLaw.rotationSweepOrderTwo

/-! ### The table and the theorem -/

/-- **Table `tab:homology`**, with no hypothesis. There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no
stationary diameter in `(r₉, r₉ + η₉)` such that the four rows of the table hold, in all degrees
and with their connectivities `3, 4, 4, 5`: row 1 on `(r₃, r₅]`, row 2 on `(r₅, r₇]`, row 3 on
`(r₇, r₉]` and row 4 on `(r₉, r₉ + η₉)`; the connectivity is `4` on `(r₅, r₉]`, and row 4 holds
in particular in degrees at least eight. The statement of `thm_main_s2_table` without its
hypotheses. -/
theorem thm_main_s2_table_full :
    ∃ η₉ > 0, rP 9 + η₉ < 2 * π / 3 ∧
      (∀ D, rP 9 < D → D < rP 9 + η₉ → ¬ StationaryDiam 2 D) ∧
      (∀ r (h0 : 0 < r), rP 3 < r → r ≤ rP 5 → RowOne (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 9 → conn (VRs r h0) = (((4 : ℕ) : ℤ) : WithTop ℤ)) ∧
      (∀ r (h0 : 0 < r), rP 5 < r → r ≤ rP 7 → RowTwo (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 7 < r → r ≤ rP 9 → RowThree (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFourHigh (VRs r h0)) ∧
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) := by
  obtain ⟨η, hη, hη2, hst, h1, hc, h2, h3, h4h, h4⟩ := thm_main_s2_table_uncond
  exact ⟨η, hη, hη2, hst, h1, hc, h2, h3, h4h,
    h4 StackTrans.stackSphereBoundary SweepLaw.rotationSweepOrderTwo⟩

/-- **Theorem `thm:main-s2`** (Theorem 5 of the introduction), with no hypothesis and no cited
input. There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no stationary diameter in `(r₉, r₉ + η₉)`
such that:

* `VR(S²; r) ≃ S²` for `0 < r ≤ r₃`;
* `VR(S²; r) ≃ S² ∗ Q₃` on `(r₃, r₅]`, `≃ S² ∗ Y^{(5)}` on `(r₅, r₇]`, `≃ S² ∗ Y^{(7)}` on
  `(r₇, r₉]` and `≃ S² ∗ Y^{(9)}` on `(r₉, r₉ + η₉)`, where `Y^{(5)} = Y₃`, `Y^{(7)}` is `Y^{(5)}`
  with a rank-four disk bundle over `SO(3)/C₇` attached, and `Y^{(9)}` is `Y^{(7)}` with a
  rank-six disk bundle over `SO(3)/C₉` and a rank-three disk bundle over `SO(3)/C₃` attached;
* in the range `0 < r ≤ s < r₉ + η₉` the homotopy type changes exactly at `r₃ < r₅ < r₇ < r₉`,
  each of which belongs to the interval on its left: `VR(S²; r) ≃ VR(S²; s)` if and only if no
  `r_p`, `p ∈ {3, 5, 7, 9}`, satisfies `r ≤ r_p < s`, and then the inclusion is a homotopy
  equivalence;
* the connectivity and all nonzero reduced integral homology groups are those of Table
  `tab:homology`: rows 1 to 4 hold on `(r₃, r₅]`, `(r₅, r₇]`, `(r₇, r₉]` and `(r₉, r₉ + η₉)`.

The statement of `thm_main_s2` without its hypotheses. Complexes are strict, with the weak
topology. -/
theorem thm_main_s2_full :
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
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) := by
  obtain ⟨η, hη, hη2, hst, h0, t1, t2, t3, t4, hch, hin, r1, r2, r3, r4h, r4⟩ := thm_main_s2
  exact ⟨η, hη, hη2, hst, h0, t1, t2, t3, t4, hch, hin, r1, r2, r3, r4h,
    r4 StackTrans.stackSphereBoundary SweepLaw.rotationSweepOrderTwo⟩

end SphericalRips.S2Hom

namespace SphericalRips

open SphericalRips.S2Hom

/-- **Theorem 5 of the introduction** (Theorem `thm:main-s2`), with no hypothesis and no cited
input: the statement `S2Hom.thm_main_s2_full`. There is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no
stationary diameter in `(r₉, r₉ + η₉)` such that `VR(S²; r) ≃ S²` on `(0, r₃]`,
`≃ S² ∗ Q₃` on `(r₃, r₅]`, `≃ S² ∗ Y^{(5)}` on `(r₅, r₇]`, `≃ S² ∗ Y^{(7)}` on `(r₇, r₉]` and
`≃ S² ∗ Y^{(9)}` on `(r₉, r₉ + η₉)`; the homotopy type changes exactly at `r₃ < r₅ < r₇ < r₉`
(and the inclusions between scales with no `r_p` in between are homotopy equivalences); and the
connectivity and the reduced integral homology are given by the four rows of Table
`tab:homology`. -/
theorem theorem5 :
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
      (∀ r (h0 : 0 < r), rP 9 < r → r < rP 9 + η₉ → RowFour (VRs r h0)) :=
  thm_main_s2_full

end SphericalRips
