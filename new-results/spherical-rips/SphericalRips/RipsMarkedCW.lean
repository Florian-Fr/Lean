import SphericalRips.RipsMarkedLevels
import SphericalRips.RipsYdCW

/-!
# The attachment models at `r₇` and `r₉` have the homotopy type of CW complexes

For a rigid configuration `X` with the standing data of Lemma `lem:attach` (`AttData`), the disk
bundle `D = SO(d) ×_{G⁺_X} P(X)` and its boundary sphere bundle `S` have the homotopy type of
finite CW complexes (`finiteCWType_dStar_of`, `finiteCWType_sStar_of`): `G⁺_X` is finite because
`X` spans, and `P(X)` is a disk of dimension `|X| - d - 1 ≥ 1`. A pushout along the cofibration
`S ⊂ D` of spaces of CW type has CW type, so

* `Y^{(7)} = Y^{(5)} ∪_{f₇} D₇` (`cwType_Y7`),
* `Y^{(9)}_0 = Y^{(7)} ∪_{f₉} D₉` (`cwType_Y9zero`),
* `Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s` (`cwType_Y9`)

have CW homotopy type, starting from `Y^{(5)} = Y_3` (`cwType_Yd`). Consequently Theorem
`thm:s2types` holds for these models without further hypotheses (`thm_s2types_models`).
-/

noncomputable section

open CategoryTheory Topology Set TauCeti Real
open TopComb TopComb.Rips TopComb.Rips.Plateau AbstractSimplicialComplex TopComb.CriticalSphere
open scoped RealInnerProductSpace ContinuousMap

namespace SphericalRips.Marked

open SphericalRips.Attach SphericalRips.Law

variable {n : ℕ} {α : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Eu (n + 1)}

omit [Fintype ι] [DecidableEq ι] in
theorem span_eq_top_of_spans (h : Spans X) : Submodule.span ℝ (Set.range X) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  exact h u fun k => (Submodule.mem_orthogonal _ u).mp hu (X k) (Submodule.subset_span ⟨k, rfl⟩)

theorem finite_attGrp_of (hα : BandParam (n + 1) α) (D : AttData (n + 1) α X) :
    Finite (attGrp X) :=
  finite_attGrp D.inj (span_eq_top_of_spans (spans_of_fullPosSpan' (fullPosSpan_of_attData hα D)))

theorem finrank_plane_of (hα : BandParam (n + 1) α) (D : AttData (n + 1) α X) :
    Module.finrank ℝ (plane X) = Fintype.card ι - (n + 1 + 1) := by
  obtain ⟨p, hp, -⟩ := D.intPt
  have h := finrank_depSub (hα.noSmall ⟨D.unit, D.pair⟩ Finset.univ) hp
  rw [Finset.card_univ] at h
  convert h using 2

/-- **The disk bundle `SO(d) ×_{G⁺_X} P(X)` has finite CW type.** -/
theorem finiteCWType_dStar_of (hα : BandParam (n + 1) α) (D : AttData (n + 1) α X) :
    FiniteCWType (DStar D.inj) := by
  have := finite_attGrp_of hα D
  exact YdCW.finiteCWType_attDisk (attGrp X) (pRep D.inj) (pGauge_pRep D.inj)
    (isDiskGauge_pGauge D.inj D.intPt)

/-- **The sphere bundle `SO(d) ×_{G⁺_X} ∂P(X)` has finite CW type** when `|X| ≥ d + 2`. -/
theorem finiteCWType_sStar_of (hα : BandParam (n + 1) α) (D : AttData (n + 1) α X) {r : ℕ}
    (hr : Fintype.card ι = r + 1 + (n + 1 + 1)) : FiniteCWType (SStar D.inj) := by
  have := finite_attGrp_of hα D
  exact YdCW.finiteCWType_attSphere (attGrp X) (pGauge_pRep D.inj)
    (isDiskGauge_pGauge D.inj D.intPt) (r := r) (by rw [finrank_plane_of hα D, hr]; omega)

/-- A pushout along `S ⊂ D` of a space of CW type has CW type. -/
theorem cwType_attSp_of (hα : BandParam (n + 1) α) (D : AttData (n + 1) α X) {r : ℕ}
    (hr : Fintype.card ι = r + 1 + (n + 1 + 1)) {Q : Type} [TopologicalSpace Q] [CWType Q]
    (f : C(SStar D.inj, Q)) : CWType (AttSp (SStar D.inj) f) := by
  have : FiniteCWType (TopCat.of (SStar D.inj)) := finiteCWType_sStar_of hα D hr
  have : CWType (TopCat.of (DStar D.inj)) := (finiteCWType_dStar_of hα D).toCWType
  have : CWType (TopCat.of Q) := ‹CWType Q›
  have hrange : range ⇑(ConcreteCategory.hom (TopCat.ofHom (sIncl (SStar D.inj)))) =
      SStar D.inj := Subtype.range_coe
  refine YdCW.cwType_of_isPushout (isPushout_attSp (SStar D.inj) f) IsEmbedding.subtypeVal ?_
  rw [hrange]
  exact hasHomotopyExtensionProperty_sStar D.inj D.intPt

/-- **`Y^{(7)}` has the homotopy type of a CW complex.** -/
instance cwType_Y7 : CWType Y7 :=
  cwType_attSp_of (n := 2) bandParam_seven attData_seven (r := 3) (by simp) fSeven

/-- **`Y^{(9)}_0` has the homotopy type of a CW complex.** -/
instance cwType_Y9zero : CWType Y9zero :=
  cwType_attSp_of (n := 2) bandParam_nine attData_nonagon (r := 5) (by simp) fNine

/-- **`Y^{(9)}` has the homotopy type of a CW complex.** -/
instance cwType_Y9 : CWType Y9 :=
  cwType_attSp_of (n := 2) bandParam_nine attData_stack (r := 2) (by rw [card_stackIdx])
    fStackZero

/-- **Theorem `thm:s2types`** with the attachment models `Y^{(5)} = Y_3`, `Y^{(7)}` and `Y^{(9)}`:
there is `η₉ > 0` with `r₉ + η₉ < 2π/3` and no stationary diameter in `(r₉, r₉ + η₉)` such that
`VR(S²; r) ≃ S² ∗ Q₃` for `r₃ < r ≤ r₅`, `≃ S² ∗ Y_3` for `r₅ < r ≤ r₇`, `≃ S² ∗ Y^{(7)}` for
`r₇ < r ≤ r₉` and `≃ S² ∗ Y^{(9)}` for `r₉ < r < r₉ + η₉`, and the inclusions between scales in
each of these intervals are homotopy equivalences. -/
theorem thm_s2types_models :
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
  thm_s2types_marked inferInstance inferInstance inferInstance

end SphericalRips.Marked
