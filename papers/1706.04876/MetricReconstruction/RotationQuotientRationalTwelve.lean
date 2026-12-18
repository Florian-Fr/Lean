module

public import MetricReconstruction.RotationQuotientRationalStable

import MetricReconstruction.RationalPrimitiveObstruction
import MetricReconstruction.RotationQuotientRationalDuality
import MetricReconstruction.RotationQuotientRationalTwelveInclusion

@[expose] public section

/-! # Twelfth rational homology of the rotation quotients -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module TauCeti TopComb
  TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev β (n j : ℕ) := finrank ℚ (H (Spin n) j)

private def quotientIso (n j : ℕ) (hn : 2 ≤ n) :
    H (Spin (n + 1)) j ≅ H (TopCat.of (SimplexRotationQuotient n)) j :=
  spinRationalHomologyIsoRotation n j hn ≪≫ rotationQuotientRationalHomologyIso n j

private theorem finite_spin_succ (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : Module.Finite ℚ (H (Spin (n + 1)) j) := by
  let := finite_rotationQuotientRationalHomology n j hn
  exact Module.Finite.equiv (quotientIso n j hn).symm.toLinearEquiv

private theorem betti_low (n : ℕ) (hn : 8 ≤ n) {j : ℕ} (hj : j ≤ 6) :
    β n j = if j = 0 ∨ j = 3 then 1 else 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show β 8 j = _ from finrank_spinEightRationalHomology j]
    interval_cases j <;> decide
  | succ n hn ih =>
    obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ (n - 1) j (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega),
      show n - 1 + 2 = n + 1 by omega] at e
    exact e.toLinearEquiv.finrank_eq.symm.trans ih

private theorem betti_low_zero (n : ℕ) (hn : 8 ≤ n) {j : ℕ} (hj : j ≤ 6) (h₀ : j ≠ 0) (h₃ : j ≠ 3) :
    β n j = 0 :=
  (betti_low n hn hj).trans (ite_eq_right (not_or.mpr ⟨h₀, h₃⟩))

private theorem spin_succ_isZero_of_betti_zero (n j : ℕ) (hn : 2 ≤ n) (h : β (n + 1) j = 0) :
    IsZero (H (Spin (n + 1)) j) := by
  let := finite_spin_succ n hn j
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h)

private theorem betti_spinEleven_nine : β 11 9 = 0 :=
  ((quotientIso 10 9 (by decide)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientNinthRationalHomology 10 (by decide))).trans (by decide)

private theorem no_mixed (n j : ℕ) (hn : 8 ≤ n) (hj : j = 3 ∨ j = 9 ∨ n = 11 ∧ j = 12) :
    ∀ i k : ℕ, 0 < i → 0 < k → i + k = j → β n i * β n k = 0 := by
  have h₁ : β n 1 = 0 := betti_low_zero n hn (by decide) (by decide) (by decide)
  have h₂ : β n 2 = 0 := betti_low_zero n hn (by decide) (by decide) (by decide)
  have h₄ : β n 4 = 0 := betti_low_zero n hn (by decide) (by decide) (by decide)
  have h₅ : β n 5 = 0 := betti_low_zero n hn (by decide) (by decide) (by decide)
  have h₆ : β n 6 = 0 := betti_low_zero n hn (by decide) (by decide) (by decide)
  intro i k hi hk hsum
  have hi' : i < j := by omega
  have hk' : k = j - i := by omega
  subst k
  rcases hj with rfl | rfl | ⟨rfl, rfl⟩ <;>
    interval_cases i <;> norm_num [h₁, h₂, h₄, h₅, h₆, betti_spinEleven_nine]

private def spinMul (n : ℕ) : Spin n ⊗ Spin n ⟶ Spin n :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

private theorem spinMul_left (n : ℕ) : leftInclusion (Spin n) 1 ≫ spinMul n = 𝟙 _ := by
  unfold leftInclusion spinMul
  ext x
  exact congrArg Subtype.val (mul_one x)

private theorem spinMul_right (n : ℕ) : rightInclusion (Spin n) 1 ≫ spinMul n = 𝟙 _ := by
  unfold rightInclusion spinMul
  ext x
  exact congrArg Subtype.val (one_mul x)

private theorem spin_cohomology_primitive (n j : ℕ) (hn : 8 ≤ n) (hj : 0 < j)
    (hm : ∀ i k : ℕ, 0 < i → 0 < k → i + k = j → β n i * β n k = 0)
    (a : ratCoh (Spin n) j) :
    pull (spinMul n) j a = leftPull (Spin n) j a + rightPull (Spin n) j a := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  let (i : ℕ) : Module.Finite ℚ (H (Spin n) i) :=
    heq ▸ finite_spin_succ (n - 1) (by omega) i
  have h₀ : β n 0 = 1 := (betti_low n hn (by decide)).trans (by decide)
  exact pull_mul_eq_projection_sum_of_noMixed 1 (spinMul n) (spinMul_left n) (spinMul_right n)
    h₀ hj hm a

private theorem spinInclusion_twelve_pull_injective :
    Function.Injective (pull (spinOrbitFibreInclusion 10) 12) := by
  let f := spinOrbitFibreInclusion 10
  let h : IsZero (H (Spin 10) 2) := spin_succ_isZero_of_betti_zero 9 2 (by decide)
    (betti_low_zero 10 (by decide) (by decide) (by decide) (by decide))
  have he : Epi (SSet.homologyMap (TopCat.toSSet.map f) Rat 12) :=
    epi_homologyMap_spinOrbitFibreInclusion ℚ 10 2 (by decide) h
  have hf := (ModuleCat.epi_iff_surjective _).mp he
  intro a b hab
  apply ((Spin 11).singularCohomologyDualEquiv 12).injective
  ext y
  obtain ⟨x, rfl⟩ := hf y
  have hEq := congrArg ((Spin 10).singularCohomologyDualEquiv (k := ℚ) 12) hab
  change (Spin 10).singularCohomologyDualEquiv (k := ℚ) 12 (TopCat.singularCohomologyMap f 12 a) =
    (Spin 10).singularCohomologyDualEquiv (k := ℚ) 12 (TopCat.singularCohomologyMap f 12 b) at hEq
  simp only [TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hEq
  exact LinearMap.congr_fun hEq x

private theorem spinInclusion_mul (n : ℕ) :
    (spinOrbitFibreInclusion n ⊗ₘ spinOrbitFibreInclusion n) ≫ spinMul (n + 1) =
      spinMul n ≫ spinOrbitFibreInclusion n := by
  ext x
  exact congrArg Subtype.val ((realCliffordSpinInclusion n).map_mul x.1 x.2).symm

private theorem spinTen_betti_three : β 10 3 = 1 :=
  (betti_low 10 (by decide) (by decide)).trans (by decide)

private theorem spinTen_betti_nine : β 10 9 = 1 :=
  ((quotientIso 9 9 (by decide)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientNinthRationalHomology 9 (by decide))).trans (by decide)

private theorem spinTen_betti_twelve : β 10 12 = 1 :=
  (quotientIso 9 12 (by decide)).toLinearEquiv.finrank_eq.trans finrank_rotationQuotientNineTwelfthRationalHomology

private theorem spinTen_nontrivial_cohomology {j : ℕ} (hj : β 10 j = 1) : Nontrivial (ratCoh (Spin 10) j) := by
  have hr : finrank ℚ (ratCoh (Spin 10) j) = 1 := ((Spin 10).finrank_singularCohomology j).trans hj
  exact Module.nontrivial_of_finrank_pos (R := ℚ) (hr.symm ▸ Nat.one_pos)

private theorem spinEleven_twelve_cohomology_subsingleton : Subsingleton (ratCoh (Spin 11) 12) := by
  let : Nontrivial (ratCoh (Spin 10) 3) := spinTen_nontrivial_cohomology spinTen_betti_three
  let : Nontrivial (ratCoh (Spin 10) 9) := spinTen_nontrivial_cohomology spinTen_betti_nine
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh (Spin 10) 3)
  obtain ⟨b, hb⟩ := exists_ne (0 : ratCoh (Spin 10) 9)
  refine subsingleton_ratCoh_of_primitive_obstruction (X := Spin 10) (Y := Spin 11)
    (spinMul 10) (spinMul 11) (spinOrbitFibreInclusion 10) (spinInclusion_mul 10)
    (p := 3) (q := 9) (by decide) a b ha hb ?_ ?_ ?_ spinInclusion_twelve_pull_injective ?_
  · exact spin_cohomology_primitive 10 3 (by decide) (by decide) (no_mixed 10 3 (by decide) (Or.inl rfl)) a
  · exact spin_cohomology_primitive 10 9 (by decide) (by decide) (no_mixed 10 9 (by decide) (Or.inr (Or.inl rfl))) b
  · exact ((Spin 10).finrank_singularCohomology 12).trans spinTen_betti_twelve
  · exact spin_cohomology_primitive 11 12 (by decide) (by decide)
      (no_mixed 11 12 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private theorem spinEleven_twelve_zero : IsZero (H (Spin 11) 12) := by
  let : Subsingleton (ratCoh (Spin 11) 12) := spinEleven_twelve_cohomology_subsingleton
  have hz : finrank ℚ (ratCoh (Spin 11) 12) = 0 := finrank_zero_of_subsingleton
  exact spin_succ_isZero_of_betti_zero 10 12 (by decide)
    (((Spin 11).finrank_singularCohomology 12).symm.trans hz)

private theorem spin_twelve_zero (m : ℕ) (hm : 11 ≤ m) : IsZero (H (Spin m) 12) := by
  induction m, hm using Nat.le_induction with
  | base => exact spinEleven_twelve_zero
  | succ m hm ih =>
    by_cases h₁₂ : m = 12
    · subst m
      exact (spin_even_orbit_rationalHomology 12 (by decide) (by decide)
        (finite_spin_succ 11 (by decide) 11)).1 ih
    obtain ⟨P, hP, hF, hlo, hR⟩ := exists_spinOrbitPair ℚ m (by omega)
    change P.fst = Spin (m + 1) at hP
    obtain ⟨e⟩ := hF 12
    let eF : H P.snd 12 ≅ H (Spin m) 12 := e
    have hFzero := ih.of_iso eF
    have hRzero : IsZero (P.singularHomology Rat 12) := by
      by_cases h₁₁ : m = 11
      · subst m
        obtain ⟨e⟩ := hR 1
        let eR : P.singularHomology Rat 12 ≅ H (Spin 11) 1 := e
        exact (spin_succ_isZero_of_betti_zero 10 1 (by decide)
          (betti_low_zero 11 (by decide) (by decide) (by decide) (by decide))).of_iso eR
      · exact hlo 12 (by omega)
    have hz : IsZero (H P.fst 12) := (P.singularHomology_exact_space Rat 12).isZero_X₂
      (hFzero.eq_of_src _ _) (hRzero.eq_of_tgt _ _)
    exact hP ▸ hz

/-- The twelfth rational homology of the simplex rotation quotient vanishes in
sphere dimensions at least ten. -/
theorem isZero_rotationQuotientTwelfthRationalHomology (n : ℕ) (hn : 10 ≤ n) :
    IsZero (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 12) :=
  (spin_twelve_zero (n + 1) (by omega)).of_iso (quotientIso n 12 (by omega)).symm

/-- The twelfth quotient group shifts to degree `n + 13` for the critical
geodesic thickening. -/
theorem isZero_criticalGeodesicSphereRationalHomology_twelfth (n : ℕ) (hn : 10 ≤ n) :
    IsZero (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (Real.arccos (-1 / ((n : ℝ) + 1)))))) (n + 13)) := by
  have e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 11)
  rw [show 11 + (n + 1) + 1 = n + 13 by omega] at e
  exact (isZero_rotationQuotientTwelfthRationalHomology n hn).of_iso e

/-- The twelfth quotient group shifts to degree `n + 13` for the critical
chordal thickening. -/
theorem isZero_criticalChordalSphereRationalHomology_twelfth (n : ℕ) (hn : 10 ≤ n) :
    IsZero (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))) (n + 13)) := by
  have e := rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 11)
  rw [show 11 + (n + 1) + 1 = n + 13 by omega] at e
  exact (isZero_rotationQuotientTwelfthRationalHomology n hn).of_iso e

end MetricReconstruction
