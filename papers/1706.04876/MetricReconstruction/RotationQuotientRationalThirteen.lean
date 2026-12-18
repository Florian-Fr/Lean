module

public import MetricReconstruction.RotationQuotientRationalTwelve

import MetricReconstruction.RotationQuotientRationalNine
import MetricReconstruction.RotationQuotientRationalDuality

@[expose] public section

/-! # Thirteenth rational homology of the rotation quotients -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module TauCeti TopComb
  TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev β (n j : ℕ) := finrank ℚ (H (Spin n) j)

private def quotientIso (n j : ℕ) (hn : 2 ≤ n) :
    H (Spin (n + 1)) j ≅ H (TopCat.of (SimplexRotationQuotient n)) j :=
  spinRationalHomologyIsoRotation n j hn ≪≫ rotationQuotientRationalHomologyIso n j

private theorem finite_spin_succ (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : Module.Finite ℚ (H (Spin (n + 1)) j) := by
  let := finite_rotationQuotientRationalHomology n j hn
  exact Module.Finite.equiv (quotientIso n j hn).symm.toLinearEquiv

private theorem betti_stable (a m j : ℕ) (ha : a ≤ m) (hj : j + 1 < a) : β m j = β a j := by
  induction m, ha using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ (m - 1) j (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega),
      show m - 1 + 2 = m + 1 by omega] at e
    exact e.toLinearEquiv.finrank_eq.symm.trans ih

private theorem spin_succ_isZero_of_betti_zero (n j : ℕ) (hn : 2 ≤ n) (h : β (n + 1) j = 0) :
    IsZero (H (Spin (n + 1)) j) := by
  let := finite_spin_succ n hn j
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h)

private theorem spin_succ_thirteen_zero (n : ℕ) (hn : 8 ≤ n)
    (hF : IsZero (H (Spin n) 13)) (hRel : n ≤ 13 → IsZero (H (Spin n) (13 - n))) :
    IsZero (H (Spin (n + 1)) 13) := by
  obtain ⟨P, hP, hFibre, hlo, hR⟩ := exists_spinOrbitPair ℚ n (by omega)
  change P.fst = Spin (n + 1) at hP
  obtain ⟨e⟩ := hFibre 13
  let eF : H P.snd 13 ≅ H (Spin n) 13 := e
  have hRzero : IsZero (HR P 13) := by
    by_cases h : n ≤ 13
    · obtain ⟨e⟩ := hR (13 - n)
      rw [Nat.sub_add_cancel h] at e
      let eR : HR P 13 ≅ H (Spin n) (13 - n) := e
      exact (hRel h).of_iso eR
    · exact hlo 13 (by omega)
  have hz : IsZero (H P.fst 13) := (P.singularHomology_exact_space Rat 13).isZero_X₂
    ((hF.of_iso eF).eq_of_src _ _) (hRzero.eq_of_tgt _ _)
  exact hP ▸ hz

private theorem spinNine_thirteen_zero : IsZero (H (Spin 9) 13) :=
  spin_succ_isZero_of_betti_zero 8 13 (by decide) ((finrank_spinNineRationalHomology 13).trans (by decide))

private theorem spinTen_thirteen_zero : IsZero (H (Spin 10) 13) :=
  spin_succ_thirteen_zero 9 (by decide) spinNine_thirteen_zero (fun _ =>
    spin_succ_isZero_of_betti_zero 8 4 (by decide) ((finrank_spinNineRationalHomology 4).trans (by decide)))

private theorem spinEleven_thirteen_zero : IsZero (H (Spin 11) 13) := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 10 (by decide)
  change P.fst = Spin 11 at hP
  obtain ⟨eF₁₂⟩ := hF 12
  obtain ⟨eF₁₃⟩ := hF 13
  obtain ⟨eR₁₃⟩ := hR 3
  let eF₁₂' : H P.snd 12 ≅ H (Spin 10) 12 := eF₁₂
  let eF₁₃' : H P.snd 13 ≅ H (Spin 10) 13 := eF₁₃
  let eR₁₃' : HR P 13 ≅ H (Spin 10) 3 := eR₁₃
  let : Module.Finite ℚ (H (Spin 10) 3) := finite_spin_succ 9 (by decide) 3
  let : Module.Finite ℚ (H (Spin 10) 12) := finite_spin_succ 9 (by decide) 12
  let : Module.Finite ℚ (H P.snd 12) := Module.Finite.equiv eF₁₂'.symm.toLinearEquiv
  let : Module.Finite ℚ (HR P 13) := Module.Finite.equiv eR₁₃'.symm.toLinearEquiv
  have hTotalZero : IsZero (H P.fst 12) := by
    rw [hP]
    exact (isZero_rotationQuotientTwelfthRationalHomology 10 (by decide)).of_iso (quotientIso 10 12 (by decide))
  have hF₁₂ : finrank ℚ (H P.snd 12) = 1 := eF₁₂'.toLinearEquiv.finrank_eq.trans
    ((quotientIso 9 12 (by decide)).toLinearEquiv.finrank_eq.trans finrank_rotationQuotientNineTwelfthRationalHomology)
  have hSpinNineThree : β 9 3 = 1 := (finrank_spinNineRationalHomology 3).trans (by decide)
  have hR₁₃ : finrank ℚ (HR P 13) = 1 := eR₁₃'.toLinearEquiv.finrank_eq.trans
    ((betti_stable 9 10 3 (by decide) (by decide)).trans hSpinNineThree)
  let δ : HR P 13 ⟶ H P.snd 12 := P.singularHomologyδ Rat 13 12 rfl
  have hEpi : Epi δ := (P.singularHomology_exact_subspace Rat 13 12 rfl).epi_f (hTotalZero.eq_of_tgt _ _)
  let : Mono δ := (ModuleCat.mono_iff_injective _).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := δ.hom) (hR₁₃.trans hF₁₂.symm)).mpr
      ((ModuleCat.epi_iff_surjective _).mp hEpi))
  have hπ : P.singularHomologyπ Rat 13 = 0 := (cancel_mono δ).mp
    ((P.singularHomologyπ_comp_singularHomologyδ Rat 13 12 rfl).trans (zero_comp (f := δ)).symm)
  have hz : IsZero (H P.fst 13) := (P.singularHomology_exact_space Rat 13).isZero_X₂
    ((spinTen_thirteen_zero.of_iso eF₁₃').eq_of_src _ _) hπ
  exact hP ▸ hz

private theorem spinTwelve_thirteen_zero : IsZero (H (Spin 12) 13) :=
  spin_succ_thirteen_zero 11 (by decide) spinEleven_thirteen_zero (fun _ =>
    spin_succ_isZero_of_betti_zero 10 2 (by decide)
      ((betti_stable 9 11 2 (by decide) (by decide)).trans ((finrank_spinNineRationalHomology 2).trans (by decide))))

private theorem spinThirteen_thirteen_zero : IsZero (H (Spin 13) 13) :=
  spin_succ_thirteen_zero 12 (by decide) spinTwelve_thirteen_zero (fun _ =>
    spin_succ_isZero_of_betti_zero 11 1 (by decide)
      ((betti_stable 9 12 1 (by decide) (by decide)).trans ((finrank_spinNineRationalHomology 1).trans (by decide))))

private theorem spinFourteen_betti_thirteen : β 14 13 = 1 := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 13 (by decide)
  change P.fst = Spin 14 at hP
  obtain ⟨eF₁₂⟩ := hF 12
  obtain ⟨eF₁₃⟩ := hF 13
  obtain ⟨eR₁₃⟩ := hR 0
  let eF₁₂' : H P.snd 12 ≅ H (Spin 13) 12 := eF₁₂
  let eF₁₃' : H P.snd 13 ≅ H (Spin 13) 13 := eF₁₃
  let eR₁₃' : HR P 13 ≅ H (Spin 13) 0 := eR₁₃
  have hF₁₂ : IsZero (H P.snd 12) :=
    (isZero_rotationQuotientTwelfthRationalHomology 12 (by decide)).of_iso
      (eF₁₂' ≪≫ quotientIso 12 12 (by decide))
  let π := P.singularHomologyπ Rat 13
  let : Mono π := (P.singularHomology_exact_space Rat 13).mono_g
    ((spinThirteen_thirteen_zero.of_iso eF₁₃').eq_of_src _ _)
  let : Epi π := (P.singularHomology_exact_relative Rat 13 12 rfl).epi_f (hF₁₂.eq_of_tgt _ _)
  let : IsIso π := isIso_of_mono_of_epi π
  have hSpinNineZero : β 9 0 = 1 := (finrank_spinNineRationalHomology 0).trans (by decide)
  have h : finrank ℚ (H P.fst 13) = 1 := (asIso π ≪≫ eR₁₃').toLinearEquiv.finrank_eq.trans
    ((betti_stable 9 13 0 (by decide) (by decide)).trans hSpinNineZero)
  rwa [hP] at h

private theorem spinFifteen_betti_thirteen : β 15 13 = 0 := by
  have h := (spin_even_orbit_rationalHomology 14 (by decide) (by decide)
    (finite_spin_succ 13 (by decide) 13)).2
  change 1 + β 15 13 = β 14 13 at h
  rw [spinFourteen_betti_thirteen] at h
  omega

/-- From sphere dimension eight onward, the thirteenth rational Betti number
of the simplex rotation quotient is one for the thirteen-sphere and zero in the
other dimensions. -/
theorem finrank_rotationQuotientThirteenthRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 13) = if n = 13 then 1 else 0 := by
  rw [← (quotientIso n 13 (by omega)).toLinearEquiv.finrank_eq]
  by_cases h : 14 ≤ n
  · rw [ite_eq_right (by omega)]
    exact (betti_stable 15 (n + 1) 13 (by omega) (by decide)).trans spinFifteen_betti_thirteen
  interval_cases n
  · exact ModuleCat.finrank_eq_zero_of_isZero spinNine_thirteen_zero
  · exact ModuleCat.finrank_eq_zero_of_isZero spinTen_thirteen_zero
  · exact ModuleCat.finrank_eq_zero_of_isZero spinEleven_thirteen_zero
  · exact ModuleCat.finrank_eq_zero_of_isZero spinTwelve_thirteen_zero
  · exact ModuleCat.finrank_eq_zero_of_isZero spinThirteen_thirteen_zero
  · exact spinFourteen_betti_thirteen

/-- The thirteenth quotient Betti number shifts to degree `n + 14` for the
critical geodesic thickening. -/
theorem finrank_criticalGeodesicSphereRationalHomology_thirteenth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (Real.arccos (-1 / ((n : ℝ) + 1)))))) (n + 14)) = if n = 13 then 1 else 0 := by
  have e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 12)
  rw [show 12 + (n + 1) + 1 = n + 14 by omega] at e
  exact e.toLinearEquiv.finrank_eq.trans (finrank_rotationQuotientThirteenthRationalHomology n hn)

/-- The thirteenth quotient Betti number shifts to degree `n + 14` for the
critical chordal thickening. -/
theorem finrank_criticalChordalSphereRationalHomology_thirteenth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))) (n + 14)) = if n = 13 then 1 else 0 := by
  have e := rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 12)
  rw [show 12 + (n + 1) + 1 = n + 14 by omega] at e
  exact e.toLinearEquiv.finrank_eq.trans (finrank_rotationQuotientThirteenthRationalHomology n hn)

end MetricReconstruction
