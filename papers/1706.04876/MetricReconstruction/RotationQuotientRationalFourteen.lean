module

public import MetricReconstruction.RotationQuotientRationalThirteen

import MetricReconstruction.RotationQuotientRationalStableExact
import MetricReconstruction.RotationQuotientRationalTwelveInclusion
import MetricReconstruction.RotationQuotientRationalDuality
import MetricReconstruction.RotationQuotientRationalFourteenSlant
import TauCeti.LinearAlgebra.Exact

@[expose] public section

/-! # Fourteenth rational homology of the rotation quotients -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module TauCeti TopComb
  TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory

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

private theorem betti_low (n : ℕ) (hn : 9 ≤ n) {j : ℕ} (hj : j ≤ 6) :
    β n j = if j = 0 ∨ j = 3 then 1 else 0 := by
  rw [betti_stable 9 n j hn (by omega), show β 9 j = _ from finrank_spinNineRationalHomology j]
  interval_cases j <;> decide

private theorem spin_succ_low_zero (n : ℕ) (hn : 8 ≤ n) {j : ℕ} (hj : j ≤ 6) (h₀ : j ≠ 0) (h₃ : j ≠ 3) :
    IsZero (H (Spin (n + 1)) j) := by
  let := finite_spin_succ n (by omega) j
  have hz : β (n + 1) j = 0 := (betti_low (n + 1) (by omega) hj).trans (ite_eq_right (not_or.mpr ⟨h₀, h₃⟩))
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hz)

private theorem relative_zero_of_fiber_zero {P : TopPair.{0}} {n j : ℕ} (hnj : n ≤ j)
    (hR : ∀ q, Nonempty (HR P (q + n) ≅ H (Spin n) q))
    (hf : IsZero (H (Spin n) (j - n))) : IsZero (HR P j) := by
  obtain ⟨e⟩ := hR (j - n)
  rw [Nat.sub_add_cancel hnj] at e
  exact hf.of_iso e

private theorem compare_betti_fourteen (n : ℕ) (hn : 1 ≤ n)
    (hz : ∀ j : ℕ, (j = 14 ∨ j = 15) → IsZero (H (Spin n) (j - n)))
    (hn' : n ≤ 14) : β (n + 1) 14 = β n 14 := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ n hn
  change P.fst = Spin (n + 1) at hP
  have hr := relative_zero_of_fiber_zero (j := 14) hn' hR (hz 14 (Or.inl rfl))
  have hr' := relative_zero_of_fiber_zero (j := 15) (by omega) hR (hz 15 (Or.inr rfl))
  let := P.isIso_homologyMap_map_of_isZero Rat hr' hr
  obtain ⟨e⟩ := hF 14
  let e' : H P.snd 14 ≅ H (Spin n) 14 := e
  have h := (asIso (SSet.homologyMap (TopCat.toSSet.map P.map) Rat 14)).toLinearEquiv.finrank_eq.symm.trans
    e'.toLinearEquiv.finrank_eq
  rwa [hP] at h

private theorem betti_spinNine_fourteen : β 9 14 = 1 :=
  (finrank_spinNineRationalHomology 14).trans (by decide)

private theorem betti_spinTen_fourteen : β 10 14 = 1 := by
  have h := compare_betti_fourteen 9 (by decide) (fun j hj => ?_) (by decide)
  · exact h.trans betti_spinNine_fourteen
  · exact spin_succ_low_zero 8 (by decide) (by omega) (by omega) (by omega)

private theorem betti_spinEleven_fourteen : β 11 14 = 1 := by
  have h := compare_betti_fourteen 10 (by decide) (fun j hj => ?_) (by decide)
  · exact h.trans betti_spinTen_fourteen
  · exact spin_succ_low_zero 9 (by decide) (by omega) (by omega) (by omega)

private theorem betti_spinTwelve_fourteen : β 12 14 = 2 := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 11 (by decide)
  change P.fst = Spin 12 at hP
  obtain ⟨e₁₄⟩ := hF 14
  obtain ⟨e₁₃⟩ := hF 13
  obtain ⟨eR⟩ := hR 3
  let eF : H P.snd 14 ≅ H (Spin 11) 14 := e₁₄
  let ePrev : H P.snd 13 ≅ H (Spin 11) 13 := e₁₃
  let eRel : HR P 14 ≅ H (Spin 11) 3 := eR
  let : Module.Finite ℚ (H (Spin 11) 14) := finite_spin_succ 10 (by decide) 14
  let : Module.Finite ℚ (H (Spin 11) 3) := finite_spin_succ 10 (by decide) 3
  let : Module.Finite ℚ (H P.snd 14) := Module.Finite.equiv eF.symm.toLinearEquiv
  let : Module.Finite ℚ (HR P 14) := Module.Finite.equiv eRel.symm.toLinearEquiv
  let : Module.Finite ℚ (H P.fst 14) := hP.symm ▸ finite_spin_succ 11 (by decide) 14
  have hRzero := relative_zero_of_fiber_zero (n := 11) (j := 15) (by decide) hR
    (spin_succ_low_zero 10 (by decide) (by decide) (by decide) (by decide))
  have hPrev : IsZero (H P.snd 13) := by
    let : Module.Finite ℚ (H (Spin 11) 13) := finite_spin_succ 10 (by decide) 13
    have hz : β 11 13 = 0 := (quotientIso 10 13 (by decide)).toLinearEquiv.finrank_eq.trans
      ((finrank_rotationQuotientThirteenthRationalHomology 10 (by decide)).trans (by decide))
    exact (ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hz)).of_iso ePrev
  let f : H P.snd 14 ⟶ H P.fst 14 := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 14
  let g : H P.fst 14 ⟶ HR P 14 := P.singularHomologyπ Rat 14
  have hf : Mono f := P.mono_homologyMap_map_of_isZero Rat hRzero
  have hg : Epi g := (P.singularHomology_exact_relative Rat 14 13 rfl).epi_f (hPrev.eq_of_tgt _ _)
  have he : Function.Exact f.hom g.hom := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_space Rat 14)
  have h := he.finrank_eq_add ((ModuleCat.mono_iff_injective _).mp hf) ((ModuleCat.epi_iff_surjective _).mp hg)
  change finrank ℚ (H P.fst 14) = finrank ℚ (H P.snd 14) + finrank ℚ (HR P 14) at h
  have h₃ : β 11 3 = 1 := (betti_low 11 (by decide) (by decide)).trans (by decide)
  rw [eF.toLinearEquiv.finrank_eq, eRel.toLinearEquiv.finrank_eq, hP] at h
  change β 12 14 = β 11 14 + β 11 3 at h
  simpa only [betti_spinEleven_fourteen, h₃] using h

private theorem betti_eleven (m : ℕ) (hm : 9 ≤ m) : β m 11 = if m = 12 then 2 else 1 := by
  have h := (quotientIso (m - 1) 11 (by omega)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientTenthEleventhRationalHomology (m - 1) (by omega)).2
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at h
  simpa only [show m - 1 = 11 ↔ m = 12 by omega] using h

private theorem no_mixed (n j : ℕ) (hn : 9 ≤ n) (hj : j = 3 ∨ j = 11) :
    ∀ i k : ℕ, 0 < i → 0 < k → i + k = j → β n i * β n k = 0 := by
  have h₁ : β n 1 = 0 := (betti_low n hn (by decide)).trans (by decide)
  have h₂ : β n 2 = 0 := (betti_low n hn (by decide)).trans (by decide)
  have h₄ : β n 4 = 0 := (betti_low n hn (by decide)).trans (by decide)
  have h₅ : β n 5 = 0 := (betti_low n hn (by decide)).trans (by decide)
  have h₆ : β n 6 = 0 := (betti_low n hn (by decide)).trans (by decide)
  have h₈ : β n 8 = 0 := by
    have h := (quotientIso (n - 1) 8 (by omega)).toLinearEquiv.finrank_eq.trans
      (ModuleCat.finrank_eq_zero_of_isZero (isZero_rotationQuotientEighthRationalHomology (n - 1) (by omega)))
    change β (n - 1 + 1) 8 = 0 at h
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  intro i k hi hk hsum
  have hi' : i < j := by omega
  have hk' : k = j - i := by omega
  subst k
  rcases hj with rfl | rfl <;> interval_cases i <;> norm_num [h₁, h₂, h₄, h₅, h₆, h₈]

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

private theorem spinInclusion_mul (n : ℕ) :
    (spinOrbitFibreInclusion n ⊗ₘ spinOrbitFibreInclusion n) ≫ spinMul (n + 1) =
      spinMul n ≫ spinOrbitFibreInclusion n := by
  ext x
  exact congrArg Subtype.val ((realCliffordSpinInclusion n).map_mul x.1 x.2).symm

private theorem spin_cohomology_primitive (n j : ℕ) (hn : 9 ≤ n) (hj : j = 3 ∨ j = 11)
    (a : ratCoh (Spin n) j) :
    pull (spinMul n) j a = leftPull (Spin n) j a + rightPull (Spin n) j a := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  let (i : ℕ) : Module.Finite ℚ (H (Spin n) i) := heq ▸ finite_spin_succ (n - 1) (by omega) i
  have h₀ : β n 0 = 1 := (betti_low n hn (by decide)).trans (by decide)
  exact pull_mul_eq_projection_sum_of_noMixed 1 (spinMul n) (spinMul_left n) (spinMul_right n)
    h₀ (by omega) (no_mixed n j hn hj) a

private theorem betti_fourteen_pos (n : ℕ) (hn : 9 ≤ n) : 0 < β n 14 := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  let (i : ℕ) : Module.Finite ℚ (H (Spin n) i) := heq ▸ finite_spin_succ (n - 1) (by omega) i
  have h₀ : β n 0 = 1 := (betti_low n hn (by decide)).trans (by decide)
  have h₃ : β n 3 = 1 := (betti_low n hn (by decide)).trans (by decide)
  have h₃pos : 0 < β n 3 := h₃.symm ▸ Nat.one_pos
  have h₁₁ : 0 < β n 11 := by rw [betti_eleven n hn]; split <;> decide
  exact finrank_fieldHomology_add_pos_of_unital_mul (X := Spin n) 1 (spinMul n)
    (spinMul_left n) (spinMul_right n) h₀ (p := 3) (q := 11) (by decide) (by decide) (by decide)
    (no_mixed n 3 hn (Or.inl rfl)) (no_mixed n 11 hn (Or.inr rfl)) h₃pos h₁₁

private theorem spinInclusion_fourteen_pull_injective :
    Function.Injective (pull (spinOrbitFibreInclusion 12) 14) := by
  let f := spinOrbitFibreInclusion 12
  have he : Epi (SSet.homologyMap (TopCat.toSSet.map f) Rat 14) :=
    epi_homologyMap_spinOrbitFibreInclusion ℚ 12 2 (by decide)
      (spin_succ_low_zero 11 (by decide) (by decide) (by decide) (by decide))
  have hf := (ModuleCat.epi_iff_surjective _).mp he
  intro a b hab
  apply ((Spin 13).singularCohomologyDualEquiv 14).injective
  ext y
  obtain ⟨x, rfl⟩ := hf y
  have hEq := congrArg ((Spin 12).singularCohomologyDualEquiv (k := ℚ) 14) hab
  change (Spin 12).singularCohomologyDualEquiv (k := ℚ) 14 (TopCat.singularCohomologyMap f 14 a) =
    (Spin 12).singularCohomologyDualEquiv (k := ℚ) 14 (TopCat.singularCohomologyMap f 14 b) at hEq
  simp only [TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hEq
  exact LinearMap.congr_fun hEq x

private theorem betti_spinThirteen_fourteen_ne_two : β 13 14 ≠ 2 := by
  intro h₂
  let : Module.Finite ℚ (H (Spin 12) 14) := finite_spin_succ 11 (by decide) 14
  let : Module.Finite ℚ (H (Spin 13) 14) := finite_spin_succ 12 (by decide) 14
  let : Module.Finite ℚ (H (Spin 13) 11) := finite_spin_succ 12 (by decide) 11
  let : Module.Finite ℚ (ratCoh (Spin 12) 14) := ((Spin 12).finite_singularCohomology_iff 14).mpr inferInstance
  let : Module.Finite ℚ (ratCoh (Spin 13) 14) := ((Spin 13).finite_singularCohomology_iff 14).mpr inferInstance
  let : Module.Finite ℚ (ratCoh (Spin 13) 11) := ((Spin 13).finite_singularCohomology_iff 11).mpr inferInstance
  have hX : finrank ℚ (ratCoh (Spin 12) 14) = 2 :=
    ((Spin 12).finrank_singularCohomology 14).trans betti_spinTwelve_fourteen
  have hY : finrank ℚ (ratCoh (Spin 13) 14) = 2 := ((Spin 13).finrank_singularCohomology 14).trans h₂
  have h₃ : β 12 3 = 1 := (betti_low 12 (by decide) (by decide)).trans (by decide)
  have hCoh₃ : finrank ℚ (ratCoh (Spin 12) 3) = 1 := ((Spin 12).finrank_singularCohomology 3).trans h₃
  let : Nontrivial (ratCoh (Spin 12) 3) := Module.nontrivial_of_finrank_pos (R := ℚ) (hCoh₃.symm ▸ Nat.one_pos)
  obtain ⟨a, ha⟩ := exists_ne (0 : ratCoh (Spin 12) 3)
  let f := spinOrbitFibreInclusion 12
  have hs : Function.Surjective (pull f 14) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := pull f 14) (hY.trans hX.symm)).mp
      spinInclusion_fourteen_pull_injective
  have hsurj : Function.Surjective (pull f 11) := by
    apply surjective_pull_of_surjective_pull_add_of_primitive (X := Spin 12) (Y := Spin 13)
      (spinMul 12) (spinMul 13) f (spinInclusion_mul 12) (p := 3) (by decide) (by decide) (by decide) a ha
    · exact spin_cohomology_primitive 12 3 (by decide) (Or.inl rfl) a
    · exact spin_cohomology_primitive 12 11 (by decide) (Or.inr rfl)
    · exact hs
  have hle : β 12 11 ≤ β 13 11 := calc
    β 12 11 = finrank ℚ (ratCoh (Spin 12) 11) := ((Spin 12).finrank_singularCohomology 11).symm
    _ ≤ finrank ℚ (ratCoh (Spin 13) 11) := LinearMap.finrank_le_finrank_of_surjective (f := pull f 11) hsurj
    _ = β 13 11 := (Spin 13).finrank_singularCohomology 11
  rw [betti_eleven 12 (by decide), betti_eleven 13 (by decide)] at hle
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hle

private theorem betti_spinThirteen_fourteen : β 13 14 = 1 := by
  let : Module.Finite ℚ (H (Spin 12) 14) := finite_spin_succ 11 (by decide) 14
  let : Module.Finite ℚ (ratCoh (Spin 12) 14) := ((Spin 12).finite_singularCohomology_iff 14).mpr inferInstance
  have hle : β 13 14 ≤ β 12 14 := calc
    β 13 14 = finrank ℚ (ratCoh (Spin 13) 14) := ((Spin 13).finrank_singularCohomology 14).symm
    _ ≤ finrank ℚ (ratCoh (Spin 12) 14) := LinearMap.finrank_le_finrank_of_injective
      (f := pull (spinOrbitFibreInclusion 12) 14) spinInclusion_fourteen_pull_injective
    _ = β 12 14 := (Spin 12).finrank_singularCohomology 14
  have hpos := betti_fourteen_pos 13 (by decide)
  have hne := betti_spinThirteen_fourteen_ne_two
  rw [betti_spinTwelve_fourteen] at hle
  omega

private theorem betti_spinFourteen_fourteen : β 14 14 = 1 := by
  have h := compare_betti_fourteen 13 (by decide) (fun j hj => ?_) (by decide)
  · exact h.trans betti_spinThirteen_fourteen
  · exact spin_succ_low_zero 12 (by decide) (by omega) (by omega) (by omega)

private theorem betti_spinFifteen_fourteen : β 15 14 = 1 := by
  obtain ⟨P, hP, hF, _, hR, hπ⟩ := exists_spinOrbitPair_even_zero_projection 14 (by decide) (by decide)
  change P.fst = Spin 15 at hP
  have hRzero : IsZero (HR P 15) := relative_zero_of_fiber_zero (n := 14) (j := 15) (by decide) hR
    (spin_succ_low_zero 13 (by decide) (by decide) (by decide) (by decide))
  let f : H P.snd 14 ⟶ H P.fst 14 := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 14
  let : Mono f := P.mono_homologyMap_map_of_isZero Rat hRzero
  let : Epi f := (P.singularHomology_exact_space Rat 14).epi_f hπ
  let : IsIso f := isIso_of_mono_of_epi f
  obtain ⟨e⟩ := hF 14
  let e' : H P.snd 14 ≅ H (Spin 14) 14 := e
  have h : finrank ℚ (H P.fst 14) = 1 := (asIso f).toLinearEquiv.finrank_eq.symm.trans
    (e'.toLinearEquiv.finrank_eq.trans betti_spinFourteen_fourteen)
  rwa [hP] at h

private theorem betti_spinSixteen_fourteen : β 16 14 = 1 := by
  obtain ⟨P, hP, hF, hlo, _⟩ := exists_spinOrbitPair ℚ 15 (by decide)
  change P.fst = Spin 16 at hP
  obtain ⟨e⟩ := hF 14
  let e' : H P.snd 14 ≅ H (Spin 15) 14 := e
  let : Module.Finite ℚ (H (Spin 15) 14) := finite_spin_succ 14 (by decide) 14
  let : Module.Finite ℚ (H P.snd 14) := Module.Finite.equiv e'.symm.toLinearEquiv
  have hle : finrank ℚ (H P.fst 14) ≤ finrank ℚ (H P.snd 14) :=
    LinearMap.finrank_le_finrank_of_surjective ((ModuleCat.epi_iff_surjective _).mp
      (P.epi_homologyMap_map_of_isZero Rat (hlo 14 (by decide))))
  rw [e'.toLinearEquiv.finrank_eq, hP] at hle
  change β 16 14 ≤ β 15 14 at hle
  have hpos := betti_fourteen_pos 16 (by decide)
  rw [betti_spinFifteen_fourteen] at hle
  omega

/-- In sphere dimensions at least eight the fourteenth rational Betti number
of the simplex rotation quotient is two for the eleven-sphere and one in the
other dimensions. -/
theorem finrank_rotationQuotientFourteenthRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 14) = if n = 11 then 2 else 1 := by
  rw [← (quotientIso n 14 (by omega)).toLinearEquiv.finrank_eq]
  by_cases h : 15 ≤ n
  · rw [ite_eq_right (by omega)]
    exact (betti_stable 16 (n + 1) 14 (by omega) (by decide)).trans betti_spinSixteen_fourteen
  interval_cases n
  · exact betti_spinNine_fourteen
  · exact betti_spinTen_fourteen
  · exact betti_spinEleven_fourteen
  · exact betti_spinTwelve_fourteen
  · exact betti_spinThirteen_fourteen
  · exact betti_spinFourteen_fourteen
  · exact betti_spinFifteen_fourteen

/-- The fourteenth quotient Betti number shifts to degree `n + 15` for the
critical geodesic thickening. -/
theorem finrank_criticalGeodesicSphereRationalHomology_fourteenth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (Real.arccos (-1 / ((n : ℝ) + 1)))))) (n + 15)) = if n = 11 then 2 else 1 := by
  have e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 13)
  rw [show 13 + (n + 1) + 1 = n + 15 by omega] at e
  exact e.toLinearEquiv.finrank_eq.trans (finrank_rotationQuotientFourteenthRationalHomology n hn)

/-- The fourteenth quotient Betti number shifts to degree `n + 15` for the
critical chordal thickening. -/
theorem finrank_criticalChordalSphereRationalHomology_fourteenth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))) (n + 15)) = if n = 11 then 2 else 1 := by
  have e := rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 13)
  rw [show 13 + (n + 1) + 1 = n + 15 by omega] at e
  exact e.toLinearEquiv.finrank_eq.trans (finrank_rotationQuotientFourteenthRationalHomology n hn)

end MetricReconstruction
