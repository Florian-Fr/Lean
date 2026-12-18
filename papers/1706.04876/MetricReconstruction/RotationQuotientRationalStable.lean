module

public import MetricReconstruction.RotationQuotientRationalEight

import MetricReconstruction.RationalLowDegreeProducts
import TauCeti.LinearAlgebra.Exact

@[expose] public section

/-!
# Tenth and eleventh rational homology in the Spin tower

The orbit exact sequence controls the ranks near the dimensions of the
base spheres. In degrees ten and twelve, products of primitive classes
give lower bounds that identify two of the connecting maps.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Module TauCeti TopComb TopComb.Discontinuity
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev β (n j : ℕ) := finrank ℚ (H (Spin n) j)

private theorem finite_spin (n : ℕ) (hn : 8 ≤ n) (j : ℕ) : Module.Finite ℚ (H (Spin n) j) := by
  revert j
  induction n, hn using Nat.le_induction with
  | base => exact finite_spinEight
  | succ n hn ih =>
    intro j
    obtain ⟨P, hP, hF, hlo, hhi⟩ := exists_spinOrbitPair ℚ n (by omega)
    change P.fst = Spin (n + 1) at hP
    let : Module.Finite ℚ (H P.snd j) := by
      obtain ⟨e⟩ := hF j
      let e' : H P.snd j ≅ H (Spin n) j := e
      let : Module.Finite ℚ (H (Spin n) j) := ih j
      exact Module.Finite.equiv e'.symm.toLinearEquiv
    let : Module.Finite ℚ (HR P j) := by
      by_cases hj : j < n
      · let := ModuleCat.subsingleton_of_isZero (hlo j hj)
        infer_instance
      · obtain ⟨e⟩ := hhi (j - n)
        rw [Nat.sub_add_cancel (le_of_not_gt hj)] at e
        let e' : HR P j ≅ H (Spin n) (j - n) := e
        let : Module.Finite ℚ (H (Spin n) (j - n)) := ih (j - n)
        exact Module.Finite.equiv e'.symm.toLinearEquiv
    let f : H P.snd j →ₗ[ℚ] H P.fst j := (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j).hom
    let g : H P.fst j →ₗ[ℚ] HR P j := (P.singularHomologyπ Rat j).hom
    have hExact : Function.Exact f g :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (P.singularHomology_exact_space Rat j)
    have h : Module.Finite ℚ (H P.fst j) := TauCeti.finiteDimensional_of_exact hExact
    exact hP ▸ h

private theorem spin_zero_of_betti_zero {n j : ℕ} (hn : 8 ≤ n) (h : β n j = 0) :
    IsZero (H (Spin n) j) := by
  let := finite_spin n hn j
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h)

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

private def quotientIso (n j : ℕ) (hn : 8 ≤ n) :
    H (Spin (n + 1)) j ≅ H (TopCat.of (SimplexRotationQuotient n)) j :=
  spinRationalHomologyIsoRotation n j (by omega) ≪≫ rotationQuotientRationalHomologyIso n j

private theorem betti_seven (n : ℕ) (hn : 9 ≤ n) : β n 7 = 1 := by
  have h := (quotientIso (n - 1) 7 (by omega)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientSeventhRationalHomology (n - 1) (by omega))
  rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h

private theorem betti_spinTen_nine : β 10 9 = 1 :=
  (quotientIso 9 9 (by decide)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientNinthRationalHomology 9 (by decide))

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

private theorem product_lower_bound (n q : ℕ) (hn : 8 ≤ n) (hq : q = 7 ∨ q = 9)
    (hqpos : 0 < β n q) : 0 < β n (3 + q) := by
  let (j : ℕ) : Module.Finite ℚ (H (Spin n) j) := finite_spin n hn j
  have h₀ : β n 0 = 1 := betti_low n hn (by decide)
  have h₁ : β n 1 = 0 := betti_low n hn (by decide)
  have h₂ : β n 2 = 0 := betti_low n hn (by decide)
  have h₃ : β n 3 = 1 := betti_low n hn (by decide)
  have h₄ : β n 4 = 0 := betti_low n hn (by decide)
  have h₅ : β n 5 = 0 := betti_low n hn (by decide)
  have h₆ : β n 6 = 0 := betti_low n hn (by decide)
  refine finrank_fieldHomology_add_pos_of_unital_mul (X := Spin n) (p := 3) (q := q)
    1 (spinMul n) (spinMul_left n) (spinMul_right n) h₀ (by decide) (by omega) (by omega)
    (fun i k hi hk hsum => ?_) (fun i k hi hk hsum => ?_) (by change 0 < β n 3; omega) hqpos
  · change β n i * β n k = 0
    have hi' : i < 3 := by omega
    have heq : k = 3 - i := by omega
    subst k
    interval_cases i <;> norm_num [h₁, h₂]
  · change β n i * β n k = 0
    rcases hq with rfl | rfl
    · have hi' : i < 7 := by omega
      have heq : k = 7 - i := by omega
      subst k
      interval_cases i <;> norm_num [h₁, h₂, h₄, h₅, h₆]
    · have hi' : i < 9 := by omega
      have heq : k = 9 - i := by omega
      subst k
      interval_cases i <;> norm_num [h₁, h₂, h₄, h₅, h₆]

private theorem betti_ten_pos (n : ℕ) (hn : 9 ≤ n) : 0 < β n 10 :=
  product_lower_bound n 7 (by omega) (Or.inl rfl) (by rw [betti_seven n hn]; decide)

private theorem relative_zero_of_fiber_zero {P : TopPair.{0}} {n j : ℕ} (hnj : n ≤ j)
    (hR : ∀ q, Nonempty (HR P (q + n) ≅ H (Spin n) q))
    (hf : IsZero (H (Spin n) (j - n))) : IsZero (HR P j) := by
  obtain ⟨e⟩ := hR (j - n)
  rw [Nat.sub_add_cancel hnj] at e
  exact hf.of_iso e

private theorem pair_betti_eq_fiber_of_relative_zero (P : TopPair.{0}) (j : ℕ)
    (hr : IsZero (HR P j)) (hr' : IsZero (HR P (j + 1))) :
    finrank ℚ (H P.fst j) = finrank ℚ (H P.snd j) := by
  let := P.isIso_homologyMap_map_of_isZero Rat hr' hr
  exact (asIso (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j)).toLinearEquiv.finrank_eq.symm

private theorem pair_betti_le_fiber_of_relative_zero (P : TopPair.{0}) (j : ℕ)
    [Module.Finite ℚ (H P.snd j)] (hr : IsZero (HR P j)) :
    finrank ℚ (H P.fst j) ≤ finrank ℚ (H P.snd j) :=
  LinearMap.finrank_le_finrank_of_surjective
    ((ModuleCat.epi_iff_surjective _).mp (P.epi_homologyMap_map_of_isZero Rat hr))

private theorem pair_adjacent_betti (P : TopPair.{0}) (j : ℕ)
    [Module.Finite ℚ (H P.snd j)] [Module.Finite ℚ (HR P (j + 1))]
    (hR : IsZero (HR P j)) (hF : IsZero (H P.snd (j + 1))) :
    finrank ℚ (H P.fst j) + finrank ℚ (HR P (j + 1)) =
      finrank ℚ (H P.snd j) + finrank ℚ (H P.fst (j + 1)) := by
  let f : H P.fst (j + 1) →ₗ[ℚ] HR P (j + 1) := (P.singularHomologyπ Rat (j + 1)).hom
  let g : HR P (j + 1) →ₗ[ℚ] H P.snd j := (P.singularHomologyδ Rat (j + 1) j rfl).hom
  let k : H P.snd j →ₗ[ℚ] H P.fst j := (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j).hom
  have hf : Function.Injective f :=
    (ModuleCat.mono_iff_injective _).mp ((P.singularHomology_exact_space Rat (j + 1)).mono_g
      (hF.eq_of_src _ _))
  have hk : Function.Surjective k :=
    (ModuleCat.epi_iff_surjective _).mp (P.epi_homologyMap_map_of_isZero Rat hR)
  have hfg : Function.Exact f g := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_relative Rat (j + 1) j rfl)
  have hgk : Function.Exact g k := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_subspace Rat (j + 1) j rfl)
  have h₁ := g.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at h₁
  have h₂ := k.finrank_range_add_finrank_ker
  rw [hgk.linearMap_ker_eq, LinearMap.range_eq_top.mpr hk, finrank_top] at h₂
  omega

private theorem spin_low_zero {n j : ℕ} (hn : 8 ≤ n) (hj : j ≤ 6) (h₀ : j ≠ 0) (h₃ : j ≠ 3) :
    IsZero (H (Spin n) j) :=
  spin_zero_of_betti_zero hn ((betti_low n hn hj).trans (ite_eq_right (not_or.mpr ⟨h₀, h₃⟩)))

private theorem spinNine_twelve_zero : IsZero (H (Spin 9) 12) := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 8 (by decide)
  change P.fst = Spin 9 at hP
  obtain ⟨eF⟩ := hF 12
  let eF' : H P.snd 12 ≅ H (Spin 8) 12 := eF
  have hFz := (spin_zero_of_betti_zero (n := 8) (by decide)
    ((finrank_spinEightRationalHomology 12).trans (by decide))).of_iso eF'
  have hRz : IsZero (HR P 12) := relative_zero_of_fiber_zero (by decide) hR
    (spin_low_zero (by decide) (by decide) (by decide) (by decide))
  have hz : IsZero (H P.fst 12) := (P.singularHomology_exact_space Rat 12).isZero_X₂
    (hFz.eq_of_src _ _) (hRz.eq_of_tgt _ _)
  exact hP ▸ hz

private theorem spinTen_betti_ten_eleven_twelve :
    β 10 10 = β 9 10 ∧ β 10 11 = β 9 11 ∧ β 10 12 = 1 := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 9 (by decide)
  change P.fst = Spin 10 at hP
  have hz (j : ℕ) (h : j = 10 ∨ j = 11) : IsZero (HR P j) :=
    relative_zero_of_fiber_zero (by omega) hR (spin_low_zero (by decide) (by omega) (by omega) (by omega))
  obtain ⟨e₁₀⟩ := hF 10
  obtain ⟨e₁₁⟩ := hF 11
  obtain ⟨e₁₂⟩ := hF 12
  obtain ⟨eR⟩ := hR 3
  let e₁₀' : H P.snd 10 ≅ H (Spin 9) 10 := e₁₀
  let e₁₁' : H P.snd 11 ≅ H (Spin 9) 11 := e₁₁
  let e₁₂' : H P.snd 12 ≅ H (Spin 9) 12 := e₁₂
  let eR' : HR P 12 ≅ H (Spin 9) 3 := eR
  let : Module.Finite ℚ (H (Spin 9) 3) := finite_spin 9 (by decide) 3
  let : Module.Finite ℚ (H (Spin 9) 11) := finite_spin 9 (by decide) 11
  let : Module.Finite ℚ (H P.snd 11) := Module.Finite.equiv e₁₁'.symm.toLinearEquiv
  let : Module.Finite ℚ (HR P 12) := Module.Finite.equiv eR'.symm.toLinearEquiv
  have hRone : finrank ℚ (HR P 12) = 1 := eR'.toLinearEquiv.finrank_eq.trans (betti_low 9 (by decide) (by decide))
  have hFzero := spinNine_twelve_zero.of_iso e₁₂'
  have hπ : Mono (P.singularHomologyπ Rat 12) :=
    (P.singularHomology_exact_space Rat 12).mono_g (hFzero.eq_of_src _ _)
  have h₁₂le : finrank ℚ (H P.fst 12) ≤ finrank ℚ (HR P 12) :=
    LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective _).mp hπ)
  have h₁₂pos : 0 < finrank ℚ (H P.fst 12) := by
    rw [hP]
    exact product_lower_bound 10 9 (by decide) (Or.inr rfl) (by rw [betti_spinTen_nine]; decide)
  have h₁₂ : finrank ℚ (H P.fst 12) = 1 := by omega
  have h₁₁ := pair_adjacent_betti P 11 (hz 11 (Or.inr rfl)) hFzero
  have h₁₀ := (pair_betti_eq_fiber_of_relative_zero P 10 (hz 10 (Or.inl rfl))
    (hz 11 (Or.inr rfl))).trans e₁₀'.toLinearEquiv.finrank_eq
  rw [e₁₁'.toLinearEquiv.finrank_eq, h₁₂, hRone] at h₁₁
  rw [hP] at h₁₀ h₁₁ h₁₂
  exact ⟨h₁₀, Nat.add_right_cancel h₁₁, h₁₂⟩

/-- The twelfth rational Betti number of the nine-sphere rotation quotient is one. -/
theorem finrank_rotationQuotientNineTwelfthRationalHomology :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 9)) 12) = 1 :=
  (quotientIso 9 12 (by decide)).toLinearEquiv.finrank_eq.symm.trans
    spinTen_betti_ten_eleven_twelve.2.2

/-- The twelfth rational homology of the eight-sphere rotation quotient vanishes. -/
theorem isZero_rotationQuotientEightTwelfthRationalHomology :
    IsZero (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 8)) 12) :=
  spinNine_twelve_zero.of_iso (quotientIso 8 12 (by decide)).symm

/-- Under the join shift, the twelfth quotient class gives a degree-twenty-two
rational class in the critical geodesic thickening of the nine-sphere. -/
theorem finrank_criticalGeodesicNineSphereRationalHomology_twentyTwo :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient 9)) (Real.arccos (-1 / ((9 : ℝ) + 1)))))) 22) = 1 :=
  (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 9 11)).toLinearEquiv.finrank_eq.trans
    finrank_rotationQuotientNineTwelfthRationalHomology

/-- The critical chordal thickening of the nine-sphere has rational Betti number one
in degree twenty-two. -/
theorem finrank_criticalChordalNineSphereRationalHomology_twentyTwo :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere 9) (Real.sqrt (2 + 2 / ((9 : ℝ) + 1)))))) 22) = 1 :=
  (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso 9 11)).toLinearEquiv.finrank_eq.trans
    finrank_rotationQuotientNineTwelfthRationalHomology

private theorem spinEleven_betti_ten_eleven : β 11 10 = β 10 10 ∧ β 11 11 = β 10 11 := by
  obtain ⟨P, hP, hF, _, hR, hπ⟩ := exists_spinOrbitPair_even_zero_projection 10 (by decide) (by decide)
  change P.fst = Spin 11 at hP
  have hz (j : ℕ) (h : j = 11 ∨ j = 12) : IsZero (HR P j) :=
    relative_zero_of_fiber_zero (by omega) hR (spin_low_zero (by decide) (by omega) (by omega) (by omega))
  let f := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 10
  let : Mono f := P.mono_homologyMap_map_of_isZero Rat (hz 11 (Or.inl rfl))
  let : Epi f := (P.singularHomology_exact_space Rat 10).epi_f hπ
  let : IsIso f := isIso_of_mono_of_epi f
  obtain ⟨e₁₀⟩ := hF 10
  obtain ⟨e₁₁⟩ := hF 11
  have h₁₀ : finrank ℚ (H P.fst 10) = β 10 10 :=
    (asIso f).toLinearEquiv.finrank_eq.symm.trans e₁₀.toLinearEquiv.finrank_eq
  have h₁₁ : finrank ℚ (H P.fst 11) = β 10 11 :=
    (pair_betti_eq_fiber_of_relative_zero P 11 (hz 11 (Or.inl rfl)) (hz 12 (Or.inr rfl))).trans
      e₁₁.toLinearEquiv.finrank_eq
  rw [hP] at h₁₀ h₁₁
  exact ⟨h₁₀, h₁₁⟩

private theorem betti_ten_le (n : ℕ) (hn : 8 ≤ n) : β n 10 ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : β 8 10 = 2 := (finrank_spinEightRationalHomology 10).trans (by decide)
    exact h.le
  | succ n hn ih =>
    by_cases h₉ : n = 9
    · subst n
      exact spinTen_betti_ten_eleven_twelve.1.le.trans ih
    by_cases h₁₀ : n = 10
    · subst n
      exact spinEleven_betti_ten_eleven.1.le.trans ih
    obtain ⟨P, hP, hF, hlo, hR⟩ := exists_spinOrbitPair ℚ n (by omega)
    change P.fst = Spin (n + 1) at hP
    obtain ⟨e⟩ := hF 10
    let e' : H P.snd 10 ≅ H (Spin n) 10 := e
    let : Module.Finite ℚ (H (Spin n) 10) := finite_spin n hn 10
    let : Module.Finite ℚ (H P.snd 10) := Module.Finite.equiv e'.symm.toLinearEquiv
    have hRzero : IsZero (HR P 10) := by
      by_cases h : n = 8
      · subst n
        exact relative_zero_of_fiber_zero (by decide) hR
          (spin_low_zero (by decide) (by decide) (by decide) (by decide))
      · exact hlo 10 (by omega)
    have hle := pair_betti_le_fiber_of_relative_zero P 10 hRzero
    rw [e'.toLinearEquiv.finrank_eq, hP] at hle
    exact hle.trans ih

/-- The tenth rational Betti number of the simplex rotation quotient is positive
and at most two in every sphere dimension at least eight. -/
theorem finrank_rotationQuotientTenthRationalHomology_bounds (n : ℕ) (hn : 8 ≤ n) :
    let r := finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 10)
    0 < r ∧ r ≤ 2 := by
  dsimp only
  rw [← (quotientIso n 10 hn).toLinearEquiv.finrank_eq]
  exact ⟨betti_ten_pos (n + 1) (by omega), betti_ten_le (n + 1) (by omega)⟩

private theorem spinTwelve_betti_ten_eleven (hten : β 11 10 = 1) :
    β 12 10 = 1 ∧ β 12 11 = β 11 11 + 1 := by
  obtain ⟨P, hP, hF, hlo, hR⟩ := exists_spinOrbitPair ℚ 11 (by decide)
  change P.fst = Spin 12 at hP
  obtain ⟨e₁₀⟩ := hF 10
  obtain ⟨e₁₁⟩ := hF 11
  obtain ⟨eR⟩ := hR 0
  let e₁₀' : H P.snd 10 ≅ H (Spin 11) 10 := e₁₀
  let e₁₁' : H P.snd 11 ≅ H (Spin 11) 11 := e₁₁
  let eR' : HR P 11 ≅ H (Spin 11) 0 := eR
  let : Module.Finite ℚ (H (Spin 11) 10) := finite_spin 11 (by decide) 10
  let : Module.Finite ℚ (H (Spin 11) 11) := finite_spin 11 (by decide) 11
  let : Module.Finite ℚ (H P.snd 10) := Module.Finite.equiv e₁₀'.symm.toLinearEquiv
  let : Module.Finite ℚ (H P.snd 11) := Module.Finite.equiv e₁₁'.symm.toLinearEquiv
  let : Module.Finite ℚ (H P.fst 10) := hP.symm ▸ finite_spin 12 (by decide) 10
  let : Module.Finite ℚ (H P.fst 11) := hP.symm ▸ finite_spin 12 (by decide) 11
  have hr₁₀ := hlo 10 (by decide)
  have hr₁₂ : IsZero (HR P 12) := relative_zero_of_fiber_zero (by decide) hR
    (spin_low_zero (by decide) (by decide) (by decide) (by decide))
  have hFone : finrank ℚ (H P.snd 10) = 1 := e₁₀'.toLinearEquiv.finrank_eq.trans hten
  have hRone : finrank ℚ (HR P 11) = 1 := eR'.toLinearEquiv.finrank_eq.trans (betti_low 11 (by decide) (by decide))
  have h₁₀ : finrank ℚ (H P.fst 10) = 1 := by
    have hle := pair_betti_le_fiber_of_relative_zero P 10 hr₁₀
    have hpos : 0 < finrank ℚ (H P.fst 10) := by rw [hP]; exact betti_ten_pos 12 (by decide)
    omega
  let f₁₀ : H P.snd 10 ⟶ H P.fst 10 := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 10
  let : Mono f₁₀ := (ModuleCat.mono_iff_injective _).mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f₁₀.hom) (hFone.trans h₁₀.symm)).mpr
      ((ModuleCat.epi_iff_surjective _).mp (P.epi_homologyMap_map_of_isZero Rat hr₁₀)))
  have hδ : P.singularHomologyδ Rat 11 10 rfl = 0 := (cancel_mono f₁₀).mp
    ((P.singularHomologyδ_comp Rat 11 10 rfl).trans (zero_comp (f := f₁₀)).symm)
  let f : H P.snd 11 ⟶ H P.fst 11 := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 11
  let g : H P.fst 11 ⟶ HR P 11 := P.singularHomologyπ Rat 11
  have hf : Mono f := P.mono_homologyMap_map_of_isZero Rat hr₁₂
  have hg : Epi g := (P.singularHomology_exact_relative Rat 11 10 rfl).epi_f hδ
  have hexact : Function.Exact f.hom g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.singularHomology_exact_space Rat 11)
  have h₁₁ := hexact.finrank_eq_add ((ModuleCat.mono_iff_injective _).mp hf)
    ((ModuleCat.epi_iff_surjective _).mp hg)
  change finrank ℚ (H P.fst 11) = finrank ℚ (H P.snd 11) + finrank ℚ (HR P 11) at h₁₁
  rw [e₁₁'.toLinearEquiv.finrank_eq, hRone, hP] at h₁₁
  rw [hP] at h₁₀
  exact ⟨h₁₀, h₁₁⟩

private theorem spin_betti_stable (a j : ℕ) (hj : j + 1 < a) (n : ℕ) (han : a ≤ n) : β n j = β a j := by
  induction n, han using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ (n - 1) j (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega),
      show n - 1 + 2 = n + 1 by omega] at e
    exact e.toLinearEquiv.finrank_eq.symm.trans ih

private theorem spinThirteen_betti_ten_eleven (hten : β 12 10 = 1) (heleven : β 12 11 = 2) :
    β 13 10 = 1 ∧ β 13 11 = 1 := by
  have h₁₀ := (spin_betti_stable 12 10 (by decide) 13 (by decide)).trans hten
  have h₁₁ := (spin_even_orbit_rationalHomology 12 (by decide) (by decide) (finite_spin 12 (by decide) 11)).2
  change 1 + β 13 11 = β 12 11 at h₁₁
  exact ⟨h₁₀, by omega⟩

private theorem spin_betti_ten_eleven_of_spinNine (hten : β 9 10 = 1) (heleven : β 9 11 = 1)
    (n : ℕ) (hn : 9 ≤ n) : β n 10 = 1 ∧ β n 11 = if n = 12 then 2 else 1 := by
  have h₁₀ten := spinTen_betti_ten_eleven_twelve.1.trans hten
  have h₁₀eleven := spinTen_betti_ten_eleven_twelve.2.1.trans heleven
  have h₁₁ten := spinEleven_betti_ten_eleven.1.trans h₁₀ten
  have h₁₁eleven := spinEleven_betti_ten_eleven.2.trans h₁₀eleven
  obtain ⟨h₁₂ten, h₁₂eleven⟩ := spinTwelve_betti_ten_eleven h₁₁ten
  rw [h₁₁eleven] at h₁₂eleven
  by_cases h : 13 ≤ n
  · obtain ⟨h₁₃ten, h₁₃eleven⟩ := spinThirteen_betti_ten_eleven h₁₂ten h₁₂eleven
    refine ⟨(spin_betti_stable 13 10 (by decide) n h).trans h₁₃ten, ?_⟩
    rw [ite_eq_right (by omega)]
    exact (spin_betti_stable 13 11 (by decide) n h).trans h₁₃eleven
  · interval_cases n
    · exact ⟨hten, heleven⟩
    · exact ⟨h₁₀ten, h₁₀eleven⟩
    · exact ⟨h₁₁ten, h₁₁eleven⟩
    · exact ⟨h₁₂ten, h₁₂eleven⟩

/-- The tenth and eleventh Betti numbers of the eight-sphere quotient determine the
corresponding ranks for all higher-dimensional simplex rotation quotients. -/
theorem finrank_rotationQuotientTenthEleventhRationalHomology_of_eight
    (hten : finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 8)) 10) = 1)
    (heleven : finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 8)) 11) = 1)
    (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 10) = 1 ∧
      finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 11) = if n = 11 then 2 else 1 := by
  have h := spin_betti_ten_eleven_of_spinNine
    ((quotientIso 8 10 (by decide)).toLinearEquiv.finrank_eq.trans hten)
    ((quotientIso 8 11 (by decide)).toLinearEquiv.finrank_eq.trans heleven) (n + 1) (by omega)
  refine ⟨(quotientIso n 10 hn).toLinearEquiv.finrank_eq.symm.trans h.1, ?_⟩
  have he : n + 1 = 12 ↔ n = 11 := by omega
  simpa only [he] using (quotientIso n 11 hn).toLinearEquiv.finrank_eq.symm.trans h.2

end MetricReconstruction
