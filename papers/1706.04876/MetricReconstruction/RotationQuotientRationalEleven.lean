module

public import MetricReconstruction.RotationQuotientRationalTen

import MetricReconstruction.RotationQuotientRationalDuality
import MetricReconstruction.RotationQuotientRationalElevenNumerical
import MetricReconstruction.RotationQuotientRationalFactorEleven
import MetricReconstruction.RotationQuotientRationalFactorRank
import TauCeti.LinearAlgebra.Exact

@[expose] public section

/-! # Rational homology of the ten-sphere rotation quotient -/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)

/-- In the Spin orbit fibration over the `n`-sphere, the connecting ranks
are bounded by the fiber and relative ranks. They account for the deficit
between the rank of total homology and the sum of those two ranks. -/
theorem exists_spinOrbit_rational_wang_ranks (n : ℕ) (hn : 1 ≤ n)
    (hfin : ∀ j, Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j)) :
    let F := TopCat.of (realCliffordSpinGroupZero n)
    let X := TopCat.of (realCliffordSpinGroupZero (n + 1))
    let b (j : ℕ) := finrank ℚ (fieldHomology ℚ F j)
    let r (j : ℕ) := if j < n then 0 else b (j - n)
    ∃ d : ℕ → ℕ,
      (∀ j, Module.Finite ℚ (fieldHomology ℚ X j)) ∧
      (∀ j, d j ≤ b j ∧ d j ≤ r (j + 1)) ∧
      (∀ j, finrank ℚ (fieldHomology ℚ X j) + d j + (if j = 0 then 0 else d (j - 1)) = b j + r j) := by
  dsimp only
  obtain ⟨P, hP, hF, hlo, hhi⟩ := exists_spinOrbitPair ℚ n hn
  change P.fst = Spin (n + 1) at hP
  let beta (j : ℕ) := finrank ℚ (H (Spin (n + 1)) j)
  let fiberRank (j : ℕ) := finrank ℚ (H (Spin n) j)
  let relativeRank (j : ℕ) := if j < n then 0 else fiberRank (j - n)
  have hF' (j : ℕ) : Module.Finite ℚ (H P.snd j) ∧ finrank ℚ (H P.snd j) = fiberRank j := by
    obtain ⟨e⟩ := hF j
    let e' : H P.snd j ≅ H (Spin n) j := e
    let := hfin j
    exact ⟨Module.Finite.equiv e'.symm.toLinearEquiv,
      e'.toLinearEquiv.finrank_eq⟩
  have hR' (j : ℕ) : Module.Finite ℚ (HR P j) ∧ finrank ℚ (HR P j) = relativeRank j := by
    by_cases hj : j < n
    · let := ModuleCat.subsingleton_of_isZero (hlo j hj)
      exact ⟨inferInstance, (ModuleCat.finrank_eq_zero_of_isZero (hlo j hj)).trans (ite_eq_left hj).symm⟩
    · obtain ⟨e⟩ := hhi (j - n)
      rw [show j - n + n = j by omega] at e
      let e' : HR P j ≅ H (Spin n) (j - n) := e
      let := hfin (j - n)
      exact ⟨Module.Finite.equiv e'.symm.toLinearEquiv,
        e'.toLinearEquiv.finrank_eq.trans (ite_eq_right hj).symm⟩
  let f (j : ℕ) : H P.snd j ⟶ H P.fst j := SSet.homologyMap (TopCat.toSSet.map P.map) Rat j
  let g (j : ℕ) : H P.fst j ⟶ HR P j := P.singularHomologyπ Rat j
  let δ (j : ℕ) : HR P (j + 1) ⟶ H P.snd j := P.singularHomologyδ Rat (j + 1) j rfl
  let d (j : ℕ) := finrank ℚ (δ j).hom.range
  have hfg (j : ℕ) : Function.Exact (f j).hom (g j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.singularHomology_exact_space Rat j)
  have hδf (j : ℕ) : Function.Exact (δ j).hom (f j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.singularHomology_exact_subspace Rat (j + 1) j rfl)
  have hgδ (j : ℕ) : Function.Exact (g (j + 1)).hom (δ j).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.singularHomology_exact_relative Rat (j + 1) j rfl)
  have hT (j : ℕ) : Module.Finite ℚ (H P.fst j) := by
    let := (hF' j).1
    let := (hR' j).1
    exact TauCeti.finiteDimensional_of_exact (hfg j)
  refine ⟨d, ?_, ?_, ?_⟩
  · intro j
    change Module.Finite ℚ (H (Spin (n + 1)) j)
    exact hP ▸ hT j
  · intro j
    change d j ≤ fiberRank j ∧ d j ≤ relativeRank (j + 1)
    rw [← (hF' j).2, ← (hR' (j + 1)).2]
    let := (hF' j).1
    let := (hR' (j + 1)).1
    exact ⟨Submodule.finrank_le _, LinearMap.finrank_range_le _⟩
  · intro j
    have hA : fiberRank j = d j + finrank ℚ (f j).hom.range := by
      let := (hF' j).1
      exact (hF' j).2.symm.trans
        (LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hδf j))
    have hB : beta j = finrank ℚ (f j).hom.range + finrank ℚ (g j).hom.range := by
      let := hT j
      have h := LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hfg j)
      change finrank ℚ (H P.fst j) = _ at h
      exact (congrArg (fun Y : TopCat.{0} => finrank ℚ (H Y j)) hP).symm.trans h
    have hC : relativeRank j = finrank ℚ (g j).hom.range + (if j = 0 then 0 else d (j - 1)) := by
      cases j with
      | zero =>
        have hz : g 0 = 0 := (hlo 0 (by omega)).eq_of_tgt _ _
        have hz' : (g 0).hom = 0 := congrArg (fun u : H P.fst 0 ⟶ HR P 0 => u.hom) hz
        rw [hz', LinearMap.range_zero, finrank_bot]
        simp [relativeRank, show 0 < n by omega]
      | succ j =>
        let := (hR' (j + 1)).1
        rw [ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
        exact (hR' (j + 1)).2.symm.trans
          (LinearMap.finrank_eq_finrank_range_add_finrank_range_of_exact _ _ (hgδ j))
    change beta j + d j + (if j = 0 then 0 else d (j - 1)) = fiberRank j + relativeRank j
    omega

private def quotientIso (j : ℕ) :
    H (Spin 11) j ≅ H (TopCat.of (SimplexRotationQuotient 10)) j :=
  spinRationalHomologyIsoRotation 10 j (by decide) ≪≫ rotationQuotientRationalHomologyIso 10 j

private theorem spinEleven_poincare (j : ℕ) (hj : j ≤ 55) :
    finrank ℚ (H (Spin 11) j) = finrank ℚ (H (Spin 11) (55 - j)) :=
  (quotientIso j).toLinearEquiv.finrank_eq.trans
    ((finrank_rotationQuotientRationalHomology_eq_compl 10 (by decide) j (55 - j)
      (by change j + (55 - j) = 55; omega)).trans
        (quotientIso (55 - j)).toLinearEquiv.finrank_eq.symm)

private theorem spinEleven_rank_nine :
    finrank ℚ (H (Spin 11) 9) = 0 :=
  (quotientIso 9).toLinearEquiv.finrank_eq.trans
    ((finrank_rotationQuotientNinthRationalHomology 10 (by decide)).trans (by decide))

/-- The rational Betti numbers of `Spin(11)`. -/
theorem finrank_spinElevenRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 11)) j) =
      if j ∈ ({18, 22, 26, 29, 33, 37} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} :
        Finset ℕ) then 1 else 0 := by
  let b (i : ℕ) := finrank ℚ (H (Spin 11) i)
  have hF (i : ℕ) : finrank ℚ (H (Spin 10) i) = SpinElevenRanks.fiber i :=
    finrank_spinTenRationalHomology i
  obtain ⟨d, _, hd, hw⟩ := exists_spinOrbit_rational_wang_ranks 10 (by decide) finite_spinTen
  have hd' (i : ℕ) : d i ≤ SpinElevenRanks.fiber i ∧ d i ≤ SpinElevenRanks.relative (i + 1) := by
    simpa only [hF, SpinElevenRanks.relative] using hd i
  have hw' (i : ℕ) : b i + d i + (if i = 0 then 0 else d (i - 1)) =
      SpinElevenRanks.fiber i + SpinElevenRanks.relative i := by
    simpa only [hF, SpinElevenRanks.relative] using hw i
  have hf (p : ℕ) (hp : p = 3 ∨ p = 7 ∨ p = 11) :
      ∃ q : ℕ → ℕ, ∀ i, b i = q i + (if p ≤ i then q (i - p) else 0) := by
    let : SimplyConnectedSpace (Spin 11) := simplyConnectedSpace_realCliffordSpinGroupZero 11 (by decide)
    let := finite_spinElevenRationalHomology
    obtain ⟨a, ha, hprim⟩ := exists_spinEleven_nonzero_primitive p hp
    have hodd : Odd p := by rcases hp with rfl | rfl | rfl <;> decide
    exact exists_finrank_fieldHomology_add_of_nonzero_primitive 1 (spinRationalMul 11)
      (spinRationalMul_left 11) (spinRationalMul_right 11) hodd a ha hprim
  exact SpinElevenRanks.betti_eq_of_wang_duality_factors b d hd' hw' spinEleven_poincare spinEleven_rank_nine hf j

/-- The rational Betti numbers of the ten-sphere rotation quotient. -/
theorem finrank_rotationQuotientTenRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 10)) j) =
      if j ∈ ({18, 22, 26, 29, 33, 37} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} :
        Finset ℕ) then 1 else 0 :=
  (quotientIso j).toLinearEquiv.finrank_eq.symm.trans (finrank_spinElevenRationalHomology j)

/-- The rational Betti numbers of the critical geodesic thickening of the ten-sphere. -/
theorem finrank_criticalGeodesicTenSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 10))
        (Real.arccos (-1 / ((10 : ℝ) + 1))))))).homology j) =
      if j ∈ ({29, 33, 37, 40, 44, 48} : Finset ℕ) then 2 else
      if j ∈ ({0, 14, 18, 21, 22, 25, 26, 30, 32, 36, 41, 45, 47, 51, 52, 55, 56, 59, 63, 66} :
        Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 10))
      (Real.arccos (-1 / ((10 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 10).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₁₂ : 12 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₁₂
    have htwo : b + 1 ∈ ({18, 22, 26, 29, 33, 37} : Finset ℕ) ↔
        b + 12 ∈ ({29, 33, 37, 40, 44, 48} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hone : b + 1 ∈ ({0, 3, 7, 10, 11, 14, 15, 19, 21, 25, 30, 34, 36, 40, 41, 44, 45, 48, 52, 55} :
        Finset ℕ) ↔
        b + 12 ∈ ({0, 14, 18, 21, 22, 25, 26, 30, 32, 36, 41, 45, 47, 51, 52, 55, 56, 59, 63, 66} :
        Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 10 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 10)) (b + 1)) = _
    simp only [finrank_rotationQuotientTenRationalHomology, htwo, hone]
  rw [ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega), ite_eq_right (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 10)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The rational Betti numbers of the critical chordal thickening of the ten-sphere. -/
theorem finrank_criticalChordalTenSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 10)
        (Real.sqrt (2 + 2 / ((10 : ℝ) + 1))))))).homology j) =
      if j ∈ ({29, 33, 37, 40, 44, 48} : Finset ℕ) then 2 else
      if j ∈ ({0, 14, 18, 21, 22, 25, 26, 30, 32, 36, 41, 45, 47, 51, 52, 55, 56, 59, 63, 66} :
        Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 10).trans (theorem_5_4_geodesic 10).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicTenSphereRationalHomology j)

end MetricReconstruction
