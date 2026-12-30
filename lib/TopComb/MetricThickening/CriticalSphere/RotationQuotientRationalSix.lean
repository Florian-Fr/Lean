module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalFive

import TopComb.MetricThickening.CriticalSphere.RationalLowDegreeProducts
import TopComb.Homotopy.SphereFibrationProjection
import TauCeti.Topology.Homotopy.Homotopic.Translation
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

@[expose] public section

/-!
# Low-degree rational homology of the six-sphere rotation quotient

Right translation in Spin(7) makes the orbit map homotopic to its composite
with the antipodal map of the six-sphere. This forces the map on degree-six
rational homology to vanish. The relative projection for the orbit fibration
then determines the groups at the neighbouring degrees of its exact sequence.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace TopComb.CriticalSphere

open RegularFrame

private abbrev SpinSix := TopCat.of (realCliffordSpinGroupZero 6)
private abbrev SpinSeven := TopCat.of (realCliffordSpinGroupZero 7)
private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H (X : TopCat.{0}) (j : ℕ) : ModuleCat ℚ :=
  ((singularChains ℚ).obj X).homology j
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j

private abbrev V := EuclideanSpace ℝ (Fin 7)
private abbrev Base := TopCat.of (sphere (0 : V) 1)
private abbrev G := realCliffordSpinGroupZero 7

private def baseHomeomorph : realCliffordUnitLevel 7 ≃ₜ Base :=
  realCliffordUnitLevelHomeomorphSphere 7

private def orbit : C(G, realCliffordUnitLevel 7) :=
  realCliffordSpinOrbitMap 7 (realCliffordSpinLastUnit 6)

private def projection : SpinSeven ⟶ Base :=
  TopCat.ofHom ((baseHomeomorph : C(realCliffordUnitLevel 7, Base)).comp orbit)

private theorem projection_isSerreFibration : TauCeti.TopCat.serreFibrations projection := by
  have h₀ : TauCeti.TopCat.serreFibrations (TopCat.ofHom orbit) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (isFiberBundle_realCliffordSpinOrbitMap 6)
  let e : TopCat.of (realCliffordUnitLevel 7) ≅ Base := TopCat.isoOfHomeo baseHomeomorph
  change TauCeti.TopCat.serreFibrations ((TopCat.ofHom orbit) ≫ e.hom)
  exact MorphismProperty.comp_mem _ _ _ h₀ (MorphismProperty.of_isIso _ _)

private theorem projection_fiber (x : Base) :
    Nonempty ((projection ⁻¹' {x} : Set G) ≃ₜ SpinSix) := by
  obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap 6 (baseHomeomorph.symm x)
  exact ⟨(Homeomorph.setCongr (by
    ext y
    change baseHomeomorph (orbit y) = x ↔ orbit y = baseHomeomorph.symm x
    exact ⟨fun h => baseHomeomorph.injective (h.trans (baseHomeomorph.apply_symm_apply x).symm),
      fun h => (congrArg baseHomeomorph h).trans (baseHomeomorph.apply_symm_apply x)⟩)).trans
    (e.preimageSingletonHomeomorph he)⟩

private def antipodal : Base ⟶ Base := TopCat.ofHom ⟨Neg.neg, continuous_neg⟩

attribute [local instance high] SubMulAction.smul' SubMulAction.mulAction

private theorem projection_homotopic_antipodal : Nonempty (TopCat.Homotopy projection
    (projection ≫ antipodal)) := by
  let : SimplyConnectedSpace G := simplyConnectedSpace_realCliffordSpinGroupZero _ (by decide)
  let b : realCliffordUnitLevel 7 := realCliffordSpinLastUnit 6
  obtain ⟨a, ha⟩ := realCliffordSpinOrbitMap_surjective 7 (by decide) b
    (realCliffordUnitLevelAntipode b)
  have h₁ : (TopCat.ofHom (ContinuousMap.mulRight a)) ≫ projection = projection ≫ antipodal := by
    ext s : 1
    change baseHomeomorph (orbit (s * a)) = -baseHomeomorph (orbit s)
    have ha' : (a • b : realCliffordUnitLevel 7) = realCliffordUnitLevelAntipode b := by
      simpa only [realCliffordSpinOrbitMap_apply] using ha
    have he : orbit (s * a) = realCliffordUnitLevelAntipode (orbit s) := by
      simp only [orbit, realCliffordSpinOrbitMap_apply]
      rw [mul_smul, ha', smul_realCliffordUnitLevelAntipode]
    rw [he]
    apply Subtype.ext
    simp only [baseHomeomorph, coe_realCliffordUnitLevelHomeomorphSphere_apply,
      coe_realCliffordUnitLevelAntipode, coe_neg_sphere, map_neg]
  rw [← h₁]
  have ht := (PathConnectedSpace.joined (1 : G) a).homotopic_id_mulRight
  have hp := ContinuousMap.Homotopic.refl projection.hom
  exact hp.comp ht

private theorem projection_homology_six_eq_zero :
    SSet.homologyMap (TopCat.toSSet.map projection) Rat 6 = 0 := by
  let R := reducedSingularHomologyFunctor Rat 6
  let η := reducedSingularHomologySuccIso Rat 5
  obtain ⟨h⟩ := projection_homotopic_antipodal
  have he : R.map projection = R.map (projection ≫ antipodal) :=
    reducedSingularHomologyFunctor_map_eq_of_homotopy Rat h 6
  have hn : R.map antipodal = -𝟙 _ := by
    simpa only [antipodal, show (-1 : ℤ) ^ (6 + 1) = -1 by decide, neg_smul, one_smul] using
      reducedSingularHomologyFunctor_map_sphere_neg Rat (E := V) (n := 6) (by simp [V])
  rw [Functor.map_comp, hn, Preadditive.comp_neg, Category.comp_id] at he
  have htwo : (2 : ℚ) • R.map projection = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact he.symm
  have hz := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hmap : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 6).obj Rat).map projection = 0 := by
    apply (cancel_epi (η.hom.app SpinSeven)).mp
    rw [← η.hom.naturality projection]
    change R.map projection ≫ η.hom.app Base = η.hom.app SpinSeven ≫ 0
    rw [hz, zero_comp, comp_zero]
  exact hmap

private abbrev pole : Base := spherePolePoint
  (show Fintype.card (Fin 7) = 6 + 1 by decide)

private abbrev P : TopPair := TopPair.ofSubset (projection ⁻¹' {pole})

private theorem projection_pair_fiber_homology (j : ℕ) : Nonempty (H P.snd j ≅ H SpinSix j) := by
  obtain ⟨e⟩ := projection_fiber pole
  exact ⟨e.toHomotopyEquiv.singularHomologyIso Rat j⟩

private theorem projection_pair_rel_homology (j : ℕ) :
    Nonempty (HR P (j + 6) ≅ H SpinSix j) := by
  let h : Fintype.card (Fin 7) = 6 + 1 := by decide
  obtain ⟨e⟩ := projection_fiber (sphereTopCellCenter h)
  exact ⟨TauCeti.TopCat.sphereFibrationSingularHomologyIso h projection_isSerreFibration ℚ (by decide) j ≪≫
    e.toHomotopyEquiv.singularHomologyIso Rat j⟩

private theorem spinSix_homology_finrank (j : ℕ) :
    finrank ℚ (H SpinSix j) = if j ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 5 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 5 j).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientFiveRationalHomology j)

private abbrev fiberDegrees : Finset ℕ := {0, 3, 5, 7, 8, 10, 12, 15}
private abbrev relativeDegrees : Finset ℕ := {6, 9, 11, 13, 14, 16, 18, 21}

private theorem fiberFinrank (j : ℕ) :
    finrank ℚ (H P.snd j) = if j ∈ fiberDegrees then 1 else 0 := by
  obtain ⟨e⟩ := projection_pair_fiber_homology j
  exact e.toLinearEquiv.finrank_eq.trans (spinSix_homology_finrank j)

private theorem relativeFinrank (j : ℕ) :
    finrank ℚ (HR P j) = if j ∈ relativeDegrees then 1 else 0 := by
  by_cases hj : j < 6
  · have hz := TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt
      (show Fintype.card (Fin 7) = 6 + 1 by decide) projection_isSerreFibration ℚ hj
    rw [ModuleCat.finrank_eq_zero_of_isZero hz, ite_eq_right]
    simp only [relativeDegrees, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have heq : j - 6 + 6 = j := by omega
    obtain ⟨e⟩ := projection_pair_rel_homology (j - 6)
    rw [heq] at e
    have hmem : j - 6 ∈ fiberDegrees ↔ j ∈ relativeDegrees := by
      simp only [fiberDegrees, relativeDegrees, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [e.toLinearEquiv.finrank_eq, spinSix_homology_finrank]
    by_cases hm : j ∈ relativeDegrees
    · rw [ite_eq_left (hmem.mpr hm), ite_eq_left hm]
    · rw [ite_eq_right (mt hmem.mp hm), ite_eq_right hm]

private theorem fiberIsZero {j : ℕ} (hj : j ∉ fiberDegrees) : IsZero (H P.snd j) := by
  obtain ⟨e⟩ := projection_pair_fiber_homology j
  exact (isZero_spinSixRationalHomology_of_notMem j hj).of_iso e

private theorem relativeIsZero {j : ℕ} (hj : j ∉ relativeDegrees) : IsZero (HR P j) := by
  by_cases hlo : j < 6
  · exact TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt
      (show Fintype.card (Fin 7) = 6 + 1 by decide) projection_isSerreFibration ℚ hlo
  · obtain ⟨e⟩ := projection_pair_rel_homology (j - 6)
    rw [show j - 6 + 6 = j by omega] at e
    refine (isZero_spinSixRationalHomology_of_notMem _ ?_).of_iso e
    simp only [relativeDegrees, Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    omega

private theorem isZero_spinSevenRationalHomology_of_notMem {j : ℕ}
    (hjF : j ∉ fiberDegrees) (hjR : j ∉ relativeDegrees) : IsZero (H SpinSeven j) :=
  (P.singularHomology_exact_space Rat j).isZero_of_both_isZero (fiberIsZero hjF) (relativeIsZero hjR)

private theorem finite_fiber (j : ℕ) : Module.Finite ℚ (H P.snd j) := by
  by_cases h : j ∈ fiberDegrees
  · exact Module.finite_of_finrank_eq_succ ((fiberFinrank j).trans (ite_eq_left h))
  · let := ModuleCat.subsingleton_of_isZero (fiberIsZero h)
    infer_instance

private theorem finite_relative (j : ℕ) : Module.Finite ℚ (HR P j) := by
  by_cases h : j ∈ relativeDegrees
  · exact Module.finite_of_finrank_eq_succ ((relativeFinrank j).trans (ite_eq_left h))
  · let := ModuleCat.subsingleton_of_isZero (relativeIsZero h)
    infer_instance

/-- Every rational homology group of `Spin(7)` is finite-dimensional. -/
theorem finite_spinSeven (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 7)) j) := by
  let A := H P.snd j
  let B := H SpinSeven j
  let D := HR P j
  let f : A →ₗ[ℚ] B := (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j).hom
  let g : B →ₗ[ℚ] D := (P.singularHomologyπ Rat j).hom
  let : Module.Finite ℚ A := finite_fiber j
  let : Module.Finite ℚ D := finite_relative j
  have hx : Function.Exact f g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.singularHomology_exact_space Rat j)
  exact TauCeti.finiteDimensional_of_exact hx

private theorem spinSevenRankFiber (j : ℕ) (hR : j ∉ relativeDegrees)
    (hR' : j + 1 ∉ relativeDegrees) : finrank ℚ (H SpinSeven j) = finrank ℚ (H P.snd j) := by
  let := P.isIso_homologyMap_map_of_isZero Rat (relativeIsZero hR') (relativeIsZero hR)
  exact (asIso (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j)).toLinearEquiv.finrank_eq.symm

private theorem spinSevenRankRelative (j : ℕ) (hj : 0 < j) (hF : j ∉ fiberDegrees)
    (hF' : j - 1 ∉ fiberDegrees) : finrank ℚ (H SpinSeven j) = finrank ℚ (HR P j) := by
  let : Mono (P.singularHomologyπ Rat j) :=
    (P.singularHomology_exact_space Rat j).mono_g ((fiberIsZero hF).eq_of_src _ _)
  let : Epi (P.singularHomologyπ Rat j) :=
    (P.singularHomology_exact_relative Rat j (j - 1) (by omega)).epi_f
      ((fiberIsZero hF').eq_of_tgt _ _)
  let := isIso_of_mono_of_epi (P.singularHomologyπ Rat j)
  exact (asIso (P.singularHomologyπ Rat j)).toLinearEquiv.finrank_eq

private theorem spinSevenRankPair (j : ℕ) (hF : j ∈ fiberDegrees)
    (hR : j + 1 ∈ relativeDegrees) (hF' : j + 1 ∉ fiberDegrees)
    (hR' : j ∉ relativeDegrees) :
    finrank ℚ (H SpinSeven (j + 1)) = finrank ℚ (H SpinSeven j) := by
  let A := H SpinSeven (j + 1)
  let B := HR P (j + 1)
  let D := H P.snd j
  let E := H SpinSeven j
  let f : A →ₗ[ℚ] B := (P.singularHomologyπ Rat (j + 1)).hom
  let g : B →ₗ[ℚ] D := (P.singularHomologyδ Rat (j + 1) j rfl).hom
  let k : D →ₗ[ℚ] E := (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j).hom
  let : Module.Finite ℚ B := finite_relative _
  let : Module.Finite ℚ D := finite_fiber _
  have hf : Function.Injective f :=
    (ModuleCat.mono_iff_injective _).mp ((P.singularHomology_exact_space Rat (j + 1)).mono_g
      ((fiberIsZero hF').eq_of_src _ _))
  have hk : Function.Surjective k :=
    (ModuleCat.epi_iff_surjective _).mp (P.epi_homologyMap_map_of_isZero Rat (relativeIsZero hR'))
  have hfg : Function.Exact f g := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_relative Rat (j + 1) j rfl)
  have hgk : Function.Exact g k := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (P.singularHomology_exact_subspace Rat (j + 1) j rfl)
  have h₁ := g.finrank_range_add_finrank_ker
  rw [hfg.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf] at h₁
  have h₂ := k.finrank_range_add_finrank_ker
  rw [hgk.linearMap_ker_eq, LinearMap.range_eq_top.mpr hk, finrank_top] at h₂
  have h₃ : finrank ℚ B = 1 := (relativeFinrank _).trans (ite_eq_left hR)
  have h₄ : finrank ℚ D = 1 := (fiberFinrank _).trans (ite_eq_left hF)
  change finrank ℚ A = finrank ℚ E
  omega

private theorem projection_pair_homologyπ_six_eq_zero : P.singularHomologyπ Rat 6 = 0 := by
  let f := TopPair.ofSubsetMap projection
    (show MapsTo projection (projection ⁻¹' {pole}) {pole} from fun _ h => h)
  have hc (b : Base) : PathConnectedSpace (projection ⁻¹' {b} : Set G) := by
    obtain ⟨e⟩ := projection_fiber b
    let := simplyConnectedSpace_realCliffordSpinGroupZero 6 (by decide)
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  let := isIso_singularHomologyMap_sphereFibrationProjection
    (show Fintype.card (Fin 7) = 6 + 1 by decide) projection projection_isSerreFibration hc ℚ
    (by decide)
  let F := TopPair.singularHomologyMap f Rat 6
  let π := (TopPair.ofSubset {pole}).singularHomologyπ Rat 6
  have hn : SSet.homologyMap (TopCat.toSSet.map projection) Rat 6 ≫ π =
      P.singularHomologyπ Rat 6 ≫ F := by
    have h := TopPair.singularHomologyπ_naturality f Rat 6
    rw [show TopPair.Hom.fst f = projection from TopPair.ofSubsetMap_fst projection _] at h
    exact h
  have hz : SSet.homologyMap (TopCat.toSSet.map projection) Rat 6 ≫ π = 0 :=
    (congrArg (fun u : H SpinSeven 6 ⟶ H Base 6 => u ≫ π)
      projection_homology_six_eq_zero).trans (zero_comp (f := π))
  exact (cancel_mono F).mp (hn.symm.trans (hz.trans (zero_comp (f := F)).symm))

private theorem isZero_spinSevenRationalHomology_six : IsZero (H SpinSeven 6) := by
  obtain ⟨e⟩ := projection_pair_fiber_homology 6
  have hz := (isZero_spinSixRationalHomology_of_notMem 6 (by decide)).of_iso e
  exact (P.singularHomology_exact_space Rat 6).isZero_X₂ (hz.eq_of_src _ _)
    projection_pair_homologyπ_six_eq_zero

private theorem isZero_spinSevenRationalHomology_five : IsZero (H SpinSeven 5) := by
  obtain ⟨e₁⟩ := projection_pair_fiber_homology 5
  obtain ⟨e₂⟩ := projection_pair_rel_homology 0
  have h₁ : finrank ℚ (H P.snd 5) = 1 := e₁.toLinearEquiv.finrank_eq.trans
    ((spinSix_homology_finrank 5).trans (by decide))
  have h₂ : finrank ℚ (HR P 6) = 1 := e₂.toLinearEquiv.finrank_eq.trans
    ((spinSix_homology_finrank 0).trans (by decide))
  have hf : Mono (P.singularHomologyδ Rat 6 5 rfl) :=
    (P.singularHomology_exact_relative Rat 6 5 rfl).mono_g
      (isZero_spinSevenRationalHomology_six.eq_of_src _ _)
  let f : HR P 6 →ₗ[ℚ] H P.snd 5 := (P.singularHomologyδ Rat 6 5 rfl).hom
  have hinj : Function.Injective f := (ModuleCat.mono_iff_injective _).mp hf
  have hsurj : Function.Surjective f := by
    let := Module.finite_of_finrank_eq_succ h₁
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj, h₁, h₂]
  let : Epi (P.singularHomologyδ Rat 6 5 rfl) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  have hrel : IsZero (HR P 5) := TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt
    (show Fintype.card (Fin 7) = 6 + 1 by decide) projection_isSerreFibration ℚ (by decide)
  exact (P.singularHomology_exact_space Rat 5).isZero_X₂
    ((P.singularHomology_exact_subspace Rat 6 5 rfl).epi_f_iff.mp inferInstance)
    (hrel.eq_of_tgt _ _)

/-- The fifth rational homology of a simplex rotation quotient vanishes in all sphere
dimensions at least six. -/
theorem isZero_rotationQuotientFifthRationalHomology (n : ℕ) (hn : 6 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 5) := by
  have hz : IsZero (H (TopCat.of (realCliffordSpinGroupZero (n + 1))) 5) := by
    induction n, hn using Nat.le_induction with
    | base => exact isZero_spinSevenRationalHomology_five
    | succ n hn ih =>
      obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ n 5 (by omega)
      exact ih.of_iso e.symm
  exact hz.of_iso (spinRationalHomologyIsoRotation n 5 (by omega) ≪≫
    rotationQuotientRationalHomologyIso n 5).symm

/-- The sixth rational homology of a simplex rotation quotient vanishes in all sphere
dimensions at least six. -/
theorem isZero_rotationQuotientSixthRationalHomology (n : ℕ) (hn : 6 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 6) := by
  have hz : IsZero (H (TopCat.of (realCliffordSpinGroupZero (n + 1))) 6) := by
    induction n, hn using Nat.le_induction with
    | base => exact isZero_spinSevenRationalHomology_six
    | succ n hn ih =>
      by_cases he : n = 6
      · subst n
        exact isZero_spinFieldHomology_sphereStep ℚ 6 5 ih (fun a c hac h => by
          have hc : c = 5 := by omega
          subst c
          exact isZero_spinSevenRationalHomology_five)
      · obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ n 6 (by omega)
        exact ih.of_iso e.symm
  exact hz.of_iso (spinRationalHomologyIsoRotation n 6 (by omega) ≪≫
    rotationQuotientRationalHomologyIso n 6).symm

private def spinSevenMul : SpinSeven ⊗ SpinSeven ⟶ SpinSeven :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

private theorem spinSevenMul_left : leftInclusion SpinSeven 1 ≫ spinSevenMul = 𝟙 SpinSeven := by
  unfold leftInclusion spinSevenMul
  ext x
  exact congrArg Subtype.val (mul_one x)

private theorem spinSevenMul_right : rightInclusion SpinSeven 1 ≫ spinSevenMul = 𝟙 SpinSeven := by
  unfold rightInclusion spinSevenMul
  ext x
  exact congrArg Subtype.val (one_mul x)

private abbrev β (j : ℕ) := finrank ℚ (H SpinSeven j)

private theorem spinSevenRankZero {j : ℕ} (hf : j ∉ fiberDegrees) (hr : j ∉ relativeDegrees) :
    β j = 0 := ModuleCat.finrank_eq_zero_of_isZero (isZero_spinSevenRationalHomology_of_notMem hf hr)

private theorem spinSevenRationalHomologyFinrank (j : ℕ) :
    β j = if j ∈ ({0, 3, 7, 10, 11, 14, 18, 21} : Finset ℕ) then 1 else 0 := by
  let : ∀ i : ℕ, Module.Finite ℚ (fieldHomology ℚ SpinSeven i) := finite_spinSeven
  have h₀ : β 0 = 1 := (spinSevenRankFiber 0 (by decide) (by decide)).trans
    ((fiberFinrank 0).trans (by decide))
  have h₁ : β 1 = 0 := spinSevenRankZero (by decide) (by decide)
  have h₂ : β 2 = 0 := spinSevenRankZero (by decide) (by decide)
  have h₃ : β 3 = 1 := (spinSevenRankFiber 3 (by decide) (by decide)).trans
    ((fiberFinrank 3).trans (by decide))
  have h₄ : β 4 = 0 := spinSevenRankZero (by decide) (by decide)
  have h₅ : β 5 = 0 := ModuleCat.finrank_eq_zero_of_isZero isZero_spinSevenRationalHomology_five
  have h₆ : β 6 = 0 := ModuleCat.finrank_eq_zero_of_isZero isZero_spinSevenRationalHomology_six
  have h₇ : β 7 = 1 := (spinSevenRankFiber 7 (by decide) (by decide)).trans
    ((fiberFinrank 7).trans (by decide))
  have heven {d : ℕ} (hd : 0 < d) (he : Even d)
      (hs : ∀ i k : ℕ, 0 < i → 0 < k → i + k = d → β i * β k = 0)
      (hz : β (d + d) = 0 ∨ β (d + (d + d)) = 0) : β d = 0 :=
    finrank_fieldHomology_eq_zero_of_even_unital_mul (X := SpinSeven) 1 spinSevenMul
      spinSevenMul_left spinSevenMul_right h₀ hd he hs hz
  have h₂₄ : β 24 = 0 := spinSevenRankZero (by decide) (by decide)
  have h₈ : β 8 = 0 := by
    refine heven (by decide) (by decide) (fun i k hi hk hsum => ?_) (Or.inr h₂₄)
    have hib : i < 8 := by omega
    have heq : k = 8 - i := by omega
    subst k
    interval_cases i <;>
      norm_num [h₁, h₂, h₄, h₅, h₆]
  have h₉ : β 9 = 0 := (spinSevenRankPair 8 (by decide) (by decide) (by decide) (by decide)).trans h₈
  have h₁₀pos : 0 < β 10 := by
    refine finrank_fieldHomology_add_pos_of_unital_mul (X := SpinSeven) (p := 3) (q := 7)
      1 spinSevenMul spinSevenMul_left spinSevenMul_right h₀ (by decide) (by decide) (by decide)
      (fun i k hi hk hsum => ?_) (fun i k hi hk hsum => ?_)
      (by change 0 < β 3; omega) (by change 0 < β 7; omega)
    · change β i * β k = 0
      have hib : i < 3 := by omega
      have heq : k = 3 - i := by omega
      subst k
      interval_cases i <;> norm_num [h₁, h₂]
    · change β i * β k = 0
      have hib : i < 7 := by omega
      have heq : k = 7 - i := by omega
      subst k
      interval_cases i <;>
        norm_num [h₁, h₂, h₄, h₅, h₆]
  have h₁₀ : β 10 = 1 := by
    have he := P.epi_homologyMap_map_of_isZero Rat (relativeIsZero (j := 10) (by decide))
    let := finite_fiber 10
    have hle : β 10 ≤ finrank ℚ (H P.snd 10) :=
      LinearMap.finrank_le_finrank_of_surjective ((ModuleCat.epi_iff_surjective _).mp he)
    rw [fiberFinrank, ite_eq_left (by decide)] at hle
    omega
  have h₁₁ : β 11 = 1 :=
    (spinSevenRankPair 10 (by decide) (by decide) (by decide) (by decide)).trans h₁₀
  have h₁₂ : β 12 = 0 := by
    refine heven (by decide) (by decide) (fun i k hi hk hsum => ?_) (Or.inl h₂₄)
    have hib : i < 12 := by omega
    have heq : k = 12 - i := by omega
    subst k
    interval_cases i <;>
      norm_num [h₁, h₂, h₄, h₅, h₆, h₈, h₉]
  have h₁₃ : β 13 = 0 :=
    (spinSevenRankPair 12 (by decide) (by decide) (by decide) (by decide)).trans h₁₂
  have h₁₄ : β 14 = 1 := (spinSevenRankRelative 14 (by decide) (by decide) (by decide)).trans
    ((relativeFinrank 14).trans (by decide))
  have h₁₆ : β 16 = 0 := by
    refine heven (by decide) (by decide) (fun i k hi hk hsum => ?_) (Or.inl
      (spinSevenRankZero (j := 32) (by decide) (by decide)))
    have hib : i < 16 := by omega
    have heq : k = 16 - i := by omega
    subst k
    interval_cases i <;>
      norm_num [h₁, h₂, h₄, h₅, h₆, h₈, h₉, h₁₂, h₁₃]
  have h₁₅ : β 15 = 0 :=
    (spinSevenRankPair 15 (by decide) (by decide) (by decide) (by decide)).symm.trans h₁₆
  have h₁₈ : β 18 = 1 := (spinSevenRankRelative 18 (by decide) (by decide) (by decide)).trans
    ((relativeFinrank 18).trans (by decide))
  have h₂₁ : β 21 = 1 := (spinSevenRankRelative 21 (by decide) (by decide) (by decide)).trans
    ((relativeFinrank 21).trans (by decide))
  by_cases hj : j ∈ fiberDegrees ∪ relativeDegrees
  · simp only [Finset.mem_union, fiberDegrees, relativeDegrees, Finset.mem_insert,
      Finset.mem_singleton] at hj
    rcases hj with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [h₀, h₃, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₈, h₂₁]
  · have hf : j ∉ fiberDegrees := fun h => hj (Finset.mem_union_left _ h)
    have hr : j ∉ relativeDegrees := fun h => hj (Finset.mem_union_right _ h)
    rw [spinSevenRankZero hf hr, ite_eq_right]
    simp only [fiberDegrees, relativeDegrees, Finset.mem_insert, Finset.mem_singleton, not_or] at hf hr ⊢
    tauto

/-- The rational Betti numbers of the simplex rotation quotient for the six-sphere are one
in degrees zero, three, seven, ten, eleven, fourteen, eighteen, and twenty-one. -/
theorem finrank_rotationQuotientSixRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 6))).homology j) =
      if j ∈ ({0, 3, 7, 10, 11, 14, 18, 21} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 6 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 6 j).toLinearEquiv.finrank_eq.symm.trans
    (spinSevenRationalHomologyFinrank j)

/-- The critical geodesic thickening of the six-sphere has rational Betti number one in
degrees zero, ten, fourteen, seventeen, eighteen, twenty-one, twenty-five, and twenty-eight. -/
theorem finrank_criticalGeodesicSixSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 6))
        (Real.arccos (-1 / ((6 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 10, 14, 17, 18, 21, 25, 28} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 6))
      (Real.arccos (-1 / ((6 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 6).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₈ : 8 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₈
    have hmem : b + 1 ∈ ({0, 3, 7, 10, 11, 14, 18, 21} : Finset ℕ) ↔
        b + 8 ∈ ({0, 10, 14, 17, 18, 21, 25, 28} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 6 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    rw [finrank_rotationQuotientSixRationalHomology]
    by_cases hm : b + 1 ∈ ({0, 3, 7, 10, 11, 14, 18, 21} : Finset ℕ)
    · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mpr h))]
  rw [ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 6)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The critical chordal thickening of the six-sphere has the same rational Betti numbers
as its geodesic counterpart. -/
theorem finrank_criticalChordalSixSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 6)
        (Real.sqrt (2 + 2 / ((6 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 10, 14, 17, 18, 21, 25, 28} : Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 6).trans (theorem_5_4_geodesic 6).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicSixSphereRationalHomology j)

end TopComb.CriticalSphere
