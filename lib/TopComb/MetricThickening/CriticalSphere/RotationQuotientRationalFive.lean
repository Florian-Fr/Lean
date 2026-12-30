module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalFour

import TopComb.MetricThickening.CriticalSphere.RationalLowDegreeProducts

import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

@[expose] public section

/-!
# Rational homology of the five-sphere rotation quotient

The orbit bundle of compact Spin(6) over the five-sphere gives a long exact
sequence with terms in the homology of Spin(5) and its five-degree shift.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace TopComb.CriticalSphere

open RegularFrame

private abbrev SpinFive := TopCat.of (realCliffordSpinGroupZero 5)
private abbrev SpinSix := TopCat.of (realCliffordSpinGroupZero 6)
private abbrev Rat := ModuleCat.of ℚ ℚ

private abbrev H (X : TopCat.{0}) (j : ℕ) : ModuleCat ℚ :=
  ((singularChains ℚ).obj X).homology j

private abbrev HR (P : TopPair.{0}) (j : ℕ) : ModuleCat ℚ :=
  P.singularHomology Rat j

private theorem spinFiveHomologyFinrank (j : ℕ) :
    finrank ℚ (H SpinFive j) = if j ∈ ({0, 3, 7, 10} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 4 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 4 j).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientFourRationalHomology j)

private theorem exists_spinSixOrbitPair :
    ∃ P : TopPair.{0}, P.fst = SpinSix ∧
      (∀ j, Nonempty (H P.snd j ≅ H SpinFive j)) ∧
      (∀ j, j < 5 → IsZero (HR P j)) ∧
      (∀ q, Nonempty (HR P (q + 5) ≅ H SpinFive q)) := by
  let G := realCliffordSpinGroupZero 6
  let E := EuclideanSpace ℝ (Fin 6)
  let B := sphere (0 : E) 1
  let b := realCliffordSpinLastUnit 5
  let p₀ : C(G, realCliffordUnitLevel 6) := realCliffordSpinOrbitMap 6 b
  let g : realCliffordUnitLevel 6 ≃ₜ B := realCliffordUnitLevelHomeomorphSphere 6
  let p : TopCat.of G ⟶ TopCat.of B := TopCat.ofHom ((g : C(_, _)).comp p₀)
  let P := TopPair.ofSubset (p ⁻¹' {spherePolePoint (show Fintype.card (Fin 6) = 5 + 1 by decide)})
  have h₀ : TauCeti.TopCat.serreFibrations (TopCat.ofHom p₀) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization
      (isFiberBundle_realCliffordSpinOrbitMap 5)
  have hp : TauCeti.TopCat.serreFibrations p := by
    let e : TopCat.of (realCliffordUnitLevel 6) ≅ TopCat.of B := TopCat.isoOfHomeo g
    change TauCeti.TopCat.serreFibrations ((TopCat.ofHom p₀) ≫ e.hom)
    exact MorphismProperty.comp_mem _ _ _ h₀ (MorphismProperty.of_isIso _ _)
  let hdim : Fintype.card (Fin 6) = 5 + 1 := by decide
  have hfiber (x : B) : Nonempty ((p ⁻¹' {x} : Set G) ≃ₜ realCliffordSpinGroupZero 5) := by
    obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap 5 (g.symm x)
    exact ⟨(Homeomorph.setCongr (by
      ext y
      change g (p₀ y) = x ↔ p₀ y = g.symm x
      exact ⟨fun h => g.injective (h.trans (g.apply_symm_apply x).symm),
        fun h => (congrArg g h).trans (g.apply_symm_apply x)⟩)).trans (e.preimageSingletonHomeomorph he)⟩
  let fiber (x : B) := Classical.choice (hfiber x)
  refine ⟨P, rfl, fun j => ⟨(fiber (spherePolePoint hdim)).toHomotopyEquiv.singularHomologyIso Rat j⟩,
    fun j hj => TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt hdim hp ℚ hj,
    fun q => ⟨?_⟩⟩
  exact TauCeti.TopCat.sphereFibrationSingularHomologyIso hdim hp ℚ (by decide) q ≪≫
    (fiber (sphereTopCellCenter hdim)).toHomotopyEquiv.singularHomologyIso Rat q

private theorem spinFiveHomologyIsZero (j : ℕ) (hj : j ∉ ({0, 3, 7, 10} : Finset ℕ)) :
    IsZero (H SpinFive j) := by
  by_cases h : j ∈ ({0, 3, 4, 6, 7, 10} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h hj
    rcases (show j = 4 ∨ j = 6 by omega) with rfl | rfl
    · exact isZero_spinFiveRationalHomology_four
    · exact isZero_spinFiveRationalHomology_six
  · exact isZero_spinFive_fieldHomology_of_notMem ℚ j h

private theorem pairRelativeIsZero {P : TopPair.{0}}
    (hlo : ∀ j, j < 5 → IsZero (HR P j))
    (hhi : ∀ q, Nonempty (HR P (q + 5) ≅ H SpinFive q))
    {j : ℕ} (hj : j ∉ ({5, 8, 12, 15} : Finset ℕ)) :
    IsZero (HR P j) := by
  by_cases h : j < 5
  · exact hlo j h
  · have heq : j - 5 + 5 = j := by omega
    obtain ⟨e⟩ := hhi (j - 5)
    rw [heq] at e
    refine (spinFiveHomologyIsZero _ ?_).of_iso e
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    omega

/-- The rational homology of Spin(6) can occur only in the support of the
fiber and its five-degree shift. -/
theorem isZero_spinSixRationalHomology_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ)) :
    IsZero (((singularChains ℚ).obj (TopCat.of (realCliffordSpinGroupZero 6))).homology j) := by
  obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinSixOrbitPair
  have h₁ := spinFiveHomologyIsZero j (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    tauto)
  have h₂ := pairRelativeIsZero hlo hhi (j := j) (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
    tauto)
  obtain ⟨ef⟩ := hfib j
  have hz : IsZero (H P.fst j) :=
    (P.singularHomology_exact_space Rat j).isZero_of_both_isZero (h₁.of_iso ef) h₂
  simpa only [hP] using hz

/-- The rotation quotient for the five-sphere has rational homology only in
degrees zero, three, five, seven, eight, ten, twelve, and fifteen. -/
theorem isZero_rotationQuotientFiveRationalHomology_of_notMem (j : ℕ)
    (hj : j ∉ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ)) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 5))).homology j) :=
  (isZero_spinSixRationalHomology_of_notMem j hj).of_iso
    (spinRationalHomologyIsoRotation 5 j (by decide) ≪≫
      rotationQuotientRationalHomologyIso 5 j).symm


private theorem spinSix_finrank_of_ne_seven_eight (j : ℕ) (h₇ : j ≠ 7) (h₈ : j ≠ 8) :
    finrank ℚ (H SpinSix j) = if j ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ) then 1 else 0 := by
  obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinSixOrbitPair
  by_cases hj : j ∈ ({0, 3, 10} : Finset ℕ)
  · have hj' := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    have hrel : IsZero (HR P j) := pairRelativeIsZero hlo hhi (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega)
    have hrels : IsZero (HR P (j + 1)) := pairRelativeIsZero hlo hhi (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega)
    let := P.isIso_homologyMap_map_of_isZero Rat hrels hrel
    obtain ⟨ef⟩ := hfib j
    let ei := asIso (SSet.homologyMap (TopCat.toSSet.map P.map) Rat j)
    rw [← hP]
    have hrank := (ei.symm ≪≫ ef).toLinearEquiv.finrank_eq.trans (spinFiveHomologyFinrank j)
    change finrank ℚ (H P.fst j) = _ at hrank
    rw [hrank]
    rcases hj' with rfl | rfl | rfl <;> decide
  by_cases hk : j ∈ ({5, 12, 15} : Finset ℕ)
  · have hk' := hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    have hfi : IsZero (H SpinFive j) := spinFiveHomologyIsZero _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega)
    have hfis : IsZero (H SpinFive (j - 1)) := spinFiveHomologyIsZero _ (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega)
    obtain ⟨ef⟩ := hfib j
    obtain ⟨efs⟩ := hfib (j - 1)
    let : Mono (P.singularHomologyπ Rat j) :=
      (P.singularHomology_exact_space Rat j).mono_g ((hfi.of_iso ef).eq_of_src _ _)
    let : Epi (P.singularHomologyπ Rat j) :=
      (P.singularHomology_exact_relative Rat j (j - 1) (by omega)).epi_f
        ((hfis.of_iso efs).eq_of_tgt _ _)
    let := isIso_of_mono_of_epi (P.singularHomologyπ Rat j)
    let ei := asIso (P.singularHomologyπ Rat j)
    obtain ⟨er⟩ := hhi (j - 5)
    rw [show j - 5 + 5 = j by omega] at er
    rw [← hP]
    have hrank := (ei ≪≫ er).toLinearEquiv.finrank_eq.trans (spinFiveHomologyFinrank (j - 5))
    change finrank ℚ (H P.fst j) = _ at hrank
    rw [hrank]
    rcases hk' with rfl | rfl | rfl <;> decide
  · have hvanish : j ∉ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hk ⊢
      tauto
    let := ModuleCat.subsingleton_of_isZero (isZero_spinSixRationalHomology_of_notMem j hvanish)
    have hnot : j ∉ ({0, 3, 5, 10, 12, 15} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvanish ⊢
      tauto
    rw [ite_eq_right hnot, finrank_zero_of_subsingleton]

private theorem finite_spinFiveRationalHomology (j : ℕ) : Module.Finite ℚ (H SpinFive j) := by
  by_cases hj : j ∈ ({0, 3, 7, 10} : Finset ℕ)
  · exact Module.finite_of_finrank_eq_succ ((spinFiveHomologyFinrank j).trans (ite_eq_left hj))
  · let := ModuleCat.subsingleton_of_isZero (spinFiveHomologyIsZero j hj)
    infer_instance

private theorem finite_spinSixRationalHomology (j : ℕ) : Module.Finite ℚ (H SpinSix j) := by
  obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinSixOrbitPair
  by_cases h₇ : j = 7
  · subst j
    obtain ⟨ef⟩ := hfib 7
    let := finite_spinFiveRationalHomology 7
    let J := H P.snd 7
    let : Module.Finite ℚ J := Module.Finite.equiv ef.toLinearEquiv.symm
    let g := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 7
    let g' : J →ₗ[ℚ] H P.fst 7 := g.hom
    have heg : Epi g := P.epi_homologyMap_map_of_isZero Rat
      (pairRelativeIsZero hlo hhi (j := 7) (by decide))
    rw [← hP]
    exact Module.Finite.of_surjective g' ((ModuleCat.epi_iff_surjective _).mp heg)
  by_cases h₈ : j = 8
  · subst j
    obtain ⟨ef⟩ := hfib 8
    obtain ⟨er⟩ := hhi 3
    let := finite_spinFiveRationalHomology 3
    let : Module.Finite ℚ (HR P 8) := Module.Finite.equiv er.toLinearEquiv.symm
    have hmono : Mono (P.singularHomologyπ Rat 8) :=
      (P.singularHomology_exact_space Rat 8).mono_g
        (((spinFiveHomologyIsZero 8 (by decide)).of_iso ef).eq_of_src _ _)
    rw [← hP]
    exact Module.Finite.of_injective (P.singularHomologyπ Rat 8).hom
      ((ModuleCat.mono_iff_injective _).mp hmono)
  by_cases hj : j ∈ ({0, 3, 5, 10, 12, 15} : Finset ℕ)
  · exact Module.finite_of_finrank_eq_succ
      ((spinSix_finrank_of_ne_seven_eight j h₇ h₈).trans (ite_eq_left hj))
  · have hnot : j ∉ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj ⊢
      tauto
    let := ModuleCat.subsingleton_of_isZero (isZero_spinSixRationalHomology_of_notMem j hnot)
    infer_instance

private theorem spinSix_finrank_seven_eight (h₈ : ¬ IsZero (H SpinSix 8)) :
    finrank ℚ (H SpinSix 7) = 1 ∧ finrank ℚ (H SpinSix 8) = 1 := by
  obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinSixOrbitPair
  obtain ⟨e₈⟩ := hfib 8
  obtain ⟨e₇⟩ := hfib 7
  obtain ⟨er⟩ := hhi 3
  have hrank : finrank ℚ (HR P 8) = 1 :=
    er.toLinearEquiv.finrank_eq.trans ((spinFiveHomologyFinrank 3).trans (by decide))
  let : Module.Finite ℚ (HR P 8) := Module.finite_of_finrank_eq_succ hrank
  let : Module.Finite ℚ (H P.fst 8) := hP.symm ▸ finite_spinSixRationalHomology 8
  have hmono : Mono (P.singularHomologyπ Rat 8) :=
    (P.singularHomology_exact_space Rat 8).mono_g
      (((spinFiveHomologyIsZero 8 (by decide)).of_iso e₈).eq_of_src _ _)
  let f := (P.singularHomologyπ Rat 8).hom
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective _).mp hmono
  have hle : finrank ℚ (H P.fst 8) ≤ 1 := hrank ▸ LinearMap.finrank_le_finrank_of_injective hf
  have hne : finrank ℚ (H P.fst 8) ≠ 0 := by
    intro h
    exact h₈ (hP ▸ ModuleCat.isZero_iff_subsingleton.mpr ((Module.finrank_zero_iff).mp h))
  have hH₈ : finrank ℚ (H P.fst 8) = 1 := by omega
  have hs : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hf]
    change finrank ℚ (H P.fst 8) = finrank ℚ (HR P 8)
    rw [hH₈, hrank]
  let : Epi (P.singularHomologyπ Rat 8) := (ModuleCat.epi_iff_surjective _).mpr hs
  have hd : P.singularHomologyδ Rat 8 7 rfl = 0 := by
    apply (cancel_epi (P.singularHomologyπ Rat 8)).mp
    simpa only [comp_zero] using P.singularHomologyπ_comp_singularHomologyδ Rat 8 7 rfl
  let g := SSet.homologyMap (TopCat.toSSet.map P.map) Rat 7
  let : Mono g := (P.singularHomology_exact_subspace Rat 8 7 rfl).mono_g hd
  let : Epi g := P.epi_homologyMap_map_of_isZero Rat (pairRelativeIsZero hlo hhi (j := 7) (by decide))
  let := isIso_of_mono_of_epi g
  rw [← hP]
  exact ⟨((asIso g).symm ≪≫ e₇).toLinearEquiv.finrank_eq.trans
    ((spinFiveHomologyFinrank 7).trans (by decide)), hH₈⟩

private def spinSixMul : SpinSix ⊗ SpinSix ⟶ SpinSix :=
  TopCat.ofHom ⟨fun a => a.1 * a.2, continuous_fst.mul continuous_snd⟩

private theorem spinSixHomologyEightIsNonzero : ¬ IsZero (H SpinSix 8) := by
  let (j : ℕ) : Module.Finite ℚ (fieldHomology ℚ SpinSix j) := finite_spinSixRationalHomology j
  have h₁ : leftInclusion SpinSix 1 ≫ spinSixMul = 𝟙 SpinSix := by
    unfold leftInclusion spinSixMul
    ext x
    exact congrArg Subtype.val (mul_one x)
  have h₂ : rightInclusion SpinSix 1 ≫ spinSixMul = 𝟙 SpinSix := by
    unfold rightInclusion spinSixMul
    ext x
    exact congrArg Subtype.val (one_mul x)
  have hd (j : ℕ) (h₇ : j ≠ 7) (h₈ : j ≠ 8) :=
    spinSix_finrank_of_ne_seven_eight j h₇ h₈
  have hp : 0 < finrank ℚ (H SpinSix 8) :=
    finrank_fieldHomology_eight_pos_of_unital_mul 1 spinSixMul h₁ h₂
      ((hd 0 (by decide) (by decide)).trans (by decide))
      ((hd 1 (by decide) (by decide)).trans (by decide))
      ((hd 2 (by decide) (by decide)).trans (by decide))
      ((hd 4 (by decide) (by decide)).trans (by decide))
      (by change 0 < finrank ℚ (H SpinSix 3); rw [hd 3 (by decide) (by decide)]; decide)
      (by change 0 < finrank ℚ (H SpinSix 5); rw [hd 5 (by decide) (by decide)]; decide)
  exact fun h => (Nat.ne_of_gt hp) (ModuleCat.finrank_eq_zero_of_isZero h)

private theorem spinSixRationalHomologyFinrank (j : ℕ) :
    finrank ℚ (H SpinSix j) = if j ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) then 1 else 0 := by
  by_cases h₇ : j = 7
  · subst j
    rw [ite_eq_left (by decide)]
    exact (spinSix_finrank_seven_eight spinSixHomologyEightIsNonzero).1
  by_cases h₈ : j = 8
  · subst j
    rw [ite_eq_left (by decide)]
    exact (spinSix_finrank_seven_eight spinSixHomologyEightIsNonzero).2
  rw [spinSix_finrank_of_ne_seven_eight j h₇ h₈]
  simp [Finset.mem_insert, Finset.mem_singleton, h₇, h₈]

/-- The rational Betti number of the simplex rotation quotient for the five-sphere
is one in degrees zero, three, five, seven, eight, ten, twelve, and fifteen. -/
theorem finrank_rotationQuotientFiveRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient 5))).homology j) =
      if j ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 5 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 5 j).toLinearEquiv.finrank_eq.symm.trans
    (spinSixRationalHomologyFinrank j)

/-- Every simplex rotation quotient with sphere dimension at least four has
vanishing fourth rational homology. -/
theorem isZero_rotationQuotientFourthRationalHomology (n : ℕ) (hn : 4 ≤ n) :
    IsZero (((singularChains ℚ).obj (TopCat.of (SimplexRotationQuotient n))).homology 4) := by
  by_cases hn₄ : n = 4
  · subst n
    exact isZero_rotationQuotientFourRationalHomology_four
  have hs (m : ℕ) (hm : 5 ≤ m) : IsZero (H (TopCat.of (realCliffordSpinGroupZero (m + 1))) 4) := by
    induction m, hm using Nat.le_induction with
    | base => exact isZero_spinSixRationalHomology_of_notMem 4 (by decide)
    | succ m hm ih =>
      obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ m 4 (by omega)
      exact ih.of_iso e.symm
  exact (hs n (by omega)).of_iso
    (spinRationalHomologyIsoRotation n 4 (by omega) ≪≫ rotationQuotientRationalHomologyIso n 4).symm

/-- The critical geodesic thickening of the five-sphere has rational Betti number one in
degrees zero, nine, eleven, thirteen, fourteen, sixteen, eighteen, and twenty-one. -/
theorem finrank_criticalGeodesicFiveSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 5))
        (Real.arccos (-1 / ((5 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 9, 11, 13, 14, 16, 18, 21} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 5))
      (Real.arccos (-1 / ((5 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 5).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₇ : 7 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₇
    have hmem : b + 1 ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ) ↔
        b + 7 ∈ ({0, 9, 11, 13, 14, 16, 18, 21} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 5 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    rw [finrank_rotationQuotientFiveRationalHomology]
    by_cases hm : b + 1 ∈ ({0, 3, 5, 7, 8, 10, 12, 15} : Finset ℕ)
    · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm)]
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm (hmem.mpr h))]
  rw [ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 5)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The critical chordal thickening of the five-sphere has the same rational Betti numbers
as its geodesic counterpart. -/
theorem finrank_criticalChordalFiveSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 5)
        (Real.sqrt (2 + 2 / ((5 : ℝ) + 1))))))).homology j) =
      if j ∈ ({0, 9, 11, 13, 14, 16, 18, 21} : Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 5).trans (theorem_5_4_geodesic 5).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicFiveSphereRationalHomology j)

end TopComb.CriticalSphere
