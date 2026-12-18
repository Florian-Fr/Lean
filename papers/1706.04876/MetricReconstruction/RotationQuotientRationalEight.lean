module

public import MetricReconstruction.RotationQuotientRationalSeven

import TopComb.Homotopy.SphereFibrationProjection
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.Homotopy.Homotopic.Translation
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

@[expose] public section

/-!
# Stable seventh and eighth rational homology of the rotation quotients

In the spin orbit fibration over an even sphere, the top-degree projection
vanishes over the rationals. Over the eight-sphere this removes one of the
two classes of degree seven in the fiber, and degree eight stays zero.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace MetricReconstruction

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev Spin (n : ℕ) := TopCat.of (realCliffordSpinGroupZero n)
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
private abbrev Base (n : ℕ) := TopCat.of (sphere (0 : E n) 1)

private def orbit (n : ℕ) : C(Spin (n + 1), realCliffordUnitLevel (n + 1)) :=
  realCliffordSpinOrbitMap (n + 1) (realCliffordSpinLastUnit n)

private def baseHomeomorph (n : ℕ) : realCliffordUnitLevel (n + 1) ≃ₜ Base n :=
  realCliffordUnitLevelHomeomorphSphere (n + 1)

private def projection (n : ℕ) : Spin (n + 1) ⟶ Base n :=
  TopCat.ofHom ((baseHomeomorph n : C(_, _)).comp (orbit n))

private def antipodal (n : ℕ) : Base n ⟶ Base n := TopCat.ofHom ⟨Neg.neg, continuous_neg⟩

attribute [local instance high] SubMulAction.smul' SubMulAction.mulAction

private theorem projection_homotopic_antipodal (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (TopCat.Homotopy (projection n) (projection n ≫ antipodal n)) := by
  let : SimplyConnectedSpace (realCliffordSpinGroupZero (n + 1)) :=
    simplyConnectedSpace_realCliffordSpinGroupZero _ (by omega)
  let b := realCliffordSpinLastUnit n
  obtain ⟨a, ha⟩ := realCliffordSpinOrbitMap_surjective (n + 1) (by omega) b
    (realCliffordUnitLevelAntipode b)
  have h₁ : (TopCat.ofHom (ContinuousMap.mulRight a)) ≫ projection n =
      projection n ≫ antipodal n := by
    ext s : 1
    change baseHomeomorph n (orbit n (s * a)) = -baseHomeomorph n (orbit n s)
    have ha' : (a • b : realCliffordUnitLevel (n + 1)) = realCliffordUnitLevelAntipode b := by
      simpa only [realCliffordSpinOrbitMap_apply] using ha
    have he : orbit n (s * a) = realCliffordUnitLevelAntipode (orbit n s) := by
      simp only [orbit, realCliffordSpinOrbitMap_apply]
      rw [mul_smul, ha', smul_realCliffordUnitLevelAntipode]
    rw [he]
    apply Subtype.ext
    simp only [baseHomeomorph, coe_realCliffordUnitLevelHomeomorphSphere_apply,
      coe_realCliffordUnitLevelAntipode, coe_neg_sphere, map_neg]
  rw [← h₁]
  have ht := (PathConnectedSpace.joined (1 : realCliffordSpinGroupZero (n + 1)) a).homotopic_id_mulRight
  exact (ContinuousMap.Homotopic.refl (projection n).hom).comp ht

set_option maxHeartbeats 700000 in
private theorem projection_homology_eq_zero (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    SSet.homologyMap (TopCat.toSSet.map (projection n)) Rat n = 0 := by
  let R := reducedSingularHomologyFunctor Rat n
  obtain ⟨h⟩ := projection_homotopic_antipodal n hn
  have he : R.map (projection n) = R.map (projection n ≫ antipodal n) :=
    reducedSingularHomologyFunctor_map_eq_of_homotopy Rat h n
  have hsign : (-1 : ℤ) ^ (n + 1) = -1 := heven.add_one.neg_one_pow
  have hneg : R.map (antipodal n) = -𝟙 _ := by
    simpa only [antipodal, hsign, neg_smul, one_smul] using
      reducedSingularHomologyFunctor_map_sphere_neg Rat (E := E n) (n := n) (by simp [E])
  rw [Functor.map_comp, hneg, Preadditive.comp_neg, Category.comp_id] at he
  have htwo : (2 : ℚ) • R.map (projection n) = 0 := by
    rw [two_smul, ← neg_eq_iff_add_eq_zero]
    exact he.symm
  have hz : R.map (projection n) = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  cases n with
  | zero => omega
  | succ k =>
    change (reducedSingularHomologyFunctor Rat (k + 1)).map (projection (k + 1)) = 0 at hz
    rw [reducedSingularHomologyFunctor_succ] at hz
    exact hz

private theorem projection_isSerreFibration (n : ℕ) (hn : 2 ≤ n) :
    TauCeti.TopCat.serreFibrations (projection n) := by
  let : NeZero n := ⟨by omega⟩
  have h₀ : TauCeti.TopCat.serreFibrations (TopCat.ofHom (orbit n)) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (isFiberBundle_realCliffordSpinOrbitMap n)
  let e : TopCat.of (realCliffordUnitLevel (n + 1)) ≅ Base n := TopCat.isoOfHomeo (baseHomeomorph n)
  change TauCeti.TopCat.serreFibrations ((TopCat.ofHom (orbit n)) ≫ e.hom)
  exact MorphismProperty.comp_mem _ _ _ h₀ (MorphismProperty.of_isIso _ _)

private theorem projection_fiber (n : ℕ) (hn : 2 ≤ n) (x : Base n) :
    Nonempty ((projection n ⁻¹' {x} : Set (Spin (n + 1))) ≃ₜ Spin n) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap n ((baseHomeomorph n).symm x)
  exact ⟨(Homeomorph.setCongr (by
    ext y
    change baseHomeomorph n (orbit n y) = x ↔ orbit n y = (baseHomeomorph n).symm x
    exact ⟨fun h => (baseHomeomorph n).injective (h.trans ((baseHomeomorph n).apply_symm_apply x).symm),
      fun h => (congrArg (baseHomeomorph n) h).trans ((baseHomeomorph n).apply_symm_apply x)⟩)).trans
    (e.preimageSingletonHomeomorph he)⟩

private abbrev pole (n : ℕ) : Base n := spherePolePoint (Fintype.card_fin (n + 1))

private abbrev orbitPair (n : ℕ) : TopPair.{0} := TopPair.ofSubset (projection n ⁻¹' {pole n})

private theorem orbitPair_projection_eq_zero (n : ℕ) (hn : 3 ≤ n) (heven : Even n) :
    (orbitPair n).singularHomologyπ Rat n = 0 := by
  have hn₂ : 2 ≤ n := by omega
  let f := TopPair.ofSubsetMap (projection n)
    (show MapsTo (projection n) (projection n ⁻¹' {pole n}) {pole n} from fun _ h => h)
  have hc (b : Base n) : PathConnectedSpace (projection n ⁻¹' {b} : Set (Spin (n + 1))) := by
    obtain ⟨e⟩ := projection_fiber n hn₂ b
    let := simplyConnectedSpace_realCliffordSpinGroupZero n hn
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  let F : HR (orbitPair n) n ⟶ HR (TopPair.ofSubset {pole n}) n := TopPair.singularHomologyMap f Rat n
  have : IsIso F := isIso_singularHomologyMap_sphereFibrationProjection (Fintype.card_fin (n + 1))
    (projection n) (projection_isSerreFibration n hn₂) hc ℚ (by omega)
  let pmap : H (Spin (n + 1)) n ⟶ H (Base n) n := SSet.homologyMap (TopCat.toSSet.map (projection n)) Rat n
  let π : H (Base n) n ⟶ HR (TopPair.ofSubset {pole n}) n :=
    (TopPair.ofSubset {pole n}).singularHomologyπ Rat n
  have hnat : pmap ≫ π = (orbitPair n).singularHomologyπ Rat n ≫ F := by
    have h := TopPair.singularHomologyπ_naturality f Rat n
    rw [show TopPair.Hom.fst f = projection n from TopPair.ofSubsetMap_fst (projection n) _] at h
    exact h
  have hpzero : pmap = 0 := projection_homology_eq_zero n hn₂ heven
  rw [hpzero, zero_comp] at hnat
  exact (cancel_mono F).mp (hnat.symm.trans (zero_comp (f := F)).symm)

/-- The spin orbit fibration over an even sphere has zero absolute-to-relative
rational homology map in the degree of the sphere. -/
theorem exists_spinOrbitPair_even_zero_projection (n : ℕ) (hn : 3 ≤ n) (heven : Even n) :
    ∃ P : TopPair.{0}, P.fst = TopCat.of (realCliffordSpinGroupZero (n + 1)) ∧
      (∀ j, Nonempty (fieldHomology ℚ P.snd j ≅
        fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) j)) ∧
      (∀ j, j < n → IsZero (P.singularHomology (ModuleCat.of ℚ ℚ) j)) ∧
      (∀ q, Nonempty (P.singularHomology (ModuleCat.of ℚ ℚ) (q + n) ≅
        fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) q)) ∧
      P.singularHomologyπ (ModuleCat.of ℚ ℚ) n = 0 := by
  let hdim := Fintype.card_fin (n + 1)
  let hp := projection_isSerreFibration n (by omega)
  let fiber (x : Base n) := Classical.choice (projection_fiber n (by omega) x)
  exact ⟨orbitPair n, rfl, fun j => ⟨(fiber (pole n)).toHomotopyEquiv.singularHomologyIso Rat j⟩,
    fun j hj => TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt hdim hp ℚ hj,
    fun q => ⟨TauCeti.TopCat.sphereFibrationSingularHomologyIso hdim hp ℚ (by omega) q ≪≫
      (fiber (sphereTopCellCenter hdim)).toHomotopyEquiv.singularHomologyIso Rat q⟩,
    orbitPair_projection_eq_zero n hn heven⟩

private theorem finrank_spinRationalHomology_zero (n : ℕ) (hn : 3 ≤ n) :
    finrank ℚ (H (Spin n) 0) = 1 := by
  let : SimplyConnectedSpace (Spin n) := simplyConnectedSpace_realCliffordSpinGroupZero n hn
  exact (asIso ((Spin n).singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

/-- In the degree just below an even orbit sphere the total space loses one
rational class from the fiber. Vanishing in the degree of the sphere also
passes from the fiber to the total space. -/
theorem spin_even_orbit_rationalHomology (n : ℕ) (hn : 3 ≤ n) (heven : Even n)
    (hfinite : Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) (n - 1))) :
    (IsZero (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) n) →
      IsZero (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) n)) ∧
      1 + finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero (n + 1))) (n - 1)) =
        finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero n)) (n - 1)) := by
  obtain ⟨P, hP, hF, hlo, hhi, hπ⟩ := exists_spinOrbitPair_even_zero_projection n hn heven
  obtain ⟨eF⟩ := hF n
  have htotal (hzero : IsZero (H (Spin n) n)) : IsZero (H P.fst n) :=
    (P.singularHomology_exact_space Rat n).isZero_X₂ ((hzero.of_iso eF).eq_of_src _ _) hπ
  have hd : n - 1 + 1 = n := by omega
  let f : HR P n ⟶ H P.snd (n - 1) := P.singularHomologyδ Rat n (n - 1) hd
  let g : H P.snd (n - 1) ⟶ H P.fst (n - 1) := SSet.homologyMap (TopCat.toSSet.map P.map) Rat (n - 1)
  have hf : Mono f := (P.singularHomology_exact_relative Rat n (n - 1) hd).mono_g hπ
  have hg : Epi g := (P.singularHomology_exact_space Rat (n - 1)).epi_f
    ((hlo (n - 1) (by omega)).eq_of_tgt _ _)
  have hexact : Function.Exact f.hom g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.singularHomology_exact_subspace Rat n (n - 1) hd)
  obtain ⟨e₁⟩ := hF (n - 1)
  obtain ⟨e₀⟩ := hhi 0
  rw [Nat.zero_add] at e₀
  have h₀ : finrank ℚ (HR P n) = 1 := e₀.toLinearEquiv.finrank_eq.trans
    (finrank_spinRationalHomology_zero n hn)
  let : Module.Finite ℚ (H P.snd (n - 1)) := Module.Finite.equiv e₁.symm.toLinearEquiv
  have hdim := hexact.finrank_eq_add ((ModuleCat.mono_iff_injective _).mp hf)
    ((ModuleCat.epi_iff_surjective _).mp hg)
  change finrank ℚ (H P.snd (n - 1)) = finrank ℚ (HR P n) + finrank ℚ (H P.fst (n - 1)) at hdim
  rw [h₀, e₁.toLinearEquiv.finrank_eq, hP] at hdim
  rw [hP] at htotal
  exact ⟨htotal, hdim.symm⟩

private theorem isZero_spinEightRationalHomology (j : ℕ)
    (hj : finrank ℚ (H (Spin 8) j) = 0) : IsZero (H (Spin 8) j) := by
  let : Module.Finite ℚ (H (Spin 8) j) := finite_spinEight j
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hj)

private theorem spinNineRationalHomology : IsZero (H (Spin 9) 8) ∧ finrank ℚ (H (Spin 9) 7) = 1 := by
  obtain ⟨h₈, h₇⟩ := spin_even_orbit_rationalHomology 8 (by decide) (by decide) (finite_spinEight 7)
  change 1 + finrank ℚ (H (Spin 9) 7) = finrank ℚ (H (Spin 8) 7) at h₇
  rw [show finrank ℚ (H (Spin 8) 7) = 2 from (finrank_spinEightRationalHomology 7).trans (by decide)] at h₇
  exact ⟨h₈ (isZero_spinEightRationalHomology 8 ((finrank_spinEightRationalHomology 8).trans (by decide))),
    Nat.add_left_cancel (h₇.trans (show 2 = 1 + 1 from rfl))⟩

/-- In sphere dimensions at least eight, the seventh rational Betti number
of the simplex rotation quotient equals one. -/
theorem finrank_rotationQuotientSeventhRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 7) = 1 := by
  have hspin : finrank ℚ (H (Spin (n + 1)) 7) = 1 := by
    induction n, hn using Nat.le_induction with
    | base => exact spinNineRationalHomology.2
    | succ n hn ih =>
      obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ n 7 (by omega)
      exact e.toLinearEquiv.finrank_eq.symm.trans ih
  exact (spinRationalHomologyIsoRotation n 7 (by omega) ≪≫
    rotationQuotientRationalHomologyIso n 7).toLinearEquiv.finrank_eq.symm.trans hspin

/-- In sphere dimensions at least eight, the eighth rational homology of the
simplex rotation quotient vanishes. -/
theorem isZero_rotationQuotientEighthRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    IsZero (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 8) := by
  have hspin : IsZero (H (Spin (n + 1)) 8) := by
    induction n, hn using Nat.le_induction with
    | base => exact spinNineRationalHomology.1
    | succ n hn ih =>
      obtain ⟨P, hP, hF, hlo, _⟩ := exists_spinOrbitPair ℚ (n + 1) (by omega)
      obtain ⟨e⟩ := hF 8
      change P.fst = Spin (n + 1 + 1) at hP
      rw [← hP]
      exact (P.singularHomology_exact_space Rat 8).isZero_X₂ ((ih.of_iso e).eq_of_src _ _)
        ((hlo 8 (by omega)).eq_of_tgt _ _)
  exact hspin.of_iso (spinRationalHomologyIsoRotation n 8 (by omega) ≪≫
    rotationQuotientRationalHomologyIso n 8).symm

/-- The critical geodesic thickening has seventh shifted Betti number one
and zero eighth shifted homology, over the rationals. -/
theorem criticalGeodesicSphereRationalHomology_seventh_eighth (n : ℕ) (hn : 8 ≤ n) :
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
      (Real.arccos (-1 / ((n : ℝ) + 1)))))
    finrank ℚ (fieldHomology ℚ X (n + 8)) = 1 ∧ IsZero (fieldHomology ℚ X (n + 9)) := by
  have h₇ := (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 6)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientSeventhRationalHomology n hn)
  have h₈ := (isZero_rotationQuotientEighthRationalHomology n hn).of_iso
    (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 7))
  rw [show 6 + (n + 1) + 1 = n + 8 by omega] at h₇
  exact ⟨h₇, by rwa [show 7 + (n + 1) + 1 = n + 9 by omega] at h₈⟩

/-- The critical chordal thickening has seventh shifted Betti number one
and zero eighth shifted homology, over the rationals. -/
theorem criticalChordalSphereRationalHomology_seventh_eighth (n : ℕ) (hn : 8 ≤ n) :
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
      (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))
    finrank ℚ (fieldHomology ℚ X (n + 8)) = 1 ∧ IsZero (fieldHomology ℚ X (n + 9)) := by
  have h₇ := (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 6)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientSeventhRationalHomology n hn)
  have h₈ := (isZero_rotationQuotientEighthRationalHomology n hn).of_iso
    (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 7))
  rw [show 6 + (n + 1) + 1 = n + 8 by omega] at h₇
  exact ⟨h₇, by rwa [show 7 + (n + 1) + 1 = n + 9 by omega] at h₈⟩

private theorem isZero_spinNineNinthRationalHomology : IsZero (H (Spin 9) 9) := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 8 (by decide)
  change P.fst = Spin 9 at hP
  obtain ⟨eF⟩ := hF 9
  obtain ⟨eR⟩ := hR 1
  have h₁ := (isZero_spinEightRationalHomology 1 ((finrank_spinEightRationalHomology 1).trans (by decide))).of_iso eR
  have h₉ := (isZero_spinEightRationalHomology 9 ((finrank_spinEightRationalHomology 9).trans (by decide))).of_iso eF
  rw [← hP]
  exact (P.singularHomology_exact_space Rat 9).isZero_X₂ (h₉.eq_of_src _ _) (h₁.eq_of_tgt _ _)

private theorem finrank_spinTenNinthRationalHomology : finrank ℚ (H (Spin 10) 9) = 1 := by
  obtain ⟨P, hP, hF, _, hR⟩ := exists_spinOrbitPair ℚ 9 (by decide)
  change P.fst = Spin 10 at hP
  obtain ⟨e₈⟩ := hF 8
  obtain ⟨e₉⟩ := hF 9
  obtain ⟨e⟩ := hR 0
  have : Mono (P.singularHomologyπ Rat 9) := (P.singularHomology_exact_space Rat 9).mono_g
    ((isZero_spinNineNinthRationalHomology.of_iso e₉).eq_of_src _ _)
  have : Epi (P.singularHomologyπ Rat 9) := (P.singularHomology_exact_relative Rat 9 8 rfl).epi_f
    ((spinNineRationalHomology.1.of_iso e₈).eq_of_tgt _ _)
  let := isIso_of_mono_of_epi (P.singularHomologyπ Rat 9)
  rw [← hP]
  exact (asIso (P.singularHomologyπ Rat 9) ≪≫ e).toLinearEquiv.finrank_eq.trans
    (finrank_spinRationalHomology_zero 9 (by decide))

/-- In sphere dimensions at least eight, the ninth rational Betti number of the
simplex rotation quotient is one for the nine-sphere and zero otherwise. -/
theorem finrank_rotationQuotientNinthRationalHomology (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 9) =
      if n = 9 then 1 else 0 := by
  have hspin : ∀ m, 10 ≤ m → finrank ℚ (H (Spin (m + 1)) 9) = 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have hf : Module.Finite ℚ (H (Spin 10) 9) :=
        Module.finite_of_finrank_eq_succ finrank_spinTenNinthRationalHomology
      have hd := (spin_even_orbit_rationalHomology 10 (by decide) (by decide) hf).2
      change 1 + finrank ℚ (H (Spin 11) 9) = finrank ℚ (H (Spin 10) 9) at hd
      rw [finrank_spinTenNinthRationalHomology] at hd
      exact Nat.add_left_cancel (hd.trans (show 1 = 1 + 0 from rfl))
    | succ m hm ih =>
      obtain ⟨e⟩ := nonempty_spinHomology_succIso ℚ m 9 (by omega)
      exact e.toLinearEquiv.finrank_eq.symm.trans ih
  let e : H (Spin (n + 1)) 9 ≅ fieldHomology ℚ (TopCat.of (SimplexRotationQuotient n)) 9 :=
    spinRationalHomologyIsoRotation n 9 (by omega) ≪≫ rotationQuotientRationalHomologyIso n 9
  rw [← e.toLinearEquiv.finrank_eq]
  split_ifs with h₉
  · subst n
    exact finrank_spinTenNinthRationalHomology
  · by_cases h₈ : n = 8
    · subst n
      exact ModuleCat.finrank_eq_zero_of_isZero isZero_spinNineNinthRationalHomology
    · exact hspin n (by omega)

/-- Under the join shift, the ninth quotient rank occurs in degree `n + 10`
of the critical geodesic thickening. -/
theorem finrank_criticalGeodesicSphereRationalHomology_ninth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening
      (vietorisRipsLe (AngSphere (SphereAmbient n)) (Real.arccos (-1 / ((n : ℝ) + 1)))))) (n + 10)) =
        if n = 9 then 1 else 0 := by
  have h := (rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso n 8)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientNinthRationalHomology n hn)
  rwa [show 8 + (n + 1) + 1 = n + 10 by omega] at h

/-- Under the join shift, the ninth quotient rank occurs in degree `n + 10`
of the critical chordal thickening. -/
theorem finrank_criticalChordalSphereRationalHomology_ninth (n : ℕ) (hn : 8 ≤ n) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (ComplexThickening
      (vietorisRipsLe (Examples.Sphere n) (Real.sqrt (2 + 2 / ((n : ℝ) + 1)))))) (n + 10)) =
        if n = 9 then 1 else 0 := by
  have h := (rationalHomologyIsoOfIntegralIso (criticalChordalSphereHomologySuccIso n 8)).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientNinthRationalHomology n hn)
  rwa [show 8 + (n + 1) + 1 = n + 10 by omega] at h

end MetricReconstruction
