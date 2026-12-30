module

public import TopComb.MetricThickening.CriticalSphere.RotationQuotientRationalSix

import TauCeti.AlgebraicTopology.Singular.Fibration.Sphere
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

@[expose] public section

/-!
# Rational homology of the seven-sphere rotation quotient

In the orbit fibration over the seven-sphere, the relative rational homology
of Spin(8) is the homology of Spin(7) shifted by seven degrees. The connecting
maps vanish because the relative degrees, lowered by one, are absent from the
fiber homology. The dimensions therefore add in each degree.

The quotient `SO(n+1)/A_{n+2}` is the one in Theorem 5.4 and Remark 5.6 of M. Adamaszek, H. Adams,
F. Frick, *Metric reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module Set TauCeti TopComb
  TopComb.Discontinuity TopologicalSpace
open scoped ContinuousMap MonoidalCategory

namespace TopComb.CriticalSphere

open RegularFrame

private abbrev Rat := ModuleCat.of ℚ ℚ
private abbrev H := fieldHomology ℚ
private abbrev HR (P : TopPair.{0}) (j : ℕ) := P.singularHomology Rat j
private abbrev SpinSeven := TopCat.of (realCliffordSpinGroupZero 7)
private abbrev SpinEight := TopCat.of (realCliffordSpinGroupZero 8)

/-- For the spin orbit fibration over `Sⁿ`, the fiber is `Spin(n)`. The homology
of the total space relative to the fiber is that of `Spin(n)` shifted by `n`. -/
theorem exists_spinOrbitPair (R : Type) [Ring R] (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : TopPair.{0}, P.fst = TopCat.of (realCliffordSpinGroupZero (n + 1)) ∧
      (∀ j, Nonempty (((singularChains R).obj P.snd).homology j ≅
        ((singularChains R).obj (TopCat.of (realCliffordSpinGroupZero n))).homology j)) ∧
      (∀ j, j < n → IsZero (P.singularHomology (ModuleCat.of R R) j)) ∧
      (∀ q, Nonempty (P.singularHomology (ModuleCat.of R R) (q + n) ≅
        ((singularChains R).obj (TopCat.of (realCliffordSpinGroupZero n))).homology q)) := by
  let G := realCliffordSpinGroupZero (n + 1)
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let B := sphere (0 : E) 1
  let b := realCliffordSpinLastUnit n
  let p₀ : C(G, realCliffordUnitLevel (n + 1)) := realCliffordSpinOrbitMap (n + 1) b
  let g : realCliffordUnitLevel (n + 1) ≃ₜ B := realCliffordUnitLevelHomeomorphSphere (n + 1)
  let p : TopCat.of G ⟶ TopCat.of B := TopCat.ofHom ((g : C(_, _)).comp p₀)
  let hdim : Fintype.card (Fin (n + 1)) = n + 1 := Fintype.card_fin _
  let P := TopPair.ofSubset (p ⁻¹' {spherePolePoint hdim})
  let : NeZero n := ⟨by omega⟩
  have h₀ : TauCeti.TopCat.serreFibrations (TopCat.ofHom p₀) :=
    TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (isFiberBundle_realCliffordSpinOrbitMap n)
  have hp : TauCeti.TopCat.serreFibrations p := by
    let e : TopCat.of (realCliffordUnitLevel (n + 1)) ≅ TopCat.of B := TopCat.isoOfHomeo g
    change TauCeti.TopCat.serreFibrations ((TopCat.ofHom p₀) ≫ e.hom)
    exact MorphismProperty.comp_mem _ _ _ h₀ (MorphismProperty.of_isIso _ _)
  have hfiber (x : B) : Nonempty ((p ⁻¹' {x} : Set G) ≃ₜ realCliffordSpinGroupZero n) := by
    obtain ⟨e, he⟩ := isFiberBundle_realCliffordSpinOrbitMap n (g.symm x)
    exact ⟨(Homeomorph.setCongr (by
      ext y
      change g (p₀ y) = x ↔ p₀ y = g.symm x
      exact ⟨fun h => g.injective (h.trans (g.apply_symm_apply x).symm),
        fun h => (congrArg g h).trans (g.apply_symm_apply x)⟩)).trans (e.preimageSingletonHomeomorph he)⟩
  let fiber (x : B) := Classical.choice (hfiber x)
  let coeff := ModuleCat.of R R
  refine ⟨P, rfl, fun j => ⟨(fiber (spherePolePoint hdim)).toHomotopyEquiv.singularHomologyIso coeff j⟩,
    fun j hj => TauCeti.TopCat.isZero_singularHomology_sphereFibration_of_lt hdim hp R hj,
    fun q => ⟨?_⟩⟩
  exact TauCeti.TopCat.sphereFibrationSingularHomologyIso hdim hp R hn q ≪≫
    (fiber (sphereTopCellCenter hdim)).toHomotopyEquiv.singularHomologyIso coeff q

/-- When the connecting maps vanish, the finite-dimensional homology of a
pair adds the dimensions of the subspace and relative homology. -/
theorem finite_finrank_fieldHomology_pair_of_zero_delta (k : Type) [Field k] (P : TopPair.{0})
    (hF : ∀ j, Module.Finite k (fieldHomology k P.snd j))
    (hR : ∀ j, Module.Finite k (P.singularHomology (C := ModuleCat.{0} k) (ModuleCat.of k k) j))
    (hR₀ : IsZero (P.singularHomology (ModuleCat.of k k) 0))
    (hδ : ∀ j, P.singularHomologyδ (ModuleCat.of k k) (j + 1) j rfl = 0) (j : ℕ) :
    Module.Finite k (fieldHomology k P.fst j) ∧
      finrank k (fieldHomology k P.fst j) = finrank k (fieldHomology k P.snd j) +
        finrank k (P.singularHomology (C := ModuleCat.{0} k) (ModuleCat.of k k) j) := by
  let coeff := ModuleCat.of k k
  let A := fieldHomology k P.snd j
  let B := fieldHomology k P.fst j
  let D : ModuleCat k := P.singularHomology coeff j
  let f : A ⟶ B := SSet.homologyMap (TopCat.toSSet.map P.map) coeff j
  let g : B ⟶ D := P.singularHomologyπ coeff j
  let : Module.Finite k A := hF j
  let : Module.Finite k D := hR j
  have hexact : Function.Exact f.hom g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (P.singularHomology_exact_space coeff j)
  have hf : Mono f := (P.singularHomology_exact_subspace coeff (j + 1) j rfl).mono_g (hδ j)
  have hg : Epi g := by
    cases j with
    | zero => exact hR₀.epi _
    | succ j => exact (P.singularHomology_exact_relative coeff (j + 1) j rfl).epi_f (hδ j)
  let htotal : Module.Finite k B := TauCeti.finiteDimensional_of_exact hexact
  exact ⟨htotal, hexact.finrank_eq_add ((ModuleCat.mono_iff_injective _).mp hf)
    ((ModuleCat.epi_iff_surjective _).mp hg)⟩

private abbrev fiberDegrees : Finset ℕ := {0, 3, 7, 10, 11, 14, 18, 21}
private abbrev relativeDegrees : Finset ℕ := {7, 10, 14, 17, 18, 21, 25, 28}

private theorem spinSevenFinrank (j : ℕ) :
    finrank ℚ (H SpinSeven j) = if j ∈ fiberDegrees then 1 else 0 :=
  (spinRationalHomologyIsoRotation 6 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 6 j).toLinearEquiv.finrank_eq.trans
    (finrank_rotationQuotientSixRationalHomology j)

private theorem relativeFinrank {P : TopPair.{0}} (hlo : ∀ j, j < 7 → IsZero (HR P j))
    (hhi : ∀ q, Nonempty (HR P (q + 7) ≅ H SpinSeven q)) (j : ℕ) :
    Module.Finite ℚ (HR P j) ∧ finrank ℚ (HR P j) = if j ∈ relativeDegrees then 1 else 0 := by
  by_cases hj : j < 7
  · have hz := hlo j hj
    let := ModuleCat.subsingleton_of_isZero hz
    refine ⟨inferInstance, ?_⟩
    rw [ModuleCat.finrank_eq_zero_of_isZero hz, ite_eq_right]
    simp only [relativeDegrees, Finset.mem_insert, Finset.mem_singleton, not_or]
    omega
  · have heq : j - 7 + 7 = j := by omega
    obtain ⟨e⟩ := hhi (j - 7)
    rw [heq] at e
    let := finite_spinSeven (j - 7)
    refine ⟨Module.Finite.equiv e.symm.toLinearEquiv, ?_⟩
    have hmem : j - 7 ∈ fiberDegrees ↔ j ∈ relativeDegrees := by
      simp only [fiberDegrees, relativeDegrees, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [e.toLinearEquiv.finrank_eq, spinSevenFinrank]
    by_cases h : j ∈ relativeDegrees
    · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hmem.mp hh)), ite_eq_right h]

private theorem spinEightRankSum (j : ℕ) : Module.Finite ℚ (H SpinEight j) ∧
    finrank ℚ (H SpinEight j) =
      (if j ∈ fiberDegrees then 1 else 0) + (if j ∈ relativeDegrees then 1 else 0) := by
  obtain ⟨P, hP, hfib, hlo, hhi⟩ := exists_spinOrbitPair ℚ 7 (by decide)
  have hF (i : ℕ) : Module.Finite ℚ (H P.snd i) ∧
      finrank ℚ (H P.snd i) = if i ∈ fiberDegrees then 1 else 0 := by
    obtain ⟨e⟩ := hfib i
    let e' : H P.snd i ≅ H SpinSeven i := e
    let : Module.Finite ℚ (H SpinSeven i) := finite_spinSeven i
    exact ⟨Module.Finite.equiv e'.symm.toLinearEquiv, e'.toLinearEquiv.finrank_eq.trans (spinSevenFinrank i)⟩
  have hR := relativeFinrank hlo hhi
  have hδ (i : ℕ) : P.singularHomologyδ Rat (i + 1) i rfl = 0 := by
    by_cases hi : i ∈ fiberDegrees
    · have hn : i + 1 ∉ relativeDegrees := by
        simp only [fiberDegrees, relativeDegrees, Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
        omega
      let := (hR (i + 1)).1
      have hz : IsZero (HR P (i + 1)) := ModuleCat.isZero_iff_subsingleton.mpr
        (Module.finrank_zero_iff.mp ((hR (i + 1)).2.trans (ite_eq_right hn)))
      exact hz.eq_of_src _ _
    · let := (hF i).1
      have hz : IsZero (H P.snd i) := ModuleCat.isZero_iff_subsingleton.mpr
        (Module.finrank_zero_iff.mp ((hF i).2.trans (ite_eq_right hi)))
      exact hz.eq_of_tgt _ _
  obtain ⟨hfin, hrank⟩ := finite_finrank_fieldHomology_pair_of_zero_delta ℚ P (fun i => (hF i).1)
    (fun i => (hR i).1) (hlo 0 (by decide)) hδ j
  rw [hP] at hfin hrank
  exact ⟨hfin, hrank.trans (congrArg₂ (· + ·) (hF j).2 (hR j).2)⟩

/-- Every rational homology group of `Spin(8)` is finite-dimensional. -/
theorem finite_spinEight (j : ℕ) :
    Module.Finite ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 8)) j) :=
  (spinEightRankSum j).1

/-- The rational Betti numbers of `Spin(8)` are the sums of the fiber and
relative Betti numbers in its orbit fibration. -/
theorem finrank_spinEightRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (realCliffordSpinGroupZero 8)) j) =
      if j ∈ ({7, 10, 14, 18, 21} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 11, 17, 25, 28} : Finset ℕ) then 1 else 0 := by
  rw [(spinEightRankSum j).2]
  simp only [fiberDegrees, relativeDegrees, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- The exact rational Betti numbers of the rotation quotient for the seven-sphere. -/
theorem finrank_rotationQuotientSevenRationalHomology (j : ℕ) :
    finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 7)) j) =
      if j ∈ ({7, 10, 14, 18, 21} : Finset ℕ) then 2 else
      if j ∈ ({0, 3, 11, 17, 25, 28} : Finset ℕ) then 1 else 0 :=
  (spinRationalHomologyIsoRotation 7 j (by decide) ≪≫
    rotationQuotientRationalHomologyIso 7 j).toLinearEquiv.finrank_eq.symm.trans
    (finrank_spinEightRationalHomology j)

/-- The exact rational Betti numbers of the critical geodesic thickening of the seven-sphere. -/
theorem finrank_criticalGeodesicSevenSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 7))
        (Real.arccos (-1 / ((7 : ℝ) + 1))))))).homology j) =
      if j ∈ ({15, 18, 22, 26, 29} : Finset ℕ) then 2 else
      if j ∈ ({0, 11, 19, 25, 33, 36} : Finset ℕ) then 1 else 0 := by
  by_cases hj₀ : j = 0
  · subst j
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    let X := TopCat.of (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 7))
      (Real.arccos (-1 / ((7 : ℝ) + 1)))))
    let : PathConnectedSpace X :=
      ((isConnBelow_one_iff X).1 ((isConnBelow_criticalGeodesicThickening 7).mono (by decide))).2
    exact (asIso (X.singularHomology₀ε Rat)).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)
  by_cases hj₉ : 9 ≤ j
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hj₉
    have htwo : b + 1 ∈ ({7, 10, 14, 18, 21} : Finset ℕ) ↔
        b + 9 ∈ ({15, 18, 22, 26, 29} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hone : b + 1 ∈ ({0, 3, 11, 17, 25, 28} : Finset ℕ) ↔
        b + 9 ∈ ({0, 11, 19, 25, 33, 36} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    let e := rationalHomologyIsoOfIntegralIso (criticalGeodesicSphereHomologySuccIso 7 b)
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change finrank ℚ (fieldHomology ℚ (TopCat.of (SimplexRotationQuotient 7)) (b + 1)) = _
    rw [finrank_rotationQuotientSevenRationalHomology]
    by_cases ht : b + 1 ∈ ({7, 10, 14, 18, 21} : Finset ℕ)
    · rw [ite_eq_left ht, ite_eq_left (htwo.mp ht)]
    · rw [ite_eq_right ht, ite_eq_right (fun h => ht (htwo.mpr h))]
      by_cases ho : b + 1 ∈ ({0, 3, 11, 17, 25, 28} : Finset ℕ)
      · rw [ite_eq_left ho, ite_eq_left (hone.mp ho)]
      · rw [ite_eq_right ho, ite_eq_right (fun h => ho (hone.mpr h))]
  rw [ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
    ite_eq_right (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)]
  have hc := isConnBelow_succ_iff_isNConnected'.mp (isConnBelow_criticalGeodesicThickening 7)
  exact ModuleCat.finrank_eq_zero_of_isZero (hc.isZero_singularHomology ℚ (by omega) (by omega))

/-- The exact rational Betti numbers of the critical chordal thickening of the seven-sphere. -/
theorem finrank_criticalChordalSevenSphereRationalHomology (j : ℕ) :
    finrank ℚ (((singularChains ℚ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 7)
        (Real.sqrt (2 + 2 / ((7 : ℝ) + 1))))))).homology j) =
      if j ∈ ({15, 18, 22, 26, 29} : Finset ℕ) then 2 else
      if j ∈ ({0, 11, 19, 25, 33, 36} : Finset ℕ) then 1 else 0 :=
  let e := ((theorem_5_4_chordal 7).trans (theorem_5_4_geodesic 7).symm).singularHomologyIso Rat j
  e.toLinearEquiv.finrank_eq.trans (finrank_criticalGeodesicSevenSphereRationalHomology j)

end TopComb.CriticalSphere
