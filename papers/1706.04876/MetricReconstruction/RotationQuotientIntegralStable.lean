module

public import MetricReconstruction.RotationQuotientThirdIntegral
public import MetricReconstruction.RotationQuotientThirdSplit

@[expose] public section

/-!
# Integral homology bounds in low degrees

The degree-four term of the orbit-pair long exact sequence gives stability of
the vanishing of integral fourth homology of the Spin groups. Transfer bounds
fourth homology of the simplex rotation quotients. The homology shift of
Remark 5.6 of arXiv:1706.04876 gives the bounds for the critical thickenings.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CliffordAlgebra Limits Metric Module TauCeti TopComb
  TopComb.Discontinuity

namespace MetricReconstruction

open RegularFrame

/-- Fourth integral homology vanishes for compact `Spin(m)` when `m ≥ 5`. -/
theorem isZero_spinFourthIntegralHomology (m : ℕ) (hm : 5 ≤ m) :
    IsZero (((singularChains ℤ).obj (TopCat.of (realCliffordSpinGroupZero m))).homology 4) := by
  induction m, hm using Nat.le_induction with
  | base => exact isZero_spinFiveFourthIntegralHomology
  | succ m hm ih =>
    obtain ⟨P, hP, hfib, hlo, _⟩ := exists_spinOrbitPair ℤ m (by omega)
    obtain ⟨e⟩ := hfib 4
    let R := ModuleCat.of ℤ ℤ
    let f := SSet.homologyMap (TopCat.toSSet.map P.map) R 4
    have hfibzero := ih.of_iso e
    have hrelzero := hlo 4 (by omega)
    let : Epi f := (P.singularHomology_exact_space R 4).epi_f (hrelzero.eq_of_tgt _ _)
    have hzero := IsZero.of_epi f hfibzero
    exact hP ▸ hzero

/-- Fourth integral homology of the simplex rotation quotient. -/
abbrev rotationQuotientFourthHomology (n : ℕ) :=
  ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 4

/-- For sphere dimensions at least four, the degree of the Spin cover kills fourth integral
homology of the simplex rotation quotient. -/
theorem factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero (n : ℕ) (hn : 4 ≤ n) :
    (n + 2).factorial • 𝟙 (rotationQuotientFourthHomology n) = 0 := by
  obtain ⟨t, f, h⟩ := exists_spinTransfer_factorial n 4
  rw [(isZero_spinFourthIntegralHomology (n + 1) (by omega)).eq_of_tgt t 0, zero_comp] at h
  exact h.symm

/-- The fourth integral homology of the simplex rotation quotient is finite in sphere
dimensions at least four. -/
theorem finite_rotationQuotientFourthHomology (n : ℕ) (hn : 4 ≤ n) :
    Finite (rotationQuotientFourthHomology n) := by
  let A := rotationQuotientFourthHomology n
  have hM : A.isModule = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hF : @Module.Finite ℤ A _ _ (AddCommGroup.toIntModule A) :=
    hM ▸ (finite_rotationQuotientIntegralHomology n 4 : @Module.Finite ℤ A _ _ A.isModule)
  let : AddGroup.FG A := Module.Finite.iff_addGroup_fg.mp hF
  exact AddCommGroup.finite_of_fg_isAddTorsion A fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, Nat.factorial_pos _,
      ConcreteCategory.congr_hom (factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn) x⟩

private theorem torsion_nsmul_eq_zero_of_iso {A B : ModuleCat ℤ} (e : A ≅ B) (m : ℕ)
    (hB : ∀ (x : B), IsOfFinAddOrder x → m • x = 0)
    (x : A) (hx : IsOfFinAddOrder x) : m • x = 0 := by
  obtain ⟨r, hr, hzero⟩ := hx.exists_nsmul_eq_zero
  let f := e.toLinearEquiv
  have hf : r • f x = 0 := by rw [← map_nsmul, hzero, map_zero]
  apply f.injective
  rw [map_nsmul, map_zero]
  exact hB (f x) (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨r, hr, hf⟩)

private theorem nsmul_id_eq_zero_of_iso {A B : ModuleCat ℤ} (e : A ≅ B) (m : ℕ)
    (hB : m • 𝟙 B = 0) : m • 𝟙 A = 0 := by
  apply (cancel_mono e.hom).mp
  rw [Preadditive.nsmul_comp, Category.id_comp, zero_comp]
  simpa only [Preadditive.comp_nsmul, Category.comp_id, comp_zero] using
    congrArg (e.hom ≫ ·) hB

/-- The binary simplex group order kills the degree-`n + 4` torsion of the critical
geodesic thickening in sphere dimension `n ≥ 4`. -/
theorem factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalGeodesicSphereHomology_add_four
    (n : ℕ) (hn : 4 ≤ n)
    (x : ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 4))
    (hx : IsOfFinAddOrder x) : (n + 2).factorial • x = 0 := by
  revert x
  rw [show n + 4 = 2 + (n + 1) + 1 by omega]
  intro x hx
  exact torsion_nsmul_eq_zero_of_iso (criticalGeodesicSphereHomologySuccIso n 2) _
    (factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology n hn) x hx

/-- The binary simplex group order kills the degree-`n + 4` torsion of the critical
chordal thickening in sphere dimension `n ≥ 4`. -/
theorem factorial_nsmul_eq_zero_of_isOfFinAddOrder_criticalChordalSphereHomology_add_four
    (n : ℕ) (hn : 4 ≤ n)
    (x : ((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 4))
    (hx : IsOfFinAddOrder x) : (n + 2).factorial • x = 0 := by
  revert x
  rw [show n + 4 = 2 + (n + 1) + 1 by omega]
  intro x hx
  exact torsion_nsmul_eq_zero_of_iso (criticalChordalSphereHomologySuccIso n 2) _
    (factorial_nsmul_eq_zero_of_isOfFinAddOrder_rotationQuotientThirdHomology n hn) x hx

/-- The binary simplex group order kills the degree-`n + 5` integral homology of the critical
geodesic thickening in sphere dimension `n ≥ 4`. -/
theorem factorial_nsmul_id_criticalGeodesicSphereHomology_add_five_eq_zero (n : ℕ) (hn : 4 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient n))
        (Real.arccos (-1 / ((n : ℝ) + 1))))))).homology (n + 5)) = 0 := by
  rw [show n + 5 = 3 + (n + 1) + 1 by omega]
  exact nsmul_id_eq_zero_of_iso (criticalGeodesicSphereHomologySuccIso n 3) _
    (factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn)

/-- The binary simplex group order kills the degree-`n + 5` integral homology of the critical
chordal thickening in sphere dimension `n ≥ 4`. -/
theorem factorial_nsmul_id_criticalChordalSphereHomology_add_five_eq_zero (n : ℕ) (hn : 4 ≤ n) :
    (n + 2).factorial • 𝟙 (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere n)
        (Real.sqrt (2 + 2 / ((n : ℝ) + 1))))))).homology (n + 5)) = 0 := by
  rw [show n + 5 = 3 + (n + 1) + 1 by omega]
  exact nsmul_id_eq_zero_of_iso (criticalChordalSphereHomologySuccIso n 3) _
    (factorial_nsmul_id_rotationQuotientFourthHomology_eq_zero n hn)

end MetricReconstruction
