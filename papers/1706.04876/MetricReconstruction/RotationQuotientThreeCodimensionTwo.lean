module

public import MetricReconstruction.RotationQuotientFiniteCoefficients
public import MetricReconstruction.RotationQuotientThreeIntegral
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Topology.Algebra.Quaternion.Unitary
import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import TauCeti.Topology.VectorBundle.Thom.Bijective

public section

/-!
# Integral codimension-two homology of the three-sphere rotation quotient

The homology Thom isomorphism computes the relative groups of the quaternion bundle over
the first quaternion quotient. Its long exact sequence gives vanishing in codimension one
over every prime field. The Bockstein criterion gives integral vanishing in codimension two.
-/

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Metric Module TauCeti TopComb TopComb.Discontinuity
open scoped ContinuousMap Quaternion

namespace MetricReconstruction

open RegularFrame

private theorem isZero_nonzeroBundleHomology_of_isZero_base
    {B F K : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Field K]
    {E : B → Type} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hF : 2 ≤ finrank ℝ F) {ι : Type} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
    (o : VectorBundleOrientation F E ι) (e : (thomPair F E).fst ≃ₕ B)
    {j p : ℕ} (h : finrank ℝ F + p = j + 1)
    (hj : IsZero (((singularChains K).obj (TopCat.of B)).homology j))
    (hp : IsZero (((singularChains K).obj (TopCat.of B)).homology p)) :
    IsZero (((singularChains K).obj (thomPair F E).snd).homology j) := by
  let R : ModuleCat.{0} K := ModuleCat.of K K
  obtain ⟨u, hu⟩ := o.exists_isThomClass hι K
  have hrelative : IsZero ((thomPair F E).singularHomology R (j + 1)) := by
    have hbase := ModuleCat.subsingleton_of_isZero hp
    have hinj := (hu.bijective_homologyThomMap hF h).1
    exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => hinj (hbase.allEq _ _)⟩
  have htotal := hj.of_iso (e.singularHomologyIso R j)
  exact ((thomPair F E).singularHomology_exact_subspace R (j + 1) j rfl).isZero_of_both_isZero
    hrelative htotal

private theorem isZero_quaternionSimplexHomology_zmod_succ (j p : ℕ) (hp : p ≠ 0)
    (hs₃ : j + 1 ≠ 3) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of QuaternionSimplexQuotient)).homology
      (j + 1)) := by
  let X := TopCat.of QuaternionSimplexQuotient
  let H := ((singularChains ℤ).obj X).homology j
  let : Module.Free ℤ H := by
    by_cases hj₀ : j = 0
    · subst j
      exact ModuleCat.free_singularChainComplex_homology_zero (ModuleCat.of ℤ ℤ)
    by_cases hj₃ : j = 3
    · subst j
      exact Module.Free.of_equiv quaternionSimplexThirdHomologyLinearEquiv.symm
    let : Subsingleton H :=
      ModuleCat.subsingleton_of_isZero (isZero_quaternionSimplexHomology_of_ne j hj₀ hj₃)
    infer_instance
  let : HasUniqueDiv H := .of_isTorsionFree ℤ H
  have hinj : Function.Injective (fun x : H => p • x) := nsmul_right_injective hp
  let : Subsingleton (LinearMap.ker (p • (LinearMap.id : H →ₗ[ℤ] H))) :=
    ⟨fun x y => Subtype.ext (hinj (x.property.trans y.property.symm))⟩
  let e := singularHomologyZModLinearEquivKerNsmul X j p hp
    (isZero_quaternionSimplexHomology_of_ne (j + 1) (Nat.succ_ne_zero _) hs₃)
  exact (isZero_singularHomology_zmod_iff X (j + 1) p).mp
    (ModuleCat.isZero_iff_subsingleton.mpr e.injective.subsingleton)

/-- The simplex rotation quotient has zero prime-field homology in degrees at least four,
except in degree six. -/
theorem isZero_rotationQuotientThreePrimeFieldHomology
    (p : ℕ) (hp : p.Prime) (j : ℕ) (hj₄ : 4 ≤ j) (hj₆ : j ≠ 6) :
    IsZero (((singularChains (ZMod p)).obj (TopCat.of (SimplexRotationQuotient 3))).homology j) := by
  let : Fact p.Prime := ⟨hp⟩
  let : CompactSpace (unitary ℍ[ℝ]) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  have h₁ : IsZero (((singularChains (ZMod p)).obj (TopCat.of QuaternionSimplexQuotient)).homology j) := by
    rw [show j = (j - 1) + 1 by omega]
    exact isZero_quaternionSimplexHomology_zmod_succ (j - 1) p hp.ne_zero (by omega)
  have h₂ : IsZero (((singularChains (ZMod p)).obj (TopCat.of QuaternionSimplexQuotient)).homology
      (j - 3)) := by
    rw [show j - 3 = (j - 4) + 1 by omega]
    exact isZero_quaternionSimplexHomology_zmod_succ (j - 4) p hp.ne_zero (by omega)
  have hz := isZero_nonzeroBundleHomology_of_isZero_base (K := ZMod p)
    (F := ℍ[ℝ]) (E := QuaternionSphereVectorBundle) (p := j - 3)
    (by rw [Quaternion.finrank_eq_four]; decide)
    (by rw [Quaternion.finrank_eq_four, Fintype.card_fin])
    quaternionSphereVectorBundleOrientation quaternionThomFstHomotopyEquiv
    (by rw [Quaternion.finrank_eq_four]; omega) h₁ h₂
  exact hz.of_iso (quaternionThomSndHomotopyEquiv.singularHomologyIso
    (ModuleCat.of (ZMod p) (ZMod p)) j).symm

/-- The simplex rotation quotient has vanishing fourth integral homology. -/
theorem isZero_rotationQuotientThreeHomology_four :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology 4) := by
  apply (isZero_rotationQuotientCodimensionTwoHomology_iff_forall_prime_field 3 le_rfl).mpr
  intro p hp _
  exact isZero_rotationQuotientThreePrimeFieldHomology p hp 5 (by decide) (by decide)

/-- The simplex rotation quotient has zero integral homology outside degrees zero, three,
and six. -/
theorem isZero_rotationQuotientThreeHomology_of_ne (j : ℕ) (h₀ : j ≠ 0) (h₃ : j ≠ 3)
    (h₆ : j ≠ 6) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology j) := by
  by_cases h : 6 < j
  · exact isZero_rotationQuotientHomology_of_dim_lt 3 j h
  rcases (show j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl
  · exact isZero_rotationQuotientFirstHomology 3 le_rfl
  · exact isZero_rotationQuotientThreeHomology_two
  · exact isZero_rotationQuotientThreeHomology_four
  · exact isZero_rotationQuotientCodimensionOneHomology 3 (by decide)

private theorem isZero_criticalThreeSphereHomology_of_ne (X : TopCat.{0})
    (hlow : ∀ j, j ≤ 4 →
      IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) j).obj X))
    (hshift : ∀ k, ((singularChains ℤ).obj X).homology ((k + 4) + 1) ≅
      ((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 3))).homology (k + 1))
    (j : ℕ) (h₀ : j ≠ 0) (h₇ : j ≠ 7) (h₁₀ : j ≠ 10) :
    IsZero (((singularChains ℤ).obj X).homology j) := by
  by_cases h : j ≤ 4
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
    exact (hlow (k + 1) h).of_iso ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) k).app X).symm
  obtain ⟨k, hk⟩ : ∃ k, j = (k + 4) + 1 := ⟨j - 5, by omega⟩
  rw [hk]
  exact (isZero_rotationQuotientThreeHomology_of_ne (k + 1) (by omega) (by omega) (by omega)).of_iso
    (hshift k)

/-- The critical geodesic thickening of the three-sphere has zero integral homology outside
degrees zero, seven, and ten. -/
theorem isZero_criticalGeodesicThreeSphereHomology_of_ne
    (j : ℕ) (h₀ : j ≠ 0) (h₇ : j ≠ 7) (h₁₀ : j ≠ 10) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 3))
        (Real.arccos (-1 / ((3 : ℝ) + 1))))))).homology j) :=
  isZero_criticalThreeSphereHomology_of_ne _ (isZero_criticalGeodesicSphereReducedHomology 3)
    (criticalGeodesicSphereHomologySuccIso 3) j h₀ h₇ h₁₀

/-- The critical chordal thickening of the three-sphere has zero integral homology outside
degrees zero, seven, and ten. -/
theorem isZero_criticalChordalThreeSphereHomology_of_ne
    (j : ℕ) (h₀ : j ≠ 0) (h₇ : j ≠ 7) (h₁₀ : j ≠ 10) :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 3)
        (Real.sqrt (2 + 2 / ((3 : ℝ) + 1))))))).homology j) :=
  isZero_criticalThreeSphereHomology_of_ne _ (isZero_criticalChordalSphereReducedHomology 3)
    (criticalChordalSphereHomologySuccIso 3) j h₀ h₇ h₁₀

/-- The critical geodesic thickening of the three-sphere has vanishing eighth integral homology. -/
theorem isZero_criticalGeodesicThreeSphereHomology_eight :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (AngSphere (SphereAmbient 3))
        (Real.arccos (-1 / ((3 : ℝ) + 1))))))).homology 8) :=
  isZero_rotationQuotientThreeHomology_four.of_iso (criticalGeodesicSphereHomologySuccIso 3 3)

/-- The critical chordal thickening of the three-sphere has vanishing eighth integral homology. -/
theorem isZero_criticalChordalThreeSphereHomology_eight :
    IsZero (((singularChains ℤ).obj (TopCat.of
      (ComplexThickening (vietorisRipsLe (Examples.Sphere 3)
        (Real.sqrt (2 + 2 / ((3 : ℝ) + 1))))))).homology 8) :=
  isZero_rotationQuotientThreeHomology_four.of_iso (criticalChordalSphereHomologySuccIso 3 3)

end MetricReconstruction
