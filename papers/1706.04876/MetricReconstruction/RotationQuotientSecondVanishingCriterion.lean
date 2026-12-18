module

public import MetricReconstruction.RotationQuotientSecondStable
public import MetricReconstruction.RotationQuotientThirdTorsion
public import TopComb.GroupTheory.CentralExtensionCohomology

public section

/-! # A central-extension criterion for second homology of the six-sphere quotient -/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti TopComb

namespace MetricReconstruction

open RegularFrame

/-- The second integral homology of the six-sphere quotient vanishes if the binary deck
group has no second cohomology over the field of two elements. -/
theorem isZero_rotationQuotientSixSecondHomology_of_subsingleton_binaryGroupCohomology
    (h : Subsingleton (groupCohomology
      (Rep.trivial (ZMod 2) (SpinSimplexGroup 6).op (ZMod 2)) 2)) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 2) := by
  let X := TopCat.of (SimplexRotationQuotient 6)
  let H := ((singularChains ℤ).obj X).homology 2
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let e := binaryGroupSecondCohomologyIsoDual (ZMod 2) 6 (by decide)
  have hdual : Subsingleton (Module.Dual (ZMod 2)
      (((singularChains (ZMod 2)).obj X).homology 2)) :=
    e.toLinearEquiv.symm.injective.subsingleton
  have hfield := (Module.subsingleton_dual_iff (ZMod 2)).mp hdual
  let S := modCoefficients 2
  let hS := modCoefficients_shortExact 2 (by decide)
  let f := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map S.f).app X
  have hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj S.X₃).obj X) := by
    let er := singularHomologyRestrictModPrimeIso X 2 2
    let : Subsingleton ((ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))).obj
        (((singularChains (ZMod 2)).obj X).homology 2)) := hfield
    exact ModuleCat.isZero_iff_subsingleton.mpr (er.toLinearEquiv.surjective.subsingleton)
  have hf : Epi f := (X.singularHomology_exact_coefficient₂ hS 2).epi_f (hz.eq_of_tgt _ _)
  have hs : Function.Surjective (f : H → H) := (ModuleCat.epi_iff_surjective _).mp hf
  have hmap : f = (2 : ℕ) • 𝟙 H := coefficientMultiplicationHomology X 2 2
  rw [hmap] at hs
  change Function.Surjective (fun x : H => (2 : ℕ) • x) at hs
  refine ModuleCat.isZero_iff_subsingleton.mpr ((subsingleton_iff_forall_eq 0).mpr fun x => ?_)
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨w, rfl⟩ := hs z
  have hw := ConcreteCategory.congr_hom nsmul8_id_rotationQuotientSixSecondHomology_eq_zero w
  change (8 : ℕ) • w = 0 at hw
  simpa only [← mul_nsmul] using hw

/-- To show that the six-sphere quotient has zero second integral homology, it suffices
to split every central extension of its binary simplex group by a group of exponent two. -/
theorem isZero_rotationQuotientSixSecondHomology_of_split_central_extensions
    (hsplit : ∀ {E : Type} [Group E] (p : E →* SpinSimplexGroup 6),
      Function.Surjective p → p.ker ≤ Subgroup.center E →
      (∀ x ∈ p.ker, x ^ 2 = 1) →
      ∃ s : SpinSimplexGroup 6 →* E, p.comp s = MonoidHom.id _) :
    IsZero (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient 6))).homology 2) := by
  apply isZero_rotationQuotientSixSecondHomology_of_subsingleton_binaryGroupCohomology
  apply subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions
  intro E _ p hp hc h₂
  let e := (MulEquiv.inv' (SpinSimplexGroup 6)).trans (SpinSimplexGroup 6).mopMulEquivOp
  let q := e.symm.toMonoidHom.comp p
  have hker : q.ker = p.ker := by
    ext x
    change e.symm (p x) = 1 ↔ p x = 1
    rw [← e.symm.map_one, e.symm.injective.eq_iff]
  obtain ⟨s, hs⟩ := hsplit q (e.symm.surjective.comp hp) (hker.symm ▸ hc) (hker.symm ▸ h₂)
  refine ⟨s.comp e.symm.toMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro x
  have hx := DFunLike.congr_fun hs (e.symm x)
  change e.symm (p (s (e.symm x))) = e.symm x at hx
  exact e.symm.injective hx

end MetricReconstruction
