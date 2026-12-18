module

public import MetricReconstruction.RotationQuotientCodimensionThree
public import MetricReconstruction.RotationQuotientThreePrimary

import TopComb.GroupTheory.InflationTwo
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic

@[expose] public section

/-!
# Detection of second integral homology by alternating-group cohomology

Inflation along the binary simplex projection detects a nonzero degree-two
cohomology class over the field of three elements. The class then detects the
cyclic integral second homology of the rotation quotient in dimensions four and five.
-/

noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits CliffordAlgebra Equiv.Perm
  TauCeti TauCeti.ContCohomology TopComb
namespace MetricReconstruction

open RegularFrame

@[instance_reducible]
private def trivialDistribAction (G M : Type) [Monoid G] [AddMonoid M] :
    DistribMulAction G M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Nontrivial second cohomology of the alternating group over `ZMod 3` detects the
cyclic order-three integral homology of the rotation quotient. -/
theorem rotationQuotientSecondHomology_cyclicThree_of_nontrivial_alternatingGroupCohomology
    (n : ℕ) (hn : n = 4 ∨ n = 5)
    (h₂ : Nontrivial (groupCohomology
      (Rep.trivial (ZMod 3) (alternatingGroup (Vertices n)) (ZMod 3)) 2)) :
    Nonempty (((singularChains ℤ).obj (TopCat.of (SimplexRotationQuotient n))).homology 2
      ≃ₗ[ℤ] ZMod 3) := by
  rcases rotationQuotientSecondHomology_isZero_or_cyclicThree n hn with hz | h
  · exfalso
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero _⟩
    have h₃ : 3 ≤ n := by omega
    let k := ZMod 3
    let G := (SpinSimplexGroup n).op
    let A := alternatingGroup (Vertices n)
    let g : G ≃* SpinSimplexGroup n :=
      ((MulEquiv.inv' (SpinSimplexGroup n)).trans (SpinSimplexGroup n).mopMulEquivOp).symm
    let e : A ≃* simplexRotationGroup n := MulEquiv.ofBijective
      (alternatingRotation n).rangeRestrict
      ⟨fun _ _ h => alternatingRotation_injective n (congrArg Subtype.val h),
        (alternatingRotation n).rangeRestrict_surjective⟩
    let : TopologicalSpace G := ⊥
    let : TopologicalSpace A := ⊥
    let : TopologicalSpace k := ⊥
    let : DiscreteTopology G := ⟨rfl⟩
    let : DiscreteTopology A := ⟨rfl⟩
    let : DiscreteTopology k := ⟨rfl⟩
    let : DistribMulAction G k := trivialDistribAction G k
    let : DistribMulAction A k := trivialDistribAction A k
    let : ContinuousSMul G k := ⟨continuous_of_discreteTopology⟩
    let : ContinuousSMul A k := ⟨continuous_of_discreteTopology⟩
    let φ : G →ₜ* A := ⟨e.symm.toMonoidHom.comp ((spinSimplexProjection n).comp g.toMonoidHom),
      continuous_of_discreteTopology⟩
    have hφ : Function.Surjective φ :=
      e.symm.surjective.comp ((spinSimplexProjection_surjective n).comp g.surjective)
    have hker (x : G) (hx : φ x = 1) : x ^ 2 = 1 := by
      have hx' : spinSimplexProjection n (g x) = 1 := by
        change e.symm (spinSimplexProjection n (g x)) = 1 at hx
        exact e.symm.injective (hx.trans e.symm.map_one.symm)
      apply g.injective
      rw [map_pow, map_one]
      rcases mem_ker_spinSimplexProjection (g x) hx' with hx | hx
      · rw [hx, one_pow]
      · exact hx ▸ spinSimplexNegOne_sq n
    have htwo : Function.Injective (2 • · : k → k) := by
      intro x y hxy
      change 2 • x = 2 • y at hxy
      simp only [← Nat.cast_smul_eq_nsmul k, smul_eq_mul] at hxy
      exact mul_left_cancel₀ (by decide : (2 : k) ≠ 0) hxy
    let eA : H2 A k ≃+ groupCohomology (Rep.trivial k A k) 2 :=
      explicitH2AddEquivGroupCohomology (MulEquiv.refl A) (AddEquiv.refl k) (fun _ _ => rfl)
    let eG : H2 G k ≃+ groupCohomology (Rep.trivial k G k) 2 :=
      explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl k) (fun _ _ => rfl)
    have hInfl := injective_explicitMap2_of_pow_eq_one_on_kernel φ hφ
      (fun _ _ => rfl : ∀ (x : G) (m : k), x • m = m)
      (fun _ _ => rfl : ∀ (x : A) (m : k), x • m = m) 2 hker htwo
    have hz' := isZero_rotationQuotientSecondPrimeFieldHomology_of_annihilator n h₃ 3 1
      (by decide) (by decide) (by rw [one_nsmul]; exact hz.eq_of_src _ _)
    have hdual : Subsingleton (Module.Dual k
        (((singularChains k).obj (TopCat.of (SimplexRotationQuotient n))).homology 2)) :=
      (Module.subsingleton_dual_iff k).mpr (ModuleCat.subsingleton_of_isZero hz')
    let iso := binaryGroupSecondCohomologyIsoDual k n (by omega)
    let : Subsingleton (groupCohomology (Rep.trivial k G k) 2) :=
      iso.toLinearEquiv.injective.subsingleton
    let : Subsingleton (H2 G k) := eG.injective.subsingleton
    let : Subsingleton (H2 A k) := hInfl.subsingleton
    exact not_nontrivial_iff_subsingleton.mpr eA.symm.injective.subsingleton h₂
  · exact h

end MetricReconstruction
