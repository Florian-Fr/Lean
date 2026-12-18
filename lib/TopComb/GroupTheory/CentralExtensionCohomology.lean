module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! # Detecting vanishing second cohomology by splitting central extensions -/

noncomputable section

open TauCeti TauCeti.ContCohomology

namespace TopComb

/-- If every central extension with kernel of exponent dividing `m` splits, then second
cohomology with trivial `ZMod m` coefficients vanishes. -/
theorem subsingleton_groupCohomologyTwo_trivial_zmod_of_split_central_extensions
    (G : Type) [Group G] (m : ℕ)
    (hsplit : ∀ {E : Type} [Group E] (p : E →* G), Function.Surjective p →
      p.ker ≤ Subgroup.center E → (∀ x ∈ p.ker, x ^ m = 1) →
      ∃ s : G →* E, p.comp s = MonoidHom.id G) :
    Subsingleton (groupCohomology (Rep.trivial (ZMod m) G (ZMod m)) 2) := by
  let k := ZMod m
  let M := Multiplicative k
  let : MulDistribMulAction G M := trivialMulDistribMulAction G M
  have hzero : Subsingleton (groupCohomology (Rep.ofMulDistribMulAction G M) 2) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun x => ?_
    obtain ⟨c, rfl⟩ := FactorSet.exists_cohomologyClass_eq x
    let p := c.rightHom
    have hcentral : p.ker ≤ Subgroup.center c.Extension := by
      rw [← c.range_inl_eq_ker_rightHom]
      exact c.inl_range_le_center (fun _ _ => rfl)
    have hker (x : c.Extension) (hx : x ∈ p.ker) : x ^ m = 1 := by
      rw [← c.range_inl_eq_ker_rightHom] at hx
      obtain ⟨a, rfl⟩ := hx
      have ha : a ^ m = 1 := ZModModule.char_nsmul_eq_zero m a.toAdd
      rw [← map_pow, ha, map_one]
    obtain ⟨s, hs⟩ := hsplit p c.rightHom_surjective hcentral hker
    exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero.mp
      ⟨⟨s, fun g => by
        rw [FactorSet.groupExtension_rightHom]
        exact DFunLike.congr_fun hs g⟩⟩
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  let : DistribMulAction G k :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  let : ContinuousSMul G k := ⟨continuous_of_discreteTopology⟩
  let eZ : H2 G k ≃+ groupCohomology (Rep.ofMulDistribMulAction G M) 2 :=
    explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl k) (fun _ _ => rfl)
  let eK : H2 G k ≃+ groupCohomology (Rep.trivial k G k) 2 :=
    explicitH2AddEquivGroupCohomology (MulEquiv.refl G) (AddEquiv.refl k) (fun _ _ => rfl)
  exact (eK.symm.trans eZ).injective.subsingleton

end TopComb
