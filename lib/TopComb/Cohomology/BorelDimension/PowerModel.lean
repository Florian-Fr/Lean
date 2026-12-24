module

public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings
public import TopComb.Volovikov.Kunneth
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod

/-!
# The classifying space of a power of a group

For a group `C` the maps `B(prᵢ)` form a weak homotopy equivalence `B(Cⁿ) → (BC)ⁿ`, because both
spaces are aspherical and the map is the identity of `Cⁿ` on fundamental groups. In particular it is
an isomorphism on cohomology over a field.

* `TopComb.BorelDimension.powerMap`: the map `B(Cⁿ) → (BC)ⁿ`;
* `TopComb.BorelDimension.bijective_powerMap`: it is bijective on cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace TopComb.BorelDimension

variable (C : Type) [Group C] (n : ℕ)

/-- The map `B(Cⁿ) → (BC)ⁿ` with components `B(prᵢ)`. -/
def powerMap : C(classifyingSpace (Fin n → C), Fin n → classifyingSpace C) :=
  ContinuousMap.pi fun i ↦ (Pi.evalMonoidHom (fun _ : Fin n ↦ C) i).classifyingSpaceMap

theorem powerMap_basepoint : powerMap C n (classifyingSpaceBasepoint (Fin n → C)) =
    fun _ ↦ classifyingSpaceBasepoint C :=
  funext fun i ↦ (Pi.evalMonoidHom (fun _ : Fin n ↦ C) i).classifyingSpaceMap_basepoint

/-- The map `B(Cⁿ) → (BC)ⁿ` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_powerMap : (powerMap C n).IsWeakHomotopyEquivalence := by
  refine (IsAspherical.isWeakHomotopyEquivalence_iff
    (isEilenbergMacLaneSpaceOne_classifyingSpace (Fin n → C)).isAspherical
    (IsAspherical.pi fun _ ↦ (isEilenbergMacLaneSpaceOne_classifyingSpace C).isAspherical)
    (powerMap_basepoint C n)).mpr ?_
  let e := (FundamentalGroup.piMulEquiv fun _ : Fin n ↦ classifyingSpaceBasepoint C).trans
    (MulEquiv.piCongrRight fun _ ↦ classifyingSpaceFundamentalGroupMulEquiv C)
  have h : ⇑(FundamentalGroup.mapOfEq (powerMap C n) (powerMap_basepoint C n)) =
      e.symm ∘ classifyingSpaceFundamentalGroupMulEquiv (Fin n → C) := by
    funext γ
    rw [Function.comp_apply, MulEquiv.eq_symm_apply]
    funext i
    change classifyingSpaceFundamentalGroupMulEquiv C (FundamentalGroup.piMulEquiv
      (fun _ : Fin n ↦ classifyingSpaceBasepoint C) (FundamentalGroup.mapOfEq (powerMap C n)
        (powerMap_basepoint C n) γ) i) = _
    rw [FundamentalGroup.piMulEquiv_apply, ← FundamentalGroup.mapOfEq_rfl,
      FundamentalGroup.mapOfEq_comp]
    exact (congrArg _ (FundamentalGroup.mapOfEq_congr (ContinuousMap.ext fun _ ↦ rfl) _ _ γ)).trans
      ((Pi.evalMonoidHom (fun _ : Fin n ↦ C) i).classifyingSpaceFundamentalGroupMulEquiv_mapOfEq γ)
  rw [h]
  exact e.symm.bijective.comp (MulEquiv.bijective _)

/-- The map `B(Cⁿ) → (BC)ⁿ` is bijective on cohomology over a field. -/
theorem bijective_powerMap (K : Type) [Field K] (q : ℕ) :
    Function.Bijective (cohomologyMap (K := K) (TopCat.ofHom (powerMap C n)) q) := by
  have hw := isWeakHomotopyEquivalence_powerMap C n
  have hb := (hw.singularCohomologyFieldEquiv K q).bijective
  rwa [show ⇑(hw.singularCohomologyFieldEquiv K q) =
    ⇑(cohomologyMap (K := K) (TopCat.ofHom (powerMap C n)) q) from
      funext fun a ↦ hw.singularCohomologyFieldEquiv_apply K q a] at hb

end TopComb.BorelDimension
