module

public import TopComb.BorelGeneralGroups.DiscreteComparison
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.PowerRings
public import TopComb.ClassifyingSpaces.CircleActions.CohomologySpheres
public import TopComb.Cohomology.BorelDimension.ConeSphere
public import TopComb.Cohomology.DoubleCover.PullbackKernel
public import TopComb.PolyhedralProducts.DavisJanuszkiewicz
public import TopComb.QuasitoricManifolds.Classes

/-!
# The mod 2 cohomology of the powers of the classifying space of the group of signs

The cohomology ring of `(B{±1})^ι` with coefficients in `𝔽₂` is the polynomial ring on the pullbacks
of the first Stiefel–Whitney class `universalSign` of the universal double cover, for Milnor's model
of the classifying space and every finite index set `ι`. This follows from the computation for the
model `classifyingSpace (Multiplicative (ZMod 2))` by the comparison of the two models.

## References

* T. tom Dieck, *Transformation Groups*, 1987.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti CategoryTheory Module TopComb.PolyhedralProducts

namespace TopComb.QuasitoricManifolds

/-- The first Stiefel–Whitney class of the universal double cover is not zero. -/
theorem universalSign_ne_zero : universalSign ≠ 0 := by
  have : ContractibleSpace (MilnorJoin ℤˣ) :=
    (isUniversalPrincipal_iff.1 (isUniversalPrincipal_milnorJoin (G := ℤˣ))).2
  exact (Height.DoubleCover.eq_w₁_iff_ne_zero_of_contractibleSpace
    isQuotientCoveringMap_universal _).mp rfl

/-- The group of signs is cyclic of order two. -/
def signEquiv : Multiplicative (ZMod 2) ≃* ℤˣ :=
  mulEquivOfPrimeCardEq (p := 2) (by simp) (by simp)

/-- The comparison of the model `classifyingSpace (Multiplicative (ZMod 2))` with Milnor's model of
the classifying space of the group of signs. -/
def signComparison :
    C(classifyingSpace (Multiplicative (ZMod 2)), MilnorJoin.Base ℤˣ) :=
  (JoinBorel.comparisonBase ℤˣ).comp signEquiv.toMonoidHom.classifyingSpaceMap

/-- The comparison map induces isomorphisms in cohomology. -/
theorem bijective_signComparison (n : ℕ) : Function.Bijective
    (cohomologyMap (K := ZMod 2) (TopCat.ofHom signComparison) n) := by
  have h₁ := JoinBorel.isIso_comparisonBase (G := ℤˣ) (ModuleCat.of (ZMod 2) (ZMod 2))
    (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n
  let i : classifyingSpace (Multiplicative (ZMod 2)) ≃ₜ classifyingSpace ℤˣ :=
    { toFun := signEquiv.toMonoidHom.classifyingSpaceMap
      invFun := signEquiv.symm.toMonoidHom.classifyingSpaceMap
      left_inv := fun x => by
        rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
        simp
      right_inv := fun x => by
        rw [← ContinuousMap.comp_apply, ← MonoidHom.classifyingSpaceMap_comp]
        simp }
  let i' : TopCat.of (classifyingSpace (Multiplicative (ZMod 2))) ≅
      TopCat.of (classifyingSpace ℤˣ) := TopCat.isoOfHomeo i
  have h₂ := BorelDimension.bijective_of_iso (k := ZMod 2) i' n
  have h₃ := h₂.comp (ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
    (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.ofHom (JoinBorel.comparisonBase ℤˣ)) n))
  have h : TopCat.ofHom signComparison = i'.hom ≫ TopCat.ofHom (JoinBorel.comparisonBase ℤˣ) :=
    rfl
  change Function.Bijective (ConcreteCategory.hom (TopCat.singularCohomologyMap
    (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (TopCat.ofHom signComparison) n))
  rw [h, TopCat.singularCohomologyMap_comp]
  exact h₃

/-- **The mod 2 cohomology ring of `(B{±1})^ι`** is the polynomial ring on the pullbacks of the
first Stiefel–Whitney class of the universal double cover. -/
theorem exists_signPowerRingEquiv (ι : Type) [Finite ι] :
    ∃ e : MvPolynomial ι (ZMod 2) ≃ₐ[ZMod 2]
        CohomologyRing (ZMod 2) (TopCat.of (ι → MilnorJoin.Base ℤˣ)),
      ∀ i, e (MvPolynomial.X i) = ringPull (ZMod 2)
        (ContinuousMap.eval i : C(ι → MilnorJoin.Base ℤˣ, MilnorJoin.Base ℤˣ))
          (cohomologyOf 1 universalSign) := by
  have := Fintype.ofFinite ι
  have hd (p : ℕ) : finrank (ZMod 2)
      (CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base ℤˣ)) p) = 1 :=
    (LinearEquiv.ofBijective _ (bijective_signComparison p)).finrank_eq.trans
      (CyclicCohomologyRing.finrank_coh 2 p)
  let s₀ := cohomologyMap (K := ZMod 2) (TopCat.ofHom signComparison) 1 universalSign
  have hs₀ : s₀ ≠ 0 := fun h => universalSign_ne_zero
    ((bijective_signComparison 1).1 (h.trans (map_zero _).symm))
  have hs (k : ℕ) : classPow universalSign k ≠ 0 := fun h => by
    refine CyclicCohomologyRing.classPow_ne_zero hs₀ k
      (CircleEuler.injective_cohomologyOf (ZMod 2) _ k ?_)
    have h₁ := congrArg (ringPull (ZMod 2) signComparison)
      (cohomologyOf_classPow universalSign k)
    rw [h, map_zero, map_zero, map_pow] at h₁
    rw [cohomologyOf_classPow, map_zero, h₁]
    exact congrArg (· ^ k) (cohomologyRingMap_of _ _ _).symm
  obtain ⟨e, he⟩ := exists_mvPolynomialEquiv (K := ZMod 2) (by decide) hd universalSign hs
    (Fintype.card ι)
  exact exists_powerRingEquiv_of_equiv (ZMod 2) (Fintype.equivFin ι) _ e fun i =>
    (he i).trans (cohomologyRingMap_of _ _ _).symm

end TopComb.QuasitoricManifolds
