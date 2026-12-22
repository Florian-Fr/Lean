module

public import TopComb.Cohomology.QuaternionLocalization
public import TopComb.Cohomology.ElementaryRelative

/-!
# Relative localization at the central involution

The inclusion of the central fixed subpair is a local isomorphism on both
entries. The relative localization comparison proves tom Dieck III(4.33).
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology

namespace TopComb.QuaternionAction

variable {G X : Type} [Group G] [Finite G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {k : ℕ} (e : G ≃* QuaternionGroup (2^(k+1))) (A : SubMulAction G X)

/-- The map of Borel pairs induced by the inclusion of the central fixed subpair. -/
abbrev fixedPairIncl :=
  PairLocalization.incl A (fixedSpace e X) (fixedSpace e A)
    (fun x hx => (mem_fixedSpace e X x).mpr (congrArg Subtype.val ((mem_fixedSpace e A x).mp hx)))

/-- Tom Dieck III(4.33). Restriction to the central fixed subpair is a local
isomorphism at powers of the degree-four class. -/
theorem relative_localization [T2Space X] [ParacompactSpace X]
    (u : DegreeFour G) (M : ModuleCat.{0} (ZMod 2))
    (hfin : Cech.Finitistic X) (hA : IsClosed (A : Set X))
    (hx : IsBorelTaut M (fixedSpace e X)) (ha : IsBorelTaut M (fixedSpace e A)) :
    PairLocalization.Relative M (powers u)
      (TopCat.ofHom (borelBaseProj G X)) (fixedPairIncl e A) := by
  have : ParacompactSpace A := hA.isClosedEmbedding_subtypeVal.paracompactSpace
  exact PairLocalization.of_absolute _ _ _ _ (BorelClass.isMultiplicative_powers _)
    (localization e u M hfin hx) (localization e u M (hfin.subtype_of_isClosed hA) ha)

end TopComb.QuaternionAction
