module

public import TopComb.Homology.CrossPrismCellular

/-!
# Chapter II, Section 3. Multiplication by the interval class

T. tom Dieck, *Transformation Groups*, p. 114. The oriented class `z`
is represented by the singular edge of the identity map of the interval.
Its boundary is the top vertex minus the bottom vertex. Multiplication by
`z` via the external shuffle product agrees on homology with the suspension
defined using the prism operator. On cellular chains this identifies the map
in (3.8) with the product followed by inclusion into the skeletal pair.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopComb TopComb.PrismProduct

universe v u

namespace TomDieck

section Pairs

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{0} C] {Y : TopCat.{0}} (S : C) (Q : Set Y)
  [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]

/-- **Display II(3.8), the prism identity** (p. 114). Multiplication by
the oriented class of the interval is prism suspension in every degree. -/
theorem display_II_3_8_prism (p : ℕ) :
    intervalProduct S Q p = RelativeSuspension.suspension Q S p :=
  intervalProduct_eq_suspension S Q p

/-- **Display II(3.8), product isomorphism** (p. 114).
The external product with the class of the identity edge gives an
isomorphism for every pair. -/
theorem display_II_3_8_product_iso (p : ℕ) : IsIso (intervalProduct S Q p) := by
  rw [intervalProduct_eq_suspension]
  exact RelativeSuspension.isIso_suspension Q S p

end Pairs

section Cellular

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {A B : Set X} (K : RelGCWComplex G A B)
  (R : Type) [CommRing R]

/-- **Display II(3.8), cellular identification** (p. 114).
The equivariant suspension isomorphism acts on the underlying cellular
chains by the external product with the interval class and inclusion. -/
theorem display_II_3_8_product (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    (K.cellularSuspensionIso R n).hom.hom.toLinearMap = (K.cellularIntervalProduct R n).hom := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  rw [K.cellularIntervalProduct_eq R n]
  exact K.cellularSuspensionIso_hom R n

/-- **Display II(3.8), product boundary diagram** (p. 114).
The cellular interval product anticommutes with the differentials. -/
theorem display_II_3_8_product_d (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    K.cellularIntervalProduct R (n + 1) ≫
        TauCeti.cellularDifferential {p : GCyl X | p.2 ∈ A} (ModuleCat.of R R) (n + 1) =
      -(TauCeti.cellularDifferential A (ModuleCat.of R R) n ≫ K.cellularIntervalProduct R n) :=
  K.cellularIntervalProduct_d R n

end Cellular

end TomDieck
