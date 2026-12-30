module

public import TopComb.Hedetniemi.Endgame.CanonicalY
public import TopComb.Hedetniemi.Product.Homotopy

/-!
# Counterexamples to the topological Hedetniemi conjecture

There are finite simplicial complexes `L` and `K` with free simplicial involutions such that
`ind L = ind K = 398` and `ind (L × K) = 395`, with the diagonal involution on the product
(`topological_hedetniemi_counterexample`). The index is the mapping index into antipodal spheres.
The first factor is a finite model of the height-399 nullhomotopy family, the second a finite
model of the double mapping cylinder, and the equivariant homotopy between the attaching maps is
`ProductWitness.cylinderFamily 64 34`.
-/

@[expose] public section

noncomputable section
open TopComb TopComb.Hedetniemi AbstractSimplicialComplex
attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

namespace TopComb.Hedetniemi.Endgame

/-- There are finite free \(\mathbb Z/2\)-simplicial complexes of mapping
index 398 whose product has mapping index exactly 395. -/
theorem topological_hedetniemi_counterexample :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      Z2.ind L.Realization = 398 ∧ Z2.ind K.Realization = 398 ∧
      Z2.ind (L.Realization × K.Realization) = 395 :=
  finite_large_counterexample_of_homotopy
    (ProductWitness.cylinderFamily 64 34)
    (ProductWitness.cylinderFamily_zero 64 34)
    (ProductWitness.cylinderFamily_one 64 34)
    (ProductWitness.cylinderFamily_odd 64 34)

end TopComb.Hedetniemi.Endgame
