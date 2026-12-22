module

public import TopComb.Homology.CrossPrismComparison
public import TopComb.GCW.SuspensionIso

/-!
# The external product in cellular suspension

In the cylinder of a relative complex for a discrete group, multiplying
by the oriented interval class and including into the skeletal pair gives
the cellular map used in tom Dieck II(3.8).
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace TopComb.RelGCWComplex

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {A B : Set X} (K : RelGCWComplex G A B)
  (R : Type) [CommRing R]

/-- The map on cellular chains defined by the shuffle product. -/
def cellularIntervalProduct (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    TauCeti.cellularChainGroup A (ModuleCat.of R R) n ⟶
      TauCeti.cellularChainGroup {p : GCyl X | p.2 ∈ A} (ModuleCat.of R R) (n + 1) :=
  letI := K.toRelCWComplex
  letI := K.cylinder.toRelCWComplex
  TopPair.singularHomologyMap (K.skelIso n).inv (ModuleCat.of R R) n ≫
    PrismProduct.intervalProduct (ModuleCat.of R R) (K.skelQ n) n ≫
      TopPair.singularHomologyMap (K.suspPairMap n) (ModuleCat.of R R) (n + 1)

/-- The cellular interval product is the cellular prism map. -/
theorem cellularIntervalProduct_eq (n : ℕ) :
    K.cellularIntervalProduct R n = K.cellularSuspension R n := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  unfold cellularIntervalProduct cellularSuspension
  rw [PrismProduct.intervalProduct_eq_suspension]

/-- **tom Dieck II(3.8).** Multiplication by the interval class followed by
the inclusion of pairs anticommutes with the cellular differential. -/
theorem cellularIntervalProduct_d (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    K.cellularIntervalProduct R (n + 1) ≫
        TauCeti.cellularDifferential {p : GCyl X | p.2 ∈ A} (ModuleCat.of R R) (n + 1) =
      -(TauCeti.cellularDifferential A (ModuleCat.of R R) n ≫ K.cellularIntervalProduct R n) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  rw [cellularIntervalProduct_eq, cellularIntervalProduct_eq]
  exact K.cellularSuspension_d R n

end TopComb.RelGCWComplex
