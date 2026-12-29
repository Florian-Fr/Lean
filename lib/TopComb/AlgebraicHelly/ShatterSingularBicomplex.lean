module

public import TopComb.AlgebraicHelly.ShatterDiagramCochains
public import TopComb.AlgebraicHelly.ShatterNatRestrictionCochains
public import TopComb.AlgebraicHelly.ShatterSingularChains

/-!
# Coefficient cochain complexes for the singular-chain diagrams

Instantiates the verified natural-index coefficient-cochain interface on
the singular support and finite subchain diagrams. The vertical
differentials are dual singular boundaries; the horizontal Koszul
differentials are those of the linear-form construction.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology Convexity

namespace TopComb.AlgebraicHelly.SubchainDiagram

universe u v w

variable {ι : Type u} [DecidableEq ι] {K : Type v} [Field K]
variable {C : ℕ → Type w} [∀ q, AddCommGroup (C q)] [∀ q, Module K (C q)]
variable {bd : ∀ q, C (q+1) →ₗ[K] C q}
variable (D : SubchainDiagram (ι := Finset ι) bd)

/-- The dual restriction cochain complex, with the empty support
suppressed. -/
def dualNatCochains (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0) :
    ShatterNatRestrictionCochains.{u,v,max v w} ι K where
  Dnat := D.dualRestrictionDiagram
  dNat := D.dualRestrictionDifferential
  dsqNat := D.dualRestrictionDifferential_sq hdd

variable {D E : SubchainDiagram (ι := Finset ι) bd}

/-- The cochain map of finite stages (or inclusion into the open
source chains) in the contravariant direction. -/
def dualNatCochainsMap (hdd : ∀ q, (bd q).comp (bd (q+1)) = 0)
    (hDE : ∀ S q, D.V S q ≤ E.V S q) :
    ShatterNatRestrictionCochains.Hom (E.dualNatCochains hdd) (D.dualNatCochains hdd) where
  app := dualRestrictionMap hDE
  comm := dualRestrictionMap_differential hDE

end TopComb.AlgebraicHelly.SubchainDiagram

namespace TopComb.AlgebraicHelly

universe u

variable (X : TopCat.{u}) (K : Type u) [Field K]
variable {ι : Type u} [DecidableEq ι] [Fintype ι]

/-- The coefficient cochains on all singular chains supported in
intersections of an arbitrary family. -/
def singularRestrictionCochains (A : ι → Set X) :
    ShatterNatRestrictionCochains.{u,u,u} ι K :=
  (singularIntersectionDiagram X K A).dualNatCochains (singularBoundary_comp X K)

/-- The finite chain approximation has its coefficient cochains in
the same natural-index interface. -/
def finiteRestrictionCochains
    (D : SubchainDiagram (K := K) (C := SingularChainSpace X K)
      (ι := Finset ι) (singularBoundary X K)) :
    ShatterNatRestrictionCochains.{u,u,u} ι K :=
  D.dualNatCochains (singularBoundary_comp X K)

end TopComb.AlgebraicHelly
