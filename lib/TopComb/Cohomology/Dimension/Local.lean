module

public import TopComb.Cohomology.Configurations
public import TopComb.Covering.Dold
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.GroupCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

@[expose] public section

/-!
# Local cohomological dimension

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/LocalDimension.lean` (general part).
-/

noncomputable section
namespace TopComb.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open Sampling ConnectedCover LocalCoefficientSystem
abbrev Local (X : Type) [TopologicalSpace X] := LocalCoefficientSystem.{0,0,0} ℤ (TopCat.of X)
def CdLE (G : Type) [Group G] (d : ℕ) := ∀ (A : Rep.{0} ℤ G) n,d < n → Subsingleton (groupCohomology A n)
def LocalLE (X : Type) [TopologicalSpace X] (d : ℕ) := ∀ (L : Local X) n,d < n → Subsingleton (L.cohomology n)

instance (q n) : MulAction (Equiv.Perm (Fin n)) (Conf q n) where
  smul s x := ⟨x.val ∘ s.symm,x.2.comp s.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev Unordered (n) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Conf 2 n)

end TopComb.Geometry
