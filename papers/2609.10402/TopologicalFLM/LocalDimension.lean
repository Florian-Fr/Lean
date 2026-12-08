module

public import TopologicalFLM.Configurations
public import TopologicalFLM.UniformCover
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.GroupCohomology
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

@[expose] public section
noncomputable section
namespace TopologicalFLM.Geometry

open CategoryTheory TauCeti Topology Postnikov ContinuousMap
variable {V X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype V] (K : AbstractSimplicialComplex V)

open Sampling ConnectedCover LocalCoefficientSystem
abbrev Local (X : Type) [TopologicalSpace X] := LocalCoefficientSystem.{0,0,0} ℤ (TopCat.of X)
def CdLE (G : Type) [Group G] (d : ℕ) := ∀ (A : Rep.{0} ℤ G) n,d < n → Subsingleton (groupCohomology A n)
def LocalLE (X : Type) [TopologicalSpace X] (d : ℕ) := ∀ (L : Local X) n,d < n → Subsingleton (L.cohomology n)

theorem domination (e : HomotopyEquiv K.Realization X) (ht : Truncated.IsType X 1) :
    ∃ (Z : FiniteModel.{0} (Postnikov.dimension 1 (Fintype.card V))) (f : C(X,Z.set)) (g : C(Z.set,X)),
      (g.comp f).Homotopic (ContinuousMap.id X) := by
  have h : ∃ (Z : FiniteModel.{0} (Postnikov.dimension 1 (Fintype.card V))) (j : C(K.Realization,Z.set)),Universal.{0} 1 j := by
    by_cases h : 2 ≤ Fintype.card V
    · obtain ⟨Z,j,_,hj⟩ := universal_factor K 1 h;exact ⟨Z,j,hj⟩
    have he : Postnikov.dimension 1 (Fintype.card V) = 0 := by
      rcases (show Fintype.card V=0 ∨ Fintype.card V=1 by omega) with eq|eq <;> simp [Postnikov.dimension,eq]
    rw [he];exact few K (by omega)
  obtain ⟨Z,j,hj⟩ := h
  obtain ⟨g,hg⟩ := hj X _ ht e.toFun
  exact ⟨Z,j.comp e.invFun,g,(hg.comp (Homotopic.refl _)).trans e.right_inv⟩

instance (q n) : MulAction (Equiv.Perm (Fin n)) (Conf q n) where
  smul s x := ⟨x.val ∘ s.symm,x.2.comp s.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev Unordered (n) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Conf 2 n)

end TopologicalFLM.Geometry
