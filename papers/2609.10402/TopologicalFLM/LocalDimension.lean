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

/-- Classical homotopy invariance, cellular vanishing, and Brown's
identification of group cohomology with cohomology of a K(G,1). -/
structure LocalInput : Prop where
  homotopy : ∀ (X : Type) [TopologicalSpace X] (f : C(X,X)),f.Homotopic (ContinuousMap.id X) →
    ∀ (L : Local X) n,Function.Injective (cohomologyPullback (TopCat.ofHom f) L n)
  cellular : ∀ d (Z : FiniteModel.{0} d),LocalLE Z.set d
  brown : ∀ (X : Type) [TopologicalSpace X] [CWType X] [PathConnectedSpace X],Truncated.IsType X 1 →
    ∀ (x : X) d,LocalLE X d → CdLE (FundamentalGroup X x) d

theorem local_injective (t : LocalInput) (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (L : Local X) (n : ℕ) :
    Function.Injective (cohomologyPullback (TopCat.ofHom g) L n) := by
  let a := TopCat.ofHom f
  let b := TopCat.ofHom g
  let e := (pullbackCompIso a.hom b.hom).app L
  have he : Function.Injective (cohomologyCoefficientMap e.hom n) := by
    intro x y eq
    have hh := congrArg (cohomologyCoefficientMap e.inv n) eq
    simpa [←ConcreteCategory.comp_apply,←cohomologyCoefficientMap_comp] using hh
  intro x y eq
  apply t.homotopy X (g.comp f) h L n
  apply he
  have hm := cohomologyPullback_comp a b L n
  change (cohomologyPullback (a ≫ b) L n ≫ cohomologyCoefficientMap e.hom n) x =
    (cohomologyPullback (a ≫ b) L n ≫ cohomologyCoefficientMap e.hom n) y
  change cohomologyPullback (a ≫ b) L n ≫ cohomologyCoefficientMap e.hom n = _ at hm
  rw [hm]
  exact congrArg (cohomologyPullback a ((pullback b.hom).obj L) n) eq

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

theorem local_dimension (t : LocalInput) (e : HomotopyEquiv K.Realization X) (ht : Truncated.IsType X 1) :
    LocalLE X (Postnikov.dimension 1 (Fintype.card V)) := by
  obtain ⟨Z,f,g,h⟩ := domination K e ht
  intro L n hn
  have := t.cellular _ Z ((pullback g).obj L) n hn
  exact (local_injective t f g h L n).subsingleton

theorem cohomological_dimension (t : LocalInput) (e : HomotopyEquiv K.Realization X)
    [PathConnectedSpace X] (ht : Truncated.IsType X 1) (x : X) :
    CdLE (FundamentalGroup X x) (Postnikov.dimension 1 (Fintype.card V)) := by
  have := cw K
  have := e.symm.cwType
  exact t.brown X ht x _ (local_dimension K t e ht)

instance (q n) : MulAction (Equiv.Perm (Fin n)) (Conf q n) where
  smul s x := ⟨x.val ∘ s.symm,x.2.comp s.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
abbrev Unordered (n) := MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Conf 2 n)
/-- Fadell–Neuwirth and the braid-group dimension result [28,50].
The geometric braid group is the fundamental group of Unordered n. -/
structure BraidInput : Prop where
  conn : ∀ n,2 ≤ n → PathConnectedSpace (Unordered n)
  asph : ∀ n,2 ≤ n → Truncated.IsType (Unordered n) 1
  lower : ∀ n,2 ≤ n → ∀ x : Unordered n,∀ d,CdLE (FundamentalGroup (Unordered n) x) d → n-1 ≤ d

theorem unordered (t : LocalInput) (b : BraidInput) (n) (hn : 2 ≤ n)
    (e : HomotopyEquiv K.Realization (Unordered n)) : Estimates 1 (n-1) (Fintype.card V) := by
  have := b.conn n hn
  let x := Classical.arbitrary (Unordered n)
  have h := b.lower n hn x _ (cohomological_dimension K t e (b.asph n hn) x)
  have hv : 2 ≤ Fintype.card V := by
    by_contra! hh
    rcases (show Fintype.card V=0 ∨ Fintype.card V=1 by omega) with eq|eq <;> simp [Postnikov.dimension,eq] at h <;> omega
  exact estimates hv h
end TopologicalFLM.Geometry
