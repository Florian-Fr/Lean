module

public import TopComb.Cohomology.RelativeChainRestriction
public import TauCeti.AlgebraicTopology.Singular.Excision

@[expose] public section

/-! # Restricting relative singular chains to a subspace -/

noncomputable section

open CategoryTheory Limits Simplicial Topology

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

/-- A morphism of simplicial pairs with monomorphic ambient map and whose
subspace is the full preimage of the target subspace is split injective on
relative chains in each degree. -/
theorem isSplitMono_chainComplexMap_of_reflects_subspace
    {P Q : SSetPair.{w}} (f : P ⟶ Q) [Mono f.right]
    (hf : ∀ (j : SimplexCategoryᵒᵖ) (x : P.right.obj j),
      f.right.app j x ∈ Set.range (Q.hom.app j) → x ∈ Set.range (P.hom.app j))
    (R : C) (n : ℕ) : IsSplitMono ((SSetPair.chainComplexMap f R).f n) := by
  let A := SSet.Subcomplex.range f.right
  have hA : SSet.Subcomplex.range f.left ≤ A.preimage Q.hom := by
    rintro j _ ⟨x, rfl⟩
    exact ⟨P.hom.app j x, (ConcreteCategory.congr_hom (NatTrans.congr_app f.w j) x).symm⟩
  let g : P ⟶ Q.restrict A := SSetPair.homMk
    (SSet.Subcomplex.lift f.left hA)
    (SSet.Subcomplex.toRange f.right)
    (by
      ext j x
      apply Subtype.ext
      change Q.hom.app j (f.left.app j x) = f.right.app j (P.hom.app j x)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app f.w j) x)
  have hg : g ≫ Q.restrictι A = f := by
    apply MorphismProperty.Arrow.Hom.ext
    · rw [MorphismProperty.Comma.comp_left, SSetPair.restrictι_left]
      exact SSet.Subcomplex.lift_ι f.left hA
    · rw [MorphismProperty.Comma.comp_right, SSetPair.restrictι_right]
      exact SSet.Subcomplex.toRange_ι _
  have hright : IsIso g.right := inferInstanceAs (IsIso (SSet.Subcomplex.toRange f.right))
  have hmono : Mono f.left := by
    have : Mono (f.left ≫ Q.hom) := f.w.symm ▸ inferInstanceAs (Mono (P.hom ≫ f.right))
    exact mono_of_mono f.left Q.hom
  have hleft : IsIso g.left := by
    have (j : SimplexCategoryᵒᵖ) : IsIso (g.left.app j) := by
      apply (isIso_iff_bijective _).2
      constructor
      · intro x y hxy
        exact injective_of_mono (f.left.app j) (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨x, hx⟩ := y.property
        obtain ⟨z, hz⟩ := hf j x ⟨y.val, hx.symm⟩
        refine ⟨z, Subtype.ext (injective_of_mono (Q.hom.app j) ?_)⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app f.w j) z).trans
          ((congrArg (f.right.app j) hz).trans hx)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso (SSetPair.forget.map g) := by
    have : IsIso (SSetPair.forget.map g).left := hleft
    have : IsIso (SSetPair.forget.map g).right := hright
    exact Arrow.isIso_of_isIso_left_of_isIso_right _
  have : IsIso g := isIso_of_reflects_iso g SSetPair.forget
  have : IsIso ((SSetPair.chainComplexMap g R).f n) := by
    have : IsIso (SSetPair.chainComplexMap g R) := Functor.map_isIso _ _
    exact Functor.map_isIso (HomologicalComplex.eval _ _ n) (SSetPair.chainComplexMap g R)
  have := isSplitMono_chainComplexMap_restrictι_f Q A R n
  rw [← hg]
  change IsSplitMono ((((SSetPair.chainComplexFunctor C).obj R).map (g ≫ Q.restrictι A)).f n)
  rw [Functor.map_comp, HomologicalComplex.comp_f]
  infer_instance

/-- Excision to a subspace induces a split monomorphism in each degree of
relative singular chains, even before assuming an open cover for excision
on homology. -/
theorem isSplitMono_singularChainComplexMap_excisionMap_f {X : TopCat.{w}} (A B : Set X)
    (R : C) (n : ℕ) : IsSplitMono ((TopPair.singularChainComplexMap (TopPair.excisionMap A B) R).f n) := by
  let f := TopPair.excisionMap A B
  have hf : Mono (TopPair.Hom.fst f) :=
    (TopCat.mono_iff_injective _).2 (TopPair.isEmbedding_fst_excisionMap A B).injective
  have hmono : Mono (TopPair.toSSetPair.map f).right := by
    rw [TopPair.toSSetPair_map_right]
    exact Functor.map_mono TopCat.toSSet (TopPair.Hom.fst f)
  apply isSplitMono_chainComplexMap_of_reflects_subspace (TopPair.toSSetPair.map f) _ R n
  intro j x hx
  have hx' := ((TopPair.ofSubset B).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ _).1 hx
  change Set.range (X.toSSetObjEquiv j ((TopCat.toSSet.map (TopPair.Hom.fst f)).app j x)) ⊆
    Set.range (TopPair.ofSubset B).map at hx'
  apply ((TopPair.interPair A B).isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ _).2
  rintro _ ⟨t, rfl⟩
  apply TopPair.mem_range_map_of_fst_excisionMap_mem A B
  apply hx'
  exact ⟨t, DFunLike.congr_fun (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (TopPair.Hom.fst f) x) t⟩

end TopComb
