module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TopComb.Homology.ExcisiveCouple

/-!
# Comparison of chain complexes along excisive couples

Let `A` and `B` be an excisive couple in a space `X`, and let `F₁`, `F₂`, `F₃` be chain complexes
that form a pushout square with `F₀`, such that `F₀ ⟶ F₁` is a monomorphism. If chain maps from
`F₀`, `F₁`, `F₂` and `F₃` to the singular chains of `A ∩ B`, `A`, `B` and `X` are compatible with
the inclusions, and the first three are quasi-isomorphisms, then so is the fourth
(`TopComb.IsExcisiveCouple.quasiIso_of_isPushout`). This is the five lemma for the two
Mayer–Vietoris sequences.
-/

noncomputable section

open CategoryTheory Limits TopCat

universe w v u

namespace TopComb.IsExcisiveCouple

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {X : TopCat.{w}} {A B : Set X}

/-- **Comparison along an excisive couple.** Chain maps from the corners of a pushout square of
chain complexes to the singular chains of `A ∩ B`, `A`, `B` and `X`, compatible with the inclusions:
if the first three are quasi-isomorphisms and `A`, `B` is an excisive couple, the fourth is a
quasi-isomorphism. -/
public theorem quasiIso_of_isPushout (h : IsExcisiveCouple R A B)
    {F₀ F₁ F₂ F₃ : ChainComplex C ℕ} {a : F₀ ⟶ F₁} {b : F₀ ⟶ F₂} {c : F₁ ⟶ F₃} {d : F₂ ⟶ F₃}
    (sq : IsPushout a b c d) [Mono a]
    {φ₀ : F₀ ⟶ (toSSet.obj (of ↥(A ∩ B))).chainComplex R}
    {φ₁ : F₁ ⟶ (toSSet.obj (of A)).chainComplex R}
    {φ₂ : F₂ ⟶ (toSSet.obj (of B)).chainComplex R} {φ₃ : F₃ ⟶ (toSSet.obj X).chainComplex R}
    (ha : a ≫ φ₁ = φ₀ ≫ SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B))))) R)
    (hb : b ≫ φ₂ = φ₀ ≫ SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) R)
    (hc : c ≫ φ₃ = φ₁ ≫ SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) R)
    (hd : d ≫ φ₃ = φ₂ ≫ SSet.chainComplexMap (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) R)
    (h₀ : QuasiIso φ₀) (h₁ : QuasiIso φ₁) (h₂ : QuasiIso φ₂) : QuasiIso φ₃ := by
  have sq' := (isPushout_toSSet_inter_smallSingularSubcomplex A B).map
    ((SSet.chainComplexFunctor C).obj R)
  have : Mono (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := A)
    (t := B))))) := inferInstance
  have hS' := SSet.shortExact_mayerVietorisShortComplex R
    (isPushout_toSSet_inter_smallSingularSubcomplex A B)
  have hS : sq.shortComplex.ShortExact :=
    { exact := sq.exact_shortComplex
      mono_f := by
        change Mono (biprod.lift a (-b))
        exact mono_of_mono_fac (biprod.lift_fst a (-b))
      epi_g := sq.epi_shortComplex_g }
  -- the map to the small simplices
  let ρ : F₃ ⟶ (X.smallSingularSubcomplex ![A, B] : SSet).chainComplex R :=
    sq.desc (φ₁ ≫ SSet.chainComplexMap
        (toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset) R)
      (φ₂ ≫ SSet.chainComplexMap (toSmallSingularSubcomplex ![A, B]
        ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) R) (by
        rw [← Category.assoc, ← Category.assoc, ha, hb, Category.assoc, Category.assoc]
        exact congrArg (φ₀ ≫ ·) sq'.w)
  have hρ₁ : c ≫ ρ = _ := sq.inl_desc _ _ _
  have hρ₂ : d ≫ ρ = _ := sq.inr_desc _ _ _
  have hρ : ρ ≫ SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R = φ₃ := by
    refine sq.hom_ext ?_ ?_
    · rw [← Category.assoc, hρ₁, Category.assoc, hc]
      refine congrArg (φ₁ ≫ ·) ((Functor.map_comp _ _ _).symm.trans ?_)
      rw [toSmallSingularSubcomplex_ι]
    · rw [← Category.assoc, hρ₂, Category.assoc, hd]
      refine congrArg (φ₂ ≫ ·) ((Functor.map_comp _ _ _).symm.trans ?_)
      rw [toSmallSingularSubcomplex_ι]
  let τ : sq.shortComplex ⟶ sq'.shortComplex :=
    { τ₁ := φ₀
      τ₂ := biprod.map φ₁ φ₂
      τ₃ := ρ
      comm₁₂ := by
        change φ₀ ≫ biprod.lift _ (-_) = biprod.lift a (-b) ≫ biprod.map φ₁ φ₂
        apply biprod.hom_ext
        · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
          exact ha.symm
        · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
            Preadditive.comp_neg, Preadditive.neg_comp]
          exact congrArg Neg.neg hb.symm
      comm₂₃ := by
        change biprod.map φ₁ φ₂ ≫ biprod.desc _ _ = biprod.desc c d ≫ ρ
        apply biprod.hom_ext'
        · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
          exact hρ₁.symm
        · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
          exact hρ₂.symm }
  have h₁₂ : QuasiIso (biprod.map φ₁ φ₂) := HomologicalComplex.quasiIso_biprod_map _ _
  have h₃ : QuasiIso ρ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ τ hS hS' h₀ h₁₂
  have h₄ : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R) := h
  rw [← hρ]
  infer_instance

end TopComb.IsExcisiveCouple
