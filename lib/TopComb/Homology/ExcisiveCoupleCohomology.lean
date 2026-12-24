module

public import TopComb.Homology.ExcisiveCouple
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic
import TauCeti.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

@[expose] public section

/-!
# The Mayer–Vietoris sequence of an excisive couple in cohomology

For an excisive couple `A`, `B` of subsets of a space `X` (`TopComb.IsExcisiveCouple`) with
projective coefficients `R` of the singular chains, and for every object `M`, the sequence
`⋯ ⟶ Hⁿ(X; M) ⟶ Hⁿ(A; M) ⊞ Hⁿ(B; M) ⟶ Hⁿ(A ∩ B; M) ⟶ Hⁿ⁺¹(X; M) ⟶ ⋯`
of singular cohomology groups is exact. The first map is `(j_A^*, j_B^*)`, the second map is
`i_A^* - i_B^*`, as for open covers (`TopCat.singularCohomologyMayerVietorisToBiprod`,
`TopCat.singularCohomologyMayerVietorisFromBiprod`).

* `TopComb.IsExcisiveCouple.cohomologyδ`: the connecting morphism.
* `TopComb.IsExcisiveCouple.cohomology_exact₁`, `cohomology_exact₂`, `cohomology_exact₃`:
  exactness at `Hᵐ(X)`, at `Hⁿ(A) ⊞ Hⁿ(B)` and at `Hⁿ(A ∩ B)`.
* `TopComb.IsExcisiveCouple.cohomologyδ_naturality`: naturality.

Projectivity of `R` makes the quasi-isomorphism in the definition of an excisive couple a homotopy
equivalence of chain complexes, which `Hom(-, M)` preserves. For modules over a ring `k`, the case
`R = k` is ordinary cohomology with coefficients in a module `M`.

Reference: A. Hatcher, *Algebraic Topology*, Section 3.1.
-/

noncomputable section

open CategoryTheory Limits TopCat Opposite

universe w v u

namespace TopComb

namespace IsExcisiveCouple

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  (k : Type*) [Ring k] [Linear k C] (M : C) {X : TopCat.{w}} {A B : Set X}
  [Projective R] (h : IsExcisiveCouple R A B)

include h in
/-- Restricting cochains to the small simplices of an excisive couple is an isomorphism on
cohomology. -/
theorem isIso_cohomologyMap (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R) (k := k) (M := M)
      (X.smallSingularSubcomplex ![A, B]).ι) n) := by
  have hq : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R) := h
  have h₁ : ∀ (K : SSet.{w}) (n : ℕ), Projective ((K.chainComplex R).X n) := fun K n =>
    SSet.projective_chainComplex_X_of_projective K R n
  have := h₁ (X.smallSingularSubcomplex ![A, B])
  have := h₁ (toSSet.obj X)
  have : QuasiIso (SSet.cochainComplexMap (R := R) (k := k) (M := M)
      (X.smallSingularSubcomplex ![A, B]).ι) :=
    ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R) k M
  infer_instance

/-- The restriction isomorphism from the cohomology of `X` to that of the small simplices of an
excisive couple. -/
def smallCohomologyIso (n : ℕ) :
    X.singularCohomology R k M n ≅
      (((X.smallSingularSubcomplex ![A, B] : SSet).chainComplex R).linearYonedaObj k M).homology
        n :=
  have := h.isIso_cohomologyMap k M n
  asIso (HomologicalComplex.homologyMap (SSet.cochainComplexMap (R := R) (k := k) (M := M)
    (X.smallSingularSubcomplex ![A, B]).ι) n)

@[simp]
theorem smallCohomologyIso_hom (n : ℕ) :
    (h.smallCohomologyIso k M n).hom = HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (X.smallSingularSubcomplex ![A, B]).ι) n := rfl

private theorem smallCohomologyIso_hom_comp_toBiprod (n : ℕ) :
    (h.smallCohomologyIso k M n).hom ≫
        SSet.mayerVietorisCochainToBiprod R k M
          (toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset)
          (toSmallSingularSubcomplex ![A, B]
            ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) n =
      singularCohomologyMayerVietorisToBiprod R k M A B n := by
  rw [smallCohomologyIso_hom]
  apply biprod.hom_ext <;>
    simp [← HomologicalComplex.homologyMap_comp, ← SSet.cochainComplexMap_comp,
      toSmallSingularSubcomplex_ι]

omit [Projective R] in
private theorem cochainFromBiprod_eq (n : ℕ) :
    SSet.mayerVietorisCochainFromBiprod R k M
        (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
        (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) n =
      singularCohomologyMayerVietorisFromBiprod R k M A B n := by
  apply biprod.hom_ext' <;> simp

/-- The **Mayer–Vietoris connecting morphism** `Hⁿ(A ∩ B) ⟶ Hᵐ(X)`, `n + 1 = m`, of an excisive
couple in singular cohomology. -/
def cohomologyδ (n m : ℕ) (hm : n + 1 = m := by lia) :
    (of ↥(A ∩ B)).singularCohomology R k M n ⟶ X.singularCohomology R k M m :=
  SSet.mayerVietorisCochainδ R k M (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm ≫
    (h.smallCohomologyIso k M m).inv

@[reassoc (attr := simp)]
theorem cohomologyδ_toBiprod (n m : ℕ) (hm : n + 1 = m := by lia) :
    h.cohomologyδ k M n m hm ≫ singularCohomologyMayerVietorisToBiprod R k M A B m = 0 := by
  rw [← h.smallCohomologyIso_hom_comp_toBiprod k M, cohomologyδ, Category.assoc,
    Iso.inv_hom_id_assoc, SSet.mayerVietorisCochainδ_toBiprod R k M _ n m hm]

@[reassoc (attr := simp)]
theorem cohomologyFromBiprod_δ (n m : ℕ) (hm : n + 1 = m := by lia) :
    singularCohomologyMayerVietorisFromBiprod R k M A B n ≫ h.cohomologyδ k M n m hm = 0 := by
  rw [← cochainFromBiprod_eq, cohomologyδ,
    SSet.mayerVietorisCochainFromBiprod_δ_assoc R k M _ n m hm, zero_comp]

/-- **Exactness of the Mayer–Vietoris sequence at `Hᵐ(X)`.** -/
theorem cohomology_exact₁ (n m : ℕ) (hm : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (h.cohomologyδ_toBiprod k M n m hm)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (SSet.mayerVietorisCochain_exact₁ R k M
    (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm)
  refine ShortComplex.isoMk (Iso.refl _) (h.smallCohomologyIso k M m).symm (Iso.refl _) ?_ ?_
  · simp [cohomologyδ]
  · dsimp only
    rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id,
      ← h.smallCohomologyIso_hom_comp_toBiprod k M, Iso.inv_hom_id_assoc]

include h in
/-- **Exactness of the Mayer–Vietoris sequence at `Hⁿ(A) ⊞ Hⁿ(B)`.** -/
theorem cohomology_exact₂ (n : ℕ) : (ShortComplex.mk _ _
    (singularCohomologyMayerVietorisToBiprod_fromBiprod R k M A B n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (SSet.mayerVietorisCochain_exact₂ R k M
    (isPushout_toSSet_inter_smallSingularSubcomplex A B) n)
  refine ShortComplex.isoMk (h.smallCohomologyIso k M n).symm (Iso.refl _) (Iso.refl _) ?_ ?_
  · dsimp only
    rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id,
      ← h.smallCohomologyIso_hom_comp_toBiprod k M, Iso.inv_hom_id_assoc]
  · dsimp only
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, cochainFromBiprod_eq]

/-- **Exactness of the Mayer–Vietoris sequence at `Hⁿ(A ∩ B)`.** -/
theorem cohomology_exact₃ (n m : ℕ) (hm : n + 1 = m := by lia) :
    (ShortComplex.mk _ _ (h.cohomologyFromBiprod_δ k M n m hm)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1 (SSet.mayerVietorisCochain_exact₃ R k M
    (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (h.smallCohomologyIso k M m).symm ?_ ?_
  · dsimp only
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id, cochainFromBiprod_eq]
  · simp [cohomologyδ]

include h in
/-- The map `H⁰(X) ⟶ H⁰(A) ⊞ H⁰(B)` at the start of the Mayer–Vietoris sequence of an excisive
couple is a monomorphism. -/
theorem mono_cohomologyToBiprod_zero :
    Mono (singularCohomologyMayerVietorisToBiprod R k M A B 0) := by
  have := SSet.mono_mayerVietorisCochainToBiprod_zero R k M
    (isPushout_toSSet_inter_smallSingularSubcomplex A B)
  rw [← h.smallCohomologyIso_hom_comp_toBiprod k M]
  infer_instance

variable {Y : TopCat.{w}} {A' B' : Set Y} (h' : IsExcisiveCouple R A' B') (f : X ⟶ Y)
  (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')

/-- **Naturality of the Mayer–Vietoris connecting morphism in cohomology.** A map `f : X ⟶ Y` that
carries `A` into `A'` and `B` into `B'` commutes with the connecting morphisms. -/
@[reassoc]
theorem cohomologyδ_naturality (n m : ℕ) (hm : n + 1 = m := by lia) :
    h'.cohomologyδ k M n m hm ≫ TopCat.singularCohomologyMap f m =
      TopCat.singularCohomologyMap (ofHom ⟨(hfA.inter_inter hfB).restrict,
          f.hom.continuous.restrict (hfA.inter_inter hfB)⟩) n ≫ h.cohomologyδ k M n m hm := by
  have hf : ∀ i, Set.MapsTo f (![A, B] i) (![A', B'] (id i)) := by
    simp [Fin.forall_fin_two, hfA, hfB]
  have hsmall : (h'.smallCohomologyIso k M m).inv ≫ TopCat.singularCohomologyMap f m =
      HomologicalComplex.homologyMap
          (SSet.cochainComplexMap (X.smallSingularSubcomplexMap ![A, B] ![A', B'] f id hf)) m ≫
        (h.smallCohomologyIso k M m).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    simp only [smallCohomologyIso_hom, TopCat.singularCohomologyMap,
      TopCat.singularCochainComplexMap, ← HomologicalComplex.homologyMap_comp,
      ← SSet.cochainComplexMap_comp, TopCat.smallSingularSubcomplexMap_ι]
  have hnat := SSet.mayerVietorisCochainδ_naturality R k M
    (toSSet.map (ofHom ⟨(hfA.inter_inter hfB).restrict,
      f.hom.continuous.restrict (hfA.inter_inter hfB)⟩))
    (toSSet.map (ofHom ⟨hfA.restrict, f.hom.continuous.restrict hfA⟩))
    (toSSet.map (ofHom ⟨hfB.restrict, f.hom.continuous.restrict hfB⟩))
    (X.smallSingularSubcomplexMap ![A, B] ![A', B'] f id hf)
    (isPushout_toSSet_inter_smallSingularSubcomplex A B)
    (isPushout_toSSet_inter_smallSingularSubcomplex A' B')
    (by rw [← Functor.map_comp, ← Functor.map_comp, ofHom_inclusion_comp])
    (by rw [← Functor.map_comp, ← Functor.map_comp, ofHom_inclusion_comp])
    (toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfA)
    (toSmallSingularSubcomplex_comp_smallSingularSubcomplexMap _ _ f id hf _ _ hfB) n m hm
  rw [cohomologyδ, cohomologyδ, Category.assoc, hsmall, ← Category.assoc, hnat, Category.assoc]

end IsExcisiveCouple

end TopComb
