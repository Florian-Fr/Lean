module

public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Excisive

@[expose] public section

/-!
# The Mayer–Vietoris sequence of an excisive couple

Two subsets `A` and `B` of a space `X` form an *excisive couple* for the coefficients `R`
(`TopComb.IsExcisiveCouple R A B`) if the singular simplices of `X` with image in `A` or in `B`
carry the singular homology of `X`: the inclusion of these small simplices induces a
quasi-isomorphism of singular chain complexes. Two open sets that cover `X` are an excisive couple,
and so are two subcomplexes of a CW complex with union `X` (`CW/SubcomplexCover.lean`).

For an excisive couple the Mayer–Vietoris sequence
`⋯ ⟶ Hₙ(A ∩ B) ⟶ Hₙ(A) ⊞ Hₙ(B) ⟶ Hₙ(X) ⟶ Hₙ₋₁(A ∩ B) ⟶ ⋯`
is exact, and its connecting morphism is natural in all maps of couples. The maps and signs are
those of the sequence of an open cover (`TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic`):
the first map is `(i_A, -i_B)` and the second is `j_A + j_B`.

* `TopComb.IsExcisiveCouple.of_nhds`: a couple `A ⊆ U`, `B ⊆ V` with `U`, `V` open, `U ∪ V = X`,
  is excisive if the inclusions of `A`, `B` and `A ∩ B` in `U`, `V` and `U ∩ V` are
  quasi-isomorphisms on singular chains.
* `TopComb.IsExcisiveCouple.δ`: the connecting morphism.
* `TopComb.IsExcisiveCouple.exact₁`, `exact₂`, `exact₃`: exactness at `Hₘ(A ∩ B)`, at
  `Hₙ(A) ⊞ Hₙ(B)` and at `Hₙ(X)`.
* `TopComb.IsExcisiveCouple.δ_naturality`: naturality of the connecting morphism.

Reference: A. Hatcher, *Algebraic Topology*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits TopCat

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X : TopCat.{w}}

/-- Two subsets `A` and `B` of a space `X` form an **excisive couple** for the coefficients `R` if
the inclusion of the singular simplices of `X` with image in `A` or in `B` into all singular
simplices is a quasi-isomorphism on chains with coefficients in `R`. -/
def IsExcisiveCouple (A B : Set X) : Prop :=
  QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R)

namespace IsExcisiveCouple

variable {A B : Set X}

/-- A couple with good open neighbourhoods is excisive: `A ⊆ U` and `B ⊆ V` for open sets with
`U ∪ V = X`, and the inclusions `A ⊆ U`, `B ⊆ V` and `A ∩ B ⊆ U ∩ V` are quasi-isomorphisms on
singular chains. -/
theorem of_nhds {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hAU : A ⊆ U) (hBV : B ⊆ V)
    (hA : QuasiIso (SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.inclusion hAU))) R))
    (hB : QuasiIso (SSet.chainComplexMap
      (toSSet.map (ofHom (ContinuousMap.inclusion hBV))) R))
    (hAB : QuasiIso (SSet.chainComplexMap (toSSet.map
      (ofHom (ContinuousMap.inclusion (Set.inter_subset_inter hAU hBV)))) R)) :
    IsExcisiveCouple R A B :=
  TauCeti.quasiIso_chainComplexMap_smallSingularSubcomplex_ι_of_nhds R hU hV hUV hAU hBV hA hB hAB

variable {R} (h : IsExcisiveCouple R A B)

include h in
/-- The inclusion of the small simplices of an excisive couple is an isomorphism on homology. -/
theorem isIso_homologyMap (n : ℕ) :
    IsIso (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n) := by
  have : QuasiIso (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R) := h
  exact inferInstanceAs (IsIso (HomologicalComplex.homologyMap
    (SSet.chainComplexMap (X.smallSingularSubcomplex ![A, B]).ι R) n))

/-- The isomorphism from the homology of the small simplices of an excisive couple to the singular
homology of the space. -/
def smallIso (n : ℕ) :
    (X.smallSingularSubcomplex ![A, B] : SSet).homology R n ≅ (toSSet.obj X).homology R n :=
  have := h.isIso_homologyMap n
  asIso (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n)

@[simp]
theorem smallIso_hom (n : ℕ) :
    (h.smallIso n).hom = SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n := rfl

/-- The **Mayer–Vietoris connecting morphism** `Hₙ(X) ⟶ Hₘ(A ∩ B)`, `m + 1 = n`, of an excisive
couple. -/
def δ (n m : ℕ) (hm : m + 1 = n := by lia) :
    (toSSet.obj X).homology R n ⟶ (toSSet.obj (of ↥(A ∩ B))).homology R m :=
  (h.smallIso n).inv ≫
    SSet.mayerVietorisδ R (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm

@[reassoc (attr := simp)]
theorem homologyMap_ι_comp_δ (n m : ℕ) (hm : m + 1 = n := by lia) :
    SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫ h.δ n m hm =
      SSet.mayerVietorisδ R (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm := by
  rw [δ, ← smallIso_hom h, Iso.hom_inv_id_assoc]

variable (R A B) in
/-- The first map `x ↦ (i_A x, -i_B x)` of the Mayer–Vietoris sequence. -/
abbrev toBiprod (n : ℕ) :
    (toSSet.obj (of ↥(A ∩ B))).homology R n ⟶
      (toSSet.obj (of A)).homology R n ⊞ (toSSet.obj (of B)).homology R n :=
  SSet.mayerVietorisToBiprod R
    (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
    (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A))))) n

variable (R A B) in
/-- The second map `(x, y) ↦ j_A x + j_B y` of the Mayer–Vietoris sequence. -/
abbrev fromBiprod (n : ℕ) :
    (toSSet.obj (of A)).homology R n ⊞ (toSSet.obj (of B)).homology R n ⟶
      (toSSet.obj X).homology R n :=
  SSet.mayerVietorisFromBiprod R (toSSet.map (ofHom (ContinuousMap.subtypeVal A)))
    (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) n

private theorem fromBiprod_comp_homologyMap_ι (n : ℕ) :
    SSet.mayerVietorisFromBiprod R
        (toSmallSingularSubcomplex ![A, B] (Matrix.cons_val_zero A ![B]).superset)
        (toSmallSingularSubcomplex ![A, B]
          ((Matrix.cons_val_one A ![B]).trans (Matrix.cons_val_zero B ![])).superset) n ≫
      SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n = fromBiprod R A B n := by
  ext <;> simp [← SSet.homologyMap_comp]

@[reassoc (attr := simp)]
theorem δ_toBiprod (n m : ℕ) (hm : m + 1 = n := by lia) :
    h.δ n m hm ≫ toBiprod R A B m = 0 := by
  simp [δ]

@[reassoc (attr := simp)]
theorem fromBiprod_δ (n m : ℕ) (hm : m + 1 = n := by lia) :
    fromBiprod R A B n ≫ h.δ n m hm = 0 := by
  rw [← fromBiprod_comp_homologyMap_ι, Category.assoc, h.homologyMap_ι_comp_δ n m hm,
    SSet.mayerVietorisFromBiprod_δ R _ n m hm]

variable (R A B) in
@[reassoc (attr := simp)]
theorem toBiprod_fromBiprod (n : ℕ) : toBiprod R A B n ≫ fromBiprod R A B n = 0 :=
  SSet.mayerVietorisToBiprod_fromBiprod R ((commSq_ofHom_inter A B).map toSSet) n

/-- **Exactness of the Mayer–Vietoris sequence at `Hₘ(A ∩ B)`.** -/
theorem exact₁ (n m : ℕ) (hm : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (h.δ_toBiprod n m hm)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₁ R (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm)
  refine ShortComplex.isoMk (h.smallIso n) (Iso.refl _) (Iso.refl _) ?_
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
  dsimp only
  rw [Iso.refl_hom, Category.comp_id, smallIso_hom, h.homologyMap_ι_comp_δ n m hm]

include h in
/-- **Exactness of the Mayer–Vietoris sequence at `Hₙ(A) ⊞ Hₙ(B)`.** -/
theorem exact₂ (n : ℕ) : (ShortComplex.mk _ _ (toBiprod_fromBiprod R A B n)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₂ R (isPushout_toSSet_inter_smallSingularSubcomplex A B) n)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (h.smallIso n)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]) ?_
  dsimp only
  rw [smallIso_hom, Iso.refl_hom, Category.id_comp, fromBiprod_comp_homologyMap_ι]

/-- **Exactness of the Mayer–Vietoris sequence at `Hₙ(X)`.** -/
theorem exact₃ (n m : ℕ) (hm : m + 1 = n := by lia) :
    (ShortComplex.mk _ _ (h.fromBiprod_δ n m hm)).Exact := by
  refine (ShortComplex.exact_iff_of_iso ?_).1
    (SSet.mayerVietoris_exact₃ R (isPushout_toSSet_inter_smallSingularSubcomplex A B) n m hm)
  refine ShortComplex.isoMk (Iso.refl _) (h.smallIso n) (Iso.refl _) ?_ ?_
  · dsimp only
    rw [smallIso_hom, Iso.refl_hom, Category.id_comp, fromBiprod_comp_homologyMap_ι]
  · dsimp only
    rw [Iso.refl_hom, Category.comp_id, smallIso_hom, h.homologyMap_ι_comp_δ n m hm]

include h in
/-- The map `H₀(A) ⊞ H₀(B) ⟶ H₀(X)` at the end of the Mayer–Vietoris sequence of an excisive
couple is an epimorphism. -/
theorem epi_fromBiprod_zero : Epi (fromBiprod R A B 0) := by
  have := h.isIso_homologyMap 0
  have := SSet.epi_mayerVietorisFromBiprod_zero R
    (isPushout_toSSet_inter_smallSingularSubcomplex A B)
  rw [← fromBiprod_comp_homologyMap_ι]
  exact epi_comp _ _

variable {Y : TopCat.{w}} {A' B' : Set Y} (h' : IsExcisiveCouple R A' B') (f : X ⟶ Y)
  (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')

/-- **Naturality of the Mayer–Vietoris connecting morphism.** A map `f : X ⟶ Y` that carries `A`
into `A'` and `B` into `B'` commutes with the connecting morphisms of the two excisive couples,
where `A ∩ B ⟶ A' ∩ B'` is the restriction of `f`. -/
@[reassoc]
theorem δ_naturality (n m : ℕ) (hm : m + 1 = n := by lia) :
    h.δ n m hm ≫ SSet.homologyMap (toSSet.map (ofHom ⟨(hfA.inter_inter hfB).restrict,
        f.hom.continuous.restrict (hfA.inter_inter hfB)⟩)) R m =
      SSet.homologyMap (toSSet.map f) R n ≫ h'.δ n m hm := by
  have hf : ∀ i, Set.MapsTo f (![A, B] i) (![A', B'] (id i)) := by
    simp [Fin.forall_fin_two, hfA, hfB]
  have hsmall : SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n ≫
        SSet.homologyMap (toSSet.map f) R n =
      SSet.homologyMap (X.smallSingularSubcomplexMap ![A, B] ![A', B'] f id hf) R n ≫
        SSet.homologyMap (Y.smallSingularSubcomplex ![A', B']).ι R n := by
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, smallSingularSubcomplexMap_ι]
  have hnat := SSet.mayerVietorisδ_naturality R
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
  have := h.isIso_homologyMap n
  rw [← cancel_epi (SSet.homologyMap (X.smallSingularSubcomplex ![A, B]).ι R n),
    h.homologyMap_ι_comp_δ_assoc n m hm, hnat, reassoc_of% hsmall, h'.homologyMap_ι_comp_δ n m hm]

/-- The first map of the Mayer–Vietoris sequence is natural in maps of couples. -/
@[reassoc]
theorem toBiprod_naturality (n : ℕ) :
    toBiprod R A B n ≫ biprod.map
        (SSet.homologyMap (toSSet.map (ofHom ⟨hfA.restrict,
          f.hom.continuous.restrict hfA⟩)) R n)
        (SSet.homologyMap (toSSet.map (ofHom ⟨hfB.restrict,
          f.hom.continuous.restrict hfB⟩)) R n) =
      SSet.homologyMap (toSSet.map (ofHom ⟨(hfA.inter_inter hfB).restrict,
        f.hom.continuous.restrict (hfA.inter_inter hfB)⟩)) R n ≫ toBiprod R A' B' n := by
  ext <;> simp [← SSet.homologyMap_comp, ← Functor.map_comp] <;> rfl

/-- The second map of the Mayer–Vietoris sequence is natural in maps of couples. -/
@[reassoc]
theorem fromBiprod_naturality (n : ℕ) :
    fromBiprod R A B n ≫ SSet.homologyMap (toSSet.map f) R n =
      biprod.map
        (SSet.homologyMap (toSSet.map (ofHom ⟨hfA.restrict,
          f.hom.continuous.restrict hfA⟩)) R n)
        (SSet.homologyMap (toSSet.map (ofHom ⟨hfB.restrict,
          f.hom.continuous.restrict hfB⟩)) R n) ≫ fromBiprod R A' B' n := by
  ext <;> simp [← SSet.homologyMap_comp, ← Functor.map_comp] <;> rfl

end IsExcisiveCouple

end TopComb
