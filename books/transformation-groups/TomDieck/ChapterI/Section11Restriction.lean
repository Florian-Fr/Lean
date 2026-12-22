module

public import TopComb.Algebra.CategoryModules.EIRestrictionFinite
public import TopComb.Algebra.CategoryModules.EIRestrictionKTheory

/-!
# Chapter I, Section 11.C: admissible functors and restriction

T. tom Dieck, *Transformation Groups*, pp. 89–91. We take the freeness condition in (11.38)
on the irreducible arrows themselves. The resulting orbit bases give finite free right modules
over every coefficient ring. We distinguish restriction with a basis of actual arrows from
restriction with an arbitrary linear basis. The latter detects admissibility integrally, and
therefore when required over every commutative coefficient ring. For finite source
automorphism groups, a single arbitrary nontrivial coefficient ring suffices.

For the Whitehead groups we use that target automorphisms act by signed permutations in
the splitting coordinates. The entries of the restriction matrix are specified on all
generators, including their automorphisms.
-/

@[expose] public section

open CategoryTheory Opposite Limits TopComb

universe u

namespace TomDieck

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ]
  {Λ : Type u} [SmallCategory Λ] {F : Γ ⥤ Λ}

variable (R) in
/-- **Definition I.(11.38)** (pp. 89–90). The set-level factorization criterion is equivalent
to a finite basis of arrows for each restricted representable. In particular each irreducible
right module is finitely generated and free. -/
theorem definition_I_11_38 [IsEICategory Γ] (F : Γ ⥤ Λ) :
    (KAdmissible F ↔ ∀ y, HasRestrictionBasis F y) ∧
    (KAdmissible F → ∀ x y,
      IsFinitelyGeneratedCategoryModule (irreducibleModule R F x y) ∧
      IsFreeCategoryModule (irreducibleModule R F x y)) :=
  ⟨kAdmissible_iff_restrictionBasis, fun h x y => h.irreducibleModule_finite_free R x y⟩

/-- **Proposition I.(11.39)(i)** (p. 90), coefficient-independent form. Admissibility is
equivalent to preservation of finitely generated free modules over every coefficient ring. -/
theorem proposition_I_11_39_i [IsEICategory Γ] (F : Γ ⥤ Λ) :
    KAdmissible F ↔ ∀ (S : Type u) [CommRing S], PreservesFiniteFreeRestriction S F :=
  kAdmissible_iff_preservesFiniteFreeRestriction

/-- **Proposition I.(11.39)(i)**, fixed-ring test for arbitrary linear bases when no integer
greater than one is a unit. In particular this applies to integral coefficients. -/
theorem proposition_I_11_39_i_integral [IsEICategory Γ] [Nontrivial R]
    (hR : NoNontrivialUnitNat R) (F : Γ ⥤ Λ) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissible_iff_integral_restriction hR

variable (R) in
/-- **Proposition I.(11.39)(i)**, arbitrary linear bases at a fixed nontrivial ring with
finite source automorphism groups. In an EI-category all endomorphisms are invertible. -/
theorem proposition_I_11_39_i_finite [IsEICategory Γ] [Nontrivial R] (F : Γ ⥤ Λ)
    (hf : ∀ x : Γ, Finite (x ⟶ x)) :
    KAdmissible F ↔ PreservesFiniteFreeRestriction R F :=
  kAdmissible_iff_finite_automorphisms R hf

variable (R) in
/-- **Proposition I.(11.39)(i)**, fixed-ring test with a basis of actual arrows.
The map sends the summand generator indexed by `i` to the arrow `a i`. -/
theorem proposition_I_11_39_i_based [IsEICategory Γ] [Nontrivial R] (F : Γ ⥤ Λ) :
    KAdmissible F ↔ ∀ y : Λ, ∃ (ι : Type u) (v : ι → Γ) (a : ∀ i, F.obj (v i) ⟶ y),
      Finite ι ∧ IsIso (restrictionEvaluation R v F y a) :=
  kAdmissible_iff_evaluation R

variable (R) in
/-- **Proposition I.(11.39)(ii)** (p. 90). The restricted representable is the finite sum
with `index(x,y)` copies of each source representable. The orbit quotient is the indexing
type whose cardinality defines the index. -/
theorem proposition_I_11_39_ii (h : KAdmissible F) (y : Λ) {ι : Type u} (v : ι → Γ)
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z)) :
    Finite (irrIndices F y v) ∧
    Nonempty ((restrictionFunctor R F).obj (freeYoneda R y) ≅
      ∐ (fun i : irrIndices F y v => freeYoneda R (v i.1))) :=
  ⟨h.finite y v hv, ⟨h.restrictionIso R y v hv sv⟩⟩

variable [IsEICategory Γ] [IsEICategory Λ]

variable (R) in
/-- **Display I.(11.42)** (p. 91). Restriction along an admissible functor acts on all
seven K-groups by restriction of the underlying modules and automorphisms. -/
theorem display_I_11_42 (k : EIKKind) (h : KAdmissible F) :
    ∃ f : EIKGroup k R Λ →+ EIKGroup k R Γ,
      ∀ A, f (EIKGroup.cls A) = EIKGroup.cls (A.restrict h) :=
  ⟨EIKGroup.restrictionMap k R h, EIKGroup.restrictionMap_cls h⟩

variable {k : EIKKind}

/-- **Proposition I.(11.43)** (p. 91), individual restriction entry. At `(x,y)` the module
is tensored with the irreducible-arrow bimodule and the automorphism acts on the first
factor. -/
theorem proposition_I_11_43_restriction_entry (h : KAdmissible F) (x : Γ) (y : Λ)
    (A : EIKGenerator k R (PointCat y)) :
    ∃ (B : EIKGenerator k R (PointCat x))
      (e : B.obj ≅ CatTensor.bimodule A.obj (irreducibleBimodule R F x y)),
      EIKGroup.restrictionEntry k R h x y (EIKGroup.cls A) = EIKGroup.cls B ∧
      B.aut.hom ≫ e.hom =
        e.hom ≫ CatTensor.bimoduleMapLeft A.obj (irreducibleBimodule R F x y) A.aut.hom :=
  EIKGroup.restrictionEntry_tensor h x y A

/-- **Proposition I.(11.43)** (p. 91), restriction. Under the splittings the restriction
map is the matrix with the tensor entries of (11.37). -/
theorem proposition_I_11_43_restriction (h : KAdmissible F)
    {ι κ : Type u} [DecidableEq ι] [DecidableEq κ]
    (v : ι → Γ) (w : κ → Λ)
    (hv : ∀ i j, Nonempty (v i ≅ v j) → i = j) (sv : ∀ z : Γ, ∃ i, Nonempty (v i ≅ z))
    (hw : ∀ i j, Nonempty (w i ≅ w j) → i = j) (sw : ∀ z : Λ, ∃ i, Nonempty (w i ≅ z))
    (a : EIKGroup k R Λ) :
    (EIKGroup.extensionEquiv k R v hv sv).symm (EIKGroup.restrictionMap k R h a) =
      EIKGroup.restrictionMatrix k R h v w hv sv ((EIKGroup.extensionEquiv k R w hw sw).symm a) ∧
    ∀ i j b, EIKGroup.restrictionMatrix k R h v w hv sv
        (DirectSum.of (fun l => EIKGroup k R (PointCat (w l))) j b) i =
      EIKGroup.restrictionEntry k R h (v i) (w j) b :=
  ⟨EIKGroup.restrictionMatrix_coordinates h v w hv sv hw sw a,
    EIKGroup.restrictionMatrix_of h v w hv sv⟩

end TomDieck
