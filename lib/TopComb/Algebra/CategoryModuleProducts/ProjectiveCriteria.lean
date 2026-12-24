module

public import TopComb.Algebra.CategoryModules.EIKZero
public import Mathlib.CategoryTheory.Abelian.Projective.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Criteria for projective modules over a category

For a commutative ring `R` and a small category `Γ`, as in (11.44), Exercise 2, of Chapter I of
T. tom Dieck, *Transformation Groups* (de Gruyter, 1987):

* `projective_iff_forall_splitting`, `projective_iff_forall_hom_shortExact`: an `RΓ`-module `P` is
  projective if and only if each short exact sequence ending in `P` splits, and if and only if
  `Hom_Γ(P, ?)` preserves short exact sequences;
* `projective_iff_exists_free_summand`: `P` is projective if and only if it is a direct summand of a
  free module;
* `finitelyGenerated_projective_iff`: `P` is finitely generated and projective if and only if it is
  a direct summand of a finitely generated free module;
* `exists_projective_not_exact_hom_to`: a projective `P` for which `Hom_Γ(?, P)` is not exact.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite Limits

universe u

namespace TopComb

section Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- An object `P` is projective if and only if each short exact sequence `0 → M → N → P → 0`
splits, provided that there are enough projectives. -/
theorem projective_iff_forall_splitting [EnoughProjectives C] {P : C} :
    Projective P ↔ ∀ S : ShortComplex C, S.ShortExact → Nonempty (S.X₃ ≅ P) →
      Nonempty S.Splitting := by
  refine ⟨fun h S hS ⟨e⟩ => ?_, fun h => ?_⟩
  · have : Projective S.X₃ := Projective.of_iso e.symm h
    exact ⟨hS.splittingOfProjective⟩
  · let S := ShortComplex.mk (kernel.ι (Projective.π P)) (Projective.π P) (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel _)
        mono_f := inferInstanceAs (Mono (kernel.ι _))
        epi_g := inferInstanceAs (Epi (Projective.π P)) }
    obtain ⟨s⟩ := h S hS ⟨Iso.refl _⟩
    exact (Retract.mk s.s (Projective.π P) s.s_g).projective

/-- An object `P` is projective if and only if `Hom(P, ?)` maps short exact sequences to short exact
sequences. -/
theorem projective_iff_forall_hom_shortExact {P : C} :
    Projective P ↔ ∀ S : ShortComplex C, S.ShortExact →
      (S.map (preadditiveCoyoneda.obj (op P))).ShortExact := by
  refine ⟨fun h S hS => ?_, fun h => ?_⟩
  · have h1 := hS.mono_f
    have h2 := hS.epi_g
    refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
    · refine (ShortComplex.ab_exact_iff _).2 fun x hx => ?_
      exact ⟨hS.exact.lift x hx, hS.exact.lift_f x hx⟩
    · exact (AddCommGrpCat.mono_iff_injective _).2 fun a b hab => (cancel_mono S.f).1 hab
    · exact (AddCommGrpCat.epi_iff_surjective _).2 fun a => h.factors a S.g
  · refine ⟨fun {E X} f e he => ?_⟩
    let S := ShortComplex.mk (kernel.ι e) e (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel _)
        mono_f := inferInstanceAs (Mono (kernel.ι _))
        epi_g := he }
    exact (AddCommGrpCat.epi_iff_surjective _).1 (h S hS).epi_g f

/-- A retract of an object is a direct summand of it. -/
theorem exists_biprod_iso_of_retract {P F : C} (r : Retract P F) :
    ∃ Q : C, Nonempty (P ⊞ Q ≅ F) := by
  let S := ShortComplex.mk (kernel.ι r.r) r.r (kernel.condition _)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel _)
  have : Mono S.f := inferInstanceAs (Mono (kernel.ι _))
  let s := ShortComplex.Splitting.ofExactOfSection S hS r.i r.retract this
  exact ⟨S.X₁, ⟨biprod.braiding _ _ ≪≫ s.isoBinaryBiproduct.symm⟩⟩

end Abelian

variable {R : Type u} [CommRing R] {Γ : Type u} [SmallCategory Γ] {P : Γᵒᵖ ⥤ ModuleCat.{u} R}

/-- There are enough projective modules over a category: each module is a quotient of a free one. -/
instance enoughProjectives_categoryModule : EnoughProjectives (Γᵒᵖ ⥤ ModuleCat.{u} R) where
  presentation M := by
    obtain ⟨ι, F, hF, p, hp⟩ := generatedIn_support M
    have hP : Projective (∐ F) := IsFreeCategoryModule.projective
      ⟨ι, F, fun i => (hF i).imp_right fun ⟨y, _, hy⟩ => ⟨y, trivial, hy⟩, ⟨Iso.refl _⟩⟩
    exact ⟨{ p := ∐ F, f := p, projective := hP, epi := hp }⟩

/-- **Projective modules are the direct summands of free modules.** -/
theorem projective_iff_exists_free_summand :
    Projective P ↔
      ∃ F Q : Γᵒᵖ ⥤ ModuleCat.{u} R, IsFreeCategoryModule F ∧ Nonempty (P ⊞ Q ≅ F) := by
  constructor
  · intro h
    obtain ⟨ι, F, hF, p, hp⟩ := generatedIn_support P
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) p
    obtain ⟨Q, hQ⟩ := exists_biprod_iso_of_retract (Retract.mk s p hs)
    exact ⟨∐ F, Q, ⟨ι, F, fun i => (hF i).imp_right fun ⟨y, _, hy⟩ => ⟨y, trivial, hy⟩,
      ⟨Iso.refl _⟩⟩, hQ⟩
  · rintro ⟨F, Q, hF, ⟨e⟩⟩
    have := hF.projective
    exact (Retract.mk (biprod.inl ≫ e.hom) (e.inv ≫ biprod.fst) (by simp) : Retract P F).projective

/-- **The finitely generated projective modules are the direct summands of finitely generated free
modules.** -/
theorem finitelyGenerated_projective_iff :
    IsFinitelyGeneratedCategoryModule P ∧ Projective P ↔
      ∃ F Q : Γᵒᵖ ⥤ ModuleCat.{u} R, IsFreeCategoryModule F ∧ IsFinitelyGeneratedCategoryModule F ∧
        Nonempty (P ⊞ Q ≅ F) := by
  constructor
  · rintro ⟨⟨ι, F, hι, hF, p, hp⟩, h⟩
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) p
    obtain ⟨Q, hQ⟩ := exists_biprod_iso_of_retract (Retract.mk s p hs)
    exact ⟨∐ F, Q, ⟨ι, F, hF, ⟨Iso.refl _⟩⟩, ⟨ι, F, hι, hF, 𝟙 _, inferInstance⟩, hQ⟩
  · rintro ⟨F, Q, hF, ⟨ι, G, hι, hG, p, hp⟩, ⟨e⟩⟩
    refine ⟨⟨ι, G, hι, hG, p ≫ e.inv ≫ biprod.fst, inferInstance⟩, ?_⟩
    exact projective_iff_exists_free_summand.2 ⟨F, Q, hF, ⟨e⟩⟩

/-- **`Hom_Γ(?, P)` need not be exact for a projective module `P`.** For the category with one
morphism and `R = ℤ`, the module `P = ℤ Hom(?, *)` is projective, and multiplication by `2` on `P`
is a monomorphism along which the identity of `P` does not extend. -/
theorem exists_projective_not_exact_hom_to :
    ∃ (P : (Discrete PUnit.{1})ᵒᵖ ⥤ ModuleCat.{0} ℤ) (f : P ⟶ P), Projective P ∧ Mono f ∧
      ¬ Function.Surjective fun g : P ⟶ P => f ≫ g := by
  let y : Discrete PUnit.{1} := ⟨⟨⟩⟩
  refine ⟨freeYoneda ℤ y, (2 : ℤ) • 𝟙 _, projective_freeYoneda y, ?_, fun h => ?_⟩
  · rw [NatTrans.mono_iff_mono_app]
    intro w
    rw [ModuleCat.mono_iff_injective]
    intro a b hab
    have h2 : (2 : ℤ) • a = (2 : ℤ) • b := hab
    exact smul_right_injective _ (two_ne_zero) h2
  · obtain ⟨g, hg⟩ := h (𝟙 _)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op y)) (Finsupp.single (𝟙 y) 1)
    have h2 : (2 : ℤ) • (g.app (op y) (Finsupp.single (𝟙 y) 1) : (y ⟶ y) →₀ ℤ) =
        Finsupp.single (𝟙 y) 1 := (map_smul (g.app (op y)).hom (2 : ℤ) _).symm.trans h1
    have h3 := DFunLike.congr_fun h2 (𝟙 y)
    rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at h3
    omega

end TopComb
