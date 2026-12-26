module

public import TopComb.InvolutionSignature.UnionCochains

@[expose] public section

/-!
# Cochains for the connecting homomorphism of the Mayer–Vietoris sequence

Let the open sets `U` and `V` cover `X`, and let `y ∈ Hⁿ(U ∩ V; k)`. There are cochains `a` of `U`
and `b` of `V` and a cocycle `ζ` of `X` that represents `δ y`, such that `δ a = ζ|_U`,
`δ b = ζ|_V`, and such that the restriction of `a` minus the restriction of `b` represents `y`
(`TopComb.InvolutionSignature.exists_represents_mayerVietorisδ`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti Opposite Simplicial
open TopComb.FramedManifolds TopComb.SimplexCochains

namespace TopComb.InvolutionSignature

variable {k : Type} [CommRing k] {n : ℕ}

local notation "𝕜" => ModuleCat.of k k

/-- The elements of a biproduct of complexes in terms of the two components. -/
theorem biprod_desc_apply {R : Type} [Ring R] {K L N : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : K ⟶ N) (g : L ⟶ N) (x : (K ⊞ L).X n) :
    ((biprod.desc f g : K ⊞ L ⟶ N).f n) x =
      f.f n ((biprod.fst : K ⊞ L ⟶ K).f n x) + g.f n ((biprod.snd : K ⊞ L ⟶ L).f n x) := by
  have h : (biprod.desc f g : K ⊞ L ⟶ N) = biprod.fst ≫ f + biprod.snd ≫ g := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  rw [h]
  rfl

theorem biprod_lift_apply {R : Type} [Ring R] {K L N : CochainComplex (ModuleCat.{0} R) ℕ}
    (f : N ⟶ K) (g : N ⟶ L) (x : N.X n) :
    (biprod.fst : K ⊞ L ⟶ K).f n ((biprod.lift f g).f n x) = f.f n x ∧
      (biprod.snd : K ⊞ L ⟶ L).f n ((biprod.lift f g).f n x) = g.f n x :=
  ⟨ConcreteCategory.congr_hom (congrArg (fun h ↦ HomologicalComplex.Hom.f h n)
      (biprod.lift_fst f g)) x,
    ConcreteCategory.congr_hom (congrArg (fun h ↦ HomologicalComplex.Hom.f h n)
      (biprod.lift_snd f g)) x⟩

variable {X : TopCat.{0}} {U V : Set X}

/-- The values of the restriction of a cocycle to the simplices of `U`. -/
theorem values_small {ι : Type} (F : ι → Set X) {S : Set X} {i : ι} (h : S ⊆ F i)
    (z : (X.singularCochainComplex 𝕜 k 𝕜).cycles n) (σ : Sing (TopCat.of S) n) :
    cochainValuesEquiv k 𝕜 _ n ((SSet.cochainComplexMap (R := 𝕜) (k := k) (M := 𝕜)
      (TopCat.toSmallSingularSubcomplex F h)).f n
        ((((X.smallSingularSubcomplex F : SSet).chainComplex 𝕜).linearYonedaObj k 𝕜).iCycles n
          (HomologicalComplex.cyclesMap (SSet.cochainComplexMap (R := 𝕜) (k := k) (M := 𝕜)
            (X.smallSingularSubcomplex F).ι) n z))) σ =
      cochainValuesEquiv k 𝕜 _ n ((X.singularCochainComplex 𝕜 k 𝕜).iCycles n z)
        (push (inclusionOf S) σ) := by
  have h₁ := TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply (k := k) (Y := 𝕜)
    (SSet.chainComplexMap (X.smallSingularSubcomplex F).ι 𝕜) n z
  have h₂ := TopCat.chainComplexMap_f_toSmallSingularSubcomplex_comp (R := 𝕜) (M := 𝕜) F h n
    ((X.singularCochainComplex 𝕜 k 𝕜).iCycles n z)
  refine (congrArg (fun w ↦ cochainValuesEquiv k 𝕜 _ n
    ((SSet.chainComplexMap (TopCat.toSmallSingularSubcomplex F h) 𝕜).f n ≫ w) σ) h₁).trans ?_
  refine (congrArg (fun w ↦ cochainValuesEquiv k 𝕜 _ n w σ) h₂).trans ?_
  exact cochainValuesEquiv_chainComplexMap k 𝕜 _ _ n _ σ

/-- **The connecting homomorphism by cochains.** -/
theorem exists_represents_mayerVietorisδ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (y : (TopCat.of ↥(U ∩ V)).singularCohomology 𝕜 k 𝕜 n) :
    ∃ (ζ : Sing X (n + 1) → k) (a : Sing (TopCat.of U) n → k) (b : Sing (TopCat.of V) n → k),
      Represents (k := k) (M := 𝕜) ζ
        (TopCat.singularCohomologyMayerVietorisδ 𝕜 k 𝕜 hU hV hUV n (n + 1) rfl y) ∧
      (∀ σ, coboundary a σ = ζ (push (inclusionOf U) σ)) ∧
      (∀ σ, coboundary b σ = ζ (push (inclusionOf V) σ)) ∧
      Represents (k := k) (M := 𝕜) (fun σ ↦
        a (push (TopCat.ofHom (ContinuousMap.inclusion inter_subset_left)) σ) -
          b (push (TopCat.ofHom (ContinuousMap.inclusion inter_subset_right)) σ)) y := by
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (n + 1)
    (TopCat.singularCohomologyMayerVietorisδ 𝕜 k 𝕜 hU hV hUV n (n + 1) rfl y)
  have hS := SSet.shortExact_mayerVietorisCochainShortComplex 𝕜 k 𝕜
    (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V)
  have hδ : (hS.δ n (n + 1) rfl).hom y =
      (((X.smallSingularSubcomplex ![U, V] : SSet).chainComplex 𝕜).linearYonedaObj k 𝕜).homologyπ
        (n + 1) (HomologicalComplex.cyclesMap (SSet.cochainComplexMap (R := 𝕜) (k := k) (M := 𝕜)
          (X.smallSingularSubcomplex ![U, V]).ι) (n + 1) z) := by
    have := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMayerVietorisδ_comp_homologyMap 𝕜 k 𝕜 hU hV hUV n (n + 1) rfl) y
    rw [ConcreteCategory.comp_apply, ← hz, HomologicalComplex.moduleCat_homologyMap_homologyπ,
      SSet.mayerVietorisCochainδ_def 𝕜 k 𝕜
      (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) n (n + 1) rfl] at this
    exact this.symm
  obtain ⟨x, α, hd, hg, rfl⟩ := hS.moduleCat_exists_d_eq_of_δ_eq n (n + 1) rfl y _ hδ
  let a := cochainValuesEquiv k 𝕜 _ n (((biprod.fst :
    (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶ _).f
      n) x)
  let b := cochainValuesEquiv k 𝕜 _ n (((biprod.snd :
    (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶ _).f
      n) x)
  refine ⟨_, a, b, ⟨z, hz, rfl⟩, fun σ ↦ ?_, fun σ ↦ ?_, ⟨α, rfl, ?_⟩⟩
  · have h₁ := congrFun (values_d (k := k) (M := 𝕜) (((biprod.fst :
      (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶
        _).f n) x)) σ
    refine h₁.symm.trans ?_
    have h₂ := ConcreteCategory.congr_hom ((biprod.fst :
      (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶
        _).comm n (n + 1)) x
    refine Eq.trans (congrArg (fun w ↦ cochainValuesEquiv k 𝕜 _ (n + 1) w σ) (h₂.trans
      ((congrArg _ hd).trans (biprod_lift_apply _ _ _).1))) ?_
    exact values_small ![U, V] _ z σ
  · have h₁ := congrFun (values_d (k := k) (M := 𝕜) (((biprod.snd :
      (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶
        _).f n) x)) σ
    refine h₁.symm.trans ?_
    have h₂ := ConcreteCategory.congr_hom ((biprod.snd :
      (TopCat.of U).singularCochainComplex 𝕜 k 𝕜 ⊞ (TopCat.of V).singularCochainComplex 𝕜 k 𝕜 ⟶
        _).comm n (n + 1)) x
    refine Eq.trans (congrArg (fun w ↦ cochainValuesEquiv k 𝕜 _ (n + 1) w σ) (h₂.trans
      ((congrArg _ hd).trans (biprod_lift_apply _ _ _).2))) ?_
    exact values_small ![U, V] _ z σ
  · refine (congrArg (cochainValuesEquiv k 𝕜 _ n) (hg.symm.trans
      (biprod_desc_apply _ _ x))).trans (funext fun σ ↦ ?_)
    refine (congrFun (map_add (cochainValuesEquiv k 𝕜 _ n) _ _) σ).trans ?_
    refine (congrArg₂ (· + ·) (cochainValuesEquiv_chainComplexMap k 𝕜 _ _ n _ σ) ?_).trans
      (sub_eq_add_neg _ _).symm
    refine (congrFun (map_neg (cochainValuesEquiv k 𝕜 _ n) _) σ).trans (congrArg Neg.neg ?_)
    exact cochainValuesEquiv_chainComplexMap k 𝕜 _ _ n _ σ

end TopComb.InvolutionSignature
