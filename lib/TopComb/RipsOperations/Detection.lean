module

public import TopComb.RipsOperations.OpenStars
public import TopComb.OperationStability.Operation
public import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.Basic

/-!
# Detection of classes by two open stars

Mayer–Vietoris gives joint injectivity of the restrictions when the intersection
contracts. In a complex satisfying the mixed-face condition, two maps that fix the
respective full subcomplexes therefore detect every singular cohomology class.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AbstractSimplicialComplex
open TopComb.OperationStability
open scoped Classical ContinuousMap

universe u

namespace TopComb.RipsOperations

variable (k : Type u) [Field k] {W : TopCat.{u}} {U V : Set W}

theorem mono_cover (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ)
    (a : ↥(U ∩ V)) (hc : (ContinuousMap.id ↥(U ∩ V)).Homotopic (ContinuousMap.const _ a))
    (n : ℕ) :
    Mono (TopCat.singularCohomologyMayerVietorisToBiprod
      (ModuleCat.of k k) k (ModuleCat.of k k) U V n) := by
  let R := ModuleCat.of k k
  cases n with
  | zero => exact TopCat.mono_singularCohomologyMayerVietorisToBiprod_zero R k R hu hv h
  | succ n =>
    apply (TopCat.singularCohomologyMayerVietoris_exact₁ R k R hu hv h n (n + 1)).mono_g
    let d := TopCat.singularCohomologyMayerVietorisδ R k R hu hv h n (n + 1)
    let i : TopCat.of ↥(U ∩ V) ⟶ TopCat.of U :=
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
    let r : TopCat.of U ⟶ TopCat.of ↥(U ∩ V) := TopCat.ofHom (ContinuousMap.const _ a)
    have he : pull k n r ≫ pull k n i = 𝟙 _ := by
      unfold pull
      rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
      exact pull_homotopic k n hc.symm
    have hz : pull k n i ≫ d = 0 := by
      have hm := TopCat.singularCohomologyMayerVietorisFromBiprod_δ R k R hu hv h n (n + 1)
      have hb := TopCat.inl_singularCohomologyMayerVietorisFromBiprod R k R U V n
      change TopCat.singularCohomologyMap (R := R) (k := k) (M := R)
        (TopCat.ofHom (ContinuousMap.inclusion
          (show U ∩ V ⊆ U from Set.inter_subset_left))) n ≫ d = 0
      unfold d
      rw [← hb, Category.assoc, hm, comp_zero]
    change d = 0
    calc
      d = (pull k n r ≫ pull k n i) ≫ d := by rw [he, Category.id_comp]
      _ = 0 := by rw [Category.assoc, hz, comp_zero]

theorem cover_injective (hu : IsOpen U) (hv : IsOpen V) (h : U ∪ V = Set.univ)
    (a : ↥(U ∩ V)) (hc : (ContinuousMap.id ↥(U ∩ V)).Homotopic (ContinuousMap.const _ a))
    (n : ℕ) {x y : H k n W}
    (hx : pull k n (TopCat.ofHom (ContinuousMap.subtypeVal U)) x =
      pull k n (TopCat.ofHom (ContinuousMap.subtypeVal U)) y)
    (hy : pull k n (TopCat.ofHom (ContinuousMap.subtypeVal V)) x =
      pull k n (TopCat.ofHom (ContinuousMap.subtypeVal V)) y) : x = y := by
  let R := ModuleCat.of k k
  let g := TopCat.singularCohomologyMayerVietorisToBiprod R k R U V n
  let c (x : H k n W) : R ⟶ H k n W := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ x)
  have : Mono g := mono_cover k hu hv h a hc n
  have he : c x = c y := by
    apply (cancel_mono g).mp
    apply biprod.hom_ext
    · rw [Category.assoc, Category.assoc, TopCat.singularCohomologyMayerVietorisToBiprod_fst]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change pull k n _ ((z : k) • x) = pull k n _ ((z : k) • y)
      rw [map_smul, map_smul, hx]
    · rw [Category.assoc, Category.assoc, TopCat.singularCohomologyMayerVietorisToBiprod_snd]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change pull k n _ ((z : k) • x) = pull k n _ ((z : k) • y)
      rw [map_smul, map_smul, hy]
  have he' := ConcreteCategory.congr_hom he (1 : k)
  change (1 : k) • x = (1 : k) • y at he'
  simpa only [one_smul] using he'

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {A B : Set ι} {p : ι}

theorem restrict_eq {f : TopCat.of K.Realization ⟶ TopCat.of K.Realization}
    (hf : ∀ x : K.Realization, (x.1.support : Set ι) ⊆ A → f x = x)
    (n : ℕ) {x y : H k n (TopCat.of K.Realization)} (h : pull k n f x = pull k n f y) :
    pull k n (TopCat.ofHom (ContinuousMap.subtypeVal (K.openStarRealizationSet A))) x =
    pull k n (TopCat.ofHom (ContinuousMap.subtypeVal (K.openStarRealizationSet A))) y := by
  let i := TopCat.ofHom (ContinuousMap.subtypeVal (K.openStarRealizationSet A))
  have he : pull k n i = pull k n f ≫ pull k n i := by
    unfold pull
    rw [← TopCat.singularCohomologyMap_comp]
    exact pull_homotopic k n (fixes_on_star f.hom hf)
  change pull k n i x = pull k n i y
  rw [he]
  exact congrArg (pull k n i) h

theorem detect (ha : p ∈ A) (hb : p ∈ B) (h : Mixed K A B p)
    (hc : ∀ i, i ∈ A ∨ i ∈ B)
    {f g : TopCat.of K.Realization ⟶ TopCat.of K.Realization}
    (hf : ∀ x : K.Realization, (x.1.support : Set ι) ⊆ A → f x = x)
    (hg : ∀ x : K.Realization, (x.1.support : Set ι) ⊆ B → g x = x)
    (n : ℕ) {x y : H k n (TopCat.of K.Realization)} (h₁ : pull k n f x = pull k n f y)
    (h₂ : pull k n g x = pull k n g y) : x = y :=
  cover_injective k (W := TopCat.of K.Realization) (K.isOpen_openStarRealizationSet A)
    (K.isOpen_openStarRealizationSet B) (stars_cover K A B hc) (center K ha hb)
    ⟨contract h ha hb⟩ n (restrict_eq k hf n h₁) (restrict_eq k hg n h₂)

end TopComb.RipsOperations
