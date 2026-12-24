module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import TauCeti.CategoryTheory.Semisimple.GrothendieckRing
public import TauCeti.RepresentationTheory.RepresentationRing.Continuous
import Mathlib.RepresentationTheory.FDRep
import TauCeti.Algebra.Category.FGModuleCat.Semisimple
import TauCeti.CategoryTheory.Semisimple.Split
import TauCeti.RepresentationTheory.Compact.Semisimple

/-!
# Continuous representations of a compact group: semisimplicity and freeness

Let `G` be a compact topological group and `𝕜` one of the fields `ℝ` and `ℂ`. The category of the
continuous finite-dimensional representations of `G` over `𝕜` is abelian and each monomorphism
splits. Therefore each representation is a finite direct sum of simple representations. The
representation ring is a free abelian group on the classes of the simple representations, and two
representations with the same class are isomorphic. For infinite `G` the rank is in general
infinite.

* `ContinuousReps.splitMonoCategory`, `ContinuousReps.isFiniteSemisimpleCategory`: complete
  reducibility.
* `ContinuousReps.free_contRepRing`: the representation ring is a free abelian group.
* `ContinuousReps.nonempty_iso_of_class_eq`: representations with the same class are isomorphic.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v

namespace TopComb.ContinuousReps

section Abelian

variable {k : Type u} {G : Type v} [Field k] [Monoid G]

/-- The linear map of a morphism of finite-dimensional representations. -/
def repLinearMap {X Y : FDRep k G} (f : X ⟶ Y) : X →ₗ[k] Y := f.hom.hom.hom

/-- The linear map of a morphism is equivariant. -/
theorem repLinearMap_smul {X Y : FDRep k G} (f : X ⟶ Y) (g : G) (x : X) :
    repLinearMap f (X.ρ g x) = Y.ρ g (repLinearMap f x) :=
  LinearMap.congr_fun (FDRep.hom_hom_hom_comm f g) x

/-- The linear map of a composition. -/
theorem repLinearMap_comp {X Y Z : FDRep k G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    repLinearMap (f ≫ g) x = repLinearMap g (repLinearMap f x) := rfl

/-- The morphism of an equivariant linear map. -/
def repHom {X Y : FDRep k G} (f : X →ₗ[k] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : X ⟶ Y :=
  FDRep.forget₂HomLinearEquiv X Y (Rep.ofHom ⟨f, fun g ↦ LinearMap.ext (hf g)⟩)

/-- The linear map of `repHom f`. -/
theorem repLinearMap_repHom {X Y : FDRep k G} (f : X →ₗ[k] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) : repLinearMap (repHom f hf) = f := rfl

/-- Morphisms with the same linear map are equal. -/
theorem repHom_ext {X Y : FDRep k G} {f f' : X ⟶ Y}
    (h : ∀ x, repLinearMap f x = repLinearMap f' x) : f = f' := by
  ext x
  exact h x

/-- Monomorphisms are injective. -/
theorem injective_repLinearMap {X Y : FDRep k G} (f : X ⟶ Y) [Mono f] :
    Function.Injective (repLinearMap f) := by
  have : Mono ((forget₂ (FGModuleCat k) (ModuleCat k)).map
    ((Action.forget (FGModuleCat k) G).map f)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- Epimorphisms are surjective. -/
theorem surjective_repLinearMap {X Y : FDRep k G} (f : X ⟶ Y) [Epi f] :
    Function.Surjective (repLinearMap f) := by
  have : Epi ((forget₂ (FGModuleCat k) (ModuleCat k)).map
    ((Action.forget (FGModuleCat k) G).map f)) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

variable [TopologicalSpace k] [TopologicalSpace G]

/-- Subrepresentations of continuous representations are continuous. -/
instance : (FDRep.isContinuous k G).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY := FDRep.isContinuous_iff.2 fun l x ↦ by
    obtain ⟨p, hp⟩ := (repLinearMap f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (injective_repLinearMap f))
    refine (FDRep.isContinuous_iff.1 hY (l ∘ₗ p) (repLinearMap f x)).congr fun g ↦ ?_
    change l (p (Y.ρ g (repLinearMap f x))) = _
    rw [← repLinearMap_smul]
    exact congrArg l (LinearMap.congr_fun hp _)

/-- Quotients of continuous representations are continuous. -/
instance : (FDRep.isContinuous k G).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX := FDRep.isContinuous_iff.2 fun l y ↦ by
    obtain ⟨x, rfl⟩ := surjective_repLinearMap f y
    refine (FDRep.isContinuous_iff.1 hX (l ∘ₗ repLinearMap f) x).congr fun g ↦ ?_
    exact congrArg l (repLinearMap_smul f g x)

/-- The zero representation is continuous. -/
instance : (FDRep.isContinuous k G).ContainsZero where
  exists_zero := ⟨_, isZero_zero (FDRep k G), (FDRep.isContinuous k G).prop_of_mono
    (0 : _ ⟶ MonoidalCategoryStruct.tensorUnit (FDRep k G)) FDRep.isContinuous_tensorUnit⟩

/-- Finite products of continuous representations are continuous. -/
instance [ContinuousAdd k] : (FDRep.isContinuous k G).IsClosedUnderFiniteProducts :=
  .mk'

/-- **The category of continuous representations is abelian.** -/
instance abelianContFDRep [ContinuousAdd k] : Abelian (ContFDRep k G) := inferInstance

end Abelian

section Compact

variable (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]

/-- **Complete reducibility**: each monomorphism of continuous representations of a compact group
splits. -/
instance splitMonoCategory : SplitMonoCategory (ContFDRep 𝕜 G) where
  isSplitMono_of_mono {X Y} f _ := by
    have hf : Mono f.hom := by
      have := (FDRep.isContinuous 𝕜 G).preservesMonomorphisms_ι_of_isNormalEpiCategory
      exact inferInstanceAs (Mono ((FDRep.isContinuous 𝕜 G).ι.map f))
    have hi := injective_repLinearMap f.hom
    have := Representation.isSemisimpleRepresentation_of_continuous Y.obj.ρ
      (FDRep.isContinuous_iff.1 Y.property)
    let S : Subrepresentation Y.obj.ρ :=
      { toSubmodule := LinearMap.range (repLinearMap f.hom)
        apply_mem_toSubmodule := by
          rintro g _ ⟨x, rfl⟩
          exact ⟨_, repLinearMap_smul f.hom g x⟩ }
    obtain ⟨T, hT⟩ := exists_isCompl S
    have hc := Subrepresentation.isCompl_toSubmodule.2 hT
    let p : Y.obj →ₗ[𝕜] X.obj := (LinearEquiv.ofInjective _ hi).symm.toLinearMap ∘ₗ
      Submodule.projectionOnto S.toSubmodule T.toSubmodule hc
    have h1 : ∀ x, p (repLinearMap f.hom x) = x := fun x ↦ by
      refine (congrArg (LinearEquiv.ofInjective _ hi).symm
        (Submodule.projectionOnto_apply_left hc ⟨_, x, rfl⟩)).trans ?_
      exact (LinearEquiv.ofInjective _ hi).symm_apply_apply x
    have h2 : ∀ y ∈ T.toSubmodule, p y = 0 := fun y hy ↦
      (congrArg (LinearEquiv.ofInjective _ hi).symm
        (Submodule.projectionOnto_apply_right hc ⟨y, hy⟩)).trans (map_zero _)
    have h3 : ∀ g y, p (Y.obj.ρ g y) = X.obj.ρ g (p y) := fun g y ↦ by
      obtain ⟨_, ⟨x, rfl⟩, t, ht, rfl⟩ : ∃ s ∈ S.toSubmodule, ∃ t ∈ T.toSubmodule, s + t = y :=
        Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
      rw [map_add, map_add, map_add, map_add, ← repLinearMap_smul, h1, h1, h2 t ht,
        h2 _ (T.apply_mem_toSubmodule g ht), map_zero]
    exact ⟨⟨⟨ObjectProperty.homMk (repHom p h3), ObjectProperty.hom_ext _ (repHom_ext h1)⟩⟩⟩

/-- **Each continuous representation of a compact group is a finite direct sum of simple
representations.** -/
instance isFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (ContFDRep 𝕜 G) :=
  .of_faithful ((FDRep.isContinuous 𝕜 G).ι ⋙ Action.forget (FGModuleCat 𝕜) G)

/-- **The representation ring** of the continuous representations of a compact group **is a free
abelian group.** -/
instance free_contRepRing : Module.Free ℤ (contRepRing 𝕜 G) :=
  inferInstanceAs (Module.Free ℤ (SplitK0 (ContFDRep 𝕜 G)))

variable {𝕜 G}

/-- **Representations with the same class are isomorphic.** -/
theorem nonempty_iso_of_class_eq {X Y : ContFDRep 𝕜 G}
    (h : (SplitK0.of X : contRepRing 𝕜 G) = SplitK0.of Y) : Nonempty (X ≅ Y) :=
  (SplitK0.of_eq_of_iff_nonempty_iso X Y).1 h

end Compact

end TopComb.ContinuousReps
