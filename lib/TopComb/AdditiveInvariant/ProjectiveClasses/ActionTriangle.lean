module

public import TopComb.AdditiveInvariant.ProjectiveClasses.PerfectCriterion
public import TopComb.GCW.CellularComparison.ActionChains
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.RepresentationTheory.Rep.Iso
public import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
public import TauCeti.AlgebraicTopology.Singular.Triple

/-!
# Singular chains of pairs with an action in the derived category of the group ring

Let `G` be a group acting on a pair of spaces `(X, A)`. The relative singular chains `S(X, A; ℤ)`
define an object of the derived category of `ℤ[G]`-modules (`TopComb.PairAction.derivedChains`). An
equivariant map of pairs which is a quasi-isomorphism on singular chains induces an isomorphism
(`TopComb.PairAction.isIso_derivedMap`), and an invariant triple `(X, A, B)` gives a distinguished
triangle (`TopComb.PairAction.exists_triangle`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory MonoidAlgebra TauCeti

universe w

namespace TopComb

instance additive_toModuleMonoidAlgebra (G : Type) [Group G] :
    (Rep.toModuleMonoidAlgebra : Rep.{0} ℤ G ⥤ ModuleCat.{0} ℤ[G]).Additive where
  map_add := rfl

/-- A chain complex of representations over `ℤ` as a cochain complex of modules over the group
ring, with the module of degree `n` in degree `-n`. -/
abbrev groupRingComplex (G : Type) [Group G] :
    ChainComplex (Rep ℤ G) ℕ ⥤ CochainComplex (ModuleCat.{0} ℤ[G]) ℤ :=
  Rep.toModuleMonoidAlgebra.mapHomologicalComplex _ ⋙
    ComplexShape.embeddingDownNat.extendFunctor _

variable {G : Type} [Group G]

theorem quasiIso_groupRingComplex_map_iff {K L : ChainComplex (Rep ℤ G) ℕ} (f : K ⟶ L) :
    QuasiIso ((groupRingComplex G).map f) ↔ QuasiIso f :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _).trans
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _)

/-- Short exactness of complexes of representations can be tested on the underlying complexes. -/
theorem shortExact_of_forget (S : ShortComplex (ChainComplex (Rep ℤ G) ℕ))
    (h : (S.map ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _)).ShortExact) :
    S.ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have h' := h.map_of_exact (HomologicalComplex.eval _ _ n)
  have hf := h'.mono_f
  have hg := h'.epi_g
  have he := h'.exact
  exact
    { exact := (ShortComplex.exact_map_iff_of_faithful (S.map (HomologicalComplex.eval _ _ n))
        (forget₂ (Rep ℤ G) (ModuleCat ℤ))).1 he
      mono_f := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).mono_of_mono_map hf
      epi_g := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).epi_of_epi_map hg }

namespace PairAction

variable {P P' : TopPair.{0}} (σ : PairAction G P) (σ' : PairAction G P')

theorem quasiIso_pairActionMap_iff (φ : P ⟶ P') (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ σ'.toHom g) :
    QuasiIso (pairActionMap ℤ φ hφ) ↔
      QuasiIso (TopPair.singularChainComplexMap φ (ModuleCat.of ℤ ℤ)) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (Rep ℤ G) (ModuleCat ℤ))]
  have h : ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex _).map
      (pairActionMap ℤ φ hφ) = (pairActionForgetIso σ ℤ).hom ≫
        TopPair.singularChainComplexMap φ (ModuleCat.of ℤ ℤ) ≫ (pairActionForgetIso σ' ℤ).inv := by
    ext n x
    rfl
  rw [h, quasiIso_iff_comp_left, quasiIso_iff_comp_right]

variable [HasDerivedCategory.{w} (ModuleCat.{0} ℤ[G])]

/-- **The singular chains of a pair with an action of `G`** in the derived category of
`ℤ[G]`-modules. -/
def derivedChains : DerivedCategory (ModuleCat.{0} ℤ[G]) :=
  Q.obj ((groupRingComplex G).obj (pairActionComplex σ ℤ))

variable {σ σ'}

/-- The morphism of the derived category given by an equivariant map of pairs. -/
def derivedMap (φ : P ⟶ P') (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ σ'.toHom g) :
    σ.derivedChains ⟶ σ'.derivedChains :=
  Q.map ((groupRingComplex G).map (pairActionMap ℤ φ hφ))

theorem isIso_derivedMap (φ : P ⟶ P') (hφ : ∀ g, σ.toHom g ≫ φ = φ ≫ σ'.toHom g)
    (h : QuasiIso (TopPair.singularChainComplexMap φ (ModuleCat.of ℤ ℤ))) :
    IsIso (derivedMap φ hφ) :=
  (isIso_Q_map_iff_quasiIso _ _).2 ((quasiIso_groupRingComplex_map_iff _).2
    ((quasiIso_pairActionMap_iff σ σ' φ hφ).2 h))

/-- An equivariant isomorphism of pairs induces an isomorphism of singular chains. -/
theorem isIso_derivedMap_of_iso (ψ : P ≅ P') (hψ : ∀ g, σ.toHom g ≫ ψ.hom = ψ.hom ≫ σ'.toHom g) :
    IsIso (derivedMap ψ.hom hψ) := by
  have : IsIso (TopPair.singularChainComplexMap ψ.hom (ModuleCat.of ℤ ℤ)) :=
    ⟨TopPair.singularChainComplexMap ψ.inv _, by
      rw [← singularChainComplexMap_comp_eq, Iso.hom_inv_id, singularChainComplexMap_id_eq], by
      rw [← singularChainComplexMap_comp_eq, Iso.inv_hom_id, singularChainComplexMap_id_eq]⟩
  exact isIso_derivedMap _ hψ inferInstance

/-- **The distinguished triangle `S(A, B) → S(X, B) → S(X, A)`** of an invariant triple. -/
theorem exists_triangle (T : TopTriple.{0}) (σ₁ : PairAction G (TopTriple.innerPair.obj T))
    (σ₂ : PairAction G (TopTriple.totalPair.obj T)) (σ₃ : PairAction G (TopTriple.outerPair.obj T))
    (h₁ : ∀ g, σ₁.toHom g ≫ TopTriple.innerToTotal.app T =
      TopTriple.innerToTotal.app T ≫ σ₂.toHom g)
    (h₂ : ∀ g, σ₂.toHom g ≫ TopTriple.totalToOuter.app T =
      TopTriple.totalToOuter.app T ≫ σ₃.toHom g) :
    ∃ δ, Triangle.mk (derivedMap _ h₁) (derivedMap _ h₂) δ ∈ distTriang _ := by
  have h0 : pairActionMap ℤ _ h₁ ≫ pairActionMap ℤ _ h₂ = 0 := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    ext x
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (T.singularChainComplexMap_innerToTotal_comp_totalToOuter (ModuleCat.of ℤ ℤ)) n) x
  have hS : (ShortComplex.mk _ _ h0).ShortExact := by
    refine shortExact_of_forget _ (ShortComplex.shortExact_of_iso ?_
      (T.shortExact_singularChainComplexShortComplex (ModuleCat.of ℤ ℤ)))
    refine ShortComplex.isoMk (pairActionForgetIso σ₁ ℤ).symm (pairActionForgetIso σ₂ ℤ).symm
      (pairActionForgetIso σ₃ ℤ).symm ?_ ?_
    · ext n x
      rfl
    · ext n x
      rfl
  have hS' := (hS.map_of_exact (Rep.toModuleMonoidAlgebra.mapHomologicalComplex _)).extend
    ComplexShape.embeddingDownNat
  exact ⟨_, triangleOfSES_distinguished hS'⟩

end PairAction

end TopComb
