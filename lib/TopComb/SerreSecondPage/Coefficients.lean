module

public import TopComb.SerreSecondPage.Pages
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.GroupCohomology
public import TauCeti.RepresentationTheory.Rep.Trivial
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# The second page with local coefficients and for trivial action

Let `(X, A)` be a pair of a `G`-space and an invariant subset, for a discrete group `G`. The
representation of `G` on `H^q(X, A; k)` determines a system of local coefficients
`TopComb.cohomologySystem A k q` on `BG`, and the second page of the spectral sequence of the Borel
pair is `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with these coefficients
(`TopComb.exists_secondPageEquiv_localCoefficients`).

If `G` acts trivially on `H^q(X, A; k)`, this is singular cohomology with coefficients in the module
`H^q(X, A; k)` (`TopComb.exists_secondPageEquiv_of_trivial`). If moreover `H^q(X, A; k)` is finitely
generated and free, it is `Hᵖ(BG; k) ⊗ E₂^{0,q}` (`TopComb.exists_secondPageEquiv_tensor`), and
`E₂^{p,0} ⊗ E₂^{0,q}` if in addition `H⁰(X, A; k) ≅ k` with trivial action
(`TopComb.exists_secondPageEquiv_tensor_page`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology TauCeti TopCat TensorProduct

namespace TopComb

/-! ### Additive functors on finitely generated free modules -/

/-- An additive functor on modules commutes with the tensor product with a finitely generated free
module. -/
theorem exists_linearEquiv_tensor_of_additive {k : Type} [CommRing k]
    (F : ModuleCat.{0} k ⥤ ModuleCat.{0} k) [F.Additive] (M : Type) [AddCommGroup M] [Module k M]
    [Module.Free k M] [Module.Finite k M] :
    Nonempty (F.obj (ModuleCat.of k M) ≃ₗ[k] F.obj (ModuleCat.of k k) ⊗[k] M) := by
  classical
  let ι := Module.Free.ChooseBasisIndex k M
  let b := Module.Free.chooseBasis k M
  have : Fintype ι := inferInstance
  have h₁ : ModuleCat.of k M ≅ ⨁ fun _ : ι ↦ ModuleCat.of k k :=
    b.equivFun.toModuleIso ≪≫ (ModuleCat.biproductIsoPi fun _ : ι ↦ ModuleCat.of k k).symm
  have h₂ : F.obj (ModuleCat.of k M) ≅ ModuleCat.of k (ι → F.obj (ModuleCat.of k k)) :=
    F.mapIso h₁ ≪≫ F.mapBiproduct _ ≪≫
      ModuleCat.biproductIsoPi fun _ : ι ↦ F.obj (ModuleCat.of k k)
  exact ⟨h₂.toLinearEquiv ≪≫ₗ
    (TensorProduct.piScalarRight k k (F.obj (ModuleCat.of k k)) ι).symm ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl k _) b.equivFun.symm⟩

/-- The functor `M ↦ Hⁿ(G; M)` on modules with trivial action. -/
abbrev trivialGroupCohomology (k G : Type) [CommRing k] [Group G] (n : ℕ) :
    ModuleCat.{0} k ⥤ ModuleCat.{0} k :=
  Rep.trivialFunctor k G ⋙ groupCohomology.cochainsFunctor k G ⋙
    HomologicalComplex.homologyFunctor (ModuleCat k) _ n

/-- `Hⁿ(G; M) ≅ Hⁿ(G; k) ⊗ M` for a finitely generated free module `M` with trivial action. -/
theorem exists_groupCohomology_trivial_tensor (k G : Type) [CommRing k] [Group G] (n : ℕ)
    (M : Type) [AddCommGroup M] [Module k M] [Module.Free k M] [Module.Finite k M] :
    Nonempty (groupCohomology (Rep.trivial k G M) n ≃ₗ[k]
      groupCohomology (Rep.trivial k G k) n ⊗[k] M) :=
  exists_linearEquiv_tensor_of_additive (trivialGroupCohomology k G n) M

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] (A : SubMulAction G X) (k : Type) [CommRing k]

/-! ### Local coefficients -/

/-- **The system of local coefficients `H^q(X, A; k)`** on `BG`, given by the action of `G` on
`H^q(X, A; k)`: the bundle `EG ×_G H^q(X, A; k)`. -/
def cohomologySystem (q : ℕ) : LocalCoefficientSystem k (TopCat.of (classifyingSpace G)) :=
  IsQuotientCoveringMap.associatedLocalSystem (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k (pairRep A k q)

/-- `Hᵖ(BG; H^q(X, A; k)) ≅ Hᵖ(G; H^q(X, A; k))`, with local coefficients on the left. -/
def cohomologySystemIso (p q : ℕ) :
    (cohomologySystem A k q).cohomology p ≅ groupCohomology (pairRep A k q) p :=
  IsQuotientCoveringMap.cohomologyIsoGroupCohomology (E := TopCat.of (universalGSpace G))
    (p := TopCat.ofHom ⟨classifyingSpaceProj G, continuous_classifyingSpaceProj G⟩)
    (isQuotientCoveringMap_classifyingSpaceProj G) k (pairRep A k q) p

variable {A k} in
/-- `E₂^{p,q} ≅ Hᵖ(G; H^q(X, A; k))` composed with an isomorphism of modules. -/
theorem nonempty_secondPageEquiv_trans {p q : ℕ} {N : ModuleCat.{0} k}
    (i : groupCohomology (pairRep A k q) p ≅ N) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k] N) :=
  (nonempty_secondPageEquiv A k p q).map fun e ↦ e ≪≫ₗ i.toLinearEquiv

/-- **The second page with local coefficients**: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))`. -/
theorem exists_secondPageEquiv_localCoefficients (p q : ℕ) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (cohomologySystem A k q).cohomology p) := by
  exact nonempty_secondPageEquiv_trans (cohomologySystemIso A k p q).symm

/-! ### Trivial action -/

variable {A k}

/-- The action of `G` on `H^q(X, A; k)` is trivial if and only if every class is invariant. -/
theorem pairRepresentation_eq_self_iff {q : ℕ} : (∀ g u, pairRepresentation A k q g u = u) ↔
    SerrePages.invariantClasses A k q = ⊤ := by
  rw [Submodule.eq_top_iff']
  constructor
  · intro h u
    refine (SerrePages.mem_invariantClasses_iff A).2 fun g ↦ ?_
    have h' := h g⁻¹ u
    rwa [pairRepresentation_apply, inv_inv] at h'
  · exact fun h g u ↦ (SerrePages.mem_invariantClasses_iff A).1 (h u) g⁻¹

/-- If `G` acts trivially on `H^q(X, A; k)`, the representation is the trivial one. -/
theorem pairRep_eq_trivial {q : ℕ} (h : ∀ g u, pairRepresentation A k q g u = u) :
    pairRep A k q = Rep.trivial k G (pairCohomology A k q) := by
  have h' : pairRepresentation A k q = Representation.trivial k G (pairCohomology A k q) :=
    MonoidHom.ext fun g ↦ LinearMap.ext (h g)
  exact congrArg Rep.of h'

/-- The isomorphism of the cohomology groups of `G` for trivial action on `H^q(X, A; k)`. -/
def groupCohomologyPairRepIso (p : ℕ) {q : ℕ}
    (h : ∀ g u, pairRepresentation A k q g u = u) :
    groupCohomology (pairRep A k q) p ≅
      groupCohomology (Rep.trivial k G (pairCohomology A k q)) p :=
  eqToIso (congrArg (groupCohomology · p) (pairRep_eq_trivial h))

/-- **The second page for trivial action**: `E₂^{p,q} ≅ Hᵖ(BG; H^q(X, A; k))` with ordinary singular
cohomology, if `G` acts trivially on `H^q(X, A; k)`. -/
theorem exists_secondPageEquiv_of_trivial (p : ℕ) {q : ℕ}
    (h : ∀ g u, pairRepresentation A k q g u = u) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k (pairCohomology A k q)) p) := by
  exact nonempty_secondPageEquiv_trans (groupCohomologyPairRepIso p h ≪≫
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G (pairCohomology A k q) p).symm)

/-- For trivial action `E₂^{0,q} ≅ H^q(X, A; k)`. -/
theorem exists_secondPageEquiv_zero_of_trivial {q : ℕ}
    (h : ∀ g u, pairRepresentation A k q g u = u) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))
      ≃ₗ[k] pairCohomology A k q) := by
  exact nonempty_secondPageEquiv_trans (groupCohomologyPairRepIso 0 h ≪≫
    groupCohomology.H0IsoOfIsTrivial (Rep.trivial k G (pairCohomology A k q)))

/-- `E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ H^q(X, A; k)`, if `G` acts trivially on the finitely generated free
module `H^q(X, A; k)`. -/
theorem exists_secondPageEquiv_tensor_fiber (p : ℕ) {q : ℕ}
    (h : ∀ g u, pairRepresentation A k q g u = u) [Module.Free k (pairCohomology A k q)]
    [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] pairCohomology A k q) := by
  obtain ⟨t⟩ := exists_groupCohomology_trivial_tensor k G p (pairCohomology A k q)
  let c := (classifyingSpaceSingularCohomologyIsoGroupCohomology k G k p).toLinearEquiv.symm
  exact nonempty_secondPageEquiv_trans (groupCohomologyPairRepIso p h ≪≫
    (t ≪≫ₗ TensorProduct.congr c (LinearEquiv.refl k _)).toModuleIso)

/-- **The tensor product form of the second page.** If `G` acts trivially on `H^q(X, A; k)` and
`H^q(X, A; k)` is finitely generated and free, then `E₂^{p,q} ≅ Hᵖ(BG; k) ⊗ E₂^{0,q}`. -/
theorem exists_secondPageEquiv_tensor (p : ℕ) {q : ℕ}
    (h : ∀ g u, pairRepresentation A k q g u = u) [Module.Free k (pairCohomology A k q)]
    [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p
        ⊗[k] ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  (exists_secondPageEquiv_tensor_fiber p h).elim fun t ↦
    (exists_secondPageEquiv_zero_of_trivial h).map fun e ↦
      t.trans (TensorProduct.congr (LinearEquiv.refl k _) e.symm)

/-- For trivial action on `H⁰(X, A; k) ≅ k` the row `q = 0` is `E₂^{p,0} ≅ Hᵖ(BG; k)`. -/
theorem exists_secondPageEquiv_row_zero (p : ℕ)
    (h₀ : ∀ g u, pairRepresentation A k 0 g u = u)
    (e₀ : Nonempty (pairCohomology A k 0 ≃ₗ[k] k)) :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ))
      ≃ₗ[k] (TopCat.of (classifyingSpace G)).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) p) := by
  obtain ⟨u⟩ := e₀
  have i : groupCohomology (Rep.trivial k G (pairCohomology A k 0)) p ≅
      groupCohomology (Rep.trivial k G k) p := (trivialGroupCohomology k G p).mapIso u.toModuleIso
  exact nonempty_secondPageEquiv_trans (groupCohomologyPairRepIso p h₀ ≪≫ i ≪≫
    (classifyingSpaceSingularCohomologyIsoGroupCohomology k G k p).symm)

/-- **The tensor product form** `E₂^{p,q} ≅ E₂^{p,0} ⊗ E₂^{0,q}`, for trivial action of `G` on
`H⁰(X, A; k) ≅ k` and on the finitely generated free module `H^q(X, A; k)`. -/
theorem exists_secondPageEquiv_tensor_page (p : ℕ) {q : ℕ}
    (h₀ : ∀ g u, pairRepresentation A k 0 g u = u)
    (e₀ : Nonempty (pairCohomology A k 0 ≃ₗ[k] k))
    (h : ∀ g u, pairRepresentation A k q g u = u) [Module.Free k (pairCohomology A k q)]
    [Module.Finite k (pairCohomology A k q)] :
    Nonempty (((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)) ≃ₗ[k]
      ((SerrePages.borelTower A k).spectralSequence.page 2).X ((p : ℤ), ((0 : ℕ) : ℤ)) ⊗[k]
        ((SerrePages.borelTower A k).spectralSequence.page 2).X (((0 : ℕ) : ℤ), (q : ℤ))) :=
  (exists_secondPageEquiv_tensor p h).elim fun t ↦
    (exists_secondPageEquiv_row_zero p h₀ e₀).map fun e ↦
      t.trans (TensorProduct.congr e.symm (LinearEquiv.refl k _))

end TopComb
