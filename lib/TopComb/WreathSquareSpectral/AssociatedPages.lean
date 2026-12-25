module

public import TopComb.WreathSquareSpectral.AssociatedCharts
public import TopComb.SerreSecondPageNatural.LocalPageProducts
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.GroupCohomology

/-!
# The second page for an associated bundle of a covering

Let `π : W → B` be the bundle associated with a principal covering `p : E → B` with discrete group
`Γ`, `E` path connected, and a `Γ`-space `F`. The group `Γ` operates on `H^s(F; k)`
(`TopComb.WreathSquareSpectral.fibreRepresentation`), and the second page of the Serre spectral
sequence of `π` is `E₂^{r,s} ≅ H^r(B; ℋ^s(F; k))` for the system of local coefficients of this
representation (`TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquiv`). If `E` is
contractible, this is the cohomology `H^r(Γ; H^s(F; k))` of the group `Γ`
(`TopComb.WreathSquareSpectral.IsAssociatedBundle.pageEquivGroupCohomology`).

References: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Section 3.2.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  Convexity Topology TauCeti.LocalCoefficientSystem

namespace TopComb.WreathSquareSpectral

variable {k : Type} [CommRing k] {Γ E B F W : Type} [Group Γ] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace W] [MulAction Γ E] [MulAction Γ F]
  [ContinuousConstSMul Γ F]

variable (k Γ F) in
/-- The operation of `Γ` on `H^s(F; k)`: the element `g` acts as `(y ↦ g⁻¹ y)^*`. -/
def fibreRepresentation (s : ℕ) : Representation k Γ
    ((TopCat.of F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) s) where
  toFun g := (TopCat.singularCohomologyMap (TopCat.ofHom
    (⟨fun y ↦ g⁻¹ • y, continuous_const_smul g⁻¹⟩ : C(F, F))) s).hom
  map_one' := by
    have h : TopCat.ofHom (⟨fun y ↦ (1 : Γ)⁻¹ • y, continuous_const_smul (1 : Γ)⁻¹⟩ : C(F, F)) =
        𝟙 _ := TopCat.ext fun y ↦ by
      change (1 : Γ)⁻¹ • (show F from y) = y
      rw [inv_one, one_smul]
    rw [h, TopCat.singularCohomologyMap_id]
    rfl
  map_mul' g g' := by
    have h : TopCat.ofHom (⟨fun y ↦ (g * g')⁻¹ • y, continuous_const_smul (g * g')⁻¹⟩ : C(F, F)) =
        TopCat.ofHom (⟨fun y ↦ g⁻¹ • y, continuous_const_smul g⁻¹⟩ : C(F, F)) ≫
          TopCat.ofHom (⟨fun y ↦ g'⁻¹ • y, continuous_const_smul g'⁻¹⟩ : C(F, F)) :=
      TopCat.ext fun y ↦ by
        change (g * g')⁻¹ • (show F from y) = g'⁻¹ • g⁻¹ • (show F from y)
        rw [mul_inv_rev, mul_smul]
    rw [h, TopCat.singularCohomologyMap_comp]
    rfl

theorem fibreRepresentation_apply (s : ℕ) (g : Γ) (u) : fibreRepresentation k Γ F s g u =
    TopCat.singularCohomologyMap (TopCat.ofHom
      (⟨fun y ↦ g⁻¹ • y, continuous_const_smul g⁻¹⟩ : C(F, F))) s u := rfl

variable (k Γ F) in
/-- The module `H^s(F; k)` over the group algebra of `Γ`. -/
abbrev fibreRep (s : ℕ) : Rep.{0} k Γ := Rep.of (fibreRepresentation k Γ F s)

theorem absoluteEquiv_fibreAct (s : ℕ) (g : Γ)
    (u : (relCochains k (singularAbsolute F)).homology s) :
    absoluteEquiv k F s (relPullback k (fibreAct g⁻¹) s u) =
      fibreRepresentation k Γ F s g (absoluteEquiv k F s u) :=
  absoluteEquiv_relPullback _ s u

namespace IsAssociatedBundle

variable {p : C(E, B)} {q : C(E × F, W)} {π : C(W, B)} (h : IsAssociatedBundle Γ p q π)

variable (k) in
/-- The system of local coefficients `ℋ^s(F; k)` on `B`. -/
abbrev fibreSystem (s : ℕ) : LocalCoefficientSystem.{0, 0, 0} k (TopCat.of B) :=
  h.cover.associatedLocalSystem (p := TopCat.ofHom p) k (fibreRep k Γ F s)

variable (k) in
/-- The coordinate of an element of a fibre of the system of local coefficients in a sheet. -/
def sheetEquiv (s : ℕ) (e : E) {x : FundamentalGroupoid (TopCat.of B)} (hx : p e = x.as) :
    (h.fibreSystem k s).obj x ≃ₗ[k]
      (TopCat.of F).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) s :=
  (h.cover.associatedLocalSystemFiberIso (p := TopCat.ofHom p) k (fibreRep k Γ F s)
    ⟨e, hx⟩).toLinearEquiv

theorem sheetEquiv_smul (s : ℕ) (e e' : E) (g : Γ) (he : e' = g • e)
    {x : FundamentalGroupoid (TopCat.of B)} (hx : p e = x.as) (hx' : p e' = x.as)
    (y : (h.fibreSystem k s).obj x) :
    h.sheetEquiv k s e' hx' y = fibreRepresentation k Γ F s g (h.sheetEquiv k s e hx y) := by
  subst he
  exact ConcreteCategory.congr_hom (h.cover.associatedLocalSystemFiberIso_hom_smul
    (p := TopCat.ofHom p) k (fibreRep k Γ F s) (x := x) ⟨e, hx⟩ g) y

theorem sheetEquiv_map (s : ℕ) {x y : FundamentalGroupoid (TopCat.of E)} (γ : x ⟶ y)
    (u : (h.fibreSystem k s).obj ((FundamentalGroupoid.map p).obj x)) :
    h.sheetEquiv k s y.as (x := (FundamentalGroupoid.map p).obj y) rfl
        ((h.fibreSystem k s).map ((FundamentalGroupoid.map p).map γ) u) =
      h.sheetEquiv k s x.as (x := (FundamentalGroupoid.map p).obj x) rfl u := by
  have h₁ := h.cover.associatedLocalSystemFiberIso_map_hom (p := TopCat.ofHom p) k
    (fibreRep k Γ F s) ((FundamentalGroupoid.map p).map γ) ⟨x.as, rfl⟩
  have h₂ := h.cover.isCoveringMap.monodromy_map γ
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h₁ u)
  exact congrArg (fun e ↦ (h.cover.associatedLocalSystemFiberIso (p := TopCat.ofHom p) k
    (fibreRep k Γ F s) e).hom ((h.fibreSystem k s).map ((FundamentalGroupoid.map p).map γ) u))
      h₂.symm

variable [PathConnectedSpace E]

variable (k) in
/-- The system of local coefficients `ℋ^s(F; k)` represents the cohomology groups of the fibres. -/
def fibreValues (s : ℕ) : (h.chartSystem k).LocalValues s (h.fibreSystem k s) where
  equiv σ e he := (h.sheetEquiv k s (initialVertex e).as
    (congrArg (fun σ ↦ (initialVertex σ).as) he)).trans (absoluteEquiv k F s).symm
  symm_valueClass {n m} hn σ e e' he he' x := by
    obtain ⟨g, hg⟩ := (h.cover.toSSet_map_app_eq_iff (p := TopCat.ofHom p) e' e).1
      (he'.trans he.symm)
    have hg' (t : TopSimplex n) : singularSimplex e' t = g • singularSimplex e t :=
      (DFunLike.congr_fun (congrArg singularSimplex hg) t).symm
    have h₁ : (initialVertex e').as = g • (initialVertex e).as := by
      refine (congrArg FundamentalGroupoid.as (initialVertex_eq e')).trans
        ((hg' (StdSimplex.single 0)).trans (congrArg (g • ·) ?_))
      exact (congrArg FundamentalGroupoid.as (initialVertex_eq e)).symm
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    refine Eq.trans ?_ (h.valueClass_chart_smul e e' g hg' hn x).symm
    refine (absoluteEquiv k F s).injective ?_
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    refine Eq.trans ?_ (absoluteEquiv_fibreAct s g _).symm
    refine (h.sheetEquiv_smul s (initialVertex (X := TopCat.of E) e).as _ g h₁
      (congrArg (fun σ ↦ (initialVertex σ).as) he) _ _).trans (congrArg _ ?_)
    exact LinearEquiv.apply_symm_apply
      (h.sheetEquiv k s (initialVertex (X := TopCat.of E) e).as _) _
  equiv_map {m n} α σ e he he' y := by
    subst he
    refine congrArg (absoluteEquiv k F s).symm ?_
    have h₁ : inv (vertexTransport α.op ((TopCat.toSSet.map (TopCat.ofHom p)).app (op ⦋n⦌) e)) =
        (FundamentalGroupoid.map p).map (inv (vertexTransport α.op e)) := by
      rw [Functor.map_inv]
      exact congrArg (fun f ↦ inv f) (map_vertexTransport (TopCat.ofHom p) α.op e).symm
    refine (congrArg (fun f ↦ h.sheetEquiv k s (initialVertex e).as rfl
      ((h.fibreSystem k s).map f y)) h₁).trans ?_
    exact h.sheetEquiv_map s (inv (vertexTransport α.op e)) y

variable (k π) in
/-- The tower of the singular cochains of `W` over the skeleta of the singular complex of `B`. Its
spectral sequence is the Serre spectral sequence of `π : W → B`. -/
abbrev _root_.TopComb.WreathSquareSpectral.serreTower : RestrictionTower
    ((absolutePair W).singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) :=
  skeletalTower k (singularProj π)

variable (k) in
/-- **The second page of the Serre spectral sequence of an associated bundle**:
`E₂^{r,s} ≅ H^r(B; ℋ^s(F; k))`. -/
def pageEquiv (r s : ℕ) : ((serreTower k π).spectralSequence.page 2).X ((r : ℤ), (s : ℤ)) ≃ₗ[k]
    (h.fibreSystem k s).cohomology r :=
  (h.fibreValues k s).secondPageEquiv r

variable (k) in
/-- **The second page as group cohomology**: if `E` is contractible, then
`E₂^{r,s} ≅ H^r(Γ; H^s(F; k))`. -/
def pageEquivGroupCohomology [ContractibleSpace E] (r s : ℕ) :
    ((serreTower k π).spectralSequence.page 2).X ((r : ℤ), (s : ℤ)) ≃ₗ[k]
      groupCohomology (fibreRep k Γ F s) r :=
  (h.pageEquiv k r s).trans (h.cover.cohomologyIsoGroupCohomology (p := TopCat.ofHom p) k
    (fibreRep k Γ F s) r).toLinearEquiv

end IsAssociatedBundle

end TopComb.WreathSquareSpectral
