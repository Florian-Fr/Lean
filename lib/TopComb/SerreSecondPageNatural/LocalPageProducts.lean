module

public import TopComb.SerreSecondPageNatural.BaseModule
public import TopComb.SerreSecondPageNatural.LocalPages
public import TopComb.SerreSecondPageNatural.LocalProducts

/-!
# Products on the second page with local coefficients

Consider the products `E_r^{p,q}(E₁, Z₁) × E_r^{p',q'}(E₂, Z₂) → E_r^{p + p',q + q'}(E₃, Z₃)` over
the singular simplicial set of a space `Y`, and systems of local coefficients `L₁`, `L₂`, `L₃` on
`Y` that represent the cohomology groups of the fibres in the degrees `q`, `q'` and `q + q'`. If a
pairing `μ : L₁ ⊗ L₂ → L₃` corresponds to the product in the cohomology of the fibres, the product
on the second page is `(-1)^{q p'}` times the cup product with local coefficients
`Hᵖ(Y; L₁) × H^{p'}(Y; L₂) → H^{p + p'}(Y; L₃)`
(`TopComb.ChartSystem.LocalValues.secondPageEquiv_pageProduct`).

The cohomology with coefficients in the constant system is singular cohomology
(`TopComb.constantCohomologyEquiv`), and the action of `H^*(Y; k)` on the second page is the cup
product `H^s(Y; k) × Hᵖ(Y; L) → H^{s + p}(Y; L)`
(`TopComb.ChartSystem.LocalValues.secondPageEquiv_baseAction`). For trivial action on the cohomology
of the fibres the isomorphism with local coefficients agrees with the one for constant coefficients
(`TopComb.ChartSystem.LocalValues.cohomologyCoefficientMap_secondPageEquiv`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb

variable {k : Type} [CommRing k] {Y : TopCat.{0}}

local notation "kk" => ModuleCat.of k k

/-! ### The constant system -/

section Constant

variable (Y) (M : ModuleCat.{0} k)

/-- The singular cochains with values in a module `M` are the cochains with values in the constant
system of local coefficients `M`. -/
def constantCochainIso :
    moduleCochains (TopCat.toSSet.obj Y) M ≅ cochainComplex ((constantFunctor Y).obj M) :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ (moduleValues _ M p).toModuleIso ≪≫
      (cochainComplexXIso ((constantFunctor Y).obj M) p).symm) (by
    rintro p _ rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ cochainComplex_ext _ fun σ ↦ ?_)
    refine (cochainComplex_d_eval_constant M p _ σ).trans ?_
    refine Eq.trans ?_ (cochainComplexXIso_inv_eval ((constantFunctor Y).obj M) (p + 1)
      (moduleValues _ M (p + 1) ((moduleCochains (TopCat.toSSet.obj Y) M).d p (p + 1) x)) σ).symm
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_)
      (congrFun (moduleValues_d x) σ).symm
    exact cochainComplexXIso_inv_eval ((constantFunctor Y).obj M) p (moduleValues _ M p x) _)

theorem cochainComplexEval_constantCochainIso {p : ℕ}
    (x : (moduleCochains (TopCat.toSSet.obj Y) M).X p) (σ : (TopCat.toSSet.obj Y) _⦋p⦌) :
    cochainComplexEval ((constantFunctor Y).obj M) p σ ((constantCochainIso Y M).hom.f p x) =
      moduleValues _ M p x σ :=
  cochainComplexXIso_inv_eval ((constantFunctor Y).obj M) p (moduleValues _ M p x) σ

/-- **Cohomology with constant coefficients.** The cohomology with values in the constant system of
local coefficients `M` is singular cohomology with coefficients in `M`. -/
def constantCohomologyEquiv (p : ℕ) :
    Y.singularCohomology kk k M p ≃ₗ[k] cohomology ((constantFunctor Y).obj M) p :=
  ((homologyFunctor _ _ p).mapIso (constantCochainIso Y M)).toLinearEquiv

variable {M}

/-- A normalized cocycle with values in a module as a cocycle with values in the constant system. -/
def constantCocycle {p : ℕ} (a : normalizedCocycles (TopCat.toSSet.obj Y) M p) :
    localCocycles ((constantFunctor Y).obj M) p :=
  ⟨(constantCochainIso Y M).hom.f p ((moduleValues _ M p).symm a.1), fun σ hσ ↦ by
    rw [cochainComplexEval_constantCochainIso, LinearEquiv.apply_symm_apply]
    exact a.2.1 σ hσ, d_f_eq_zero _ (d_moduleValues_symm a.2.2)⟩

theorem cochainComplexEval_constantCocycle {p : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj Y) M p) (σ : (TopCat.toSSet.obj Y) _⦋p⦌) :
    cochainComplexEval ((constantFunctor Y).obj M) p σ (constantCocycle Y a).1 = a.1 σ := by
  refine (cochainComplexEval_constantCochainIso Y M _ σ).trans ?_
  rw [LinearEquiv.apply_symm_apply]

theorem constantCohomologyEquiv_normalizedClass {p : ℕ}
    (a : normalizedCocycles (TopCat.toSSet.obj Y) M p) :
    constantCohomologyEquiv Y M p (normalizedClass _ M p a) =
      localClass _ p (constantCocycle Y a) :=
  homologyMap_kerClass _ _ _

end Constant

namespace ChartSystem.LocalValues

/-! ### Products -/

section Products

variable {P₁ P₂ P₃ Q₁ Q₂ Q₃ : SSetPair.{0}} {π₁ : P₁.right ⟶ TopCat.toSSet.obj Y}
  {π₂ : P₂.right ⟶ TopCat.toSSet.obj Y} {π₃ : P₃.right ⟶ TopCat.toSSet.obj Y}
  {G₁ G₂ G₃ : Type} {act₁ : G₁ → (Q₁ ⟶ Q₁)} {act₂ : G₂ → (Q₂ ⟶ Q₂)} {act₃ : G₃ → (Q₃ ⟶ Q₃)}
  {S₁ : ChartSystem k π₁ act₁} {S₂ : ChartSystem k π₂ act₂} {S₃ : ChartSystem k π₃ act₃}
  {q q' Q : ℕ} {L₁ L₂ L₃ : LocalCoefficientSystem.{0, 0, 0} k Y}

/-- A pairing of systems of local coefficients corresponds to the product in the cohomology of the
fibres: for every chart `T₃` of the third system there are charts `T₁` and `T₂` over the same
simplex with `g₁ ∘ T₃ = T₁ ∘ (id × f₁)` and `g₂ ∘ T₃ = T₂ ∘ (id × f₂)`, for which the pairing is the
product. -/
def IsPairing (V₁ : S₁.LocalValues q L₁) (V₂ : S₂.LocalValues q' L₂) (V₃ : S₃.LocalValues Q L₃)
    (m : PairProduct P₁ P₂ P₃) (f : PairProduct Q₁ Q₂ Q₃) (hQ : q + q' = Q)
    (μ : L₁ ⊗ L₂ ⟶ L₃) : Prop :=
  ∀ {R : ℕ} (e : S₃.total _⦋R⦌), ∃ (e₁ : S₁.total _⦋R⦌) (e₂ : S₂.total _⦋R⦌)
    (h₁ : S₁.proj.app (op ⦋R⦌) e₁ = S₃.proj.app (op ⦋R⦌) e)
    (h₂ : S₂.proj.app (op ⦋R⦌) e₂ = S₃.proj.app (op ⦋R⦌) e),
      (S₃.chart e).toHom ≫ m.fst = Δ[R] ◁ f.fst ≫ (S₁.chart e₁).toHom ∧
      (S₃.chart e).toHom ≫ m.snd = Δ[R] ◁ f.snd ≫ (S₂.chart e₂).toHom ∧
      ∀ u v, V₃.equiv _ e rfl (fibrePairing μ _ u v) =
        f.relProduct hQ (V₁.equiv _ e₁ h₁ u) (V₂.equiv _ e₂ h₂ v)

/-- The value on a face, in terms of any chart over the simplex. -/
theorem equiv_localFace {P Q : SSetPair.{0}} {π : P.right ⟶ TopCat.toSSet.obj Y} {G : Type}
    {act : G → (Q ⟶ Q)} {S : ChartSystem k π act} {L : LocalCoefficientSystem.{0, 0, 0} k Y}
    (V : S.LocalValues q L) {p n N : ℕ} (hn : p + q = n) (x : filteredCochains k π 1 p n)
    (α : ⦋p⦌ ⟶ ⦋N⦌) (σ : (TopCat.toSSet.obj Y) _⦋N⦌) (e : S.total _⦋N⦌)
    (h : S.proj.app (op ⦋N⦌) e = σ) :
    V.equiv σ e h (localFace L α σ (V.valueCochain hn x)) =
      (S.chart (S.total.map α.op e)).valueClass hn x := by
  have h' : S.proj.app (op ⦋p⦌) (S.total.map α.op e) = (TopCat.toSSet.obj Y).map α.op σ :=
    (NatTrans.naturality_apply S.proj α.op e).trans (congrArg _ h)
  exact (V.equiv_map α σ e h h' _).trans (V.equiv_valueCochain hn x _ _ h')

variable {V₁ : S₁.LocalValues q L₁} {V₂ : S₂.LocalValues q' L₂} {V₃ : S₃.LocalValues Q L₃}
  {m : PairProduct P₁ P₂ P₃} {f : PairProduct Q₁ Q₂ Q₃} {hQ : q + q' = Q} {μ : L₁ ⊗ L₂ ⟶ L₃}
  (hμ : IsPairing V₁ V₂ V₃ m f hQ μ) (hm : m.IsOver π₁ π₂ π₃)

include hμ

/-- **The classes of a product**, as cochains with values in the local coefficients. -/
theorem valueCochain_filteredProduct {p p' R n n' N : ℕ} (hR : p + p' = R) (hn : p + q = n)
    (hn' : p' + q' = n') (hN : n + n' = N) (hN' : R + Q = N) (x : filteredCochains k π₁ 1 p n)
    (y : filteredCochains k π₂ 1 p' n') :
    V₃.valueCochain hN' (PairProduct.filteredProduct hm 1 hR hN x y) = (-1 : ℤ) ^ (q * p') •
      localCup μ hR (V₁.valueCochain hn x) (V₂.valueCochain hn' y) := by
  refine cochainComplex_ext L₃ fun σ ↦ ?_
  obtain ⟨e, rfl⟩ := S₃.surjective σ
  obtain ⟨e₁, e₂, h₁, h₂, hc₁, hc₂, h⟩ := hμ e
  refine (V₃.equiv _ e rfl).injective ?_
  have hT : SimplexChart.IsProduct m f hR (S₃.chart e)
      (S₁.chart (simplexFront p (by omega) e₁)) (S₂.chart (simplexBack p p' hR.le e₂)) := by
    constructor
    · rw [hc₁, simplexFront, S₁.chart_map, whisker_exchange_assoc]
    · rw [hc₂, simplexBack, S₂.chart_map, whisker_exchange_assoc]
  rw [V₃.equiv_valueCochain, map_zsmul, map_zsmul, cochainComplexEval_localCup, h,
    V₁.equiv_localFace, V₂.equiv_localFace]
  exact SimplexChart.valueClass_filteredProduct hm hT hn hn' hQ hN hN' x y

/-- **Products on the second page with local coefficients.** Let the pairing `μ : L₁ ⊗ L₂ → L₃`
correspond to the product in the cohomology of the fibres. The product
`E₂^{p,q} × E₂^{p',q'} → E₂^{p + p',q + q'}` corresponds to `(-1)^{q p'}` times the cup product
`Hᵖ(Y; L₁) × H^{p'}(Y; L₂) → H^{p + p'}(Y; L₃)`. -/
theorem secondPageEquiv_pageProduct {p p' R : ℕ} (hR : p + p' = R)
    (u : ((skeletalTower k π₁).spectralSequence.page 2).X ((p : ℤ), (q : ℤ)))
    (v : ((skeletalTower k π₂).spectralSequence.page 2).X ((p' : ℤ), (q' : ℤ))) :
    V₃.secondPageEquiv R (PairProduct.pageProduct hm 2 one_le_two hR hQ u v) =
      (-1 : ℤ) ^ (q * p') •
        localCupProduct μ hR (V₁.secondPageEquiv p u) (V₂.secondPageEquiv p' v) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π₁ 2 one_le_two p q _ rfl u
  obtain ⟨y, rfl⟩ := surjective_filteredPageClass k π₂ 2 one_le_two p' q' _ rfl v
  have h := PairProduct.pageProduct_filteredPageClass hm 2 one_le_two hR hQ rfl rfl rfl
    (by omega : R + Q = p + q + (p' + q')) x y
  refine (congrArg _ h).trans ?_
  rw [secondPageEquiv_filteredPageClass, secondPageEquiv_filteredPageClass,
    secondPageEquiv_filteredPageClass, localCupProduct_localClass, ← map_zsmul]
  exact congrArg _ (Subtype.ext (valueCochain_filteredProduct hμ hm hR rfl rfl rfl _
    (toOne one_le_two x) (toOne one_le_two y)))

end Products

/-! ### The module structure -/

section Module

variable {P Q : SSetPair.{0}} {π : P.right ⟶ TopCat.toSSet.obj Y} {G : Type} {act : G → (Q ⟶ Q)}
  {S : ChartSystem k π act} {q : ℕ} {L : LocalCoefficientSystem.{0, 0, 0} k Y}
  (V : S.LocalValues q L)

/-- **The module structure on the second page with local coefficients.** The isomorphism
`E₂^{p,q} ≅ Hᵖ(Y; L)` maps the product of `a ∈ H^s(Y; k)` and `u` to the cup product of `a` with the
image of `u`, for the scalar multiplication of `k` on the fibres of `L`. -/
theorem secondPageEquiv_baseAction {s p R : ℕ} (hR : s + p = R)
    (a : Y.singularCohomology kk k kk s)
    (u : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    V.secondPageEquiv R (baseAction k π 2 le_rfl hR q a u) =
      localCupProduct (L₁ := (constantFunctor Y).obj kk) (λ_ L).hom hR
        (constantCohomologyEquiv Y kk s a) (V.secondPageEquiv p u) := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π 2 one_le_two p q _ rfl u
  have h := baseAction_filteredPageClass 2 le_rfl hR rfl rfl (by omega) a x
  refine (congrArg _ h).trans ?_
  rw [secondPageEquiv_filteredPageClass, secondPageEquiv_filteredPageClass,
    constantCohomologyEquiv_normalizedClass]
  refine Eq.trans ?_ (localCupProduct_localClass (L₁ := (constantFunctor Y).obj kk) (λ_ L).hom hR
    (constantCocycle Y a) (V.valueCocycle rfl x)).symm
  refine congrArg _ (Subtype.ext (cochainComplex_ext L fun σ ↦ ?_))
  obtain ⟨e, rfl⟩ := S.surjective σ
  refine (V.equiv _ e rfl).injective ((V.equiv_valueCochain _ _ _ e rfl).trans ?_)
  refine (S.valueClass_baseAction hR rfl rfl _ e a (toOne one_le_two x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (cochainComplexEval_localCup
    (L₁ := (constantFunctor Y).obj kk) (λ_ L).hom hR _ _ _)).symm
  have h₁ : localFace ((constantFunctor Y).obj kk)
      (SimplexCategory.subinterval 0 s (by omega)) (S.proj.app (op ⦋R⦌) e)
        (constantCocycle Y a).1 = a.1 (simplexFront s (by omega) (S.proj.app (op ⦋R⦌) e)) := by
    refine (localFace_apply _ _ _ _).trans ?_
    rw [constantFunctor_obj_map]
    exact cochainComplexEval_constantCocycle Y a _
  refine Eq.trans ?_ (congrArg (V.equiv _ e rfl) ((congrArg (fun r ↦ fibrePairing _ _ r _)
    h₁).trans (ModuleCat.MonoidalCategory.leftUnitor_hom_apply _ _))).symm
  rw [map_smul]
  exact congrArg _ (V.equiv_localFace rfl _ _ _ e rfl).symm

/-- **Comparison for trivial action.** If the operation on the cohomology of the fibres is trivial
and `η` is the homomorphism from `L` to the constant system `H^q(Y, D; k)` given by the values for
the charts, `η` maps the class for local coefficients to the class for constant coefficients. -/
theorem cohomologyCoefficientMap_secondPageEquiv (hact : invariants act k q = ⊤)
    (η : L ⟶ (constantFunctor Y).obj ((relCochains k Q).homology q))
    (hη : ∀ {p : ℕ} (e : S.total _⦋p⦌) (y : L.obj (initialVertex (S.proj.app (op ⦋p⦌) e))),
      η.app _ y = V.equiv _ e rfl y) (p : ℕ)
    (u : ((skeletalTower k π).spectralSequence.page 2).X ((p : ℤ), (q : ℤ))) :
    cohomologyCoefficientMap η p (V.secondPageEquiv p u) =
      constantCohomologyEquiv Y _ p (S.moduleSecondPageEquiv p q hact u) := by
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k π 2 one_le_two p q _ rfl u
  rw [secondPageEquiv_filteredPageClass, moduleSecondPageEquiv_filteredPageClass,
    cohomologyCoefficientMap_localClass, constantCohomologyEquiv_normalizedClass]
  refine congrArg _ (Subtype.ext (cochainComplex_ext _ fun σ ↦ ?_))
  obtain ⟨e, rfl⟩ := S.surjective σ
  refine (cochainComplexCoefficientMap_eval η p _ _).trans ((hη e _).trans ?_)
  refine (V.equiv_valueCochain rfl _ _ e rfl).trans ?_
  refine Eq.trans ?_ (cochainComplexEval_constantCocycle Y _ _).symm
  exact (S.valueFunction_proj rfl hact (toOne one_le_two x) e).symm

end Module

end ChartSystem.LocalValues

end TopComb
