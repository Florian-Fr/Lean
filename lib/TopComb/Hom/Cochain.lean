module

public import TauCeti.Algebra.Homology.DerivedCategory.KProjective
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TopComb.Hom.CellComparison

/-!
# Cellular cochains of a complex of products of simplices

Let `K` be a complex of products of simplices with factors indexed by `V` and vertices in `W`, and
let `M` be a module over a commutative ring `R`. A cellular cochain of degree `n` is a function on
the cells of dimension `n` with values in `M`, and its coboundary is
`(δ f) η = ∑ [η : del η v w] f (del η v w)`, the sum over the facets of `η` with the incidence
numbers `[η : del η v w] = (-1)^(k + d)` of the standard orientations (`ProductComplex.facetSign`).

* `ProductComplex.cellCoboundary`, `ProductComplex.cellCochainComplex R K M`: the cochain complex.
* `ProductComplex.cellCoboundary_apply_eq_sum_incidence`, `ProductComplex.cellCoboundary_single`:
  the coboundary in terms of the incidence numbers; the coboundary of the cochain of a cell is the
  sum over the cells that have it as a facet.
* `ProductComplex.cellCochainIso`: the cochain complex is the dual of the cellular chain complex;
  `ProductComplex.cochainMap φ`: the cochain map given by a chain map `φ`.
* `ProductComplex.cellCohomologyIso`: its cohomology is the singular cohomology of the space with
  coefficients in `M`; `ProductComplex.cellCohomologyIso_naturality`: naturality for a continuous
  map with a cellular approximation.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory Limits Opposite TauCeti

namespace TopComb.ProductComplex

universe u

variable {V W V' W' V'' W'' : Type u} [Fintype V] [LinearOrder V] [LinearOrder W]
  [Fintype V'] [LinearOrder V'] [LinearOrder W'] [Fintype V''] [LinearOrder V''] [LinearOrder W'']
  {R : Type u} [CommRing R] {K : ProductComplex V W} {L : ProductComplex V' W'}
  {N : ProductComplex V'' W''} {M : ModuleCat.{u} R} {n : ℕ}

/-! ### The coboundary -/

omit [LinearOrder V] [LinearOrder W] in
open scoped Classical in
/-- The value of a cochain on a cell, or `0` if `θ` is not a cell of `K` of dimension `n`. -/
def cochainValue (f : K.Cell n → M) (θ : V → NonemptyFinset W) : M :=
  if h : θ ∈ K ∧ dim θ = n then f ⟨θ, h⟩ else 0

omit [LinearOrder V] [LinearOrder W] in
theorem cochainValue_of_mem (f : K.Cell n → M) {θ : V → NonemptyFinset W} (h : θ ∈ K)
    (hd : dim θ = n) : cochainValue f θ = f ⟨θ, h, hd⟩ := dite_eq_left ⟨h, hd⟩

omit [LinearOrder V] [LinearOrder W] in
/-- The value of a cochain on the chain of a cell. -/
theorem linearCombination_cellChain (f : K.Cell n → M) (θ : V → NonemptyFinset W) :
    Finsupp.linearCombination R f (cellChain R K n θ) = cochainValue f θ := by
  by_cases h : θ ∈ K ∧ dim θ = n
  · rw [cellChain_of_mem h.1 h.2, cochainValue_of_mem f h.1 h.2, Finsupp.linearCombination_single,
      one_smul]
  · rw [cellChain_of_notMem h, map_zero, cochainValue, dite_eq_right h]

variable (R K M n) in
/-- **The coboundary**: `(δ f) η = ∑ ± f (del η v w)`, the sum over the facets of `η` with the signs
of the standard orientations. -/
def cellCoboundary : (K.Cell n → M) →ₗ[R] (K.Cell (n + 1) → M) where
  toFun f η := ∑ p ∈ facetIndex η.1, facetSign η.1 p.1 p.2 • cochainValue f (del η.1 p.1 p.2)
  map_add' f g := by
    funext η
    simp only [Pi.add_apply, ← linearCombination_cellChain (R := R), ← sum_add_distrib, ← smul_add]
    refine sum_congr rfl fun p _ => congrArg _ ?_
    rw [← LinearMap.add_apply]
    congr 1
    exact cellChains_ext fun θ => by simp
  map_smul' a f := by
    funext η
    simp only [Pi.smul_apply, RingHom.id_apply, ← linearCombination_cellChain (R := R), smul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [smul_comm a]
    refine congrArg _ ?_
    rw [← LinearMap.smul_apply]
    congr 1
    exact cellChains_ext fun θ => by simp

theorem cellCoboundary_apply (f : K.Cell n → M) (η : K.Cell (n + 1)) :
    cellCoboundary R K M n f η =
      ∑ p ∈ facetIndex η.1, facetSign η.1 p.1 p.2 • cochainValue f (del η.1 p.1 p.2) := rfl

/-- The coboundary is dual to the boundary. -/
theorem linearCombination_cellCoboundary (f : K.Cell n → M) (x : K.Cell (n + 1) →₀ R) :
    Finsupp.linearCombination R (cellCoboundary R K M n f) x =
      Finsupp.linearCombination R f (cellBoundary R K n x) := by
  suffices h : Finsupp.linearCombination R (cellCoboundary R K M n f) =
      Finsupp.linearCombination R f ∘ₗ cellBoundary R K n from LinearMap.congr_fun h x
  refine cellChains_ext fun η => ?_
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, cellBoundary_single,
    map_sum, cellCoboundary_apply]
  exact sum_congr rfl fun p _ => by rw [map_zsmul, linearCombination_cellChain]

theorem cellCoboundary_cellCoboundary (f : K.Cell n → M) :
    cellCoboundary R K M (n + 1) (cellCoboundary R K M n f) = 0 := by
  funext η
  have h := linearCombination_cellCoboundary (cellCoboundary R K M n f) (Finsupp.single η 1)
  rw [Finsupp.linearCombination_single, one_smul] at h
  rw [h, linearCombination_cellCoboundary, cellBoundary_cellBoundary, map_zero]
  rfl

/-- The coboundary in terms of the incidence numbers. -/
theorem cellCoboundary_apply_eq_sum_incidence [Fintype (K.Cell n)] (f : K.Cell n → M)
    (η : K.Cell (n + 1)) :
    cellCoboundary R K M n f η = ∑ θ : K.Cell n, incidence θ.1 η.1 • f θ := by
  have h := linearCombination_cellCoboundary f (Finsupp.single η 1)
  rw [Finsupp.linearCombination_single, one_smul] at h
  rw [h, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_fintype _ _ fun θ => zero_smul R (f θ)).trans ?_
  exact sum_congr rfl fun θ _ => by rw [cellBoundary_single_apply, Int.cast_smul_eq_zsmul]

/-- The coboundary of the cochain with value `m` on the cell `θ` and `0` on the other cells: its
value on `η` is the incidence number of `θ` in `η` times `m`. -/
theorem cellCoboundary_single [DecidableEq (K.Cell n)] (θ : K.Cell n) (m : M)
    (η : K.Cell (n + 1)) :
    cellCoboundary R K M n (Pi.single θ m) η = incidence θ.1 η.1 • m := by
  have h := linearCombination_cellCoboundary (Pi.single θ m) (Finsupp.single η 1)
  rw [Finsupp.linearCombination_single, one_smul] at h
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum, sum_eq_single θ,
    Pi.single_eq_same, cellBoundary_single_apply, Int.cast_smul_eq_zsmul]
  · intro θ' _ hne
    rw [Pi.single_eq_of_ne hne, smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, zero_smul]

/-! ### The cochain complex -/

variable (R K M) in
/-- **The cellular cochain complex** of a complex of products of simplices for the standard
orientations, with coefficients in `M`. -/
def cellCochainComplex : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (K.Cell n → M))
    (fun n => ModuleCat.ofHom (cellCoboundary R K M n)) fun n => by
      ext1
      exact LinearMap.ext fun x => cellCoboundary_cellCoboundary x

variable (R K M n) in
@[simp] theorem cellCochainComplex_X :
    (cellCochainComplex R K M).X n = ModuleCat.of R (K.Cell n → M) := rfl

variable (R K M n) in
@[simp] theorem cellCochainComplex_d :
    (cellCochainComplex R K M).d n (n + 1) = ModuleCat.ofHom (cellCoboundary R K M n) :=
  CochainComplex.of_d (fun n => ModuleCat.of R (K.Cell n → M))
    (fun n => ModuleCat.ofHom (cellCoboundary R K M n)) n

theorem cellCochainComplex_d_apply (f : K.Cell n → M) :
    (cellCochainComplex R K M).d n (n + 1) f = cellCoboundary R K M n f := by
  rw [cellCochainComplex_d]
  rfl

variable (R K M n) in
/-- Functions on the cells are the linear maps on the chains. -/
def cochainEquiv : (K.Cell n → M) ≃ₗ[R] (ModuleCat.of R (K.Cell n →₀ R) ⟶ M) where
  toFun f := ModuleCat.ofHom (Finsupp.linearCombination R f)
  invFun g θ := g.hom (Finsupp.single θ 1)
  map_add' f g := by
    ext1
    exact cellChains_ext fun θ => by simp
  map_smul' a f := by
    ext1
    exact cellChains_ext fun θ => by simp
  left_inv f := by
    funext θ
    simp
  right_inv g := by
    ext1
    exact cellChains_ext fun θ => by simp

variable (R K M) in
/-- The cochain complex is the dual of the chain complex. -/
def cellCochainIso :
    cellCochainComplex R K M ≅
      (ChainComplex.linearYonedaFunctor R M).obj (op (cellChainComplex R K)) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cochainEquiv R K M n).toModuleIso) (by
    rintro n _ rfl
    ext1
    refine LinearMap.ext fun f => ModuleCat.hom_ext (cellChains_ext fun η => ?_)
    refine (congrArg (Finsupp.linearCombination R f)
      (cellChainComplex_d_apply (Finsupp.single η 1))).trans ?_
    refine (linearCombination_cellCoboundary f _).symm.trans ?_
    exact congrArg (fun g => Finsupp.linearCombination R g (Finsupp.single η 1))
      (cellCochainComplex_d_apply f).symm)

theorem cellCochainIso_hom_f_apply (f : K.Cell n → M) :
    (((cellCochainIso R K M).hom.f n) f : ModuleCat.of R (K.Cell n →₀ R) ⟶ M) =
      ModuleCat.ofHom (Finsupp.linearCombination R f) := rfl

theorem cellCochainIso_inv_f_apply (g : ModuleCat.of R (K.Cell n →₀ R) ⟶ M) (θ : K.Cell n) :
    (((cellCochainIso R K M).inv.f n) g : K.Cell n → M) θ = g.hom (Finsupp.single θ 1) := rfl

/-! ### Cochain maps -/

variable (M) in
/-- The cochain map given by a chain map: composition of the linear extensions of cochains with
`φ`. -/
def cochainMap (φ : cellChainComplex R K ⟶ cellChainComplex R L) :
    cellCochainComplex R L M ⟶ cellCochainComplex R K M :=
  (cellCochainIso R L M).hom ≫ (ChainComplex.linearYonedaFunctor R M).map φ.op ≫
    (cellCochainIso R K M).inv

/-- The value of the image of a cochain `f` on a cell `θ` is the value of the linear extension of
`f` on the chain `φ θ`. -/
theorem cochainMap_f_apply (φ : cellChainComplex R K ⟶ cellChainComplex R L) (f : L.Cell n → M)
    (θ : K.Cell n) : ((cochainMap M φ).f n f : K.Cell n → M) θ =
      Finsupp.linearCombination R f ((φ.f n).hom (Finsupp.single θ 1)) := rfl

theorem cochainMap_id : cochainMap M (𝟙 (cellChainComplex R K)) = 𝟙 _ := by
  rw [cochainMap, op_id, CategoryTheory.Functor.map_id]
  rw [Category.id_comp, Iso.hom_inv_id]

theorem cochainMap_comp (φ : cellChainComplex R K ⟶ cellChainComplex R L)
    (ψ : cellChainComplex R L ⟶ cellChainComplex R N) :
    cochainMap M (φ ≫ ψ) = cochainMap M ψ ≫ cochainMap M φ := by
  rw [cochainMap, cochainMap, cochainMap, op_comp, Functor.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-! ### Comparison with singular cohomology -/

section Comparison

variable [Fintype W] [Fintype W']

private instance (n : ℕ) : Projective ((cellChainComplex R K).X n) :=
  ModuleCat.projective_of_free (Finsupp.basisSingleOne (R := R) (ι := K.Cell n))

variable (R K M) in
/-- The comparison map from the singular cochains of the space to the cellular cochains. -/
def singularToCellCochain :
    (TopCat.of K.pointSet).singularCochainComplex (ModuleCat.of R R) R M ⟶
      cellCochainComplex R K M :=
  (ChainComplex.linearYonedaFunctor R M).map (cellToSingular R K).op ≫ (cellCochainIso R K M).inv

private theorem projective_singularChains (X : TopCat.{u}) (n : ℕ) :
    Projective (((singularChains R).obj X).X n) :=
  ⟨fun {E Y} f e _ => by
    let l (σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))) : ModuleCat.of R R ⟶ E :=
      Projective.factorThru (((TopCat.toSSet.obj X).ιChainComplex σ : ModuleCat.of R R ⟶ _) ≫ f) e
    refine ⟨ModuleCat.ofHom (chainsDesc fun σ => (l σ).hom (1 : R)), ?_⟩
    ext1
    refine singularChains_linearMap_ext fun σ => ?_
    refine (congrArg e.hom (chainsDesc_simplexChain_one _ σ)).trans ?_
    exact congrArg (fun g => g.hom (1 : R)) (Projective.factorThru_comp
      (((TopCat.toSSet.obj X).ιChainComplex σ : ModuleCat.of R R ⟶ _) ≫ f) e)⟩

theorem quasiIso_singularToCellCochain : QuasiIso (singularToCellCochain R K M) := by
  have h₁ := quasiIso_cellToSingular R K
  have h₃ := fun n => projective_singularChains (R := R) (TopCat.of K.pointSet) n
  have h₂ : QuasiIso ((ChainComplex.linearYonedaFunctor R M).map (cellToSingular R K).op) :=
    ChainComplex.quasiIso_linearYonedaFunctor_map_of_projective _ R M
  change QuasiIso ((ChainComplex.linearYonedaFunctor R M).map (cellToSingular R K).op ≫
    (cellCochainIso R K M).inv)
  infer_instance

variable (R K M) in
/-- **The cohomology of the cellular cochain complex is the singular cohomology** of the space, with
coefficients in `M`. -/
def cellCohomologyIso (n : ℕ) :
    (TopCat.of K.pointSet).singularCohomology (ModuleCat.of R R) R M n ≅
      (cellCochainComplex R K M).homology n :=
  have := quasiIso_singularToCellCochain (R := R) (K := K) (M := M)
  isoOfQuasiIsoAt (singularToCellCochain R K M) n

@[simp] theorem cellCohomologyIso_hom (n : ℕ) : (cellCohomologyIso R K M n).hom =
    HomologicalComplex.homologyMap (singularToCellCochain R K M) n := rfl

private theorem homologyMap_dual_comp_eq {X Y : ChainComplex (ModuleCat.{u} R) ℕ} {a b : X ⟶ Y}
    (h : Homotopy a b) {Z : CochainComplex (ModuleCat.{u} R) ℕ}
    (p : (ChainComplex.linearYonedaFunctor R M).obj (op X) ⟶ Z) (n : ℕ) :
    HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor R M).map a.op ≫ p) n =
      HomologicalComplex.homologyMap ((ChainComplex.linearYonedaFunctor R M).map b.op ≫ p) n := by
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact congrArg (· ≫ _) ((h.linearYonedaFunctorMap R M).homologyMap_eq n)

/-- **Naturality in cohomology**: if the chain map `φ` corresponds to the continuous map `f` up to a
chain homotopy, then the isomorphisms on cohomology are compatible with `f` and `φ`. -/
theorem cellCohomologyIso_naturality {φ : cellChainComplex R K ⟶ cellChainComplex R L}
    {f : TopCat.of K.pointSet ⟶ TopCat.of L.pointSet}
    (h : Homotopy (φ ≫ cellToSingular R L) (cellToSingular R K ≫ (singularChains R).map f))
    (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M) f n ≫
        (cellCohomologyIso R K M n).hom =
      (cellCohomologyIso R L M n).hom ≫ HomologicalComplex.homologyMap (cochainMap M φ) n := by
  rw [cellCohomologyIso_hom, cellCohomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp]
  have e₁ : TopCat.singularCochainComplexMap (R := ModuleCat.of R R) (k := R) (M := M) f ≫
      singularToCellCochain R K M = (ChainComplex.linearYonedaFunctor R M).map
        (cellToSingular R K ≫ (singularChains R).map f).op ≫ (cellCochainIso R K M).inv := by
    refine Eq.trans ?_ (congrArg (· ≫ (cellCochainIso R K M).inv)
      ((ChainComplex.linearYonedaFunctor R M).map_comp ((singularChains R).map f).op
        (cellToSingular R K).op).symm)
    exact (Category.assoc _ _ _).symm
  have e₂ : singularToCellCochain R L M ≫ cochainMap M φ =
      (ChainComplex.linearYonedaFunctor R M).map (φ ≫ cellToSingular R L).op ≫
        (cellCochainIso R K M).inv := by
    rw [op_comp, Functor.map_comp, singularToCellCochain, cochainMap]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _)
  rw [e₁, e₂]
  exact (homologyMap_dual_comp_eq h _ n).symm

/-- Naturality in homology. -/
theorem cellHomologyIso_naturality {φ : cellChainComplex R K ⟶ cellChainComplex R L}
    {f : TopCat.of K.pointSet ⟶ TopCat.of L.pointSet}
    (h : Homotopy (φ ≫ cellToSingular R L) (cellToSingular R K ≫ (singularChains R).map f))
    (n : ℕ) :
    HomologicalComplex.homologyMap φ n ≫ (cellHomologyIso R L n).hom =
      (cellHomologyIso R K n).hom ≫
        HomologicalComplex.homologyMap ((singularChains R).map f) n := by
  rw [cellHomologyIso_hom, cellHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, h.homologyMap_eq n]

end Comparison

end TopComb.ProductComplex
