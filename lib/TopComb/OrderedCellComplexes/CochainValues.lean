module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TopComb.Trisp.Cells
public import TopComb.Trisp.CohomologyClass

/-!
# Values of singular cocycles on the simplices of a trisp

Let `S` be a trisp (Δ-complex) with space `|S|`. A singular cochain of `|S|` has a value on each
simplex of `S`, namely its value on the characteristic map. This file describes the cohomology of
`|S|` by these values.

* `TopComb.GluingData.cellValues z`: the values of a singular cocycle `z` on the simplices of `S`;
* `TopComb.GluingData.cohomologyIsoSingular_cellValues`: they form a cocycle of `S`, and its class
  corresponds to the class of `z`. No condition on degenerate simplices is needed, because the
  faces of nondegenerate simplices of a trisp are nondegenerate;
* `TopComb.GluingData.homologyπ_eq_zero_of_cellValues`: a class is zero if the values of a cocycle
  of it vanish on all simplices of `S` of the given dimension;
* `TopComb.GluingData.exists_cellValues_add_coboundary`: the values can be changed by the coboundary
  of any cochain of `S` without changing the class;
* `TopComb.GluingData.cellValues_cupCycles`: the values of a cup product are the products of the
  values on the front and the back faces.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet TauCeti MonoidalCategory Convexity
open scoped Simplicial

namespace TopComb.GluingData

variable {S : GluingData.{u}} (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- Maps of simplicial sets from the simplicial set of a trisp are compatible with faces. -/
theorem map_app_ofSimplex {X : SSet.{u}} (χ : S.toSSet ⟶ X) {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) [Mono f]
    (s : S.Simplex n) :
    X.map f.op (χ.app (op ⦋n⦌) (ofSimplex s)) = χ.app (op ⦋m⦌) (ofSimplex (face f s)) :=
  (ConcreteCategory.congr_hom (χ.naturality f.op) (ofSimplex s)).symm.trans
    (congrArg (χ.app (op ⦋m⦌)) (toSSet_map_ofSimplex f s))

/-- The values of a cochain of a simplicial set `X` on the simplices of a trisp, for a map from the
simplicial set of the trisp to `X`. -/
def restrictCochain {X : SSet.{u}} (χ : S.toSSet ⟶ X) (n : ℕ) :
    (homCochainsSSet k M X).X n →ₗ[k] (S.Simplex n → M) where
  toFun φ s := cochainValuesEquiv k (ModuleCat.of k M) X n φ (χ.app (op ⦋n⦌) (ofSimplex s))
  map_add' φ ψ := by
    funext s
    exact congrFun (map_add (cochainValuesEquiv k (ModuleCat.of k M) X n) φ ψ) _
  map_smul' c φ := by
    funext s
    refine (cochainValuesEquiv_apply k (ModuleCat.of k M) X n (c • φ) _).trans ?_
    exact (congrArg (c • ·) (cochainValuesEquiv_apply k (ModuleCat.of k M) X n φ _)).symm

/-- The restriction of the cochains of a simplicial set `X` to the simplices of a trisp, for a map
from the simplicial set of the trisp to `X`. -/
def restrictCochains {X : SSet.{u}} (χ : S.toSSet ⟶ X) :
    homCochainsSSet k M X ⟶ S.cochains k M where
  f n := ModuleCat.ofHom (restrictCochain k M χ n)
  comm' := by
    rintro i j (rfl : i + 1 = j)
    rw [cochains_d]
    ext φ
    funext s
    refine (?_ : (∑ a : Fin (i + 2), (-1 : ℤ) ^ a.val •
      cochainValuesEquiv k (ModuleCat.of k M) X i φ
        (χ.app (op ⦋i⦌) (ofSimplex (face (SimplexCategory.δ a) s)))) = _)
    refine Eq.trans ?_ (cochainValuesEquiv_linearYonedaObj_d k (ModuleCat.of k M) X i φ _).symm
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact congrArg (fun y ↦ (-1 : ℤ) ^ a.val • cochainValuesEquiv k (ModuleCat.of k M) X i φ y)
      (map_app_ofSimplex χ (SimplexCategory.δ a) s).symm

/-- Restriction along a composition. -/
theorem restrictCochains_comp {X Y : SSet.{u}} (χ : S.toSSet ⟶ X) (ψ : X ⟶ Y) :
    restrictCochains k M (χ ≫ ψ) = SSet.cochainComplexMap ψ ≫ restrictCochains k M χ := by
  ext n φ
  funext s
  exact (cochainValuesEquiv_chainComplexMap k (ModuleCat.of k M) X ψ n φ _).symm

/-- The extension by zero to the degenerate simplices, followed by the restriction, is the
identity. -/
theorem homChainsToSSet_restrictCochains :
    S.homChainsToSSet k M ≫ restrictCochains k M (𝟙 S.toSSet) = (S.cochainsIso k M).hom := by
  ext n φ
  funext s
  exact values_homChainsToSSet k M φ s

/-- The map from the singular cohomology of the space of a trisp to the cohomology of the trisp
given by the values on the characteristic maps. -/
def cellClass (n : ℕ) : S.Space.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k M) n ⟶
    ModuleCat.of k (S.cohomology k M n) :=
  HomologicalComplex.homologyMap (restrictCochains k M (desc S.toSingular)) n ≫
    (S.cohomologyCochainsIso k M n).hom

/-- The characteristic maps, followed by the homeomorphism from the space of a trisp to the
realization of its simplicial set, are the unit of the adjunction. -/
theorem desc_toSingular_comp (S : GluingData.{u}) :
    desc S.toSingular ≫ TopCat.toSSet.map (realizationIso S).hom =
      sSetTopAdj.unit.app S.toSSet := by
  have h := unit_comp_fromRealization S
  rw [← h, Category.assoc, ← CategoryTheory.Functor.map_comp]
  refine (congrArg (fun f ↦ sSetTopAdj.unit.app S.toSSet ≫ TopCat.toSSet.map f)
    (realizationIso S).inv_hom_id).trans ?_
  rw [CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The values on the characteristic maps give the inverse of the isomorphism of the cohomology of
a trisp with the singular cohomology of its space. -/
theorem cohomologyIsoSingular_hom_cellClass (n : ℕ) :
    (S.cohomologyIsoSingular k M n).hom ≫ cellClass k M n = 𝟙 _ := by
  have h1 : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (realizationIso S).hom n ≫
        HomologicalComplex.homologyMap (restrictCochains k M (desc S.toSingular)) n =
      (singularCohomologyIsoSSet k M S.toSSet n).hom ≫
        HomologicalComplex.homologyMap (restrictCochains k M (𝟙 S.toSSet)) n := by
    refine (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ _))
    refine congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n) ?_
    refine (restrictCochains_comp k M _ _).symm.trans
      (Eq.trans ?_ (restrictCochains_comp k M _ _))
    rw [desc_toSingular_comp, Category.id_comp]
  have h2 : HomologicalComplex.homologyMap (S.homChainsToSSet k M) n ≫
      HomologicalComplex.homologyMap (restrictCochains k M (𝟙 S.toSSet)) n =
        HomologicalComplex.homologyMap (S.cochainsIso k M).hom n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      (congrArg (fun φ ↦ HomologicalComplex.homologyMap φ n)
        (homChainsToSSet_restrictCochains k M))
  change ((S.cohomologyIsoSSet k M n).hom ≫ (singularCohomologyIsoSSet k M S.toSSet n).inv ≫
    TopCat.singularCohomologyMap (realizationIso S).hom n) ≫
      HomologicalComplex.homologyMap (restrictCochains k M (desc S.toSingular)) n ≫
        (S.cohomologyCochainsIso k M n).hom = _
  rw [Category.assoc, Category.assoc, reassoc_of% h1, Iso.inv_hom_id_assoc]
  change ((S.cohomologyIso k M n).inv ≫
    HomologicalComplex.homologyMap (S.homChainsToSSet k M) n) ≫ _ = _
  rw [Category.assoc, reassoc_of% h2]
  exact (S.cohomologyIso k M n).inv_hom_id

variable {k M}

/-- The **values of a singular cocycle** of the space of a trisp on the simplices of the trisp. -/
def cellValues {n : ℕ} (z : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles n)
    (s : S.Simplex n) : M :=
  cocycleValues k M z ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s))

/-- **Singular cocycles and cocycles of a trisp.** The values of a singular cocycle on the
simplices of a trisp form a cocycle of the trisp, and its class corresponds to the class of the
singular cocycle. -/
theorem cohomologyIsoSingular_cellValues {n : ℕ}
    (z : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles n) :
    ∃ hc : cellValues z ∈ S.cocycles k M n,
      (S.cohomologyIsoSingular k M n).hom (cocycleClass k M ⟨cellValues z, hc⟩) =
        (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ n z := by
  let φ := restrictCochains k M (desc S.toSingular)
  let w := HomologicalComplex.cyclesMap φ n z
  have hw : (S.cochains k M).iCycles n w = cellValues z :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
  have hc : (S.cochains k M).iCycles n w ∈ S.cocycles k M n := by
    have h := ConcreteCategory.congr_hom ((S.cochains k M).iCycles_d n (n + 1)) w
    rw [cochains_d] at h
    exact h
  refine ⟨hw ▸ hc, ?_⟩
  have h1 : cellClass k M n ((homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ n z) =
      cocycleClass k M ⟨cellValues z, hw ▸ hc⟩ := by
    refine (congrArg (S.cohomologyCochainsIso k M n).hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z)).trans ?_
    exact (cohomologyCochainsIso_homologyπ k M w hc).trans
      (congrArg (cocycleClass k M) (Subtype.ext hw))
  have h2 : cellClass k M n ≫ (S.cohomologyIsoSingular k M n).hom = 𝟙 _ := by
    rw [← cancel_epi (S.cohomologyIsoSingular k M n).hom, ← Category.assoc,
      cohomologyIsoSingular_hom_cellClass, Category.id_comp, Category.comp_id]
  rw [← h1]
  exact ConcreteCategory.congr_hom h2 _

/-- **A class vanishes if the values of a cocycle of it vanish** on the simplices of the trisp. -/
theorem homologyπ_eq_zero_of_cellValues {n : ℕ}
    (z : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles n)
    (h : ∀ s : S.Simplex n, cellValues z s = 0) :
    (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ n z = 0 := by
  obtain ⟨hc, hz⟩ := cohomologyIsoSingular_cellValues z
  rw [← hz, show (⟨cellValues z, hc⟩ : S.cocycles k M n) = 0 from Subtype.ext (funext h)]
  exact map_zero _

/-- Every simplex has interior points. -/
theorem exists_isInterior (n : ℕ) : ∃ t : StdSimplex ℝ (Fin (n + 1)), IsInterior t :=
  ⟨StdSimplex.barycenter, fun i ↦ by
    simp only [StdSimplex.weights_barycenter_apply, Fintype.card_fin]
    positivity⟩

/-- Different simplices of a trisp have different characteristic maps. -/
theorem injective_desc_toSingular (n : ℕ) : Function.Injective fun s : S.Simplex n ↦
    (desc S.toSingular).app (op ⦋n⦌) (ofSimplex s) := by
  intro s s' h
  have h' := (desc_ofSimplex S.toSingular s).symm.trans (h.trans (desc_ofSimplex S.toSingular s'))
  have h'' := congrArg (TopCat.toSSetObjEquiv S.Space (op ⦋n⦌)) h'
  obtain ⟨t, ht⟩ := exists_isInterior n
  have h3 := point_injective_of_isInterior ht ht (DFunLike.congr_fun h'' t)
  simpa using h3

/-- The values of a singular cocycle can be changed by the coboundary of a cochain of the trisp
without changing the class. -/
theorem exists_cellValues_add_coboundary {n : ℕ}
    (z : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles (n + 1)) (b : S.Simplex n → M) :
    ∃ z' : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles (n + 1),
      (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ (n + 1) z' =
        (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ (n + 1) z ∧
      cellValues z' = cellValues z + S.coboundary k M n b := by
  let C := homCochainsSSet k M (TopCat.toSSet.obj S.Space)
  let g := Function.extend (fun s : S.Simplex n ↦
    (desc S.toSingular).app (op ⦋n⦌) (ofSimplex s)) b 0
  let φ : C.X n := (cochainValuesEquiv k (ModuleCat.of k M) (TopCat.toSSet.obj S.Space) n).symm g
  have hφ : restrictCochain k M (desc S.toSingular) n φ = b := by
    funext s
    refine (congrFun (LinearEquiv.apply_symm_apply _ g) _).trans ?_
    exact (injective_desc_toSingular n).extend_apply b 0 s
  refine ⟨z + C.toCycles n (n + 1) φ, ?_, ?_⟩
  · rw [map_add]
    exact (congrArg _ (ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ n (n + 1)) φ)).trans
      (add_zero _)
  · funext s
    have h1 : C.iCycles (n + 1) (z + C.toCycles n (n + 1) φ) =
        C.iCycles (n + 1) z + C.d n (n + 1) φ := by
      rw [map_add]
      exact congrArg _ (ConcreteCategory.congr_hom (C.toCycles_i n (n + 1)) φ)
    have h2 := ConcreteCategory.congr_hom
      ((restrictCochains k M (desc S.toSingular)).comm n (n + 1)) φ
    rw [cochains_d] at h2
    have h3 : cochainValuesEquiv k (ModuleCat.of k M) (TopCat.toSSet.obj S.Space) (n + 1)
        (C.d n (n + 1) φ) ((desc S.toSingular).app (op ⦋n + 1⦌) (ofSimplex s)) =
          S.coboundary k M n b s := by
      rw [← hφ]
      exact (congrFun h2 s).symm
    refine (congrArg (fun f ↦ restrictCochain k M (desc S.toSingular) (n + 1) f s) h1).trans ?_
    refine (congrFun (map_add (restrictCochain k M (desc S.toSingular) (n + 1)) _ _) s).trans ?_
    exact congrArg (cellValues z s + ·) h3

/-! ### Cup products -/

instance mono_subinterval {n : ℕ} (j l : ℕ) (h : j + l ≤ n) :
    Mono (SimplexCategory.subinterval (n := n) j l h) :=
  SimplexCategory.mono_iff_injective.2 fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab
    change a.1 + j = b.1 + j at this
    omega)

/-- **The values of a cup product** of singular cocycles on a simplex of a trisp are the products of
the values on the front face and on the back face. -/
theorem cellValues_cupCycles {p q n : ℕ} (h : p + q = n)
    (z : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles p)
    (w : (homCochainsSSet k k (TopCat.toSSet.obj S.Space)).cycles q) (s : S.Simplex n) :
    cellValues (TauCeti.ChainComplex.cupCycles k
        (S.Space.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom p q n h z w) s =
      cellValues z (face (SimplexCategory.subinterval 0 p (by omega)) s) *
        cellValues w (face (SimplexCategory.subinterval p q (by omega)) s) := by
  rw [cellValues, cocycleValues, TauCeti.ChainComplex.iCycles_cupCycles]
  refine (TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal S.Space k p q n h
    ((homCochainsSSet k k (TopCat.toSSet.obj S.Space)).iCycles p z)
    ((homCochainsSSet k k (TopCat.toSSet.obj S.Space)).iCycles q w)
    ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s))).trans ?_
  rw [map_app_ofSimplex, map_app_ofSimplex]
  rfl

/-- The cocycle of the unit class has the value `1` on all vertices. -/
theorem cellValues_constSingularCocycle (s : S.Simplex 0) :
    cellValues (S := S) (k := k) (M := k)
      (S.Space.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{u} k)))) s = 1 := by
  rw [cellValues, cocycleValues]
  refine (cochainValuesEquiv_apply k (ModuleCat.of k k) _ 0 _ _).trans ?_
  have h := (TopCat.toSSet.obj S.Space).ιChainComplex_constCochain (𝟙 (𝟙_ (ModuleCat.{u} k)))
    ((desc S.toSingular).app (op ⦋0⦌) (ofSimplex s))
  rw [← TopCat.iCycles_constSingularCocycle (k := k)] at h
  exact congrArg (fun f ↦ f.hom (1 : k)) h

end TopComb.GluingData
