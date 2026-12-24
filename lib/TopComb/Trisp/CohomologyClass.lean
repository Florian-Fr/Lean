module

public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TopComb.Trisp.Cohomology

/-!
# Cohomology classes of trisps given by cochains

Let `S` be a trisp. A function `c` on the `n`-simplices of `S` with vanishing coboundary has a class
in the cohomology of `S` (`TopComb.GluingData.cocycleClass`). This file compares this class with
the classes of cocycles of the simplicial set of `S` and of singular cocycles of the space of `S`.

* `TopComb.GluingData.cohomologyIsoSSet_cocycleClass`: if a cocycle `z` of the simplicial set of `S`
  vanishes on the degenerate simplices and has the values `c` on the simplices of `S`, then `c` is a
  cocycle, and its class corresponds to the class of `z`;
* `TopComb.GluingData.cohomologyIsoSingular_cocycleClass`: the same for a singular cocycle of the
  realization, evaluated on the characteristic maps of the simplices.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits Opposite SSet TauCeti
open scoped Simplicial

namespace TopComb.GluingData

variable {S : GluingData.{u}} (k : Type u) [CommRing k] (M : Type u) [AddCommGroup M] [Module k M]

/-- The class of a cycle under the isomorphism `shortComplexHomologyIso`. -/
theorem shortComplexHomologyIso_homologyπ (K : ShortComplex (ModuleCat.{u} k))
    (Z B : Submodule k K.X₂) (hZ : Z = LinearMap.ker K.g.hom) (hB : B = LinearMap.range K.f.hom)
    (z : K.cycles) (hz : K.iCycles z ∈ Z) :
    (shortComplexHomologyIso k K Z B hZ hB).hom (K.homologyπ z) =
      Submodule.Quotient.mk ⟨K.iCycles z, hz⟩ := by
  subst hZ hB
  have h := ConcreteCategory.congr_hom K.π_moduleCatCyclesIso_hom z
  have h' := ConcreteCategory.congr_hom K.moduleCatCyclesIso_hom_i z
  rw [shortComplexHomologyIso, Iso.trans_hom, ModuleCat.comp_apply,
    show K.moduleCatHomologyIso.hom (K.homologyπ z) =
      K.moduleCatLeftHomologyData.π (K.moduleCatCyclesIso.hom z) from h]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h')

/-- The **class of a cocycle** in the cohomology of a trisp. -/
def cocycleClass {n : ℕ} (c : S.cocycles k M n) : S.cohomology k M n := Submodule.Quotient.mk c

/-- The class of a cycle of the simplicial cochain complex. -/
theorem cohomologyCochainsIso_homologyπ {n : ℕ} (z : (S.cochains k M).cycles n)
    (hz : (S.cochains k M).iCycles n z ∈ S.cocycles k M n) :
    (S.cohomologyCochainsIso k M n).hom ((S.cochains k M).homologyπ n z) =
      cocycleClass k M ⟨(S.cochains k M).iCycles n z, hz⟩ :=
  shortComplexHomologyIso_homologyπ k _ _ _ _ _ z hz

variable (S) in
/-- The complex of homomorphisms from the simplicial chain complex of a trisp to `M`. -/
abbrev homCochains : CochainComplex (ModuleCat.{u} k) ℕ :=
  (S.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)

/-- The class of a cycle of the complex of homomorphisms from the simplicial chain complex. -/
theorem cohomologyIso_homologyπ {n : ℕ} (z : (S.homCochains k M).cycles n)
    (hz : cochainEquiv k M n ((S.homCochains k M).iCycles n z) ∈ S.cocycles k M n) :
    (S.cohomologyIso k M n).hom ((S.homCochains k M).homologyπ n z) =
      cocycleClass k M ⟨cochainEquiv k M n ((S.homCochains k M).iCycles n z), hz⟩ := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (S.cochainsIso k M).hom n) z
  have h' : (S.cochains k M).iCycles n (HomologicalComplex.cyclesMap (S.cochainsIso k M).hom n z) =
      cochainEquiv k M n ((S.homCochains k M).iCycles n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (S.cochainsIso k M).hom n) z
  change (S.cohomologyCochainsIso k M n).hom
    (HomologicalComplex.homologyMap (S.cochainsIso k M).hom n ((S.homCochains k M).homologyπ n z))
      = _
  refine (congrArg (S.cohomologyCochainsIso k M n).hom h).trans ?_
  refine (cohomologyCochainsIso_homologyπ k M _ (h' ▸ hz)).trans ?_
  exact congrArg (cocycleClass k M) (Subtype.ext h')

/-- The values of the extension by zero of a cochain to the simplices of the simplicial set. -/
theorem values_homChainsToSSet {n : ℕ}
    (g : (S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) (s : S.Simplex n) :
    cochainValuesEquiv k (ModuleCat.of k M) S.toSSet n ((S.homChainsToSSet k M).f n g)
      (ofSimplex s) = cochainEquiv k M n g s := by
  refine (cochainValuesEquiv_apply k (ModuleCat.of k M) S.toSSet n _ _).trans ?_
  have h := S.toSSet.ιChainComplex_toNormalizedChainComplex_f (C := ModuleCat.{u} k)
    (R := ModuleCat.of k k) (ofSimplex s)
  exact congrArg (fun φ ↦ (φ ≫ g).hom (1 : k)) h

/-- The extension by zero of a cochain vanishes on the degenerate simplices. -/
theorem values_homChainsToSSet_of_degenerate {n : ℕ}
    (g : (S.chainComplex (ModuleCat.of k k)).X n ⟶ ModuleCat.of k M) {y : S.toSSet _⦋n⦌}
    (hy : y ∈ S.toSSet.degenerate n) :
    cochainValuesEquiv k (ModuleCat.of k M) S.toSSet n ((S.homChainsToSSet k M).f n g) y = 0 := by
  refine (cochainValuesEquiv_apply k (ModuleCat.of k M) S.toSSet n _ _).trans ?_
  have h := S.toSSet.ιChainComplex_toNormalizedChainComplex_f (C := ModuleCat.{u} k)
    (R := ModuleCat.of k k) y
  rw [S.toSSet.ιNormalizedChainComplex_eq_zero y hy] at h
  exact (congrArg (fun φ ↦ (φ ≫ g).hom (1 : k)) h).trans 
    (congrArg (fun φ : ModuleCat.of k k ⟶ ModuleCat.of k M ↦ φ.hom (1 : k)) (zero_comp (f := g)))

/-- The complex of homomorphisms from the chain complex of the simplicial set of a trisp. -/
abbrev homCochainsSSet (X : SSet.{u}) : CochainComplex (ModuleCat.{u} k) ℕ :=
  (X.chainComplex (ModuleCat.of k k)).linearYonedaObj k (ModuleCat.of k M)

/-- The values of a cocycle of a simplicial set on the simplices. -/
abbrev cocycleValues {X : SSet.{u}} {n : ℕ} (z : (homCochainsSSet k M X).cycles n) : X _⦋n⦌ → M :=
  cochainValuesEquiv k (ModuleCat.of k M) X n ((homCochainsSSet k M X).iCycles n z)

variable {k M}

/-- Let `z` be an `n`-cocycle of the simplicial set of a trisp which vanishes on the degenerate
simplices, and let `c` be the function of its values on the simplices of the trisp. Then `c` is the
image of the extension by zero. -/
theorem homChainsToSSet_symm {n : ℕ} (z : (homCochainsSSet k M S.toSSet).cycles n)
    (hd : ∀ y ∈ S.toSSet.degenerate n, cocycleValues k M z y = 0) :
    (S.homChainsToSSet k M).f n
      ((cochainEquiv k M n).symm fun s ↦ cocycleValues k M z (ofSimplex s)) =
        (homCochainsSSet k M S.toSSet).iCycles n z := by
  refine (cochainValuesEquiv k (ModuleCat.of k M) S.toSSet n).injective (funext fun y ↦ ?_)
  by_cases hy : y ∈ S.toSSet.degenerate n
  · rw [values_homChainsToSSet_of_degenerate k M _ hy]
    exact (hd y hy).symm
  · obtain ⟨s, rfl⟩ := (mem_nonDegenerate_iff y).1 hy
    rw [values_homChainsToSSet, LinearEquiv.apply_symm_apply]

/-- The values of a cocycle of the simplicial set of a trisp on the simplices of the trisp are a
cocycle, if the cocycle vanishes on the degenerate simplices. -/
theorem cocycleValues_mem_cocycles {n : ℕ} (z : (homCochainsSSet k M S.toSSet).cycles n)
    (hd : ∀ y ∈ S.toSSet.degenerate n, cocycleValues k M z y = 0) :
    (fun s ↦ cocycleValues k M z (ofSimplex s)) ∈ S.cocycles k M n := by
  let g := (cochainEquiv k M n).symm fun s : S.Simplex n ↦ cocycleValues k M z (ofSimplex s)
  have hg : cochainEquiv k M n g = fun s ↦ cocycleValues k M z (ofSimplex s) :=
    LinearEquiv.apply_symm_apply _ _
  rw [cocycles, LinearMap.mem_ker, ← hg, ← cochainEquiv_d]
  funext s
  rw [← values_homChainsToSSet]
  have h1 : (S.homChainsToSSet k M).f (n + 1) ((S.homCochains k M).d n (n + 1) g) =
      (homCochainsSSet k M S.toSSet).d n (n + 1) ((S.homChainsToSSet k M).f n g) :=
    (ConcreteCategory.congr_hom ((S.homChainsToSSet k M).comm n (n + 1)) g).symm
  rw [homChainsToSSet_symm z hd] at h1
  have h2 : (homCochainsSSet k M S.toSSet).d n (n + 1)
      ((homCochainsSSet k M S.toSSet).iCycles n z) = 0 :=
    ConcreteCategory.congr_hom ((homCochainsSSet k M S.toSSet).iCycles_d n (n + 1)) z
  exact (congrArg (fun φ ↦ cochainValuesEquiv k (ModuleCat.of k M) S.toSSet (n + 1) φ
    (ofSimplex s)) (h1.trans h2)).trans (congrFun (map_zero _) _)

/-- **Cochains and cocycles of the simplicial set.** Let `z` be an `n`-cocycle of the simplicial set
of a trisp which vanishes on the degenerate simplices. Its class corresponds to the class of the
function of its values on the simplices of the trisp. -/
theorem cohomologyIsoSSet_cocycleClass {n : ℕ} (z : (homCochainsSSet k M S.toSSet).cycles n)
    (hd : ∀ y ∈ S.toSSet.degenerate n, cocycleValues k M z y = 0) :
    (S.cohomologyIsoSSet k M n).hom (cocycleClass k M ⟨_, cocycleValues_mem_cocycles z hd⟩) =
      (homCochainsSSet k M S.toSSet).homologyπ n z := by
  let g : (S.homCochains k M).X n :=
    (cochainEquiv k M n).symm fun s : S.Simplex n ↦ cocycleValues k M z (ofSimplex s)
  have hg : cochainEquiv k M n g = fun s ↦ cocycleValues k M z (ofSimplex s) :=
    LinearEquiv.apply_symm_apply _ _
  have hdg : (S.homCochains k M).d n (n + 1) g = 0 := by
    refine (cochainEquiv k M (n + 1)).injective ((cochainEquiv_d k M g).trans ?_)
    rw [hg]
    exact (cocycleValues_mem_cocycles z hd).trans (map_zero (cochainEquiv k M (n + 1))).symm
  let w := (S.homCochains k M).moduleCatCyclesMk g (n + 1) (by simp) hdg
  have hw : (S.homCochains k M).iCycles n w = g := HomologicalComplex.iCycles_moduleCatCyclesMk ..
  have h1 : (S.cohomologyIso k M n).hom ((S.homCochains k M).homologyπ n w) =
      cocycleClass k M ⟨_, cocycleValues_mem_cocycles z hd⟩ :=
    (cohomologyIso_homologyπ k M w (by rw [hw, hg]; exact cocycleValues_mem_cocycles z hd)).trans
      (congrArg (cocycleClass k M) (Subtype.ext ((congrArg _ hw).trans hg)))
  have h2 : (S.cohomologyIso k M n).inv (cocycleClass k M ⟨_, cocycleValues_mem_cocycles z hd⟩) =
      (S.homCochains k M).homologyπ n w := by
    rw [← h1]
    exact ConcreteCategory.congr_hom (S.cohomologyIso k M n).hom_inv_id _
  change HomologicalComplex.homologyMap (S.homChainsToSSet k M) n
    ((S.cohomologyIso k M n).inv (cocycleClass k M ⟨_, cocycleValues_mem_cocycles z hd⟩)) = _
  rw [h2]
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (S.homChainsToSSet k M) n) w).trans ?_
  refine congrArg ((homCochainsSSet k M S.toSSet).homologyπ n)
    ((homCochainsSSet k M S.toSSet).moduleCat_iCycles_injective n ?_)
  refine (ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (S.homChainsToSSet k M) n) w).trans ?_
  exact (congrArg ((S.homChainsToSSet k M).f n) hw).trans (homChainsToSSet_symm z hd)

/-- **Cochains and singular cocycles.** Let `z` be a singular `n`-cocycle of the realization of the
simplicial set of a trisp which vanishes on the degenerate simplices of the simplicial set, and let
`c` be the function of its values on the simplices of the trisp. Then the class of `c` corresponds
to the class of `z`. -/
theorem singularCohomologyIsoSSet_cocycleClass {n : ℕ}
    (z : (homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).cycles n)
    (hd : ∀ y ∈ S.toSSet.degenerate n,
      cocycleValues k M z ((sSetTopAdj.unit.app S.toSSet).app _ y) = 0) :
    ∃ hc : (fun s : S.Simplex n ↦ cocycleValues k M z
      ((sSetTopAdj.unit.app S.toSSet).app _ (ofSimplex s))) ∈ S.cocycles k M n,
      (S.cohomologyIsoSSet k M n).hom (cocycleClass k M ⟨_, hc⟩) =
        (singularCohomologyIsoSSet k M S.toSSet n).hom
          ((homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).homologyπ n z) := by
  let η := sSetTopAdj.unit.app S.toSSet
  let φ : homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|) ⟶ homCochainsSSet k M S.toSSet :=
    SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M) η
  let w := HomologicalComplex.cyclesMap φ n z
  have hw (y : S.toSSet _⦋n⦌) : cocycleValues k M w y = cocycleValues k M z (η.app _ y) := by
    have h : (homCochainsSSet k M S.toSSet).iCycles n w =
        φ.f n ((homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).iCycles n z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
    rw [cocycleValues, h]
    exact cochainValuesEquiv_chainComplexMap k (ModuleCat.of k M) S.toSSet η n _ y
  have hd' : ∀ y ∈ S.toSSet.degenerate n, cocycleValues k M w y = 0 := fun y hy ↦
    (hw y).trans (hd y hy)
  have hc : (fun s : S.Simplex n ↦ cocycleValues k M w (ofSimplex s)) =
      fun s ↦ cocycleValues k M z (η.app _ (ofSimplex s)) := funext fun s ↦ hw _
  refine ⟨hc ▸ cocycleValues_mem_cocycles w hd', ?_⟩
  refine Eq.trans ?_ ((cohomologyIsoSSet_cocycleClass w hd').trans
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z).symm)
  exact congrArg (fun c ↦ (S.cohomologyIsoSSet k M n).hom (cocycleClass k M c))
    (Subtype.ext hc.symm)

/-- The map from the simplicial set of a trisp to the singular simplices of its space, given by the
characteristic maps, is the unit of the adjunction followed by the homeomorphism of the realization
with the space. -/
theorem unit_comp_fromRealization (S : GluingData.{u}) :
    sSetTopAdj.unit.app S.toSSet ≫ TopCat.toSSet.map (fromRealization S) = desc S.toSingular :=
  (sSetTopAdj.homEquiv_unit _ _ _).symm.trans ((sSetTopAdj.homEquiv _ _).apply_symm_apply _)

/-- **Cochains and singular cocycles of the space of a trisp.** Let `z` be a singular `n`-cocycle of
the space of a trisp `S` which vanishes on the singular simplices given by the degenerate simplices
of the simplicial set of `S`, and let `c` be the function of its values on the characteristic maps
of the `n`-simplices of `S`. Then `c` is a cocycle, and the isomorphism between the cohomology of
the trisp and the singular cohomology maps the class of `c` to the class of `z`. -/
theorem cohomologyIsoSingular_cocycleClass {n : ℕ}
    (z : (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).cycles n)
    (hd : ∀ y ∈ S.toSSet.degenerate n,
      cocycleValues k M z ((desc S.toSingular).app (op ⦋n⦌) y) = 0) :
    ∃ hc : (fun s : S.Simplex n ↦ cocycleValues k M z
      ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s))) ∈ S.cocycles k M n,
      (S.cohomologyIsoSingular k M n).hom (cocycleClass k M ⟨_, hc⟩) =
        (homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ n z := by
  let φ : homCochainsSSet k M (TopCat.toSSet.obj S.Space) ⟶
      homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|) :=
    SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k M)
      (TopCat.toSSet.map (fromRealization S))
  let w := HomologicalComplex.cyclesMap φ n z
  have hw (y : S.toSSet _⦋n⦌) :
      cocycleValues k M w ((sSetTopAdj.unit.app S.toSSet).app _ y) =
        cocycleValues k M z ((desc S.toSingular).app (op ⦋n⦌) y) := by
    have h : (homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).iCycles n w =
        φ.f n ((homCochainsSSet k M (TopCat.toSSet.obj S.Space)).iCycles n z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
    rw [cocycleValues, h, ← unit_comp_fromRealization]
    exact cochainValuesEquiv_chainComplexMap k (ModuleCat.of k M) _ _ n _ _
  obtain ⟨hc, h⟩ := singularCohomologyIsoSSet_cocycleClass w fun y hy ↦ (hw y).trans (hd y hy)
  have hcc : (fun s : S.Simplex n ↦ cocycleValues k M w
      ((sSetTopAdj.unit.app S.toSSet).app _ (ofSimplex s))) = fun s ↦ cocycleValues k M z
        ((desc S.toSingular).app (op ⦋n⦌) (ofSimplex s)) := funext fun s ↦ hw _
  refine ⟨hcc ▸ hc, ?_⟩
  have h' : (S.cohomologyIsoSSet k M n).hom (cocycleClass k M ⟨_, hcc ▸ hc⟩) =
      (singularCohomologyIsoSSet k M S.toSSet n).hom
        ((homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).homologyπ n w) :=
    (congrArg (fun c ↦ (S.cohomologyIsoSSet k M n).hom (cocycleClass k M c))
      (Subtype.ext hcc.symm)).trans h
  change TopCat.singularCohomologyMap (realizationIso S).hom n
    ((singularCohomologyIsoSSet k M S.toSSet n).inv ((S.cohomologyIsoSSet k M n).hom _)) = _
  rw [h', show (singularCohomologyIsoSSet k M S.toSSet n).inv
    ((singularCohomologyIsoSSet k M S.toSSet n).hom _) = _ from
      ConcreteCategory.congr_hom (singularCohomologyIsoSSet k M S.toSSet n).hom_inv_id _]
  have h2 : (homCochainsSSet k M (TopCat.toSSet.obj |S.toSSet|)).homologyπ n w =
      TopCat.singularCohomologyMap (realizationIso S).inv n
        ((homCochainsSSet k M (TopCat.toSSet.obj S.Space)).homologyπ n z) :=
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z).symm
  refine (congrArg _ h2).trans ?_
  have h3 := TopCat.singularCohomologyMap_comp (R := ModuleCat.of k k) (k := k)
    (M := ModuleCat.of k M) (realizationIso S).hom (realizationIso S).inv n
  rw [(realizationIso S).hom_inv_id, TopCat.singularCohomologyMap_id] at h3
  exact (ConcreteCategory.congr_hom h3 _).symm

end TopComb.GluingData
