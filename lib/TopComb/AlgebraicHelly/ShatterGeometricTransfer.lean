module

public import TopComb.AlgebraicHelly.ShatterGeometricRanks
public import TopComb.AlgebraicHelly.ShatterActualWitnessRank
public import TopComb.AlgebraicHelly.ShatterFractionalBound

/-! # Assembling the geometric rank transfer

The geometric construction and spectral transfer are joined.
The remaining input is the zero assertion at the indicated page of the
open-source Koszul spectral sequence. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Module
open TopComb.Leray

namespace TopComb.AlgebraicHelly

open ShatterRestrictionCochains

universe u

variable {E ι : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι]
variable (K : Type u) [Field K] [CharP K 2]

/-- A diagram of subcomplexes of the singular chains of `E`, indexed by finite sets of indices. -/
abbrev FamilyChainDiagram :=
  SubchainDiagram (K := K) (C := SingularChainSpace (TopCat.of E) K)
    (ι := Finset ι) (singularBoundary (TopCat.of E) K)

variable (T : ℕ → FamilyChainDiagram (E := E) (ι := ι) K)
variable (hm : ∀ j S q, (T j).V S q ≤ (T (j+1)).V S q)

omit [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι] [CharP K 2] in
include hm in
/-- Inclusion from the bottom of the tower into any stage. -/
theorem shatter_stage_le (j : ℕ) (S : Finset ι) (q : ℕ) :
    (T 0).V S q ≤ (T j).V S q := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (hm j S q)

/-- The dual cochains of the chain diagram at stage `j`. -/
abbrev stageCochains (j : ℕ) :=
  ((T j).dualNatCochains (singularBoundary_comp (TopCat.of E) K)).toInteger

/-- The restriction map from the cochains at stage `j + 1` to those at stage `j`. -/
abbrev stageMap (j : ℕ) :
    ShatterRestrictionCochains.Hom (stageCochains K T (j+1)) (stageCochains K T j) :=
  (SubchainDiagram.dualNatCochainsMap _ (hm j)).toInteger

omit [NormedSpace ℝ E] [Fintype ι] [CharP K 2] in
/-- Direct inclusion maps to the bottom support cochains form a coherent
tower of chain-map morphisms. -/
theorem stageBottom_map_comp (S : Finset ι) (j : ℕ) :
    SubchainDiagram.supportDualMap (singularBoundary_comp (TopCat.of E) K) S
      (shatter_stage_le K T hm (j+1)) =
    (stageMap K T hm j).supportMap S ≫
      SubchainDiagram.supportDualMap (singularBoundary_comp (TopCat.of E) K) S
        (shatter_stage_le K T hm j) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  apply LinearMap.ext
  intro z
  rfl

omit [NormedSpace ℝ E] [Fintype ι] [CharP K 2] in
theorem stageBottom_map_zero (S : Finset ι) :
    SubchainDiagram.supportDualMap (singularBoundary_comp (TopCat.of E) K) S
      (shatter_stage_le K T hm 0) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext k
  apply LinearMap.ext
  intro z
  rfl

variable (U : ι → Set E) (d : ℕ)
variable (hU : ∀ S q, (T d).V S q ≤ (singularIntersectionDiagram (TopCat.of E) K U).V S q)

/-- The restriction map from the cochains of the open family to those at stage `d`. -/
abbrev preStageMap :
    ShatterRestrictionCochains.Hom
      (singularRestrictionCochains (TopCat.of E) K U).toInteger (stageCochains K T d) :=
  (SubchainDiagram.dualNatCochainsMap _ hU).toInteger

omit [NormedSpace ℝ E] [Fintype ι] [CharP K 2] in
/-- The source-to-bottom support composite is the cohomology of
the direct inclusion of the bottom chain diagram into the open-chain
diagram. -/
theorem stage_supportComposite_eq_direct (S : Finset ι) :
    supportComposite (stageCochains K T) (stageMap K T hm)
      (singularRestrictionCochains (TopCat.of E) K U).toInteger d
      (preStageMap K T U d hU) S =
    (HomologicalComplex.homologyMap (SubchainDiagram.supportDualMap
      (singularBoundary_comp (TopCat.of E) K) S
      (fun S q => (shatter_stage_le K T hm d S q).trans (hU S q))) 0).hom := by
  rw [supportComposite_eq_of_tower _ _ _ _ _ S
    (fun j => SubchainDiagram.supportDualMap _ S (shatter_stage_le K T hm j))
    (stageBottom_map_zero K T hm S) (stageBottom_map_comp K T hm S)]
  congr 2

omit [NormedSpace ℝ E] [Fintype ι] [CharP K 2] in
/-- Every finite stage has finite support cohomology in every integer degree. -/
theorem finite_stageCohomology (hFG : ∀ j S q, ((T j).V S q).FG)
    (j : ℕ) (S : Finset ι) (q : ℤ) :
    Module.Finite K (((stageCochains K T j).supportComplex S).homology q) := by
  let D := T j
  let hdd := singularBoundary_comp (TopCat.of E) K
  change Module.Finite K ((D.supportDualComplex hdd S).homology q)
  by_cases hq : q < 0
  · have := D.subsingleton_supportDualHomology_negative hdd S q hq
    infer_instance
  · have hq' : (q.toNat : ℤ) = q := Int.toNat_of_nonneg (by omega)
    rw [← hq']
    by_cases hs : S = ∅
    · subst S
      have := D.subsingleton_supportDualHomology_empty hdd (q.toNat:ℤ)
      infer_instance
    · exact D.finite_supportDualHomology hdd S hs q.toNat (hFG j S q.toNat)

end TopComb.AlgebraicHelly
