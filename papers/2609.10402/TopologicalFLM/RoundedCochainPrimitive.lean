module

public import TopologicalFLM.SmallAffineFaces
public import TopologicalFLM.AffineTupleRestriction
import all TopologicalFLM.AffineCochainRestriction

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.AffineRounding
open TopComb

open CategoryTheory MonoidalCategory TauCeti Convexity Height TapeMachine TapeMachine.OrderedFaces
open scoped Simplicial
attribute [local instance 1500] ModuleCat.instLinear

variable {V F : Type} [LinearOrder V] [Field F] (K : AbstractSimplicialComplex V)
abbrev smallCx := ((small K : SSet).chainComplex (RF F)).linearYonedaObj F (RF F)

def word {n : ℕ} (σ : (small K : SSet) _⦋n⦌) := List.ofFn (vertex K σ)

theorem word_carried {n : ℕ} (σ : (small K : SSet) _⦋n⦌) : (word K σ).toFinset ∈ K := by
  rw [word,faceSet]
  exact vertices_carried K σ

/-- Evaluate a cochain on vertex tuples at the rounded vertices of each small singular simplex. -/
def wordCochain (n : ℕ) (g : List V → F) : (smallCx (F := F) K).X n :=
  (cochainValuesEquiv F (RF F) (small K : SSet) n).symm fun σ => g (word K σ)

omit [LinearOrder V] in
theorem wordCochain_d (n : ℕ) (g : List V → F) (σ : (small K : SSet) _⦋n+1⦌) :
    cochainValuesEquiv F (RF F) (small K : SSet) (n+1)
      ((smallCx (F := F) K).d n (n+1) (wordCochain K n g)) σ = delta g (word K σ) := by
  rw [cochainValuesEquiv_linearYonedaObj_d,word,delete_tuple]
  simp only [wordCochain,LinearEquiv.apply_symm_apply,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x => (-1:F)^i.val * g (List.ofFn x))
  exact funext (vertex_map K σ (SimplexCategory.δ i))

variable {K}
theorem straight_pull_eq (n : ℕ) (f : (singularCx F K.Realization).X n) (σ : (small K : SSet) _⦋n⦌) :
    pullWord n f (word K σ) = cochainValuesEquiv F (RF F) (small K : SSet) n
      ((SSet.cochainComplexMap (straighten K)).f n f) σ := by
  rw [word,pull_ofFn _ _ _ (vertices_carried K σ),SSet.cochainComplexMap_f_apply]
  exact (cochainValuesEquiv_chainComplexMap F (RF F) (small K : SSet) (straighten K) n f σ).symm

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A primitive on the affine vertex tuples pulls back to a primitive on the small singular complex. -/
theorem straight_class_zero [Fintype V] {fs : Facets V} (P : OrderedPresentation fs K) (d : ℕ)
    (z : (singularCx F K.Realization).cycles (d+1))
    (zero : singularToFaces fs P.presentation P.carried (d+1)
      ((singularCx F K.Realization).homologyπ (d+1) z) = 0) :
    HomologicalComplex.homologyMap
      (SSet.cochainComplexMap (R := RF F) (k := F) (M := RF F) (straighten K)) (d+1)
      ((singularCx F K.Realization).homologyπ (d+1) z) = 0 := by
  obtain ⟨g,hg⟩ := affine_tuple_primitive P d z zero
  let m := SSet.cochainComplexMap (R := RF F) (k := F) (M := RF F) (straighten K)
  let C := smallCx (F := F) K
  have prim : C.toCycles d (d+1) (wordCochain K d g) = HomologicalComplex.cyclesMap m (d+1) z := by
    apply (ModuleCat.mono_iff_injective (C.iCycles (d+1))).mp inferInstance
    apply (cochainValuesEquiv F (RF F) (small K : SSet) (d+1)).injective
    funext σ
    rw [HomologicalComplex.moduleCat_iCycles_toCycles_apply,← ModuleCat.comp_apply,
      HomologicalComplex.cyclesMap_i,ModuleCat.comp_apply]
    exact (wordCochain_d K d g σ).trans
      ((hg _ (word_carried K σ) (List.length_ofFn)).trans (straight_pull_eq (d+1) _ σ))
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality m (d+1)) z).trans
    ((C.moduleCat_homologyπ_eq_zero_iff (m := d) (by simp) _).mpr ⟨_,prim⟩)

end TopologicalFLM.Algorithms.AffineRounding
