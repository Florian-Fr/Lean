module

public import TopologicalFLM.CoverClassNaturality
public import TopologicalFLM.CoverHeightIndex
public import TopologicalFLM.InvolutionQuotient
public import TopologicalFLM.SheetElimination
import all TopologicalFLM.SheetElimination

@[expose] public section
noncomputable section
namespace TopologicalFLM.Algorithms.Sheets

open CategoryTheory Height.DoubleCover
variable {V : Type} [LinearOrder V] {K : AbstractSimplicialComplex V} (t : Involution K)

/-- The first Stiefel–Whitney class of the geometric double cover of a free simplicial involution. -/
def sheetClass : Height.H (QuotientSpace t) 1 := by
  let := OrbitCover.signs t.map t.map_involutive
  exact w₁ (p := OrbitCover.projection t.map) t.principal_cover

/-- The mapping-index hypothesis for the height algorithm, with its canonical class. -/
theorem sheet_index : IndexInput t (sheetClass t) := by
  let := OrbitCover.signs t.map t.map_involutive
  intro d hd n hn
  exact power_zero_of_index t.principal_cover (sheetClass t)
    (pull_class_zero _ (chosenLabel t.principal_cover)) hd hn

/-- The algorithm with Gaussian elimination and its canonical class requires only the
cochain comparison on the orbit simplices. -/
theorem height_sheet [Fintype V] (c : ComparisonInput t (sheetClass t))
    (fs : Facets V) (hp : Presents K fs) (L : ℕ) (hn : 2 ≤ Fintype.card V)
    (hl : Fintype.card V ≤ L) (hf : Fits fs L) :
    Maximum (PowerNonzero t (sheetClass t)) (compute t.s gaussian fs L) :=
  height_with_elimination t _ c (sheet_index t) fs hp L hn hl hf

/-- The order convention used by the program to label vertices on the two sheets. -/
def vertexBit (v : V) : Height.F := BinaryElimination.bit (decide (v < t.s v))

private theorem vertexBit_flip (v : V) : vertexBit t (t.s v) = vertexBit t v + 1 := by
  have ne : t.s v ≠ v := fun he => t.noPair {v} (K.singleton_mem v) v (by simp) (by simp [he])
  rcases lt_or_gt_of_ne ne with h | h
  · simp [vertexBit,t.ss v,h,not_lt_of_gt h,BinaryElimination.bit]
  · simp only [vertexBit,t.ss v,h,not_lt_of_gt h,decide_true,decide_false,BinaryElimination.bit]
    decide

theorem map_vertex (v : V) : t.map (K.vertex v) = K.vertex (t.s v) :=
  t.simplicialMap.realizationMap_vertex v

/-- A label on the whole realization agreeing with the program at every vertex. -/
def sheetLabelValue (x : K.Realization) : Height.F := by
  classical
  let := OrbitCover.signs t.map t.map_involutive
  exact if hv : ∃ v, K.vertex v = x then vertexBit t hv.choose
    else (chosenLabel (p := OrbitCover.projection t.map) t.principal_cover).value x

theorem sheetLabel_vertex (v : V) : sheetLabelValue t (K.vertex v) = vertexBit t v := by
  classical
  have h : ∃ u, K.vertex u = K.vertex v := ⟨v,rfl⟩
  rw [sheetLabelValue,dite_eq_left h]
  exact congrArg (vertexBit t) (K.vertex_injective h.choose_spec)

theorem sheetLabel_flip (x : K.Realization) : sheetLabelValue t (t.map x) = sheetLabelValue t x + 1 := by
  classical
  by_cases h : ∃ v, K.vertex v = x
  · obtain ⟨v,rfl⟩ := h
    rw [map_vertex,sheetLabel_vertex,sheetLabel_vertex,vertexBit_flip]
  · have hn : ¬ ∃ v, K.vertex v = t.map x := by
      rintro ⟨v,hv⟩
      exact h ⟨t.s v, (map_vertex t v).symm.trans ((congrArg t.map hv).trans (t.map_involutive x))⟩
    let := OrbitCover.signs t.map t.map_involutive
    simp only [sheetLabelValue,hn,h,dite_false]
    exact (chosenLabel (p := OrbitCover.projection t.map) t.principal_cover).flip x

def vertexLabel : letI := OrbitCover.signs t.map t.map_involutive
    Height.DoubleCover.Label K.Realization := by
  let := OrbitCover.signs t.map t.map_involutive
  exact ⟨sheetLabelValue t,sheetLabel_flip t⟩

/-- A singular sheet-change representative for the canonical characteristic class. -/
def sheetCocycle : Height.Z (Height.Sing (QuotientSpace t)) := by
  let := OrbitCover.signs t.map t.map_involutive
  exact cocycle t.principal_cover (vertexLabel t)

theorem sheetCocycle_class : Height.cl _ (sheetCocycle t) = sheetClass t := by
  let := OrbitCover.signs t.map t.map_involutive
  exact class_eq_w₁ t.principal_cover (vertexLabel t)

end TopologicalFLM.Algorithms.Sheets
