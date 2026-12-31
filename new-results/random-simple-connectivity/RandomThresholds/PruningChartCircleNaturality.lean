import RandomThresholds.PruningCellMapNaturality
import RandomThresholds.PruningCapRim
import RandomThresholds.LocalGlobalBaryWord

/-! Exact cyclic words and actual cell map naturality, needed to
transport a compressed cap's nullity between induced charts. -/
namespace RandomThresholds
open Finset TopComb AbstractSimplicialComplex LocalGlobal TriComplex Pruning
noncomputable section
set_option linter.unusedSectionVars false

namespace TriComplex.CellMap
variable {V E F W D H : Type}
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable [DecidableEq W] [DecidableEq D] [DecidableEq H]
variable {X : TriComplex V E F} {Y : TriComplex W D H}
variable (g : X.CellMap Y)

theorem baryCell_path_word {c d : Cell V E F} (p : X.barycentric.EdgePath c d) :
    edgeWord (g.baryCell_path p) = (edgeWord p).map g.baryCell := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [edgeWord,ih]

def baryCircle {b : ℕ} (c : WeakDrawnCircle X.barycentric b) :
    WeakDrawnCircle Y.barycentric b where
  vertex i := g.baryCell (c.vertex i)
  edge i := g.baryCell_edge (c.edge i)

theorem baryCircle_word {b : ℕ} (c : WeakDrawnCircle X.barycentric b) :
    (g.baryCircle c).word = c.word.map g.baryCell := by
  simp [baryCircle,WeakDrawnCircle.word,List.map_ofFn,Function.comp_def]

theorem baryCircle_path {b : ℕ} (c : WeakDrawnCircle X.barycentric b) :
    g.baryCell_path c.edgeLoop = (g.baryCircle c).edgeLoop := by
  apply EdgePath.eq_of_vertexWord
  have H₁ := fullEdgeWord_eq_vertexWord (g.baryCell_path c.edgeLoop)
  have H₂ := fullEdgeWord_eq_vertexWord (g.baryCircle c).edgeLoop
  have he : fullEdgeWord (g.baryCell_path c.edgeLoop) = fullEdgeWord (g.baryCircle c).edgeLoop := by
    unfold fullEdgeWord
    rw [g.baryCell_path_word,c.edgeLoop_word,(g.baryCircle c).edgeLoop_word,g.baryCircle_word]
    rfl
  exact H₁.symm.trans (he.trans H₂)

theorem baryCircle_class {b : ℕ} (c : WeakDrawnCircle X.barycentric b) :
    HEq (g.toVertexWordMorphism.mapClass (X.liftClass c.edgeLoop))
      (Y.liftClass (g.baryCircle c).edgeLoop) := by
  rw [← g.baryCircle_path c]
  exact g.baryCell_liftClass c.edgeLoop

end TriComplex.CellMap

namespace Pruning
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

theorem circle_ext {I : Type} {K : AbstractSimplicialComplex I} {b : ℕ}
    (a z : WeakDrawnCircle K b) (h : a.vertex = z.vertex) : a = z := by
  cases a
  cases z
  cases h
  rfl

theorem chartCircle_eq_original (c : CapIndex X.barycentric) (U : Finset V)
    (h : capRim X c ⊆ U) :
    (X.vertexChartMap U).baryCircle (chartCircle X c U h) = c.circle := by
  apply circle_ext
  funext i
  have hlabel (v : X.ChartCell U) :
      (X.vertexChartMap U).baryCell v = X.chartCellLabel U v := by cases v <;> rfl
  change (X.vertexChartMap U).baryCell ((chartCircle X c U h).vertex i) = c.circle.vertex i
  rw [hlabel,chartCircle_label]

theorem chartCircle_inclusion (c : CapIndex X.barycentric) {U W : Finset V}
    (h : capRim X c ⊆ U) (hUW : U ⊆ W) :
    (X.vertexChartInclusion hUW).baryCircle (chartCircle X c U h) =
      chartCircle X c W (h.trans hUW) := by
  apply circle_ext
  funext i
  apply X.chartCellLabel_inj W
  have hlabel (v : X.ChartCell U) :
      X.chartCellLabel W ((X.vertexChartInclusion hUW).baryCell v) = X.chartCellLabel U v := by
    cases v <;> rfl
  change X.chartCellLabel W ((X.vertexChartInclusion hUW).baryCell ((chartCircle X c U h).vertex i)) =
    X.chartCellLabel W ((chartCircle X c W (h.trans hUW)).vertex i)
  rw [hlabel,chartCircle_label,chartCircle_label]

/-- The exact word class chosen in any rim chart maps to the original
actual permitted cap word class. -/
theorem original_capClass (c : CapIndex X.barycentric) (U : Finset V)
    (h : capRim X c ⊆ U) :
    HEq ((X.vertexChartMap U).toVertexWordMorphism.mapClass
      ((X.vertexChart U).liftClass (chartCircle X c U h).edgeLoop))
      (X.liftClass c.circle.edgeLoop) := by
  rw [← chartCircle_eq_original X c U h]
  exact (X.vertexChartMap U).baryCircle_class (chartCircle X c U h)

#print axioms chartCircle_eq_original
#print axioms chartCircle_inclusion
#print axioms original_capClass
end Pruning
end
end RandomThresholds
