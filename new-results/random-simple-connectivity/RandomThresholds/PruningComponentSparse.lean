import RandomThresholds.PruningComponentSupport
import RandomThresholds.ActualMergerTestBudget

/-! Crude sparse chart events bound actual normalized component
edges (or faces in the LM model), even when a chart is pinched.
Each pure support embeds into the induced chart on its exact
distinct vertex labels, no larger than its normalized vertex count. -/
namespace RandomThresholds.Pruning
open Finset TriComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [Fintype V] [Fintype E] [Fintype F]
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

def supportChartEdge (S : Set F) (e : X.SupportEdge S) : X.ChartE (X.supportLabels S) :=
  ⟨e.1,fun b=>(X.supportLabels_mem_iff S _).mpr ⟨e,b,rfl⟩⟩

theorem supportChartEdge_inj (S : Set F) : Function.Injective (supportChartEdge X S) :=
  fun _ _ h => Subtype.ext (congrArg (fun e : X.ChartE (X.supportLabels S)=>e.1) h)

def supportChartFace (S : Set F) (f : S) : X.ChartF (X.supportLabels S) :=
  ⟨f.1,fun i b=>(X.supportLabels_mem_iff S _).mpr
    ⟨⟨(X.boundary f.1 i).1,f.1,f.2,i,rfl⟩,b,rfl⟩⟩

theorem supportChartFace_inj (S : Set F) : Function.Injective (supportChartFace X S) :=
  fun _ _ h => Subtype.ext (congrArg (fun f : X.ChartF (X.supportLabels S)=>f.1) h)

theorem support_chart_edges_le (S : Set F) :
    Nat.card (X.SupportEdge S) ≤ Nat.card (X.ChartE (X.supportLabels S)) :=
  Nat.card_le_card_of_injective _ (supportChartEdge_inj X S)

theorem support_chart_faces_le (S : Set F) :
    Nat.card S ≤ Nat.card (X.ChartF (X.supportLabels S)) :=
  Nat.card_le_card_of_injective _ (supportChartFace_inj X S)

variable {M : ℕ} (A : ActiveConfig X M) (c : ActiveComponent X A)

theorem componentSparsity_of_edge_sparse
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c))
    (hsp : ∀ U : Finset V,Nat.card (X.ChartE U)≤4*U.card) :
    componentEdges X A c≤4*componentVertices X A c := by
  have hcount := componentSupport_counts X A c hc
  rw [← hcount.2.1,← hcount.1]
  exact (support_chart_edges_le X (componentSupport X A c)).trans
    ((hsp _).trans (Nat.mul_le_mul_left _ (X.supportLabels_le_normalized _)))

theorem componentSparsity_of_face_sparse
    (hc : Nonempty ((ActiveY X A).normalize.ComponentF c))
    (hsp : ∀ U : Finset V,Nat.card (X.ChartF U)≤3*U.card) :
    (terminalFaceLabels X c).card≤3*componentVertices X A c := by
  have hcount := componentSupport_counts X A c hc
  rw [← hcount.2.2,← hcount.1]
  exact (support_chart_faces_le X (componentSupport X A c)).trans
    ((hsp _).trans (Nat.mul_le_mul_left _ (X.supportLabels_le_normalized _)))

#print axioms componentSparsity_of_edge_sparse
#print axioms componentSparsity_of_face_sparse
end
end RandomThresholds.Pruning
