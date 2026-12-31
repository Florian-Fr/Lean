import RandomThresholds.PruningLMFreeMargin

/-! Uniform actual crude sparsity passes to all nested induced charts
and to exact order-preserving finite reindexings. Thus the random
sparse event on ambient vertex subsets provides all local phase
sparsity hypotheses, with no separate probability event. -/
namespace RandomThresholds.Pruning
open Finset TriComplex AbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] (X : TriComplex V E F)
variable (M : ℕ)

theorem nested_face_sparse (hsp : ∀ U : Finset V,U.card≤M→Nat.card (X.ChartF U)≤3*U.card)
    (U : Finset V) (hU : U.card≤M) (W : Finset (ChartV U)) :
    Nat.card ((X.vertexChart U).ChartF W)≤3*W.card := by
  rw [Nat.card_congr (X.flattenChartF U W),← flattenChartSet_card U W]
  exact hsp _ ((card_le_card (flattenChartSet_subset U W)).trans hU)

theorem nested_edge_sparse (hsp : ∀ U : Finset V,U.card≤M→Nat.card (X.ChartE U)≤4*U.card)
    (U : Finset V) (hU : U.card≤M) (W : Finset (ChartV U)) :
    Nat.card ((X.vertexChart U).ChartE W)≤4*W.card := by
  rw [Nat.card_congr (X.flattenChartE U W),← flattenChartSet_card U W]
  exact hsp _ ((card_le_card (flattenChartSet_subset U W)).trans hU)

variable {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (U : Finset (Fin n))
variable (W : Finset (Fin U.card))

def finiteChartEdgeSubset :
    (originalTriComplex (chartFinComplex K U)).ChartE W →
      (originalTriComplex K).ChartE (W.image (chartFinEmbedding U)) :=
  fun e=>⟨(chartFinEdgeMap K U e.1).1,fun b=>by
    have h := (chartFinRelabel K U).endpoints e.1 b
    change chartFinVertexEquiv U ((originalTriComplex (chartFinComplex K U)).endpoint e.1 b)=_ at h
    exact mem_image.mpr ⟨_,e.2 b,congrArg Subtype.val h⟩⟩

theorem finiteChartEdgeSubset_inj : Function.Injective (finiteChartEdgeSubset K U W) := by
  intro e f h
  apply Subtype.ext
  apply (chartFinEdgeEquiv K U).injective
  apply Subtype.ext
  exact congrArg (fun z : (originalTriComplex K).ChartE (W.image (chartFinEmbedding U))=>z.1) h

theorem finiteChart_edge_sparse
    (hsp : ∀ A : Finset (Fin n),A.card≤M→Nat.card ((originalTriComplex K).ChartE A)≤4*A.card)
    (hU : U.card≤M) :
    Nat.card ((originalTriComplex (chartFinComplex K U)).ChartE W)≤4*W.card := by
  have hsub : W.image (chartFinEmbedding U) ⊆ U := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact (chartFinVertexEquiv U a).2
  have hcard : (W.image (chartFinEmbedding U)).card=W.card :=
    card_image_of_injective _ (chartFinEmbedding U).injective
  exact (Nat.card_le_card_of_injective _ (finiteChartEdgeSubset_inj K U W)).trans
    ((hsp _ ((card_le_card hsub).trans hU)).trans_eq (congrArg (4*·) hcard))

#print axioms nested_face_sparse
#print axioms finiteChart_edge_sparse
end
end RandomThresholds.Pruning
