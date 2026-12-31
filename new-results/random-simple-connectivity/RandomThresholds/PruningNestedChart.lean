import RandomThresholds.PruningConnectedChart
import RandomThresholds.PruningCellRelabel

/-! Actual nested induced charts are literally the same triangular
cell system as the corresponding induced chart in the ambient
vertex labels. This permits uniform probability events indexed by
ambient vertex subsets, not by all abstract complexes. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V]

def flattenChartSet (U : Finset V) (W : Finset (ChartV U)) : Finset V :=
  W.image Subtype.val

theorem flattenChartSet_subset (U : Finset V) (W : Finset (ChartV U)) :
    flattenChartSet U W ⊆ U := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  exact a.2

theorem flattenChartSet_card (U : Finset V) (W : Finset (ChartV U)) :
    (flattenChartSet U W).card=W.card := card_image_of_injective _ Subtype.val_injective

theorem flattenChartSet_mem (U : Finset V) (W : Finset (ChartV U)) (v : ChartV U) :
    v.1 ∈ flattenChartSet U W ↔ v ∈ W := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    exact (Subtype.ext he : a=v) ▸ ha
  · exact mem_image_of_mem _

def flattenChartV (U : Finset V) (W : Finset (ChartV U)) :
    ChartV W ≃ ChartV (flattenChartSet U W) where
  toFun v := ⟨v.1.1,mem_image_of_mem _ v.2⟩
  invFun v := ⟨⟨v.1,flattenChartSet_subset U W v.2⟩,
    (flattenChartSet_mem U W _).mp v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def flattenChartE (U : Finset V) (W : Finset (ChartV U)) :
    (X.vertexChart U).ChartE W ≃ X.ChartE (flattenChartSet U W) where
  toFun e := ⟨e.1.1,fun b => mem_image_of_mem _ (e.2 b)⟩
  invFun e := ⟨⟨e.1,fun b => flattenChartSet_subset U W (e.2 b)⟩,
    fun b => (flattenChartSet_mem U W _).mp (e.2 b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def flattenChartF (U : Finset V) (W : Finset (ChartV U)) :
    (X.vertexChart U).ChartF W ≃ X.ChartF (flattenChartSet U W) where
  toFun f := ⟨f.1.1,fun i b => mem_image_of_mem _ (f.2 i b)⟩
  invFun f := ⟨⟨f.1,fun i b => flattenChartSet_subset U W (f.2 i b)⟩,
    fun i b => (flattenChartSet_mem U W _).mp (f.2 i b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact actual nested chart cell relabeling: no new edges, vertices
or faces, even if the ambient quotient is a multigraph. -/
def flattenChartRelabel (U : Finset V) (W : Finset (ChartV U)) :
    ((X.vertexChart U).vertexChart W).CellRelabel (X.vertexChart (flattenChartSet U W)) where
  vertex := flattenChartV U W
  edge := X.flattenChartE U W
  face := X.flattenChartF U W
  endpoints _ _ := rfl
  boundaries _ _ := rfl

theorem flattenChart_connected (U : Finset V) (W : Finset (ChartV U))
    (h : ((X.vertexChart U).vertexChart W).GraphConnected) :
    (X.vertexChart (flattenChartSet U W)).GraphConnected := by
  intro a b
  let g := X.flattenChartRelabel U W
  obtain ⟨w,hw⟩ := h (g.vertex.symm a) (g.vertex.symm b)
  have H := g.mapWalk hw
  simpa only [Equiv.apply_symm_apply] using Exists.intro _ H

#print axioms flattenChartRelabel
#print axioms flattenChart_connected
end
end RandomThresholds.TriComplex
