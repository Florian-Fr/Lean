import RandomThresholds.TopologySimpleCells
import RandomThresholds.TopologyCellWordMap

/-! The actual induced chart on a finite set of original vertices,
retaining all parallel edges and literal triangular labels. -/
namespace RandomThresholds.TriComplex
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} (X : TriComplex V E F) [DecidableEq V]

abbrev ChartV (U : Finset V) := {v : V // v ∈ U}
abbrev ChartE (U : Finset V) := {e : E // ∀ b, X.endpoint e b ∈ U}
abbrev ChartF (U : Finset V) := {f : F // ∀ i b, X.endpoint (X.boundary f i).1 b ∈ U}

def vertexChart (U : Finset V) : TriComplex (ChartV U) (X.ChartE U) (X.ChartF U) where
  endpoint e b := ⟨X.endpoint e.1 b,e.2 b⟩
  endpoint_ne e h := X.endpoint_ne e.1 (congrArg Subtype.val h)
  boundary f i := (⟨(X.boundary f.1 i).1,f.2 i⟩,(X.boundary f.1 i).2)
  cyclic f i := Subtype.ext (X.cyclic f.1 i)
  edge_inj f _i _j h := X.edge_inj f.1 (congrArg Subtype.val h)
  corner_inj f _i _j h := X.corner_inj f.1 (congrArg Subtype.val h)

def vertexChartMap (U : Finset V) : (X.vertexChart U).CellMap X where
  vertex := Subtype.val
  edge := Subtype.val
  face := Subtype.val
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

def vertexChartInclusion {U W : Finset V} (h : U ⊆ W) :
    (X.vertexChart U).CellMap (X.vertexChart W) where
  vertex v := ⟨v.1,h v.2⟩
  edge e := ⟨e.1,fun b => h (e.2 b)⟩
  face f := ⟨f.1,fun i b => h (f.2 i b)⟩
  endpoint_comm _ _ := rfl
  boundary_comm _ _ := rfl

theorem chartEdge_iff (U : Finset V) (e : E) :
    (∀ b, X.endpoint e b ∈ U) ↔ X.cellVertices (.edge e) ⊆ U := by
  classical
  constructor
  · intro h v hv
    simp only [cellVertices,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact h false
    · exact h true
  · intro h b
    cases b <;> apply h <;> simp [cellVertices]

theorem chartFace_iff (U : Finset V) (f : F) :
    (∀ i b, X.endpoint (X.boundary f i).1 b ∈ U) ↔ X.cellVertices (.face f) ⊆ U := by
  classical
  letI : DecidableEq V := Classical.decEq V
  constructor
  · intro h v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact h i (X.boundary f i).2
  · intro h i b
    obtain ⟨j,hj⟩ := X.corner_of_side f i b
    apply h
    exact mem_image.mpr ⟨j,mem_univ _,hj.symm⟩

/-- A genuine original cell whose vertices lie in U is present in
the induced chart, with its actual original label. -/
def chartCell (U : Finset V) (c : Cell V E F) (hc : X.cellVertices c ⊆ U) :
    Cell (ChartV U) (X.ChartE U) (X.ChartF U) :=
  match c with
  | .vertex v => .vertex ⟨v,hc (by simp [cellVertices])⟩
  | .edge e => .edge ⟨e,(X.chartEdge_iff U e).mpr hc⟩
  | .face f => .face ⟨f,(X.chartFace_iff U f).mpr hc⟩

def chartCellLabel (U : Finset V) :
    Cell (ChartV U) (X.ChartE U) (X.ChartF U) → Cell V E F
  | .vertex v => .vertex v.1
  | .edge e => .edge e.1
  | .face f => .face f.1

@[simp] theorem chartCell_label (U : Finset V) (c : Cell V E F) (hc : X.cellVertices c ⊆ U) :
    X.chartCellLabel U (X.chartCell U c hc) = c := by cases c <;> rfl

theorem chartCellLabel_inj (U : Finset V) : Function.Injective (X.chartCellLabel U) := by
  intro a b h
  cases a <;> cases b <;> simp only [chartCellLabel,Cell.vertex.injEq,Cell.edge.injEq,Cell.face.injEq] at h ⊢ <;> first | exact Subtype.ext h | contradiction

/-- The original anchors are unchanged by restricting the actual
cell complex. -/
theorem chartCell_anchor (U : Finset V) [DecidableEq E] [DecidableEq F]
    (c : Cell V E F) (hc : X.cellVertices c ⊆ U) :
    ((X.vertexChart U).anchor (X.chartCell U c hc)).1 = X.anchor c := by cases c <;> rfl

#print axioms vertexChart
#print axioms vertexChartInclusion
#print axioms chartCell_label
#print axioms chartCell_anchor
end
end RandomThresholds.TriComplex
