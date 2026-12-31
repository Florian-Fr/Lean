import RandomThresholds.PruningCapTouchedSupport
import RandomThresholds.PruningChartFlags
import RandomThresholds.PruningBaryShortWords
import RandomThresholds.LocalGlobalDiskProjection

/-! The actual finite chart includes every original cell of every
touched cap's boundary. The cost of these boundary labels is linear
in cap radius, not in the number of its possible relators. -/
namespace RandomThresholds.Pruning
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable (X : TriComplex V E F)

def capRim (c : CapIndex X.barycentric) : Finset V :=
  univ.biUnion (X.cellVertices ∘ c.circle.vertex)

theorem cellVertices_card_le (c : Cell V E F) : (X.cellVertices c).card ≤ 3 := by
  cases c with
  | vertex v => rw [X.cellVertices_card_vertex]; decide
  | edge e => rw [X.cellVertices_card_edge]; decide
  | face f => rw [X.cellVertices_card_face]

theorem capRim_contains (c : CapIndex X.barycentric) (i : Fin (c.b+3)) :
    X.cellVertices (c.circle.vertex i) ⊆ capRim X c := by
  intro v hv
  exact mem_biUnion.mpr ⟨i,mem_univ _,hv⟩

theorem capRim_card (c : CapIndex X.barycentric) :
    (capRim X c).card ≤ 3*(c.b+3) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin (c.b+3), 3 := sum_le_sum (fun i _ => cellVertices_card_le X (c.circle.vertex i))
    _ = _ := by simp [Nat.mul_comm]

def chartCircle (c : CapIndex X.barycentric) (U : Finset V) (h : capRim X c ⊆ U) :
    WeakDrawnCircle (X.vertexChart U).barycentric c.b where
  vertex i := X.chartCell U (c.circle.vertex i) ((capRim_contains X c i).trans h)
  edge i := by
    apply X.chartBary_edge U
    simpa only [chartCell_label] using c.circle.edge i

@[simp] theorem chartCircle_label (c : CapIndex X.barycentric) (U : Finset V)
    (h : capRim X c ⊆ U) (i : Fin (c.b+3)) :
    X.chartCellLabel U ((chartCircle X c U h).vertex i) = c.circle.vertex i :=
  X.chartCell_label U _ _

variable {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable (d : WeakDrawnDisk γ)

local instance : DecidableEq {c : CapIndex X.barycentric // shortNullCap r c} := Classical.decEq _

/-- Given a selected support for the actual nullity of each permitted
short cap, one finite vertex chart contains every touched base cell,
every touched cap witness, and every boundary label of each such cap.
The dependence on the actual coarse diagram area is linear. -/
theorem chart_support_of_caps
    (C : ℕ)
    (ok : {c : CapIndex X.barycentric // shortNullCap r c} → Finset V → Prop)
    (hs : ∀ c, ∃ A, ok c A ∧ A.card ≤ C*(r+1)) :
    ∃ U : Finset V,
      U.card ≤ 3*d.domain.area*(C*(r+1)+3*(r+1)) ∧
      (∀ x ∈ touchedBase d, X.cellVertices x ⊆ U) ∧
      (∀ c ∈ touchedCaps d, ∃ A ⊆ U, ok c A ∧ capRim X c.val ⊆ U) := by
  classical
  choose A hA hcard using hs
  let B := fun c : {c : CapIndex X.barycentric // shortNullCap r c} => A c ∪ capRim X c.val
  let U := touchedSupport d X.cellVertices B
  refine ⟨U,?_,?_,?_⟩
  · apply (touchedSupport_card d X.cellVertices B (C*(r+1)+3*(r+1)) ?_ ?_).trans
    · exact Nat.mul_le_mul_right _ d.domain.card_vertices_le_three_area
    · intro x _
      have hp := cellVertices_card_le X x
      have ht : 3 ≤ 3*(r+1) := by omega
      omega
    · intro c _
      apply (card_union_le _ _).trans
      apply Nat.add_le_add (hcard c)
      exact (capRim_card X c.val).trans (Nat.mul_le_mul_left 3 (by have := c.2.1; omega))
  · intro x hx
    exact touchedSupport_base d X.cellVertices B hx
  · intro c hc
    have H := touchedSupport_cap d X.cellVertices B hc
    exact ⟨A c,Finset.subset_union_left.trans H,hA c,Finset.subset_union_right.trans H⟩

#print axioms chartCircle_label
#print axioms chart_support_of_caps
end
end RandomThresholds.Pruning
