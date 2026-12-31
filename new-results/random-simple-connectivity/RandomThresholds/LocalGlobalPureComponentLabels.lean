import RandomThresholds.LocalGlobalMinimumBridge

/-! Actual support label sets and sparse induced-chart conversion.
This separates the probability event bounding label counts from
edge counts needed by corrected local null-word compression. -/
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace RandomThresholds.Pruning
open TriComplex
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {S : FaceState X.incident}
variable [Fintype V] [Fintype E] [Fintype F] [LinearOrder V] [Nonempty V] [Nonempty E]
noncomputable section
local instance (c : PureClass X S) : Fintype (pureFaceSet c) := Fintype.ofFinite _
local instance (c : PureClass X S) : Fintype (PureSupportEdge c) := Fintype.ofFinite _
local instance (c : PureClass X S) : Fintype (PureSupportVertex c) := Fintype.ofFinite _

def pureSupportLabels (c : PureClass X S) : Finset V :=
  Finset.univ.image (fun v : PureSupportVertex c => v.1)

theorem pureSupportLabels_card (c : PureClass X S) :
    (pureSupportLabels c).card = Nat.card (PureSupportVertex c) := by
  rw [pureSupportLabels,Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_univ,Nat.card_eq_fintype_card]

theorem pureSupportLabels_endpoint (c : PureClass X S) (e : PureSupportEdge c) (b : Bool) :
    X.endpoint e.1.1 b ∈ pureSupportLabels c :=
  Finset.mem_image.mpr ⟨(pureSupport c).endpoint e b,Finset.mem_univ _,rfl⟩

def pureSupportChartEdge (c : PureClass X S) :
    PureSupportEdge c → X.ChartE (pureSupportLabels c) :=
  fun e => ⟨e.1.1,pureSupportLabels_endpoint c e⟩

theorem pureSupportChartEdge_injective (c : PureClass X S) :
    Function.Injective (pureSupportChartEdge c) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun e : X.ChartE (pureSupportLabels c) => e.1) h))

def pureSupportChartFace (c : PureClass X S) :
    pureFaceSet c → X.ChartF (pureSupportLabels c) :=
  fun f => ⟨f.1.1,fun i b => pureSupportLabels_endpoint c ((pureSupport c).boundary f i).1 b⟩

theorem pureSupportChartFace_injective (c : PureClass X S) :
    Function.Injective (pureSupportChartFace c) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun f : X.ChartF (pureSupportLabels c) => f.1) h))

theorem pureSupportEdges_le_chart (c : PureClass X S) :
    Nat.card (PureSupportEdge c) ≤ Nat.card (X.ChartE (pureSupportLabels c)) :=
  Nat.card_le_card_of_injective (pureSupportChartEdge c) (pureSupportChartEdge_injective c)

theorem pureSupportFaces_le_chart (c : PureClass X S) :
    Nat.card (pureFaceSet c) ≤ Nat.card (X.ChartF (pureSupportLabels c)) :=
  Nat.card_le_card_of_injective (pureSupportChartFace c) (pureSupportChartFace_injective c)

theorem pureSupportEdges_le_three_faces (c : PureClass X S) :
    Nat.card (PureSupportEdge c) ≤ 3*Nat.card (pureFaceSet c) := by
  have H := Nat.card_le_card_of_surjective
    (fun fi : pureFaceSet c × Fin 3 => ((pureSupport c).boundary fi.1 fi.2).1) (by
      intro e
      obtain ⟨f,i,hi⟩ := (stateComplex X S).support_every_edge (pureFaceSet c) e
      exact ⟨(f,i),hi⟩)
  simpa [Nat.card_prod,Nat.mul_comm] using H

/-- Flag sparsity turns an actual label bound into the edge bound
required by the deterministic compression theorem. -/
theorem pureSupportEdges_le_flag_sparse (c : PureClass X S) (K : ℕ)
    (h : Nat.card (X.ChartE (pureSupportLabels c)) ≤ K*(pureSupportLabels c).card) :
    (minimumComponentEdges (some c)).card ≤ K*(pureSupportLabels c).card := by
  rw [← pureSupport_edge_card c]
  exact (pureSupportEdges_le_chart c).trans h

/-- LM sparsity counts actual triangular cells rather than edges. -/
theorem pureSupportEdges_le_lm_sparse (c : PureClass X S) (K : ℕ)
    (h : Nat.card (X.ChartF (pureSupportLabels c)) ≤ K*(pureSupportLabels c).card) :
    (minimumComponentEdges (some c)).card ≤ (3*K)*(pureSupportLabels c).card := by
  rw [← pureSupport_edge_card c,Nat.mul_assoc]
  exact (pureSupportEdges_le_three_faces c).trans
    (Nat.mul_le_mul_left 3 ((pureSupportFaces_le_chart c).trans h))

/-- A simple bound by distinct actual traversed edges, valid in both
models once their respective sparse chart estimate is supplied. -/
theorem pureSupportEdges_of_label_bound (c : PureClass X S) (B K : ℕ)
    (q : List (Dart (StateEdge X S)))
    (hs : (minimumComponentEdges (some c)).card ≤ K*(pureSupportLabels c).card)
    (h : (pureSupportLabels c).card ≤ B*((componentUsed q (some c)).card+1)) :
    (minimumComponentEdges (some c)).card ≤ (K*B)*((componentUsed q (some c)).card+1) := by
  rw [Nat.mul_assoc]
  exact hs.trans (Nat.mul_le_mul_left K h)

#print axioms pureSupportLabels_card
#print axioms pureSupportEdges_le_flag_sparse
#print axioms pureSupportEdges_le_lm_sparse
#print axioms pureSupportEdges_of_label_bound
end
end RandomThresholds.Pruning
