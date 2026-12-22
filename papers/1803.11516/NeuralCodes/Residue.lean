module

public import NeuralCodes.Assembly
public import NeuralCodes.Wires

/-!
# The residual graph of a formula

Each retained binary input attaches its vertex to precisely one pole. Every other retained edge
off the axis lies on a pendant path of length at most two. Two rounds of leaf collapses therefore
reduce the graph to the edge joining the poles.
-/

@[expose] public section

namespace NeuralCodes.SAT

open Vertex Finset PreAbstractSimplicialComplex

variable {m n : ℕ}

/-- The graph on the wires retained after the gates have collapsed. -/
def residue (φ : Formula m n) (x : Fin m → Bool) :
    PreAbstractSimplicialComplex (Vertex m n) :=
  ⨆ w, ⨆ _ : Keep φ x w, simplex (edge w)

/-- Every face in the residual graph belongs to a retained edge. -/
theorem residue_public {φ : Formula m n} {x : Fin m → Bool} {σ : Finset (Vertex m n)}
    (h : σ ∈ residue φ x) : ∃ w, Keep φ x w ∧ σ ⊆ edge w := by
  obtain ⟨w, hw⟩ := mem_assembly.mp h
  obtain ⟨hk, hσ⟩ := mem_assembly.mp hw
  exact ⟨w, hk, (mem_simplex.mp hσ).2⟩

/-- A wire occurs in the residual graph precisely when it was retained. -/
theorem residue_edges (φ : Formula m n) (x : Fin m → Bool) (w : Wire m n) :
    edge w ∈ residue φ x ↔ Keep φ x w := by
  constructor
  · intro h
    obtain ⟨v, hv, hsub⟩ := residue_public h
    have he := edge_injective (eq_of_subset_of_card_le hsub (by simp [edge_card]))
    exact he.symm ▸ hv
  · intro h
    exact mem_assembly.mpr ⟨w, mem_assembly.mpr ⟨h, mem_simplex.mpr
      ⟨card_pos.mp (by rw [edge_card]; decide), Subset.rfl⟩⟩⟩

/-- Neighbors of the poles away from the axis. -/
private inductive Branch (m n : ℕ)
  | leg (i : Fin m) (b : Bool)
  | path (i : Fin m) (b : Bool)
  | input (j : Fin n) (first : Bool)
  | tail
  deriving Fintype

private def endpoint : Branch m n → Vertex m n
  | .leg i b => foot i b
  | .path i b => aux i b
  | .input j f => node j f
  | .tail => last

private def anchor (φ : Formula m n) (x : Fin m → Bool) : Branch m n → Bool
  | .leg _ b | .path _ b => b
  | .input j f => !(pick φ x j f)
  | .tail => false

private def axis (m n : ℕ) : PreAbstractSimplicialComplex (Vertex m n) :=
  simplex (edge .axis)

private def branches (φ : Formula m n) (x : Fin m → Bool) :
    PreAbstractSimplicialComplex (Vertex m n) :=
  (⨆ a, simplex {endpoint a, pole (anchor φ x a)}) ⊔ axis m n

private theorem branches_collapse (φ : Formula m n) (x : Fin m → Bool) :
    CollapsesTo (branches φ x) (axis m n) := by
  apply attach_leaves
  · intro a b h
    cases a <;> cases b <;> simp_all [endpoint]
  · intro a
    cases a <;> simp [axis, edge, endpoint]
  · intro a
    rw [axis, singleton_mem_simplex, edge]
    cases anchor φ x a <;> simp

private theorem residue_eq (φ : Formula m n) (x : Fin m → Bool) :
    residue φ x =
      (⨆ p : Fin m × Bool, simplex {tip p.1 p.2, aux p.1 p.2}) ⊔ branches φ x := by
  apply le_antisymm
  · refine iSup_le fun w => iSup_le fun hw => ?_
    cases w with
    | axis => exact le_sup_right.trans le_sup_right
    | leg i b =>
      rw [edge, pair_comm]
      exact (le_iSup (fun a => simplex {endpoint a, pole (anchor φ x a)}) (.leg i b)).trans
        (le_sup_left.trans le_sup_right)
    | path i b =>
      rw [edge, pair_comm]
      exact (le_iSup (fun a => simplex {endpoint a, pole (anchor φ x a)}) (.path i b)).trans
        (le_sup_left.trans le_sup_right)
    | stem i b =>
      rw [edge, pair_comm]
      exact (le_iSup (fun p : Fin m × Bool => simplex {tip p.1 p.2, aux p.1 p.2}) (i, b)).trans
        le_sup_left
    | input j f b =>
      have he : b = !(pick φ x j f) := by
        have hn : b ≠ pick φ x j f := hw
        cases b <;> cases h : pick φ x j f <;> simp_all
      rw [edge, he, pair_comm]
      exact (le_iSup (fun a => simplex {endpoint a, pole (anchor φ x a)}) (.input j f)).trans
        (le_sup_left.trans le_sup_right)
    | tail =>
      rw [edge, pair_comm]
      exact (le_iSup (fun a => simplex {endpoint a, pole (anchor φ x a)}) .tail).trans
        (le_sup_left.trans le_sup_right)
    | base _ | sig _ _ | stop => exact False.elim hw
  · have incl : ∀ w : Wire m n, Keep φ x w → simplex (edge w) ≤ residue φ x :=
      fun w hk => simplex_le_iff.mpr fun _ => (residue_edges φ x w).mpr hk
    refine sup_le (iSup_le fun p => ?_) (sup_le (iSup_le fun a => ?_) (incl .axis trivial))
    · rw [pair_comm]
      exact incl (.stem p.1 p.2) trivial
    · rw [pair_comm]
      cases a with
      | leg i b => exact incl (.leg i b) trivial
      | path i b => exact incl (.path i b) trivial
      | tail => exact incl .tail trivial
      | input j f => exact incl (.input j f (!(pick φ x j f))) (by simp [Keep])

/-- For any choice of truth values the residual graph collapses to a pole. -/
theorem residue_collapse (φ : Formula m n) (x : Fin m → Bool) :
    CollapsesTo (residue φ x) (point (.pole true)) := by
  rw [residue_eq]
  refine CollapsesTo.trans ?_ ((branches_collapse φ x).trans
    (collapsesTo_point_simplex (mem_insert_self _ _)))
  apply attach_leaves
  · intro p q h
    exact Prod.ext (tip.inj h).1 (tip.inj h).2
  · intro p h
    rcases h with ha | hb
    · obtain ⟨a, ha⟩ := mem_assembly.mp ha
      cases a <;> simp [endpoint] at ha
    · change {tip p.1 p.2} ∈ axis m n at hb
      simp [axis, edge] at hb
  · intro p
    exact Or.inl (mem_assembly.mpr ⟨.path p.1 p.2,
      singleton_mem_simplex.mpr (mem_insert_self _ _)⟩)

end NeuralCodes.SAT
