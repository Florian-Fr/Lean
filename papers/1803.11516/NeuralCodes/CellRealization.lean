module

public import NeuralCodes.CellRows
public import NeuralCodes.CellPoly
public import NeuralCodes.NumberPresentation

/-!
# Effective two-dimensional realization of a group presentation

A list of signed words gives a primitive recursive list of edges and triangles.
The polyhedron is path connected. The fundamental group at every point is the
presented group. Applied to the halting family this gives undecidability of
simple connectivity on lists of dimension at most two.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb.Nerve

variable {I X : Type} [Primcodable X] [Fintype I] [DecidableEq I] [Primcodable I]
  {k : ℕ} {p : X → Prop}

/-- Simple connectivity of the complex specified by a list of generators. -/
def Simple (y : Rows) := SimplyConnectedSpace (Poly (listComplex y))

/-- The uniform geometric construction for a family of indexed group presentations. -/
theorem realize (F : Rabin.Family p I k) :
    ∃ build : X → Rows, Primrec build ∧ ∀ x,
      sparseLists 3 (build x) ∧ PathConnectedSpace (Poly (listComplex (build x))) ∧
      (∀ y : Poly (listComplex (build x)),
        Nonempty (FundamentalGroup (Poly (listComplex (build x))) y ≃*
          Rabin.Presented (F.rel x))) ∧ (Simple (build x) ↔ p x) := by
  obtain ⟨f, hf, he⟩ := numbered F.rel_prim
  refine ⟨_, rows_prim.comp hf, fun x => ⟨rows_sparse _, ?_⟩⟩
  unfold Simple
  rw [rows_complex, simple_iff]
  obtain ⟨hconn, hπ⟩ := poly_equiv (rels (f x)) label
  obtain ⟨e⟩ := he x
  exact ⟨hconn, fun y => ⟨(hπ y).some.trans e⟩,
    e.toEquiv.subsingleton_congr.trans (F.trivial x)⟩

/-- All recursively enumerable predicates reduce to simple connectivity by lists
of edges and triangles. Every output is path connected. -/
theorem simple_reduction (hp : REPred p) :
    ∃ build : X → Rows, Primrec build ∧ ∀ x,
      sparseLists 3 (build x) ∧ PathConnectedSpace (Poly (listComplex (build x))) ∧
        (Simple (build x) ↔ p x) := by
  obtain ⟨I, hi, hd, hc, k, h⟩ := Rabin.presentation_family
  obtain ⟨f, hf, he⟩ := realize (h hp).some
  exact ⟨f, hf, fun x => ⟨(he x).1, (he x).2.1, (he x).2.2.2⟩⟩

/-- No algorithm decides simple connectivity even with path connectedness
and dimension at most two included in the membership test. -/
theorem simple_undecidable :
    ¬ ComputablePred (fun x => sparseLists 3 x ∧
      PathConnectedSpace (Poly (listComplex x)) ∧ Simple x) := by
  obtain ⟨f, hf, he⟩ := simple_reduction (ComputablePred.halting_problem_re 0)
  intro h
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_of_manyOneReducible ⟨f, hf.to_comp, fun x => ?_⟩ h
  rw [and_iff_right (he x).1, and_iff_right (he x).2.1, (he x).2.2]

end NeuralCodes.Cells
