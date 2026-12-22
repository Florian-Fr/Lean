module

public import NeuralCodes.CellCompletion
public import NeuralCodes.PresentationReduction

/-!
# Finding an enlargement by unbounded search

A primitive recursive family of input complexes and a pointwise existence
proof suffice. The search enumerates codes for a pair of complexes and the
two pairs of tables. The output has dimension at most three.
-/

@[expose] public section

namespace NeuralCodes.Cells

/-- Extract a computable family without any bound on the size of the enlargements. -/
theorem find_completion {X : Type} [Primcodable X] {f : X → Rows} (hf : Primrec f)
    (h : ∀ x, Completion (f x)) (hv : ∀ x, ∃ v : ℕ, ({v} : Finset ℕ) ∈ listComplex (f x)) :
    ∃ g : X → Rows, Computable g ∧ ∀ x, sparseLists 4 (g x) ∧ (g x).flatten ≠ [] ∧
      (IsContractible (listComplex (g x)) ↔ Simple (f x)) := by
  obtain ⟨t, ht, he⟩ := Rabin.search (P := fun x c => Check (f x) c)
    (check_prim.comp (hf.comp .fst) .snd) (fun x => (h x).certificate)
  refine ⟨_, Computable.fst.comp (Computable.snd.comp ht),
    fun x => ⟨(he x).2.2.1, ?_, (he x).correct⟩⟩
  intro hnil
  obtain ⟨v, hmem⟩ := hv x
  have hm := ((he x).2.1 {v} (by simp)).mp ((he x).1.le hmem)
  rw [JoinQueries.bot_of_flatten hnil] at hm
  exact hm

end NeuralCodes.Cells
