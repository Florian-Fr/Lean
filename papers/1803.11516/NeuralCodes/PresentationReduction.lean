module

public import NeuralCodes.PresentationFamily
public import NeuralCodes.GridSearch

/-!
# The presentation problem and Section 4

The contraction search gives reductions from contractibility and local goodness
to triviality in one family of finite presentations. In the other direction,
a geometric construction assigns a complex to each presentation
in the halting family. We characterize such an assignment by many-one completeness.
This is stronger than the undecidability conclusion alone.
-/

@[expose] public section

namespace NeuralCodes.Rabin

open Counter Nat.Partrec

/-- The contraction search gives presentations with computable identities on one
alphabet for the recognition problems in Lemma 4.2 and Theorem 4.3. -/
theorem section_four_families :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Primcodable I) (k : ℕ),
      Nonempty (Family Halts I k) ∧
      (∀ d, Nonempty (Family (exactContractible d) I k)) ∧
      (∀ d, Nonempty (Family (sparseGood (d + 2)) I k)) ∧
      ∀ d, Nonempty (Family (sparseGoodCover (d + 2)) I k) := by
  obtain ⟨I, hI, hd, hp, k, h⟩ := presentation_family
  exact ⟨I, hI, hd, hp, k, h (ComputablePred.halting_problem_re 0),
    fun d => h (Grid.exactContractible_re d), fun d => h (Grid.sparseGood_re d),
    fun d => h (Grid.sparseGoodCover_re d)⟩

variable {I : Type} [Fintype I] [DecidableEq I] [Primcodable I] {k : ℕ}

/-- Triviality in the halting family is undecidable even with the indexed identities
computable from the same parameter. -/
theorem Family.undecidable (F : Family Halts I k) :
    ¬ ComputablePred (fun c => Subsingleton (Presented (F.rel c))) := by
  rw [show (fun c => Subsingleton (Presented (F.rel c))) = Halts from
    funext fun c => propext (F.trivial c)]
  exact ComputablePred.halting_problem 0

/-- A computable choice of complexes, all of dimension at most `d`, contractible
exactly when the corresponding presented groups are trivial. -/
def RealizedAt (F : Family Halts I k) (d : ℕ) : Prop :=
  ∃ build : Nat.Partrec.Code → Rows, Computable build ∧ ∀ c,
    sparseLists (d + 1) (build c) ∧
    (IsContractible (listComplex (build c)) ↔ Subsingleton (Presented (F.rel c)))

/-- The dimension condition can be imposed on every output, including negative cases. -/
theorem realized_iff (F : Family Halts I k) (d : ℕ) :
    RealizedAt F d ↔ Halts ≤₀ contractibleDim d := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, fun c => ?_⟩
    rw [contractibleDim, and_iff_right (h c).1, (h c).2, F.trivial]
  rintro ⟨f, hf, h⟩
  have hp := Primrec.ite (primrec_sparseLists (d + 1)) Primrec.id (Primrec.const [])
  refine ⟨_, hp.to_comp.comp hf, fun c => ?_⟩
  by_cases hs : sparseLists (d + 1) (f c)
  · rw [ite_eq_left hs, F.trivial, h, contractibleDim, and_iff_right hs]
    exact ⟨hs, Iff.rfl⟩
  rw [ite_eq_right hs, F.trivial, h, contractibleDim]
  have hb : listComplex [] = ⊥ := JoinQueries.bot_of_flatten rfl
  simp only [hs, hb, not_contractible_bot, false_and, iff_self, and_true]
  simp [sparseLists, wordSet]

/-- A criterion for completeness of the two recognition problems for recursively
enumerable predicates, using the same presentation family in every dimension. -/
theorem realized_iff_complete (F : Family Halts I k) (d : ℕ) :
    RealizedAt F d ↔ ManyOneEquiv Halts (exactContractible d) ∧
      ManyOneEquiv Halts (sparseGood (d + 2)) := by
  rw [realized_iff]
  have he := exactContractible_manyOneEquiv d
  have hg := contractibleDim_manyOneEquiv d
  exact ⟨fun h => ⟨⟨h.trans he.2, re_reduces (Grid.exactContractible_re d)⟩,
      h.trans hg.1, re_reduces (Grid.sparseGood_re d)⟩,
    fun h => h.1.1.trans he.1⟩

end NeuralCodes.Rabin
