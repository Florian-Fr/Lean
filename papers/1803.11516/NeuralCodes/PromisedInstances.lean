module

public import NeuralCodes.RecognitionHardness

/-!
# Recognition on inputs of the stated dimension and sparsity

The reductions can meet the size and validity conditions on both positive and
negative instances. In the cone code there is exactly one missing nonempty
face, the singleton containing the apex. Even an algorithm whose answer is
unconstrained on all other codes would decide the halting problem.
-/

@[expose] public section

namespace NeuralCodes.Hardness

/-- A list of all nonempty faces of a complex of dimension exactly `d`. -/
def Exact (d : ℕ) (L : Rows) : Prop :=
  validFaceList L ∧ sparseLists (d + 1) L ∧ ¬ sparseLists d L

/-- The largest codeword has size `k + 1`. The only missing face is the apex. -/
def OneMissing (k : ℕ) (L : Rows) : Prop :=
  sparseLists (k + 1) L ∧ ¬ sparseLists k L ∧
    ∀ s, (s ∈ listComplex L ∧ s ∉ wordSet L ↔ s = {0})

variable {X : Type} [Primcodable X] {p : X → Prop} (d : ℕ) (hd : 3 ≤ d)

include hd in
/-- On all inputs the computed list is valid and has dimension exactly `d`. -/
theorem exact_instances (hp : REPred p) :
    ∃ f : X → Rows, Computable f ∧ ∀ x, Exact d (f x) ∧
      (IsContractible (listComplex (f x)) ↔ p x) := by
  obtain ⟨g, hg, hg'⟩ := Cells.contractible_reduction hp
  refine ⟨padDimension d ∘ g, (primrec_padDimension d).to_comp.comp hg, fun x => ?_⟩
  obtain ⟨hs, hn, he⟩ := hg' x
  have hl : sparseLists (d + 1) (g x) := fun s h => (hs s h).trans (Nat.succ_le_succ hd)
  have hv := padDimension_valid hn hl
  refine ⟨hv, ?_⟩
  have hh := exactContractible_padDimension d (g x)
  rwa [exactContractible, and_iff_right hv.1, and_iff_right hv.2.1, and_iff_right hv.2.2,
    contractibleDim, and_iff_right hl, he] at hh

include hd in
/-- Every output code meets the promise, including the negative instances. -/
theorem cone_instances (hp : REPred p) :
    ∃ f : X → Rows, Computable f ∧ ∀ x, OneMissing (d + 1) (f x) ∧
      (goodLists (f x) ↔ p x) := by
  obtain ⟨g, hg, hg'⟩ := exact_instances d hd hp
  refine ⟨coneLists ∘ g, primrec_coneLists.to_comp.comp hg, fun x => ?_⟩
  obtain ⟨⟨hv, hs, hn⟩, he⟩ := hg' x
  have hne : codeFaces (g x) ≠ [] := by
    intro h
    apply hn
    intro s hmem
    obtain ⟨l, hl, -⟩ := mem_codeFaces_iff.mp (((validFaceList_iff _).mp hv s).mpr hmem)
    simp [h] at hl
  exact ⟨⟨(sparseLists_coneLists_iff _ _).mpr hs,
    mt (sparseLists_coneLists_iff _ _).mp hn, coneLists_missing_iff hne⟩,
    (goodLists_coneLists_iff hne).trans he⟩

include hd in
/-- Lemma 4.2 on valid face lists alone, in every dimension at least three. -/
theorem exact_promise {q : Rows → Prop} (hq : ComputablePred q) :
    ¬ ∀ L, Exact d L → (q L ↔ IsContractible (listComplex L)) := by
  obtain ⟨f, hf, h⟩ := exact_instances d hd (ComputablePred.halting_problem_re 0)
  intro he
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    ⟨f, hf, fun x => ((he _ (h x).1).trans (h x).2).symm⟩ hq)

include hd in
/-- Theorem 4.3 restricted to codes with a single missing nonempty face. -/
theorem cone_promise {q : Rows → Prop} (hq : ComputablePred q) :
    ¬ ∀ L, OneMissing (d + 1) L → (q L ↔ goodLists L) := by
  obtain ⟨f, hf, h⟩ := cone_instances d hd (ComputablePred.halting_problem_re 0)
  intro he
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    ⟨f, hf, fun x => ((he _ (h x).1).trans (h x).2).symm⟩ hq)

end NeuralCodes.Hardness
