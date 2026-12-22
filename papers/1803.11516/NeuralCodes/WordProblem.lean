module

public import NeuralCodes.CounterControl
public import NeuralCodes.CounterHalting
public import NeuralCodes.RuleHalting
public import NeuralCodes.RuleWords
public import Mathlib.Computability.Reduce
import Mathlib.Data.Fintype.EquivFin

/-!
# An undecidable word problem for a fixed finite presentation

The input to the word problem is a signed list of generators. The group, including
the marker and all transition letters, is fixed. Only the number of copies of the
translation letter in the test word depends on the code of the partial recursive function.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Nat.Partrec

/-- The source language of codes halting at zero. -/
def Halts (c : Code) := (Code.eval c 0).Dom

/-- A primitive recursive reduction from halting to words in one fixed presentation. -/
theorem halting_words :
    ∃ (A : Type) (_ : Fintype A) (S : Set (FreeGroup A)), S.Finite ∧
      ∀ [Primcodable A], ∃ f : Code → List (A × Bool), Primrec f ∧
        ∀ c, TrivialWord S (f c) ↔ Halts c := by
  obtain ⟨c, hc⟩ := universal
  obtain ⟨Q, hQ, prog, q, hp⟩ := finite_control c
  obtain ⟨E, hE, R, H, hr⟩ := machine_group prog
  refine ⟨Gen Q E, inferInstance, rels R H, rels_finite R H, ?_⟩
  intro _
  obtain ⟨f, hf, he⟩ := words R H q
  refine ⟨_, hf.comp Primrec.encode, fun a => ?_⟩
  rw [he, hr, hp, hc, Denumerable.ofNat_encode]
  rfl

/-- The Novikov–Boone theorem. There is a finite group presentation with
undecidable word problem, for every primitive coding of its finite alphabet. -/
theorem novikov_boone :
    ∃ (A : Type) (_ : Fintype A) (S : Set (FreeGroup A)), S.Finite ∧
      ∀ [Primcodable A], ¬ ComputablePred (TrivialWord S) := by
  obtain ⟨A, hA, S, hs, h⟩ := halting_words
  refine ⟨A, hA, S, hs, ?_⟩
  intro _ hd
  obtain ⟨f, hf, he⟩ := h
  have hr : Halts ≤₀ TrivialWord S := ⟨f, hf.to_comp, fun c => (he c).symm⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hr hd)

end NeuralCodes.Counter
