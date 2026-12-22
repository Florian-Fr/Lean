module

public import NeuralCodes.RabinEmbedding
public import NeuralCodes.CentralWords
public import NeuralCodes.CentralCollapse
public import NeuralCodes.WordProblem
import Mathlib.Data.Fintype.EquivFin

/-!
# Undecidability of triviality among perfect groups

The alphabet and the number of relators are fixed. The reduction changes the
signed words of the presentation as a primitive recursive function of the input.
Every group in the family is perfect, including the nontrivial ones.
-/

@[expose] public section

namespace NeuralCodes.Rabin

open Counter Nat.Partrec

/-- Triviality of the group presented by the given list of signed words. -/
def Trivial {I : Type} (rs : List (List (I × Bool))) : Prop :=
  Subsingleton (PresentedGroup (presented rs))

/-- The central presentation is trivial exactly for a positive word problem instance. -/
theorem cover_trivial {A : Type} {S : Set (FreeGroup A)} {d : L A → ℕ} {w : FreeGroup A}
    (hd : Function.Injective d) :
    Subsingleton (PresentedGroup (cover S d w)) ↔ PresentedGroup.mk S w = 1 :=
  (cover_iff S d w).trans (trivial_iff hd)

/-- A fixed number of relators on a fixed alphabet suffices to encode halting. -/
theorem halting_presentations :
    ∃ (I : Type) (_ : Fintype I) (_ : Primcodable I) (m : ℕ)
      (p : Code → List (List (I × Bool))), Primrec p ∧
      ∀ c, (p c).length = m ∧ Group.IsPerfect (PresentedGroup (presented (p c))) ∧
        (Trivial (p c) ↔ Halts c) := by
  obtain ⟨A, hA, S, hs, h⟩ := halting_words
  let : Primcodable A := Primcodable.ofEquiv _ (Fintype.equivFin A)
  obtain ⟨f, hf, hword⟩ := h
  let d : L A → ℕ := Encodable.encode
  have hd : Function.Injective d := Encodable.encode_injective
  obtain ⟨g, m, hg, he⟩ := present_cover S hs d
  refine ⟨L A, inferInstance, inferInstance, m, _, hg.comp hf, fun c => ?_⟩
  obtain ⟨hlen, hrel⟩ := he (f c)
  refine ⟨hlen, ?_, ?_⟩
  · rw [hrel]
    exact cover_perfect _ _ _
  rw [Trivial, hrel, cover_trivial hd]
  exact hword c

/-- Undecidability of triviality for finite group presentations on a fixed alphabet. -/
theorem adian_rabin :
    ∃ (I : Type) (_ : Fintype I) (_ : Primcodable I), ¬ ComputablePred (Trivial (I := I)) := by
  obtain ⟨I, hi, hp, m, p, h, he⟩ := halting_presentations
  refine ⟨I, hi, hp, fun ht => ?_⟩
  have hr : Halts ≤₀ Trivial (I := I) := ⟨p, h.to_comp, fun c => (he c).2.2.symm⟩
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible hr ht)

end NeuralCodes.Rabin
