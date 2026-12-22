module

public import NeuralCodes.WordProblem

/-!
# Completeness of halting at zero

Given a semidecision procedure, compose its code with the constant program
returning the encoded parameter. The resulting program ignores its input,
and distinct parameters give distinct codes.
-/

@[expose] public section

namespace NeuralCodes.Counter

open Nat.Partrec

variable {X Y : Type} [Primcodable X] [Primcodable Y] {p : X → Prop} {q : Y → Prop}

/-- The reduction to halting at zero is injective and primitive recursive. -/
theorem re_primrec_reduction (h : REPred p) :
    ∃ f : X → Code, Primrec f ∧ Function.Injective f ∧ ∀ x, p x ↔ Halts (f x) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp h
  refine ⟨_, Code.primrec₂_comp.comp (Primrec.const c)
    (Code.primrec_const.comp Primrec.encode), ?_, ?_⟩
  · intro x y hxy
    injection hxy with _ he
    exact Encodable.encode_injective (Code.const_inj he)
  · intro x
    simp [Halts, Code.eval, hc, Part.assert]

/-- Every recursively enumerable predicate reduces to halting at zero. -/
theorem re_reduces (h : REPred p) : p ≤₀ Halts := by
  obtain ⟨f, hf, _, he⟩ := re_primrec_reduction h
  exact ⟨f, hf.to_comp, he⟩

/-- A computable preimage of a recursively enumerable predicate is recursively enumerable. -/
theorem re_of_reduces (h : p ≤₀ q) (hq : REPred q) : REPred p := by
  obtain ⟨f, hf, he⟩ := h
  rw [show p = fun x => q (f x) from funext fun x => propext (he x)]
  exact Partrec.comp hq hf

/-- Halting at zero is complete for recursively enumerable predicates. -/
theorem re_iff_reduces : REPred p ↔ p ≤₀ Halts :=
  ⟨re_reduces, fun h => re_of_reduces h (ComputablePred.halting_problem_re 0)⟩

end NeuralCodes.Counter
