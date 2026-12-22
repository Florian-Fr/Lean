module

public import NeuralCodes.Hardness

/-!
# Sizes of the two incidence tables

Every binary language with a polynomial time verifier admits a polynomial time
transformation to formulas whose associated face and code tables both have polynomial
length. The machine bound here is for the transformation to formulas.
-/

@[expose] public section

namespace NeuralCodes.Cook

open Polynomial ConeComposition

/-- A bound on the output length of a polynomial time machine. -/
theorem output_length {A B : Type} {f : List A → List B}
    (M : Turing.TM2ComputableInPolyTime id id f) :
    ∃ p : Polynomial ℕ, ∀ w, (f w).length ≤ p.eval w.length := by
  refine ⟨X + C (capacity M.tm) * M.time, fun w => ?_⟩
  have h := M.outputsFun w
  have hb := output_bound h.steps (w.map M.inputAlphabet.invFun)
    ((f w).map M.outputAlphabet.invFun) h.evals_in_steps
  simp only [List.length_map] at hb
  rw [eval_add, eval_X, eval_mul, eval_C]
  exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h.steps_le_m) _)

/-- The common length bound for both tables, after substitution of a polynomial
bound on the encoded formula length. -/
noncomputable def tableBound (p : Polynomial ℕ) : Polynomial ℕ :=
  let m := p + C 1
  let n := p + C 2
  let faces := m * C 64 + (C 50 * m + C 30 * n + C 19) * C 24
  let vertices := C 70 * m + C 40 * n + C 26
  C 4 * (faces * (vertices + C 1))

theorem tableBound_le (p : Polynomial ℕ) (a b : ℕ) (h : a ≤ p.eval b) :
    4 * SAT.outputBound a ≤ (tableBound p).eval b := by
  simp only [tableBound, eval_mul, eval_add, eval_C, SAT.outputBound,
    SAT.faceBound, SAT.vertexBound]
  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (by omega))

/-- A common polynomial bounds the length of the tables for both problems on all
inputs. Their dimensions and sparsities are bounded independently of the verifier. -/
theorem VerifierNP.small_tables {L : List Bool → Prop} (h : VerifierNP L) :
    ∃ (f : List Bool → List Bool) (M : Turing.TM2ComputableInPolyTime id id f)
      (p : Polynomial ℕ), (∀ k, Finite (M.tm.Γ k)) ∧ ∀ w,
        (SAT.threeSAT (f w) ↔ L w) ∧
        tableAnswer (fun _ C => PaperCollapsible C.complex)
          (fun n C => faceTable n C ∧ C.IsSparse 4) (SAT.toCollapse (f w)) (L w) ∧
        tableAnswer (fun _ C => C.LocallyGreat)
          (fun _ C => C.IsSparse 5) (SAT.toGreat (f w)) (L w) ∧
        (SAT.toCollapse (f w)).length ≤ p.eval w.length ∧
        (SAT.toGreat (f w)).length ≤ p.eval w.length := by
  obtain ⟨f, M, hm, hf⟩ := threeSAT_hard L h
  obtain ⟨p, hp⟩ := output_length M
  refine ⟨f, M, tableBound p, hm, fun w => ?_⟩
  have hb := tableBound_le p _ _ (hp w)
  refine ⟨hf w, ?_, ?_, ?_, (SAT.toGreat_bound _).trans hb⟩
  · rw [← hf w]
    exact SAT.toCollapse_dim _
  · rw [← hf w]
    exact SAT.toGreat_sparse _
  exact (SAT.toCollapse_bound _).trans (by omega)

end NeuralCodes.Cook
