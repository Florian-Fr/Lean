module

public import NeuralCodes.SatShape
public import NeuralCodes.SatLiteral
public import NeuralCodes.OutputBridge

/-!
# Polynomial time certificate checking for three-literal formulas

One cursor stays on the input for bounds checks. The other two visit potential
clause starts and assignment markers. Each literal is checked against the header
and at least one must agree with the assignment.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

open Stack

private theorem test_clause : Tests (fun _ => False) (fun x : Option Bool → Tape =>
    x none ≠ [] ∧ ClauseOK (x none) (x (some false)) (x (some true))) := by
  have hb := (test_bounds 0).conj ((test_bounds 1).conj (test_bounds 2))
  have hh := (test_hit 0).disj ((test_hit 1).disj (test_hit 2))
  refine (hb.conj hh).of_iff (fun x => ?_)
  simp only [ClauseOK, Fin.forall_fin_succ, Fin.exists_fin_succ, Fin.forall_fin_zero,
    Fin.exists_fin_zero, and_true, or_false]
  tauto

private theorem test_accept :
    Tests (fun _ => True) (fun x : Option Bool → Tape =>
      Shape (x (some false)) ∧ ∀ s : Tape, s <:+ x none → Start s →
        ∃ t : Tape, t <:+ x (some true) ∧ Mark t ∧ ClauseOK s (x (some false)) t) := by
  have he := (test_mark.conj test_clause).exSuffix (some true) (by simp)
  have hi := (test_start.mono (R' := fun i => i = some true ∨ False)
    (fun _ => False.elim)).imp he
  have ha := hi.allSuffix none (by simp)
  refine (test_shape.mono (R' := fun _ => True) (by simp) |>.conj
    (ha.mono (R' := fun _ => True) (by simp))).of_iff ?_
  intro x
  simp only [Function.update_self, Function.update_of_ne (show some true ≠ none by simp),
    Function.update_of_ne (show none ≠ some true by simp),
    Function.update_of_ne (show some false ≠ none by simp),
    Function.update_of_ne (show some false ≠ some true by simp)]
  apply and_congr_right
  intro _
  refine forall_congr' fun s => imp_congr_right fun _ => imp_congr_right fun hs => ?_
  have hn : s ≠ [] := by
    rintro rfl
    simp [Start] at hs
  simp [hn]

/-- A polynomial time machine with finite working alphabets for the certificate predicate. -/
theorem accept_machine :
    ∃ (f : Tape → Bool) (M : Turing.TM2ComputableInPolyTime id id (fun w => [f w])),
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ w, f w = true ↔ Accept w := by
  classical
  let f : Tape → Bool := fun w => decide (Accept w)
  have hf : ∀ w, f w = true ↔ Accept w := fun _ => decide_eq_true_iff
  obtain ⟨T, hT⟩ := test_accept.machine some f hf
  obtain ⟨M, hM⟩ := postMap (fun x => x.getD false) T hT
  exact ⟨f, M, hM, hf⟩

end NeuralCodes.Cook.Cert
