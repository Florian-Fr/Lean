module

public import NeuralCodes.SparseSyntax
public import NeuralCodes.SparseCount
public import NeuralCodes.LinkMachine

/-!
# Checking the syntax and certificates of sparse codes

The row checks and the link verifier operate on the same three cursors. The syntax
test requires a data row, locates the end of the input and compares each data row
with the first for width while bounding its number of set bits.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert Stack

private def cursor (b : Bool) : Fin 3 := if b then 1 else 0

private theorem cursor_inj : Function.Injective cursor := by
  rintro (_ | _) (_ | _) <;> simp [cursor]

/-- Verify the data rows and their sparsity on three copies of the joint word. -/
theorem test_sparseShape (k : ℕ) :
    ∃ P : Env → Prop, Tests (R 0) P ∧ ∀ w, P (fun _ => w) ↔ sparseShape k w := by
  have hb : Tests (fun _ => False) (fun x : Env => boundary (x 0)) :=
    (tests_boundary false).reindex cursor_inj
  have hm : Tests (fun _ => False) (fun x : Env => (x 0).head? = some none) :=
    (tests_marker false).reindex cursor_inj
  have hw : Tests (fun _ => False) (fun x : Env =>
      (track false (x 0)).length = (track false (x 1)).length) :=
    tests_width.reindex cursor_inj
  have hs := test_sparse (i := (0 : Fin 3)) (k := k)
  have hr := hm.imp (hb.disj (hs.conj hw))
  have hu := (hb.neg.mono (R' := R 0) (fun _ h => h.elim)).conj
    (((hb.exSuffix 0 id).conj (hr.allSuffix 0 id)).mono (fun _ _ => Nat.zero_le _))
  refine ⟨_, hu, fun w => ?_⟩
  simp [sparseShape, Function.update]

/-- A verifier for the conjunction of sparse syntax and the link certificate conditions.
Every stack alphabet is finite and the time bound applies to all joint words. -/
theorem sparse_machine (k : ℕ) :
    ∃ (f : Word → Bool) (M : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ w, f w = true ↔ sparseShape k w ∧ Accept k w := by
  classical
  obtain ⟨_, hs, es⟩ := test_sparseShape k
  obtain ⟨_, ha, ea⟩ := test_accept k
  let f := fun w => decide (sparseShape k w ∧ Accept k w)
  have hf : ∀ w, f w = true ↔ sparseShape k w ∧ Accept k w := fun _ => decide_eq_true_iff
  obtain ⟨M, hm⟩ := (hs.conj ha).machine answer f fun w =>
    (hf w).trans (and_congr (es w) (ea w)).symm
  exact ⟨f, M, hm, hf⟩

end NeuralCodes.LinkCert
