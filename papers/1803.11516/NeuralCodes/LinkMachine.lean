module

public import NeuralCodes.LinkGood

/-!
# Polynomial time recognition of sparse link certificates

For each data row, try every mask of length equal to the fixed sparsity bound.
Every selected nonempty subface missing from the code must have a valid list
of free pairs in its own group of certificate rows.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert Stack

private def check (k : ℕ) (a : View) (s w : Word) : Prop :=
  inputRow s → true ∈ read a s → ¬present w (read a s) →
    Good k w (read a s) (group (read a s) (pairs w))

private theorem test_mask (k : ℕ) (a : View) :
    ∃ P : Env → Prop, Tests (R 0) P ∧
      ∀ w : Word, P (fun _ => w) ↔ ∀ s : Word, s <:+ w → check k a s w := by
  obtain ⟨F, hF, hgood⟩ := test_Good k a
  have hd := (test_data 0).mono (R' := R 1) (fun _ h => h.elim)
  have hn := (test_true (0 : Fin 3) a).mono (R' := R 1) (fun _ h => h.elim)
  have h := (hd.imp (hn.imp ((test_present a).neg.imp hF))).allSuffix 0 (by unfold R; decide)
  refine ⟨_, h.mono (fun _ _ => Nat.zero_le _), fun w => ?_⟩
  refine forall_congr' fun s => imp_congr_right fun _ => ?_
  have he := hgood (Function.update (fun _ => w) 0 s) (by simp [Function.update])
  simp only [he, check, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]

private theorem all_masks (k : ℕ) (w : Word) :
    (∀ b : Fin k → Bool, ∀ s : Word, s <:+ w → check k (.mask (List.ofFn b)) s w) ↔
      Accept k w := by
  constructor
  · rintro h _ ⟨hn, _, ⟨s, hs, hd, rfl⟩, b, rfl⟩ hm
    exact h b s hs hd hn hm
  intro h b s hs hd hn hm
  exact h _ ⟨hn, track false s, ⟨s, hs, hd, rfl⟩, b, rfl⟩ hm

/-- The link predicate can be checked with three copies of the joint word. -/
theorem test_accept (k : ℕ) :
    ∃ P : Env → Prop, Tests (R 0) P ∧ ∀ w, P (fun _ => w) ↔ Accept k w := by
  choose P hp he using fun b : Fin k → Bool => test_mask k (.mask (List.ofFn b))
  have h := test_all (P := fun x b => P b x) hp
  exact ⟨_, h, fun w => (forall_congr' fun b => he b w).trans (all_masks k w)⟩

/-- For a fixed sparsity bound the joint certificate predicate admits a polynomial
time verifier with all stack alphabets finite. -/
theorem accept_machine (k : ℕ) :
    ∃ (f : Word → Bool) (M : Turing.TM2ComputableInPolyTime id id (fun w => [answer (f w)])),
      (∀ k, Finite (M.tm.Γ k)) ∧ ∀ w, f w = true ↔ Accept k w := by
  classical
  obtain ⟨P, h, he⟩ := test_accept k
  let f := fun w => decide (Accept k w)
  have hf : ∀ w, f w = true ↔ Accept k w := fun _ => decide_eq_true_iff
  obtain ⟨M, hm⟩ := h.machine answer f fun w => (hf w).trans (he w).symm
  exact ⟨f, M, hm, hf⟩

end NeuralCodes.LinkCert
