module

public import NeuralCodes.LinkView
public import NeuralCodes.LinkAtoms
public import NeuralCodes.CursorMove

/-!
# Three cursors for checking a link

Cursor zero selects the missing face, cursor one a candidate link face.
The final cursor searches the input for a row containing both. A fixed finite
family of conditions can be tested on the same workspace.
-/

@[expose] public section

namespace NeuralCodes.LinkCert

open OrderCert Stack

abbrev Env := Fin 3 → Word

/-- Prefix stacks available to the tests with `n` enclosing loops. -/
def R (n : ℕ) (i : Fin 3) := n ≤ i.val

private def place (i : Fin 3) (b : Bool) : Fin 3 := if b then i + 1 else i

private theorem place_inj (i : Fin 3) : Function.Injective (place i) := by
  have h : i + 1 ≠ i := fun he => one_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  rintro (_ | _) (_ | _) <;> simp [place, h, h.symm]

theorem test_data (i : Fin 3) : Tests (fun _ => False) (fun x : Env => inputRow (x i)) :=
  (tests_inputRow false).reindex (place_inj i)

theorem test_pair (i : Fin 3) : Tests (fun _ => False) (fun x : Env => pairRow (x i)) :=
  (tests_pairRow false).reindex (place_inj i)

theorem test_length :
    Tests (fun _ => False) (fun x : Env => (x 2).length < (x 1).length) :=
  tests_length.reindex (place_inj 1)

/-- Test all members of a fixed finite set of parameters, including an empty set. -/
theorem test_all {B : Type} [Finite B] {n : ℕ} {P : Env → B → Prop}
    (h : ∀ b, Tests (R n) (fun x => P x b)) : Tests (R n) (fun x => ∀ b, P x b) := by
  classical
  let _ := Fintype.ofFinite B
  have aux (s : Finset B) : Tests (R n) (fun x => ∀ b ∈ s, P x b) := by
    induction s using Finset.induction_on with
    | empty =>
      have ht := (test_pair 0).mono (R' := R n) (fun _ hf => hf.elim)
      exact (ht.imp ht).of_iff fun _ => by simp
    | @insert b s _ ih =>
      exact ((h b).conj ih).of_iff fun _ => by simp
  simpa using aux Finset.univ

/-- Search for a data row that contains both requested faces. -/
private theorem test_contains (a b : View) :
    Tests (R 2) (fun x : Env => ∃ l, present (x 2) l ∧
      subBits (read a (x 0)) l ∧ subBits (read b (x 1)) l) := by
  have ht := (test_data 2).conj ((test_sub 0 2 a .original).conj (test_sub 1 2 b .original))
  have he := (ht.exSuffix 2 id).mono (R' := R 2) (by rintro _ (rfl | h); exact le_rfl; exact h.elim)
  apply he.of_iff
  intro x
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), read]
  constructor
  · rintro ⟨t, hs, hd, hl, hr⟩
    exact ⟨track false t, ⟨t, hs, hd, rfl⟩, hl, hr⟩
  · rintro ⟨_, ⟨t, hs, hd, rfl⟩, hl, hr⟩
    exact ⟨t, hs, hd, hl, hr⟩

/-- Nonempty disjoint link candidates can be checked with a single search. -/
theorem test_Fits (a b : View) :
    Tests (R 2) (fun x : Env => Fits (x 2) (read a (x 0)) (read b (x 1))) :=
  ((test_true 1 b).mono (fun _ h => h.elim)).conj
    (((test_apart 0 1 a b).mono (fun _ h => h.elim)).conj (test_contains a b))

/-- A selected face appears as an entire data row. -/
theorem test_present (a : View) :
    Tests (R 1) (fun x : Env => present (x 1) (read a (x 0))) := by
  have ht := (test_data 1).conj (test_eq 1 0 .original a)
  have he := (ht.exSuffix 1 id).mono (R' := R 1) (by rintro _ (rfl | h); exact le_rfl; exact h.elim)
  exact he.of_iff fun x => by simp [present, Function.update, read]

end NeuralCodes.LinkCert
