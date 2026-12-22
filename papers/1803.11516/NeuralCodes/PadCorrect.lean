module

public import NeuralCodes.PadFormula

/-!
# Satisfiability after padding

On an encoded formula, the live positions correspond exactly to the delimiters
before triples. An assignment on the padded variables restricts to one on the
original indices. Conversely, an assignment on the original indices extends by
arbitrary values at unused positions.
-/

@[expose] public section

namespace NeuralCodes.Cook

open SAT Cert

variable {m : ℕ}

private def tape (l : List ℕ) : Tape := (blocks l).map some

private theorem tape_cons (a : ℕ) (l : List ℕ) :
    tape (a :: l) = List.replicate a (some true) ++ some false :: tape l := by
  simp [tape, blocks]

private theorem data_tape (l : List ℕ) : data (tape l) = tape l := by
  suffices ∀ w : List Bool, data (w.map some) = w.map some from this (blocks l)
  intro w
  induction w with
  | nil => rfl
  | cons b w ih => simp [data] at *; assumption

private theorem zeros_tape (l : List ℕ) : zeros (tape l) = l.length := by
  rw [zeros, data_tape]
  induction l with
  | nil => rfl
  | cons a l ih => simp [tape_cons, List.count_append, List.count_replicate, ih]

private theorem live_at (l : List ℕ) :
    live (some false :: tape l) ↔ 0 < l.length ∧ l.length % 3 = 0 := by
  simp [live, zeros_tape]

private theorem lead_skip (a : ℕ) (l : List ℕ) :
    lead (tape (a :: l)) = a ∧ skip (tape (a :: l)) = tape l := by
  rw [tape_cons]
  induction a with
  | zero => exact ⟨rfl, rfl⟩
  | succ a ih => rw [List.replicate_succ, List.cons_append, lead, skip, ih.1, ih.2]; simp

private theorem entry_three (a b c : ℕ) (l : List ℕ) :
    entry (some false :: tape (a :: b :: c :: l)) = ![a, b, c] := by
  funext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact (lead_skip _ _).1
  · change lead (skip (tape (a :: b :: c :: l))) = b
    rw [(lead_skip _ _).2, (lead_skip _ _).1]
  · change lead (skip (skip (tape (a :: b :: c :: l)))) = c
    rw [(lead_skip _ _).2, (lead_skip _ _).2, (lead_skip _ _).1]

private def Checks (P : (Fin 3 → ℕ) → Prop) (s : Tape) :=
  ∀ t : Tape, t <:+ s → live t → P (entry t)

private theorem checks_cons (P : (Fin 3 → ℕ) → Prop) (a : ℕ) (l : List ℕ) :
    Checks P (tape (a :: l)) ↔
      (live (some false :: tape l) → P (entry (some false :: tape l))) ∧ Checks P (tape l) := by
  rw [tape_cons]
  induction a with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Checks, List.suffix_cons_iff]
    grind
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ← ih]
    constructor
    · exact fun h t ht => h t (List.suffix_cons_iff.mpr (Or.inr ht))
    · intro h t ht hl
      rcases List.suffix_cons_iff.mp ht with rfl | hs
      · simp [live] at hl
      exact h _ hs hl

private theorem triple_length (cs : List (Fin 3 → Fin m × Bool)) :
    (triples cs).length = 3 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [triples] at *; omega

private theorem checks_triples (P : (Fin 3 → ℕ) → Prop) (a : ℕ)
    (cs : List (Fin 3 → Fin m × Bool)) :
    Checks P (tape (a :: triples cs)) ↔
      ∀ c ∈ cs, P (fun k => literalIndex (c k)) := by
  induction cs generalizing a with
  | nil =>
    have h : Checks P (tape []) := by
      intro t ht hl
      change t <:+ [] at ht
      simp at ht
      simp [ht, live] at hl
    change Checks P (tape [a]) ↔ _
    simp [checks_cons, live_at, h]
  | cons c cs ih =>
    let u := literalIndex (c 0)
    let v := literalIndex (c 1)
    let w := literalIndex (c 2)
    have he : ![u, v, w] = (fun k => literalIndex (c k)) := by
      funext k
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) k with
        rfl | rfl | rfl <;> rfl
    change Checks P (tape (a :: u :: v :: w :: triples cs)) ↔ _
    rw [checks_cons, checks_cons, checks_cons, ih, List.forall_mem_cons, entry_three, he]
    simp only [live_at, List.length_cons, triple_length]
    grind

private theorem dropped (w : List Bool) (P : (Fin 3 → ℕ) → Prop) :
    Checks P (w.map some) ↔
      ∀ j : Pos w, live ((w.drop j.val).map some) →
        P (entry ((w.drop j.val).map some)) := by
  constructor
  · intro h j
    rw [List.map_drop]
    exact h _ (List.drop_suffix _ _)
  · intro h t ht
    have he := List.suffix_iff_eq_drop.mp ht
    rw [List.length_map] at he
    let j : Pos w := ⟨w.length - t.length, by omega⟩
    have hj : t = (w.drop j.val).map some := by rw [List.map_drop]; exact he
    rw [hj]
    exact h j

private def position (w : List Bool) (n : ℕ) : Pos w :=
  ⟨w.length - n, by omega⟩

private def Good (w : List Bool) (x : Pos w → Bool) (v : Fin 3 → ℕ) :=
  ∃ k, x (position w (v k / 2)) = decide (v k % 2 = 1)

private theorem padded (w : List Bool) (x : Pos w → Bool) :
    (∀ j, ∃ k, x (padFormula w j k).1 = (padFormula w j k).2) ↔
      Checks (Good w x) (w.map some) := by
  rw [dropped]
  apply forall_congr'
  intro j
  by_cases h : live ((w.drop j.val).map some)
  · simp [-List.map_drop, padFormula, h, Good, position]
  · simp only [h, false_implies, iff_true]
    cases hx : x ⟨w.length, by omega⟩
    · exact ⟨1, by simp [-List.map_drop, padFormula, h, hx]⟩
    · exact ⟨0, by simp [-List.map_drop, padFormula, h, hx]⟩

private theorem parts (x : Fin m × Bool) :
    literalIndex x / 2 = x.1.val ∧ decide (literalIndex x % 2 = 1) = x.2 := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [literalIndex]; omega

private theorem assignment (p : Instance) (x : Pos (encode p) → Bool) :
    (∀ j, ∃ k, x (padFormula (encode p) j k).1 = (padFormula (encode p) j k).2) ↔
      ∀ j, ∃ k, x (position (encode p) (p.formula j k).1.val) = (p.formula j k).2 := by
  rw [padded, show (encode p).map some = tape (p.vars :: triples (List.ofFn p.formula))
    from rfl, checks_triples]
  simp only [List.mem_ofFn, Good, (parts _).1, (parts _).2]
  constructor
  · exact fun h j => h _ ⟨j, rfl⟩
  · rintro h _ ⟨j, rfl⟩
    exact h j

/-- Padding by positions and reversing the indexing of the variables preserve the answer. -/
theorem pad_iff (p : Instance) :
    Satisfiable (padFormula (encode p)) ↔ Satisfiable p.formula := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨fun i => x (position (encode p) i.val), (assignment p x).mp hx⟩
  · rintro ⟨x, hx⟩
    let y := fun j : Pos (encode p) =>
      if h : (encode p).length - j.val < p.vars then x ⟨_, h⟩ else false
    have hy (i : Fin p.vars) : y (position (encode p) i.val) = x i := by
      have := encode_lower p
      simp only [y, position]
      rw [dite_eq_left (by omega)]
      exact congrArg x (Fin.ext (by simp; omega))
    refine ⟨y, (assignment p y).mpr ?_⟩
    simpa only [hy] using hx

end NeuralCodes.Cook
