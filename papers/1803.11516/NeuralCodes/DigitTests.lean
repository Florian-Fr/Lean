module

public import NeuralCodes.Digits

/-!
# Testing polynomially bounded indices

A comparison examines the high part and then the final cursor. A successor step either
increments the final cursor or carries into the high part. When the input is empty each
cursor range has just one element, so every increment carries.
-/

@[expose] public section

namespace NeuralCodes.Cook.Index

variable {X : Type} {C : Ctx X} {c d : ℕ} {i j : X → ℕ}

private theorem block_lt {m a b u v : ℕ} (hu : u < m + 1) (h : a < b) :
    a * (m + 1) + u < b * (m + 1) + v := by
  have hs := Nat.mul_le_mul_right (m + 1) h
  rw [Nat.succ_mul] at hs
  omega

private theorem lex_lt {m a b u v : ℕ} (hu : u < m + 1) (hv : v < m + 1) :
    (a < b ∨ a = b ∧ u < v) ↔ a * (m + 1) + u < b * (m + 1) + v := by
  rcases lt_trichotomy a b with h | h | h
  · exact iff_of_true (Or.inl h) (block_lt hu h)
  · simp [h]
  have hx := block_lt (v := u) hv h
  omega

private theorem digits_eq {m a b u v : ℕ} (hu : u < m + 1) (hv : v < m + 1) :
    (a = b ∧ u = v) ↔ a * (m + 1) + u = b * (m + 1) + v := by
  rcases lt_trichotomy a b with h | h | h
  · have hx := block_lt (v := v) hu h
    omega
  · simp [h]
  have hx := block_lt (v := u) hv h
  omega

private theorem carry {m a b u v : ℕ} (hu : u < m + 1) (hv : v < m + 1) :
    (a = b ∧ u + 1 = v ∨ a + 1 = b ∧ u = m ∧ v = 0) ↔
      a * (m + 1) + u + 1 = b * (m + 1) + v := by
  by_cases h : u = m
  · subst u
    have hx := digits_eq (a := a + 1) (b := b) (Nat.zero_lt_succ m) hv
    rw [Nat.succ_mul] at hx
    omega
  rw [Nat.add_assoc, ← digits_eq (by omega) hv]
  omega

/-- Strict order on two indices with the same digit ranges. -/
theorem lt (hi : Index C c d i) (hj : Index C c d j) : Test C (fun x => i x < j x) := by
  induction d generalizing i j with
  | zero =>
    obtain ⟨a, -, ha⟩ := hi
    obtain ⟨b, -, hb⟩ := hj
    exact (Test.const (a < b)).congr (fun x => by rw [ha, hb])
  | succ d ih =>
    obtain ⟨a, u, ha, hu, he⟩ := hi
    obtain ⟨b, v, hb, hv, hf⟩ := hj
    have hab := ih ha hb
    have heq := (hab.disj (ih hb ha)).neg.congr
      (Q := fun x => a x = b x) (fun _ => by omega)
    apply (hab.disj (heq.conj (hu.lt hv))).congr
    intro x
    rw [he, hf]
    exact lex_lt (u x).isLt (v x).isLt

/-- Equality of two indices. -/
theorem eq (hi : Index C c d i) (hj : Index C c d j) : Test C (fun x => i x = j x) :=
  ((hi.lt hj).disj (hj.lt hi)).neg.congr (fun _ => by omega)

/-- Detect a single increment, including carries. -/
theorem next (hi : Index C c d i) (hj : Index C c d j) :
    Test C (fun x => i x + 1 = j x) := by
  induction d generalizing i j with
  | zero =>
    obtain ⟨a, -, ha⟩ := hi
    obtain ⟨b, -, hb⟩ := hj
    exact (Test.const (a + 1 = b)).congr (fun x => by rw [ha, hb])
  | succ d ih =>
    obtain ⟨a, u, ha, hu, he⟩ := hi
    obtain ⟨b, v, hb, hv, hf⟩ := hj
    have h₁ := (ha.eq hb).conj (hu.next hv)
    have h₂ := (ih ha hb).conj (hu.last.conj hv.first)
    apply (h₁.disj h₂).congr
    intro x
    rw [he, hf]
    exact carry (u x).isLt (v x).isLt

/-- The first index has all digits zero. -/
theorem first (hi : Index C c d i) : Test C (fun x => i x = 0) := by
  induction d generalizing i with
  | zero =>
    obtain ⟨a, -, ha⟩ := hi
    exact (Test.const (a = 0)).congr (fun x => by rw [ha])
  | succ d ih =>
    obtain ⟨a, u, ha, hu, he⟩ := hi
    apply ((ih ha).conj hu.first).congr
    intro x
    rw [he]
    simp

/-- The last index is immediately below the size of the range. -/
theorem last (hi : Index C c d i) :
    Test C (fun x => i x + 1 = span c d (C.word x)) := by
  induction d generalizing i with
  | zero =>
    obtain ⟨a, -, ha⟩ := hi
    exact (Test.const (a + 1 = c)).congr (fun x => by simp [ha, span])
  | succ d ih =>
    obtain ⟨a, u, ha, hu, he⟩ := hi
    apply ((ih ha).conj hu.last).congr
    intro x
    rw [he]
    simpa [span, pow_succ, ← Nat.mul_assoc] using
      carry (a := a x) (b := span c d (C.word x)) (u x).isLt (Nat.zero_lt_succ _)

/-- Read the input bit, using the end marker for every index beyond the word. -/
theorem bit (hi : Index C c (d + 1) i) : Known C (fun x => (C.word x)[i x]?) := by
  obtain ⟨a, u, ha, hu, he⟩ := hi
  intro b
  apply ((ha.first.conj (hu.bit b)).disj (ha.first.neg.conj (Test.const (none = b)))).congr
  intro x
  simp only [he]
  by_cases h : a x = 0
  · simp [h]
  have hle := Nat.mul_le_mul_right ((C.word x).length + 1) (show 1 ≤ a x by omega)
  rw [Nat.one_mul] at hle
  simp only [h, false_and, not_false_eq_true, true_and, false_or]
  rw [List.getElem?_eq_none (by omega)]

end NeuralCodes.Cook.Index
