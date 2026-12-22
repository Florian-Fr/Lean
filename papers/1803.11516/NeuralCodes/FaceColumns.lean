module

public import NeuralCodes.Incidence

/-!
# Incidence tables by enumeration of quadruples

For complexes of dimension at most three, enumerating ordered quadruples suffices to
print every nonempty face. A repeated vertex gives a face with fewer than four elements,
and the incidence table permits repeated rows.
-/

@[expose] public section

namespace NeuralCodes.Cook

open Classical PreAbstractSimplicialComplex Finset

/-- The incidence vector of a quadruple with its row terminator. -/
def quadRow (s a b c d : ℕ) : Tape :=
  ((List.range s).map fun j => some (decide (j = a ∨ j = b ∨ j = c ∨ j = d))) ++ [none]

/-- Print a row for each ordered quadruple satisfying the test. -/
noncomputable def quadTable (s : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) : Tape :=
  (List.range s).flatMap fun a => (List.range s).flatMap fun b =>
    (List.range s).flatMap fun c => (List.range s).flatMap fun d =>
      if P a b c d then quadRow s a b c d else []

variable {s : ℕ}

private theorem four {V : Type} [DecidableEq V] {σ : Finset V} (hn : σ.Nonempty)
    (h : σ.card ≤ 4) : ∃ a b c d, σ = {a, b, c, d} := by
  have := card_pos.mpr hn
  rcases (show σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 ∨ σ.card = 4 by omega) with h | h | h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact ⟨a, a, a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact ⟨a, b, b, b, by simp⟩
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.mp h
    exact ⟨a, b, c, c, by simp⟩
  · obtain ⟨a, b, c, d, -, -, -, -, -, -, rfl⟩ := card_eq_four.mp h
    exact ⟨a, b, c, d, rfl⟩

private theorem range_cols (s : ℕ) : List.range s = (List.finRange s).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem quadRow_eq (a b c d : Fin s) :
    quadRow s a.val b.val c.val d.val = incidenceRow {a, b, c, d} := by
  rw [quadRow, incidenceRow, List.ofFn_eq_map, range_cols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Fin.val_inj]

private noncomputable def quadFaces (s : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    List (Finset (Fin s)) :=
  (List.finRange s).flatMap fun a => (List.finRange s).flatMap fun b =>
    (List.finRange s).flatMap fun c => (List.finRange s).flatMap fun d =>
      if P a.val b.val c.val d.val then [{a, b, c, d}] else []

private theorem quadFaces_flatMap (s : ℕ) (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    (quadFaces s P).flatMap incidenceRow = quadTable s P := by
  simp only [quadFaces, quadTable, List.flatMap_assoc, range_cols, List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro b _
  apply List.flatMap_congr
  intro c _
  apply List.flatMap_congr
  intro d _
  split
  · simp [quadRow_eq]
  · rfl

/-- A test for membership of quadruples in a nonvoid complex of dimension at most three
gives a valid incidence table listing all its faces. -/
theorem quadTable_encodes (K : PreAbstractSimplicialComplex (Fin s)) [DecidablePred (· ∈ K)]
    (hK : K ≠ ⊥) (hd : ∀ σ ∈ K, σ.card ≤ 4) (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (hp : ∀ a b c d : Fin s, P a.val b.val c.val d.val ↔ ({a, b, c, d} : Finset (Fin s)) ∈ K) :
    Encodes (faceSet K) (quadTable s P) := by
  have hm (σ : Finset (Fin s)) : σ ∈ quadFaces s P ↔ σ ∈ K := by
    simp only [quadFaces, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_ite_nil_right, List.mem_singleton]
    constructor
    · rintro ⟨a, b, c, d, h, rfl⟩
      exact (hp a b c d).mp h
    · intro h
      obtain ⟨a, b, c, d, rfl⟩ := four (K.isRelLowerSet_faces h).1 (hd σ h)
      exact ⟨a, b, c, d, (hp a b c d).mpr h, rfl⟩
  refine ⟨quadFaces s P, ?_, ?_, quadFaces_flatMap _ _⟩
  · intro he
    apply hK
    refine le_bot_iff.mp fun σ hs => ?_
    have h := (hm σ).mpr hs
    simp [he] at h
  · ext σ
    rw [List.mem_toFinset, hm, mem_faceSet]

end NeuralCodes.Cook
