module

public import NeuralCodes.SatBlocks

/-!
# From positions on a joint tape to clauses

Zeros on the data track delimit blocks. The suffixes beginning with these zeros
correspond to suffixes of the list that follows the variable count. A positive
multiple of three remaining blocks gives a clause, whose literals are read in order.
-/

@[expose] public section

namespace NeuralCodes.Cook.Cert

open SAT

private theorem data_joint (w z : List Bool) : data (joint w z) = w.map some := by
  rw [data, joint, List.takeWhile_append_of_pos]
  · simp
  intro a ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  rfl

private theorem blocks_cons (m : ℕ) (l : List ℕ) :
    blocks (m :: l) = List.replicate m true ++ false :: blocks l := by
  simp [blocks]

private theorem data_cons (m : ℕ) (l : List ℕ) (z : List Bool) :
    joint (blocks (m :: l)) z =
      List.replicate m (some true) ++ some false :: joint (blocks l) z := by
  simp [joint, blocks_cons]

private theorem last_block (m : ℕ) (l : List ℕ) :
    (blocks (m :: l)).getLast? = some false := by
  induction l generalizing m with
  | nil => simp [blocks]
  | cons n l ih =>
    rw [blocks_cons, ← List.singleton_append, ← List.append_assoc, List.getLast?_append, ih]
    rfl

private theorem nonempty_blocks {w : List Bool} (hw : w.getLast? = some false) :
    ∃ m l, w = blocks (m :: l) := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil =>
      have hb : b = false := by simpa using hw
      exact ⟨0, [], by rw [hb]; rfl⟩
    | cons a w =>
      obtain ⟨m, l, he⟩ := ih (by rwa [List.getLast?_cons_cons] at hw)
      cases b
      · exact ⟨0, m :: l, by rw [he, blocks_cons 0]; rfl⟩
      · exact ⟨m + 1, l, by rw [he, blocks_cons, blocks_cons, List.replicate_succ]; rfl⟩

private theorem zeros_blocks (l : List ℕ) (z : List Bool) :
    zeros (joint (blocks l) z) = l.length := by
  simp only [zeros, data_joint]
  induction l with
  | nil => rfl
  | cons m l ih => simp [blocks_cons, List.count_append, List.count_replicate, ih]

private theorem shape_blocks (m : ℕ) (l : List ℕ) (z : List Bool) :
    Shape (joint (blocks (m :: l)) z) ↔ l.length % 3 = 0 := by
  rw [Shape, data_joint, List.getLast?_map, last_block, zeros_blocks, List.length_cons]
  exact and_iff_right rfl |>.trans (by omega)

private theorem mark_iff (w z : List Bool) (t : Tape) :
    t <:+ joint w z ∧ Mark t ↔ t = none :: z.map some := by
  constructor
  · rintro ⟨hs, hm⟩
    induction w with
    | nil =>
      rcases List.suffix_cons_iff.mp hs with rfl | hs
      · rfl
      have hn : none ∈ t := by
        cases t <;> simp_all [Mark]
      have := hs.subset hn
      simp at this
    | cons b w ih =>
      rcases List.suffix_cons_iff.mp hs with rfl | hs
      · simp [Mark] at hm
      exact ih hs
  · rintro rfl
    exact ⟨List.suffix_append _ _, rfl⟩

private def row (r : List ℕ) (z : List Bool) := some false :: joint (blocks r) z

private theorem suffix_rep {s : Tape} (hs : s.head? = some (some false)) (n : ℕ) (t : Tape) :
    s <:+ List.replicate n (some true) ++ t ↔ s <:+ t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.suffix_cons_iff, or_iff_right, ih]
    rintro rfl
    simp at hs

private theorem suffix_row {s : Tape} (hs : s.head? = some (some false)) (hm : none ∈ s)
    (m : ℕ) (l : List ℕ) (z : List Bool) :
    s <:+ joint (blocks (m :: l)) z ↔ ∃ r : List ℕ, r <:+ l ∧ s = row r z := by
  induction l generalizing m with
  | nil =>
    rw [data_cons, suffix_rep hs, List.suffix_cons_iff, or_iff_left]
    · simp [row]
    · intro h
      rcases List.suffix_cons_iff.mp h with rfl | h
      · simp at hs
      have := h.subset hm
      simp at this
  | cons a l ih =>
    rw [data_cons, suffix_rep hs, List.suffix_cons_iff, ih]
    simp only [List.suffix_cons_iff, row]
    grind

private theorem lead_data (m : ℕ) (l : List ℕ) (z : List Bool) :
    lead (joint (blocks (m :: l)) z) = m := by
  rw [data_cons]
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, lead, ih]

private theorem skip_data (m : ℕ) (l : List ℕ) (z : List Bool) :
    skip (joint (blocks (m :: l)) z) = joint (blocks l) z := by
  rw [data_cons]
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.cons_append, skip, ih]

private theorem row_entry {r : List ℕ} (hr : 3 ≤ r.length) (z : List Bool) (k : Fin 3) :
    entry (row r z) k = r[k.val]?.getD 0 := by
  match r with
  | a :: b :: c :: t =>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact lead_data _ _ _
    · change lead (skip (joint (blocks (a :: b :: c :: t)) z)) = b
      rw [skip_data, lead_data]
    · change lead (skip (skip (joint (blocks (a :: b :: c :: t)) z))) = c
      rw [skip_data, skip_data, lead_data]
  | [] | [_] | [_, _] => simp at hr

private theorem clause_row {r : List ℕ} (hr : 3 ≤ r.length) (m : ℕ) (l : List ℕ)
    (z : List Bool) :
    ClauseOK (row r z) (joint (blocks (m :: l)) z) (none :: z.map some) ↔ Check m z r := by
  simp [ClauseOK, InBounds, Hit, row_entry hr, lead_data, Check, List.getElem?_map]

private theorem start_row (r : List ℕ) (z : List Bool) :
    Start (row r z) ↔ 0 < r.length ∧ r.length % 3 = 0 := by
  have hn : none ∈ row r z := by simp [row, joint]
  simp only [Start, hn, and_true]
  simp only [row, List.head?_cons, true_and, List.tail_cons, zeros_blocks]

/-- The suffix test on the joint tape is equivalent to the clause test on the list
of entries, including the empty conjunction. -/
theorem accept_iff (w z : List Bool) :
    Accept (joint w z) ↔ ∃ (m : ℕ) (l : List ℕ), w = blocks (m :: l) ∧ Body m z l := by
  constructor
  · rintro ⟨hs, h⟩
    have hw := hs.1
    rw [data_joint, List.getLast?_map] at hw
    obtain ⟨m, l, rfl⟩ := nonempty_blocks (w := w) (by simpa using hw)
    refine ⟨m, l, rfl, (shape_blocks m l z).mp hs, ?_⟩
    intro r hr hpos hmod
    have hst := (start_row r z).mpr ⟨hpos, hmod⟩
    have hsf := (suffix_row hst.1 hst.2.2.2 m l z).mpr ⟨r, hr, rfl⟩
    obtain ⟨t, ht, hm, hc⟩ := h _ hsf hst
    rw [(mark_iff _ _ t).mp ⟨ht, hm⟩] at hc
    exact (clause_row (r := r) (by omega) m l z).mp hc
  · rintro ⟨m, l, rfl, hl, h⟩
    refine ⟨(shape_blocks m l z).mpr hl, ?_⟩
    intro s hs hst
    obtain ⟨r, hr, rfl⟩ := (suffix_row hst.1 hst.2.2.2 m l z).mp hs
    obtain ⟨hpos, hmod⟩ := (start_row r z).mp hst
    exact ⟨_, List.suffix_append _ _, rfl, (clause_row (r := r) (by omega) m l z).mpr
      (h r hr hpos hmod)⟩

end NeuralCodes.Cook.Cert
