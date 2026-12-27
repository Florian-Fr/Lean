module

public import TopComb.Subdivisions.PolygonTriangles

/-!
# Exchange of diagonals

The triangulations of a convex polygon are given by binary trees, with the chords `chords t a`.

* `TopComb.Polytopes.exists_tree_exchange`: a diagonal of a triangulation can be replaced by another
  one.
* `TopComb.Polytopes.exists_tree_not_mem_chords`: a set of noncrossing chords that does not contain
  the diagonal `D` can be completed to a triangulation without `D`.
* `TopComb.Polytopes.eq_of_chords_subset`: a triangulation is determined by its chords, and no
  triangulation contains more chords than another one.
-/

@[expose] public section

namespace TopComb.Polytopes

open Finset BinaryTree

/-- **Exchange of a diagonal**: a diagonal of a triangulated polygon can be removed, and the other
diagonals belong to another triangulation. -/
theorem exists_tree_exchange {t : BinaryTree Unit} {a : ℕ} {D : ℕ × ℕ} (hD : D ∈ chords t a)
    (hne : D ≠ (a, a + t.numNodes + 1)) : ∃ s : BinaryTree Unit, s.numNodes = t.numNodes ∧
      (∀ p ∈ chords t a, p ≠ D → p ∈ chords s a) ∧ D ∉ chords s a := by
  induction t generalizing a with
  | nil => simp [chords] at hD
  | node _ l r ihl ihr =>
    have hl (p) (hp : p ∈ chords l a) := (isChordSet_chords l a).1.le p hp
    have hr (p) (hp : p ∈ chords r (a + l.numNodes + 1)) := (isChordSet_chords r _).1.le p hp
    have hne' : D ≠ (a, a + l.numNodes + r.numNodes + 2) := fun h => hne (by
      rw [h, numNodes]
      exact Prod.ext rfl (by simp only; omega))
    rw [chords, mem_insert, mem_union] at hD
    rcases hD.resolve_left hne' with hD | hD
    · have hDl := hl D hD
      by_cases h0 : D = (a, a + l.numNodes + 1)
      · cases l with
        | nil => simp [chords] at hD
        | node _ x y =>
          have hx (p) (hp : p ∈ chords x a) := (isChordSet_chords x a).1.le p hp
          have hy (p) (b) (hp : p ∈ chords y b) := (isChordSet_chords y b).1.le p hp
          have hr' (p) (b) (hp : p ∈ chords r b) := (isChordSet_chords r b).1.le p hp
          have hb : a + x.numNodes + 1 + y.numNodes + 1 = a + (node () x y).numNodes + 1 := by
            rw [numNodes]; omega
          refine ⟨node () x (node () y r), by simp only [numNodes]; omega, fun p hp hpD => ?_, ?_⟩
          · simp only [chords, mem_insert, mem_union, numNodes] at hp ⊢
            rw [numNodes] at hb
            rw [hb]
            rcases hp with hp | (hp | hp | hp) | hp
            · exact .inl (hp.trans (Prod.ext rfl (by simp only; omega)))
            · refine (hpD (hp.trans ?_)).elim
              rw [h0, numNodes]
              exact Prod.ext rfl (by simp only; omega)
            · exact .inr (.inl hp)
            · exact .inr (.inr (.inr (.inl hp)))
            · exact .inr (.inr (.inr (.inr hp)))
          · rw [h0]
            simp only [chords, mem_insert, mem_union, numNodes]
            rintro (h | h | h | h | h)
            · have := congrArg Prod.snd h
              simp only at this
              omega
            · have := hx _ h
              simp only at this
              omega
            · have := congrArg Prod.fst h
              simp only at this
              omega
            · have := hy _ _ h
              simp only at this
              omega
            · have := hr' _ _ h
              simp only at this
              omega
      · obtain ⟨s, h1, h2, h3⟩ := ihl hD h0
        refine ⟨node () s r, by simp only [numNodes, h1], fun p hp hpD => ?_, ?_⟩
        · simp only [chords, mem_insert, mem_union, h1] at hp ⊢
          exact hp.imp_right (Or.imp_left fun h => h2 p h hpD)
        · simp only [chords, mem_insert, mem_union, h1]
          rintro (h | h | h)
          · exact hne' h
          · exact h3 h
          · have := hr D h
            omega
    · have hDr := hr D hD
      by_cases h0 : D = (a + l.numNodes + 1, a + l.numNodes + 1 + r.numNodes + 1)
      · cases r with
        | nil => simp [chords] at hD
        | node _ x y =>
          have hl' (p) (b) (hp : p ∈ chords l b) := (isChordSet_chords l b).1.le p hp
          have hx (p) (b) (hp : p ∈ chords x b) := (isChordSet_chords x b).1.le p hp
          have hy (p) (b) (hp : p ∈ chords y b) := (isChordSet_chords y b).1.le p hp
          have hb : a + (node () l x).numNodes + 1 = a + l.numNodes + 1 + x.numNodes + 1 := by
            rw [numNodes]; omega
          refine ⟨node () (node () l x) y, by simp only [numNodes]; omega, fun p hp hpD => ?_, ?_⟩
          · simp only [chords, mem_insert, mem_union, numNodes] at hp ⊢
            rw [numNodes] at hb
            rw [hb]
            rcases hp with hp | hp | hp | hp | hp
            · exact .inl (hp.trans (Prod.ext rfl (by simp only; omega)))
            · exact .inr (.inl (.inr (.inl hp)))
            · refine (hpD (hp.trans ?_)).elim
              rw [h0, numNodes]
              exact Prod.ext rfl (by simp only; omega)
            · exact .inr (.inl (.inr (.inr hp)))
            · exact .inr (.inr hp)
          · rw [h0]
            simp only [chords, mem_insert, mem_union, numNodes]
            rintro (h | (h | h | h) | h)
            · have := congrArg Prod.fst h
              simp only at this
              omega
            · have := congrArg Prod.fst h
              simp only at this
              omega
            · have := hl' _ _ h
              simp only at this
              omega
            · have := hx _ _ h
              simp only at this
              omega
            · have := hy _ _ h
              simp only at this
              omega
      · obtain ⟨s, h1, h2, h3⟩ := ihr hD h0
        refine ⟨node () l s, by simp only [numNodes, h1], fun p hp hpD => ?_, ?_⟩
        · simp only [chords, mem_insert, mem_union, h1] at hp ⊢
          exact hp.imp_right (Or.imp_right fun h => h2 p h hpD)
        · simp only [chords, mem_insert, mem_union, h1]
          rintro (h | h | h)
          · exact hne' h
          · have := hl D h
            omega
          · exact h3 h

/-- **A set of noncrossing chords that does not contain the diagonal `D` can be completed to a
triangulation without `D`.** -/
theorem exists_tree_not_mem_chords {a b : ℕ} {N : Finset (ℕ × ℕ)} (h : IsChordSet a b N)
    (hab : a < b) {D : ℕ × ℕ} (hD : D ∉ N) (hne : D ≠ (a, b)) :
    ∃ t : BinaryTree Unit, a + t.numNodes + 1 = b ∧ N ⊆ chords t a ∧ D ∉ chords t a := by
  obtain ⟨t, rfl, ht⟩ := h.exists_subset_chords hab
  by_cases hDt : D ∈ chords t a
  · obtain ⟨s, h1, h2, h3⟩ := exists_tree_exchange hDt hne
    exact ⟨s, by rw [h1], fun p hp => h2 p (ht hp) fun h => hD (h ▸ hp), h3⟩
  · exact ⟨t, rfl, ht, hDt⟩

/-- Two triangulations of the same polygon are equal if the chords of one are chords of the
other. -/
theorem eq_of_chords_subset {s t : BinaryTree Unit} {a : ℕ} (hst : s.numNodes = t.numNodes)
    (h : chords s a ⊆ chords t a) : s = t :=
  chords_injective a (Finset.eq_of_subset_of_card_le h
    (by rw [(isChordSet_chords s a).2, (isChordSet_chords t a).2, hst]))

end TopComb.Polytopes
