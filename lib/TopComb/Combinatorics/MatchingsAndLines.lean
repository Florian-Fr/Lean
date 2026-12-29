module

public import Mathlib.Combinatorics.Hall.Basic

/-!
# König's theorem on lines and matchings

Let `E` be a finite set of positions in a matrix. A *line* is a row or a column. By a theorem of
D. König, the smallest number of lines that contain all positions in `E` is the largest number of
positions in `E` no two of which are in a line.

* `TopComb.exists_lines_and_matching`: there are a set `R` of rows and a set `C` of columns that
  cover `E`, and `|R| + |C|` positions in `E` with different rows and different columns.

The proof applies Hall's theorem to a cover with the smallest number of lines.
-/

@[expose] public section

open Finset

namespace TopComb

variable {α β : Type*}

/-- In a smallest cover `(R, C)` the rows in `R` can be matched with columns outside `C`. -/
private theorem exists_injective_of_minimal_cover [DecidableEq α] [DecidableEq β]
    {E : Finset (α × β)} {R : Finset α} {C : Finset β}
    (hmin : ∀ (R' : Finset α) (C' : Finset β), (∀ e ∈ E, e.1 ∈ R' ∨ e.2 ∈ C') →
      #R + #C ≤ #R' + #C') (hcov : ∀ e ∈ E, e.1 ∈ R ∨ e.2 ∈ C) :
    ∃ f : R → β, Function.Injective f ∧ ∀ a : R, ((a : α), f a) ∈ E ∧ f a ∉ C := by
  let t : R → Finset β := fun a => (E.filter fun e => e.1 = (a : α) ∧ e.2 ∉ C).image Prod.snd
  have ht : ∀ a b, b ∈ t a ↔ ((a : α), b) ∈ E ∧ b ∉ C := by
    intro a b
    simp only [t, mem_image, mem_filter, Prod.exists]
    constructor
    · rintro ⟨a', b', ⟨h1, rfl, h2⟩, rfl⟩
      exact ⟨h1, h2⟩
    · exact fun h => ⟨a, b, ⟨h.1, rfl, h.2⟩, rfl⟩
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 fun A => by
    have h := hmin (R \ A.map (Function.Embedding.subtype _)) (C ∪ A.biUnion t) fun e he => by
      rcases hcov e he with h | h
      · by_cases hA : (⟨e.1, h⟩ : R) ∈ A
        · by_cases hC : e.2 ∈ C
          · exact Or.inr (mem_union_left _ hC)
          · exact Or.inr (mem_union_right _ (mem_biUnion.2 ⟨_, hA, (ht _ _).2 ⟨he, hC⟩⟩))
        · exact Or.inl (mem_sdiff.2 ⟨h, by simpa [h] using hA⟩)
      · exact Or.inr (mem_union_left _ h)
    have h1 : A.map (Function.Embedding.subtype _) ⊆ R := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := mem_map.1 ha
      exact b.2
    have h2 := card_sdiff_add_card_eq_card h1
    rw [card_map] at h2
    have h3 := card_union_le C (A.biUnion t)
    omega
  exact ⟨f, hf, fun a => (ht _ _).1 (hft a)⟩

/-- **König's theorem.** For every finite set `E` of positions there are a set `R` of rows and a
set `C` of columns such that every position in `E` is in one of them, and `|R| + |C|` positions
`(u x, v x)` in `E` with pairwise different rows and pairwise different columns. -/
theorem exists_lines_and_matching (E : Finset (α × β)) :
    ∃ (R : Finset α) (C : Finset β) (u : R ⊕ C → α) (v : R ⊕ C → β),
      (∀ e ∈ E, e.1 ∈ R ∨ e.2 ∈ C) ∧ Function.Injective u ∧ Function.Injective v ∧
        ∀ x, (u x, v x) ∈ E := by
  classical
  let S : Set (Finset α × Finset β) := {P | ∀ e ∈ E, e.1 ∈ P.1 ∨ e.2 ∈ P.2}
  have hS : S.Nonempty := ⟨(E.image Prod.fst, ∅), fun e he => Or.inl (mem_image_of_mem _ he)⟩
  let P := Function.argminOn (fun P : Finset α × Finset β => #P.1 + #P.2) S hS
  have hP : ∀ e ∈ E, e.1 ∈ P.1 ∨ e.2 ∈ P.2 := Function.argminOn_mem _ S hS
  have hmin : ∀ (R' : Finset α) (C' : Finset β), (∀ e ∈ E, e.1 ∈ R' ∨ e.2 ∈ C') →
      #P.1 + #P.2 ≤ #R' + #C' := fun R' C' h =>
    Function.argminOn_le (fun P : Finset α × Finset β => #P.1 + #P.2) S (a := (R', C')) h
  obtain ⟨f, hf, hfE⟩ := exists_injective_of_minimal_cover hmin hP
  obtain ⟨g, hg, hgE⟩ := exists_injective_of_minimal_cover (E := E.map (Equiv.prodComm α β))
    (R := P.2) (C := P.1) (fun R' C' h => by
      have := hmin C' R' fun e he => (h e.swap (mem_map_of_mem _ he)).symm
      omega) fun e he => by
        obtain ⟨e', he', rfl⟩ := mem_map.1 he
        exact (hP e' he').symm
  refine ⟨P.1, P.2, Sum.elim (↑) g, Sum.elim f (↑), hP, ?_, ?_, ?_⟩
  · exact Subtype.val_injective.sumElim hg fun a b h => (hgE b).2 (h ▸ a.2)
  · exact hf.sumElim Subtype.val_injective fun a b h => (hfE a).2 (h ▸ b.2)
  · rintro (a | b)
    · exact (hfE a).1
    · obtain ⟨e, he, h⟩ := mem_map.1 (hgE b).1
      have : e = (g b, (b : β)) := by
        rw [← Prod.swap_swap e]
        exact congrArg Prod.swap h
      exact this ▸ he

end TopComb
