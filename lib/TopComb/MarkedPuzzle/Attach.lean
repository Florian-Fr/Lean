module

public import TopComb.MarkedPuzzle.Star

/-!
# Adding a site to a flexible puzzle

First fill the extra site. With the extra site occupied, the
original region has both vacancies. Arrange the tiles at a junction
so that the prescribed tile can move onto the extra site.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PuzzleStability Equiv

namespace TopComb.MarkedPuzzle

variable {α : Type} [DecidableEq α] {n : ℕ} {E : α → α → Prop} {S T : Set α}
    {f g : Fin n ↪ α} {a b c x : α}

omit [DecidableEq α] in
theorem covered_insert (hf : Covered (insert x S) f) (hh : ¬Free f x) :
    Covered S f := by
  intro y hy
  rcases hf _ hy with rfl|h
  · contradiction
  exact h

variable [Fintype α]

/-- A site attached at a vertex with two spare neighbors. -/
structure Junction (E : α → α → Prop) (S : Set α) (x a b c : α) : Prop where
  outside : x ∉ S
  center : a ∈ S
  first : b ∈ S
  second : c ∈ S
  spoke : E a x
  arm : E a b
  leg : E a c
  ba : b ≠ a
  ca : c ≠ a
  cb : c ≠ b

variable (hn : n+2 ≤ Fintype.card α) (hf : Flexible E n S)
    (hl : Linked E n (insert x S)) (hj : Junction E S x a b c)

include hn hf hl hj in
theorem arrange (h : Covered (insert x S) f) (i : Fin n) (hi : f i ∈ insert x S) :
    ∃ g, Slide (Within E (insert x S)) f g ∧ g i = x := by
  obtain ⟨g,hg,hg'⟩ := hl.fill (Set.mem_insert _ _) hi
  have hc := covered_insert (stays h hg) hg'
  rcases (fixes hg).preserves h hi with he|he
  · exact ⟨_,hg,he⟩
  let l := flipAt (g i) a g
  have hp : Slide (Within E S) g l := hf.exchange hc he hj.center
  have hi' : l i = a := swap_apply_left _ _
  obtain ⟨m,hm,hu,hv,heq⟩ := hf.two hn (stays hc hp) hj.first hj.second hj.cb i
    (by rw [hi']; exact hj.ba.symm) (by rw [hi']; exact hj.ca.symm)
  have hs : S ⊆ insert x S := Set.subset_insert _ _
  have hx (t) (ht : t ∈ S) : t ≠ x := by rintro rfl; exact hj.outside ht
  obtain ⟨z,hz,hzi⟩ := star (E := Within E (insert x S))
    ⟨hj.spoke,hs hj.center,Set.mem_insert _ _⟩ ⟨hj.arm,hs hj.center,hs hj.first⟩
    ⟨hj.leg,hs hj.center,hs hj.second⟩ (hx _ hj.center) hj.ba hj.ca
    (hx _ hj.first) (hx _ hj.second) hj.cb (heq.trans hi') hu hv
  exact ⟨z,(hg.trans (weaken hs (hp.trans hm))).trans hz,hzi⟩

include hn hf hl hj in
theorem attach : Flexible E n (insert x S) := by
  intro f g h h'
  by_cases he : ∃ i, f i ∈ insert x S
  · obtain ⟨i,hi⟩ := he
    obtain ⟨r,hr,hri⟩ := arrange hn hf hl hj h i hi
    obtain ⟨t,ht,hti⟩ := arrange hn hf hl hj (h'.covered h) i (h'.preserves h hi)
    have hc := covered_insert (stays h hr) (fun h₀ => h₀ i hri)
    have hg : Fixed S r t := by
      intro j hj'
      by_cases hu : r j = x
      · rw [r.injective (hu.trans hri.symm),hri,hti]
      have h₁ : r j ∉ insert x S := fun h₀ => h₀.elim hu hj'
      have he₁ := fixes hr.symm j h₁
      have he₂ := h' j (by rw [he₁]; exact h₁)
      rw [fixes ht j (by rw [he₂,he₁]; exact h₁),he₂,he₁]
    exact (hr.trans (weaken (Set.subset_insert _ _) (hf _ _ hc hg))).trans ht.symm
  have heq : g = f := by
    ext i
    exact h' i (fun u => he ⟨i,u⟩)
  rw [heq]
  exact .refl _

end TopComb.MarkedPuzzle
