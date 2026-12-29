module

public import TopComb.SkeletonChordal.Closed
public import TopComb.SkeletonChordal.Pure

/-!
# Failure of the converse to Corollary 41

The cone on a path with five vertices is weakly-closed and even
skeleton-E-chordal. In an underclosed order several forbidden exchanges
would impose incompatible inequalities between its six vertex labels.
-/

@[expose] public section

open Finset

namespace TopComb.SkeletonChordal

namespace ConePath

/-- The cone on the path 5, 3, 2, 4, 6 with apex 1. -/
def triangles : Finset (Finset ℕ) :=
  {{1, 2, 3}, {1, 2, 4}, {1, 3, 5}, {1, 4, 6}}

/-- Ground set of the cone. -/
def ground : Finset ℕ := {1, 2, 3, 4, 5, 6}

/-- Labels for weak closure. -/
def label (x : ℕ) : ℕ :=
  match x with
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 5
  | 5 => 2
  | x => x

theorem contains : ∀ T ∈ triangles, T ⊆ ground := by decide

theorem covers : ∀ x ∈ ground, ∃ T ∈ triangles, x ∈ T := by decide

theorem cone_chordal : Chordal .emtander (generated triangles) ground := by
  have initial : ∀ v ∈ ground, ∃ B ∈ triangles,
      ∀ T ∈ triangles, v ∈ T → ∀ x ∈ T, x ≤ v → x ∈ B := by decide
  refine ⟨id, Set.injOn_id _, ?_⟩
  intro v hv F hf hF hvF G hg hG hvG _ _ H ht _
  obtain ⟨B, hb, h⟩ := initial v hv
  obtain ⟨T, hT, hFT⟩ := hF
  obtain ⟨U, hU, hGU⟩ := hG
  exact ⟨B, hb, ht.trans (union_subset
    (fun x hx => h T hT (hFT hvF) x (hFT hx) (mem_filter.mp (hf hx)).2)
    (fun x hx => h U hU (hGU hvG) x (hGU hx) (mem_filter.mp (hg hx)).2))⟩

theorem cone_closed : WeaklyClosed (generated triangles) ground := by
  have hi : ∀ x ∈ ground, ∀ y ∈ ground, label x = label y → x = y := by decide
  have exch : ∀ F ∈ triangles, ∀ x ∈ ground, x ∉ F →
      (∃ a ∈ F, ∃ b ∈ F, label a < label x ∧ label x < label b) →
      ∃ G ∈ triangles, x ∈ G ∧ #G = #F ∧ #(F ∪ G) = #F + 1 := by decide
  refine ⟨label, fun _ hx _ hy => hi _ hx _ hy, ?_⟩
  intro F hF x hx hnx h
  obtain ⟨T, ht, hFT⟩ := hF.1.2
  have he := Subset.antisymm hFT (hF.2 ⟨contains T ht, T, ht, Subset.refl _⟩ hFT)
  obtain ⟨G, hg, hk⟩ := exch F (he.symm ▸ ht) x hx hnx h
  exact ⟨G, contains _ hg, ⟨G, hg, Subset.refl _⟩, hk⟩

theorem inequalities (x₁ x₂ x₃ x₄ x₅ x₆ : ℕ)
    (h₁ : x₁ < x₄ ∨ (x₄ < x₂ ∧ x₄ < x₃))
    (h₂ : x₂ < x₃ ∨ (x₃ < x₁ ∧ x₃ < x₄))
    (h₃ : x₃ < x₂ ∨ (x₂ < x₁ ∧ x₂ < x₅))
    (h₄ : x₄ < x₅ ∨ (x₅ < x₁ ∧ x₅ < x₂))
    (h₅ : x₅ < x₄ ∨ (x₄ < x₁ ∧ x₄ < x₃))
    (h₆ : x₁ < x₂ ∨ (x₂ < x₄ ∧ x₂ < x₆))
    (h₇ : x₂ < x₄ ∨ (x₄ < x₁ ∧ x₄ < x₃))
    (h₈ : x₄ < x₂ ∨ (x₂ < x₁ ∧ x₂ < x₆))
    (h₉ : x₁ < x₂ ∨ (x₂ < x₃ ∧ x₂ < x₅)) : False := by
  omega

theorem cone_not_underclosed : ¬ Underclosed (generated triangles) ground := by
  rintro ⟨l, hi, hl⟩
  have forbid (a b v x : ℕ) (h : x ∈ ground ∧ v ≠ x ∧ {a, b, v} ∈ triangles ∧
      ∀ T ∈ triangles, ¬ insert x (({a, b, v} : Finset ℕ).erase v) ⊆ T) :
      l v < l x ∨ (l x < l a ∧ l x < l b) := by
    obtain ⟨hx, hvx, hf, hn⟩ := h
    have hv : v ∈ ({a, b, v} : Finset ℕ) := by simp
    rcases lt_or_ge (l v) (l x) with hlt | hlt
    · exact .inl hlt
    have he := lt_of_le_of_ne hlt fun e => hvx (hi (contains _ hf hv) hx e.symm)
    have low (z) (hz : z ∈ ({a, b, v} : Finset ℕ)) : l x < l z := by
      by_contra! hh
      obtain ⟨T, ht, hT⟩ := hl.lower (generated_lower _) (contains _ hf)
        ⟨_, hf, Subset.refl _⟩ hz hv hx hh he
      exact hn T ht hT
    exact .inr ⟨low a (by simp), low b (by simp)⟩
  exact inequalities (l 1) (l 2) (l 3) (l 4) (l 5) (l 6)
    (forbid 2 3 1 4 (by decide)) (forbid 1 4 2 3 (by decide))
    (forbid 1 5 3 2 (by decide)) (forbid 1 2 4 5 (by decide))
    (forbid 1 3 5 4 (by decide)) (forbid 4 6 1 2 (by decide))
    (forbid 1 3 2 4 (by decide)) (forbid 1 6 4 2 (by decide))
    (forbid 3 5 1 2 (by decide))

end ConePath

open ConePath in
/-- The converse in Corollary 41 of arXiv:2607.21166 fails on six vertices. -/
theorem weaklyClosed_not_underclosed :
    ∃ (K : Set (Finset ℕ)) (S : Finset ℕ), IsLowerSet K ∧
      (∀ F ∈ K, F ⊆ S) ∧ (∀ x ∈ S, {x} ∈ K) ∧
      Chordal .emtander K S ∧ Chordal .weak K S ∧ WeaklyClosed K S ∧ ¬ Underclosed K S := by
  refine ⟨generated triangles, ground, generated_lower _, ?_, ?_, cone_chordal,
    cone_chordal.all (generated_lower _) _, cone_closed, cone_not_underclosed⟩
  · rintro F ⟨T, ht, h⟩
    exact h.trans (contains _ ht)
  · intro x hx
    obtain ⟨T, ht, h⟩ := covers _ hx
    exact ⟨_, ht, singleton_subset_iff.mpr h⟩

end TopComb.SkeletonChordal
