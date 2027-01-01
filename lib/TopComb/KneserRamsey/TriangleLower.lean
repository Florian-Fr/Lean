module

public import TopComb.KneserRamsey.Basic

/-!
# Lower bound for monochromatic triangles

Theorem 11 of arXiv:2510.25734. Partition the vertices according to whether they
meet a fixed two-point set. The two classes induce triangle-free subgraphs, so
coloring by equality of the classes precludes a monochromatic triangle.
-/

@[expose] public section

open Finset

namespace TopComb.KneserRamsey

private theorem same_class {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    {i : Bool} (h : decide (p ↔ q) = i) (g : decide (p ↔ r) = i)
    (f : decide (q ↔ r) = i) : (p ∧ q ∧ r) ∨ (¬p ∧ ¬q ∧ ¬r) := by
  cases i <;> simp at h g f <;> tauto

/-- Theorem 11 of arXiv:2510.25734. The coloring also works for `r = 1`. -/
theorem triangle_lower {r : ℕ} (hr : 1 ≤ r) : 3 * r + 2 ≤ kneserRamsey r 3 3 := by
  change 3 * r + 1 < kneserRamsey r 3 3
  apply lt_kneserRamsey hr
  intro h
  let x : Fin (3 * r + 1) := ⟨0, by omega⟩
  let y : Fin (3 * r + 1) := ⟨1, by omega⟩
  have hxy : x ≠ y := by simp [x,y]
  let hits (a : Finset (Fin (3 * r + 1))) := x ∈ a ∨ y ∈ a
  let c (a b : Finset (Fin (3 * r + 1))) := decide (hits a ↔ hits b)
  have hh := h c (by intro a b; simp [c, iff_comm])
  rw [show targets 3 3 = fun _ => 3 by funext i; cases i <;> rfl] at hh
  obtain ⟨i,A,hA,hh⟩ := hh
  obtain ⟨d01,c01⟩ := hh 0 1 (by change (0 : Fin 3) ≠ 1; decide)
  obtain ⟨d02,c02⟩ := hh 0 2 (by change (0 : Fin 3) ≠ 2; decide)
  obtain ⟨d12,c12⟩ := hh 1 2 (by change (1 : Fin 3) ≠ 2; decide)
  rcases same_class c01 c02 c12 with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · have a := disjoint_left.mp d01
    have b := disjoint_left.mp d02
    have d := disjoint_left.mp d12
    unfold hits at h₀ h₁ h₂
    grind
  · have hs : A 0 ∪ A 1 ∪ A 2 ⊆ ({x,y} : Finset _)ᶜ := by
      intro z hz
      rw [mem_compl, mem_insert, mem_singleton]
      unfold hits at h₀ h₁ h₂
      simp only [mem_union] at hz
      grind
    have he := card_le_card hs
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d02,d12⟩),
      card_union_of_disjoint d01, hA, hA, hA, card_compl, Fintype.card_fin, card_pair hxy] at he
    omega

end TopComb.KneserRamsey
