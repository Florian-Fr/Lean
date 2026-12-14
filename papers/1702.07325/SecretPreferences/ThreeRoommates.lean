module

public import SecretPreferences.Sperner

@[expose] public section

/-!
# Three roommates

Proof 1 of §3 of arXiv:1702.07325 turns the room choices `(a, b)` of Larry and Moe at a vertex into
one label by a rule with nine entries. With the rooms `1, 2, 3` of the paper written `0, 1, 2`:
the pairs `(0,0), (0,1), (1,0)` get label `2`, the pairs `(1,1), (1,2), (2,1)` get label `0`, and
the pairs `(2,2), (2,0), (0,2)` get label `1` (`threeRoommateRule`). At a corner, where Larry and
Moe name distinct free rooms, the label is the corner's own room (`threeRoommateRule_of_ne`); on
an edge, where both name the one free room, the label is not that room
(`threeRoommateRule_self_ne`). A triangle showing all three labels gives each of Larry and Moe
two rooms and covers all three rooms (`threeRoommateRule_fullyLabeled`).

The paper adds that the reduction proves a generalization of Sperner's lemma for two Sperner
labelings of a triangle (`two_labelings`).
-/

noncomputable section

-- The paper uses Mathlib's set of barycentric coordinates.
-- Mathlib deprecates `stdSimplex` for the bundled `StdSimplex`, which has a different type.
set_option linter.deprecated false

open Set
open scoped BigOperators

namespace SecretPreferences

/-- The rule of Proof 1 of §3 of arXiv:1702.07325 (rooms `0, 1, 2` for the paper's `1, 2, 3`). -/
def threeRoommateRule : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 2 | 0, 1 => 2 | 1, 0 => 2
  | 1, 1 => 0 | 1, 2 => 0 | 2, 1 => 0
  | 2, 2 => 1 | 2, 0 => 1 | 0, 2 => 1

/-- At a corner `e_i` both free rooms differ from `i`; distinct choices there get label `i`. -/
theorem threeRoommateRule_of_ne {a b i : Fin 3} (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    threeRoommateRule a b = i := by
  revert a b i
  decide

/-- On an edge only one room `k` is free and both choose it; the label `k - 1` is one of the two
rooms of the edge. -/
theorem threeRoommateRule_self_ne (k : Fin 3) : threeRoommateRule k k ≠ k := by
  revert k
  decide

/-- **Proof 1 of §3 of arXiv:1702.07325, the finite check.** If three vertices carry the labels
`0`, `1`, `2`, then Larry and Moe each name at least two rooms there, and every room is named by
one of them. -/
theorem threeRoommateRule_fullyLabeled (p q r : Fin 3 × Fin 3)
    (hp : threeRoommateRule p.1 p.2 = 0) (hq : threeRoommateRule q.1 q.2 = 1)
    (hr : threeRoommateRule r.1 r.2 = 2) :
    ¬ (p.1 = q.1 ∧ q.1 = r.1) ∧ ¬ (p.2 = q.2 ∧ q.2 = r.2) ∧
      ∀ c : Fin 3, c = p.1 ∨ c = q.1 ∨ c = r.1 ∨ c = p.2 ∨ c = q.2 ∨ c = r.2 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  obtain ⟨e, f⟩ := r
  revert a b c d e f
  decide

/-- The rule, followed by the rotation `k ↦ k + 1`, returns one of the two choices. -/
theorem finRotate_threeRoommateRule_mem (a b : Fin 3) :
    finRotate 3 (threeRoommateRule a b) = a ∨ finRotate 3 (threeRoommateRule a b) = b := by
  revert a b
  decide

/-- **The generalization of Sperner's lemma in §3 of arXiv:1702.07325.** For two Sperner
labelings of a triangulation of a triangle there is a facet on which each labeling shows at least
two labels and the two labelings together show all three labels. -/
theorem two_labelings {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hfin : T.faces.Finite)
    (hspace : T.space = stdSimplex ℝ (Fin 3)) (ℓ₁ ℓ₂ : (Fin 3 → ℝ) → Fin 3)
    (h₁ : IsSpernerLabeling T ℓ₁) (h₂ : IsSpernerLabeling T ℓ₂) :
    ∃ σ ∈ T.faces, σ.card = 3 ∧ 2 ≤ (σ.image ℓ₁).card ∧ 2 ≤ (σ.image ℓ₂).card ∧
      σ.image ℓ₁ ∪ σ.image ℓ₂ = Finset.univ := by
  classical
  let L : (Fin 3 → ℝ) → Fin 3 := fun v => finRotate 3 (threeRoommateRule (ℓ₁ v) (ℓ₂ v))
  have hL : IsSpernerLabeling T L := by
    intro v hv
    rcases finRotate_threeRoommateRule_mem (ℓ₁ v) (ℓ₂ v) with h | h
    · change 0 < v (finRotate 3 _)
      rw [h]
      exact h₁ v hv
    · change 0 < v (finRotate 3 _)
      rw [h]
      exact h₂ v hv
  obtain ⟨σ, hσ, hcard, himg⟩ := sperner hfin hspace L hL
  have hlab : ∀ c : Fin 3, ∃ v ∈ σ, threeRoommateRule (ℓ₁ v) (ℓ₂ v) = c := by
    intro c
    obtain ⟨v, hv, hvc⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ (finRotate 3 c))
    exact ⟨v, hv, (finRotate 3).injective hvc⟩
  obtain ⟨u, hu, hu0⟩ := hlab 0
  obtain ⟨v, hv, hv1⟩ := hlab 1
  obtain ⟨w, hw, hw2⟩ := hlab 2
  obtain ⟨h1, h2, hall⟩ := threeRoommateRule_fullyLabeled (ℓ₁ u, ℓ₂ u) (ℓ₁ v, ℓ₂ v)
    (ℓ₁ w, ℓ₂ w) hu0 hv1 hw2
  have htwo : ∀ ℓ : (Fin 3 → ℝ) → Fin 3, ¬ (ℓ u = ℓ v ∧ ℓ v = ℓ w) → 2 ≤ (σ.image ℓ).card := by
    intro ℓ hne
    have : 1 < (σ.image ℓ).card := by
      rw [Finset.one_lt_card]
      by_cases huv : ℓ u = ℓ v
      · refine ⟨ℓ v, Finset.mem_image_of_mem ℓ hv, ℓ w, Finset.mem_image_of_mem ℓ hw, ?_⟩
        exact fun h => hne ⟨huv, h⟩
      · exact ⟨ℓ u, Finset.mem_image_of_mem ℓ hu, ℓ v, Finset.mem_image_of_mem ℓ hv, huv⟩
    omega
  refine ⟨σ, hσ.1, hcard, htwo ℓ₁ h1, htwo ℓ₂ h2, Finset.eq_univ_of_forall fun c => ?_⟩
  simp only [Finset.mem_union, Finset.mem_image]
  rcases hall c with h | h | h | h | h | h
  · exact Or.inl ⟨u, hu, h.symm⟩
  · exact Or.inl ⟨v, hv, h.symm⟩
  · exact Or.inl ⟨w, hw, h.symm⟩
  · exact Or.inr ⟨u, hu, h.symm⟩
  · exact Or.inr ⟨v, hv, h.symm⟩
  · exact Or.inr ⟨w, hw, h.symm⟩

end SecretPreferences
