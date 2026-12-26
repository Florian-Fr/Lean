module

public import TopComb.PolygonComplexes.Walks

/-!
# Triangles and squares in graphs

* `TopComb.PolygonComplexes.triangle`, `TopComb.PolygonComplexes.square`: the closed walks around
  three and four vertices.
* `TopComb.PolygonComplexes.exists_eq_triangle`, `TopComb.PolygonComplexes.exists_eq_square`: cycles
  of length three and four are of this form.
* `TopComb.PolygonComplexes.homotopic_of_triangle`, `TopComb.PolygonComplexes.homotopic_of_square`:
  the homotopies across a triangle and across a square of a family of cycles.
-/

@[expose] public section

open SimpleGraph

namespace TopComb.PolygonComplexes

variable {V : Type*} {G : SimpleGraph V} {𝒞 : Set G.Subgraph} {u v w x : V}

/-- The closed walk around a triangle. -/
def triangle (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w u) : G.Walk u u :=
  .cons h₁ (.cons h₂ (.cons h₃ .nil))

/-- The closed walk around a square. -/
def square (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w x) (h₄ : G.Adj x u) : G.Walk u u :=
  .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil)))

theorem isCycle_triangle (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w u) :
    (triangle h₁ h₂ h₃).IsCycle := by
  rw [triangle, Walk.cons_isCycle_iff]
  simp [h₁.ne, h₂.ne, h₃.ne, h₁.ne', h₃.ne']

theorem isCycle_square_iff (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w x) (h₄ : G.Adj x u) :
    (square h₁ h₂ h₃ h₄).IsCycle ↔ u ≠ w ∧ v ≠ x := by
  rw [square, Walk.cons_isCycle_iff]
  have h1 := h₁.ne
  have h2 := h₂.ne
  have h3 := h₃.ne
  have h4 := h₄.ne
  simp
  grind

/-- A closed walk of length three is a triangle. -/
theorem exists_eq_triangle (p : G.Walk u u) (hp : p.length = 3) :
    ∃ (v w : V) (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w u), p = triangle h₁ h₂ h₃ := by
  obtain _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, p⟩⟩⟩⟩ := p <;> simp at hp
  exact ⟨_, _, h₁, h₂, h₃, rfl⟩

/-- A closed walk of length four is a square. -/
theorem exists_eq_square (p : G.Walk u u) (hp : p.length = 4) :
    ∃ (v w x : V) (h₁ : G.Adj u v) (h₂ : G.Adj v w) (h₃ : G.Adj w x) (h₄ : G.Adj x u),
      p = square h₁ h₂ h₃ h₄ := by
  obtain _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, p⟩⟩⟩⟩⟩ := p <;> simp at hp
  exact ⟨_, _, _, h₁, h₂, h₃, h₄, rfl⟩

/-- The two ways along a triangle of the family are homotopic. -/
theorem homotopic_of_triangle {h₁ : G.Adj u v} {h₂ : G.Adj v w} {h₃ : G.Adj w u}
    (h : (triangle h₁ h₂ h₃).toSubgraph ∈ 𝒞) :
    WalkHomotopic (CellLoop 𝒞) (.cons h₁ (.cons h₂ .nil)) (.cons h₃.symm .nil) := by
  refine homotopic_of_le_cycle (isCycle_triangle h₁ h₂ h₃) h ?_ ?_
  · rw [cons_toSubgraph_le, cons_toSubgraph_le, nil_toSubgraph_le]
    simp [triangle]
  · rw [cons_toSubgraph_le, nil_toSubgraph_le]
    simp [triangle]

/-- The two ways along a square of the family are homotopic. -/
theorem homotopic_of_square {h₁ : G.Adj u v} {h₂ : G.Adj v w} {h₃ : G.Adj w x} {h₄ : G.Adj x u}
    (huw : u ≠ w) (hvx : v ≠ x) (h : (square h₁ h₂ h₃ h₄).toSubgraph ∈ 𝒞) :
    WalkHomotopic (CellLoop 𝒞) (.cons h₁ (.cons h₂ .nil)) (.cons h₄.symm (.cons h₃.symm .nil)) := by
  refine homotopic_of_le_cycle ((isCycle_square_iff h₁ h₂ h₃ h₄).2 ⟨huw, hvx⟩) h ?_ ?_
  all_goals
    rw [cons_toSubgraph_le, cons_toSubgraph_le, nil_toSubgraph_le]
    simp [square]

end TopComb.PolygonComplexes
