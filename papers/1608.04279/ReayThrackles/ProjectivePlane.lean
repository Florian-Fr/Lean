module

public import TopComb.Combinatorics.ProjectivePlane
public import TopComb.Convex.Parabola
public import ReayThrackles.PlanarDefs

@[expose] public section

/-!
# Tight convex thrackles from projective planes

Example 4.2 of arXiv:1608.04279 places the points of a finite projective plane in convex
position. The convex hulls of its lines give a family with equally many convex sets and vertices.
-/

noncomputable section

namespace ReayThrackles

/-- Example 4.2 of arXiv:1608.04279: each finite projective plane gives a convex thrackle with
the number of convex sets equal to the number of vertices. -/
theorem example_4_2 (P L : Type*) [Fintype P] [Fintype L] [Membership P L]
    [Configuration.ProjectivePlane P L] :
    ∃ (V : Finset PlanarPoint) (S : Fin (Fintype.card L) → Finset PlanarPoint),
      V.card = Fintype.card P ∧ Conj41Hyp V V S ∧ Fintype.card L = V.card := by
  classical
  obtain ⟨p, hp, hconv⟩ := TopComb.exists_convex_position_plane P
  let e := (Fintype.equivFin L).symm
  let V : Finset PlanarPoint := Finset.univ.image p
  let S : Fin (Fintype.card L) → Finset PlanarPoint := fun i =>
    (Finset.univ.filter (fun x : P => x ∈ e i)).image p
  have hV : V.card = Fintype.card P := by
    simp only [V, Finset.card_image_of_injective _ hp, Finset.card_univ]
  have hS : ∀ i, (S i : Set PlanarPoint) = p '' {x : P | x ∈ e i} := by
    intro i
    ext z
    simp [S]
  have hmem : ∀ i x, p x ∈ planarHull (S i) ↔ x ∈ e i := by
    intro i x
    change p x ∈ convexHull ℝ (S i : Set PlanarPoint) ↔ x ∈ e i
    rw [hS i]
    exact hconv _ _
  refine ⟨V, S, hV, ?_, ?_⟩
  · refine ⟨Finset.Subset.refl V, ?_, ?_, ?_, ?_⟩
    · intro i z hz
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · intro i
      obtain ⟨x, hx⟩ := TopComb.projectivePlane_line_nonempty (e i)
      exact ⟨p x, Finset.mem_image.mpr ⟨x, by simp [hx], rfl⟩⟩
    · intro i j hij
      change planarHull (S i) = planarHull (S j) at hij
      apply e.injective
      apply TopComb.projectivePlane_line_set_injective
      ext x
      change x ∈ e i ↔ x ∈ e j
      rw [← hmem i x, ← hmem j x, hij]
    · intro i j hij
      have he : e i ≠ e j := fun h => hij (e.injective h)
      obtain ⟨x, hx, huniq⟩ := Configuration.HasPoints.existsUnique_point
        (P := P) (L := L) (e i) (e j) he
      apply Set.ncard_eq_one.mpr
      refine ⟨p x, Set.Subset.antisymm ?_ ?_⟩
      · intro z hz
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz.2
        apply Set.mem_singleton_iff.mpr
        exact congrArg p (huniq y ⟨(hmem i y).mp hz.1.1, (hmem j y).mp hz.1.2⟩)
      · intro z hz
        rcases Set.mem_singleton_iff.mp hz with rfl
        exact ⟨⟨(hmem i x).mpr hx.1, (hmem j x).mpr hx.2⟩,
          Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  · exact (Configuration.ProjectivePlane.card_points_eq_card_lines P L).symm.trans hV.symm

end ReayThrackles
