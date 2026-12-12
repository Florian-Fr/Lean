module

public import ReayThrackles.Thrackle.PlanarFamilyEdges
public import ReayThrackles.Thrackle.PlanarFamilyPolygons

@[expose] public section

/-!
# The cardinality bound for planar convex thrackles

Every convex set is selected by a support point, and no support point selects two
sets. This gives Theorem 4.3 of arXiv:1608.04279 for finite supports with pairwise
disjoint supports whenever both have more than two points.
-/

noncomputable section

namespace ReayThrackles

namespace PlanarHullFamily

variable {ι : Type*} (F : PlanarHullFamily ι)

/-- Every convex set is selected at one support point. -/
theorem exists_selected (i : ι) : ∃ v, F.Selected i v := by
  by_cases hi : (F.support i).card = 2
  · let e : F.Edge := ⟨i, hi⟩
    obtain ⟨b, hb⟩ := F.exists_edgeSelected e
    exact ⟨F.edgePoints e b, Or.inl ⟨e, b, rfl, rfl, hb⟩⟩
  · obtain ⟨v, hv⟩ := F.exists_polygonSelected i hi
    exact ⟨v, Or.inr ⟨hi, hv⟩⟩

/-- The support-point selection is an injection from the family into its vertices.
This is the counting conclusion of Theorem 4.3 of arXiv:1608.04279. -/
theorem card_le [Fintype ι] : Fintype.card ι ≤ F.vertices.card := by
  classical
  choose v hv using F.exists_selected
  let f : ι → F.vertices := fun i =>
    ⟨v i, F.support_subset i (Selected.mem_support F (hv i))⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : v i = v j := congrArg Subtype.val hij
    exact Selected.eq_of_point_eq F (hv i) (he.symm ▸ hv j)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

end PlanarHullFamily

/-- Finite hulls in the plane with unique pairwise transversal intersections satisfy
the thrackle bound when supports of size greater than two are pairwise disjoint.
This is the finite-support form of Theorem 4.3 of arXiv:1608.04279. -/
theorem card_le_of_planar_hulls {ι : Type*} [Fintype ι]
    (P : ι → Finset PlanarPoint) (W V : Finset PlanarPoint)
    (hV : V ⊆ W) (hP : ∀ i, P i ⊆ V) (hcard : ∀ i, 2 ≤ (P i).card)
    (hpair : ∀ i j, i ≠ j →
      (convexHull ℝ (P i : Set PlanarPoint) ∩ convexHull ℝ (P j : Set PlanarPoint) ∩
        (W : Set PlanarPoint)).ncard = 1)
    (hdisj : ∀ i j, i ≠ j → (P i).card ≠ 2 → (P j).card ≠ 2 →
      Disjoint (P i) (P j)) : Fintype.card ι ≤ V.card := by
  let F : PlanarHullFamily ι :=
    { support := P
      transversal := W
      vertices := V
      vertices_subset := hV
      support_subset := hP
      support_card := hcard
      pairwise_trace := hpair
      polygon_disjoint := hdisj }
  exact F.card_le

end ReayThrackles
