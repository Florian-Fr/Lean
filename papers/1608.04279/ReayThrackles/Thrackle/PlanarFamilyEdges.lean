module

public import ReayThrackles.Thrackle.PlanarFamilyDefs

@[expose] public section

/-!
# Edge coverage in a convex thrackle

An edge is selected at one of its endpoints. A failure of selection at an endpoint produces an
incident convex set in the backward left region. The two endpoint regions are disjoint, whereas
every pair of convex sets in the family intersects. This is the edge argument in Theorem 4.3 of
arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles.PlanarHullFamily

variable {ι : Type*} (F : PlanarHullFamily ι)

/-- The two endpoints of an edge are distinct in either order. -/
theorem edgePoints_ne_not (e : F.Edge) (b : Bool) :
    F.edgePoints e b ≠ F.edgePoints e (!b) := by
  cases b
  · exact F.edgePoints_ne e
  · exact (F.edgePoints_ne e).symm

/-- An incident hull with nonnegative orientation lies in the endpoint's separating region. -/
theorem hull_subset_leftRegion_of_incident (e : F.Edge) (b : Bool) {j : ι}
    (hej : e.val ≠ j) (hu : F.edgePoints e b ∈ F.support j)
    (hcross : ∀ x ∈ F.support j,
      0 ≤ planeCross (F.edgePoints e (!b) - F.edgePoints e b) (x - F.edgePoints e b)) :
    F.hull j ⊆ LeftRegion (F.edgePoints e b) (F.edgePoints e (!b)) := by
  have hne := F.edgePoints_ne_not e b
  apply convexHull_subset_leftRegion_of_nonincidence hu hne.symm
  · intro hv
    exact hne (F.eq_of_mem_pair hej
      (F.mem_hull (F.edgePoints_mem e b)) (F.mem_hull hu)
      (F.mem_transversal (F.edgePoints_mem e b))
      (F.mem_hull (F.edgePoints_mem e (!b))) hv
      (F.mem_transversal (F.edgePoints_mem e (!b))))
  · exact hcross
  · intro x hx hxu hxs
    apply hxu
    apply F.eq_of_mem_pair hej
    · rwa [F.hull_edge_eq e b]
    · exact F.mem_hull hx
    · exact F.mem_transversal hx
    · exact F.mem_hull (F.edgePoints_mem e b)
    · exact F.mem_hull hu
    · exact F.mem_transversal (F.edgePoints_mem e b)

/-- A failure of endpoint selection produces a convex set in its separating region. -/
theorem exists_hull_subset_leftRegion_of_not_edgeSelected (e : F.Edge) (b : Bool)
    (hn : ¬ F.EdgeSelected e b) :
    ∃ j, F.hull j ⊆ LeftRegion (F.edgePoints e b) (F.edgePoints e (!b)) := by
  classical
  by_cases hseg : SegmentSelected F.edgePoints e b
  · have hpoly : ¬ ∀ j, (F.support j).card ≠ 2 → F.edgePoints e b ∈ F.support j →
        ∃ u ∈ F.support j,
          planeCross (F.edgePoints e (!b) - F.edgePoints e b) (u - F.edgePoints e b) < 0 :=
      fun h => hn ⟨hseg, h⟩
    push Not at hpoly
    obtain ⟨j, hj, hu, hcross⟩ := hpoly
    have hej : e.val ≠ j := fun h => hj (h ▸ e.property)
    exact ⟨j, F.hull_subset_leftRegion_of_incident e b hej hu hcross⟩
  · simp only [SegmentSelected, not_forall] at hseg
    obtain ⟨f, c, hef, hfc, hcross⟩ := hseg
    have hef' : e.val ≠ f.val := fun h => hef (Subtype.ext h)
    refine ⟨f.val, F.hull_subset_leftRegion_of_incident e b hef' ?_ ?_⟩
    · exact hfc ▸ F.edgePoints_mem f c
    · intro x hx
      have hs : F.support f.val = {F.edgePoints f c, F.edgePoints f (!c)} := by
        cases c <;> simp [F.support_edge, Finset.pair_comm]
      rw [hs] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [hfc]
        simp
      · simpa only [hfc] using le_of_not_gt hcross

/-- Every edge is selected at one endpoint, as in the edge argument of Theorem 4.3 of
arXiv:1608.04279. -/
theorem exists_edgeSelected (e : F.Edge) : ∃ b, F.EdgeSelected e b := by
  by_contra h
  obtain ⟨i, hi⟩ := F.exists_hull_subset_leftRegion_of_not_edgeSelected e false
    (fun hs => h ⟨false, hs⟩)
  obtain ⟨j, hj⟩ := F.exists_hull_subset_leftRegion_of_not_edgeSelected e true
    (fun hs => h ⟨true, hs⟩)
  obtain ⟨x, hxi, hxj⟩ := F.hulls_meet i j
  exact Set.disjoint_left.mp (disjoint_leftRegion_swap (F.edgePoints_ne e))
    (by simpa only [Bool.not_false] using hi hxi)
    (by simpa only [Bool.not_true] using hj hxj)

end ReayThrackles.PlanarHullFamily
