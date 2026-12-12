module

public import ReayThrackles.Thrackle.PlanarFamilyDefs

@[expose] public section

/-!
# Polygon coverage by the selection rule

If a polygon were selected at none of its vertices, a blocking segment could be chosen
at every vertex. Their intersections lie outside the polygon. The supporting-ray lemma
then contradicts the chosen blocking direction. This proves the polygon part of
Theorem 4.3 of arXiv:1608.04279.
-/

noncomputable section

namespace ReayThrackles.PlanarHullFamily

variable {ι : Type*} (F : PlanarHullFamily ι)

/-- Every support other than a pair is selected at one of its points. -/
theorem exists_polygonSelected (i : ι) (hi : (F.support i).card ≠ 2) :
    ∃ v, F.PolygonSelected i v := by
  classical
  by_contra! hnone
  have hbad : ∀ v : F.support i, ∃ (e : F.Edge) (b : Bool),
      F.edgePoints e b = v.val ∧ ∃ u ∈ F.support i, u ≠ v.val ∧
        planeCross (F.edgePoints e (!b) - v.val) (u - v.val) ≤ 0 := by
    intro v
    have hh := hnone v.val
    simp only [PolygonSelected, v.property, true_and, not_forall, not_lt] at hh
    obtain ⟨e, b, he, u, hu, hune, hcross⟩ := hh
    exact ⟨e, b, he, u, hu, hune, hcross⟩
  choose e b he u hu hune hbadcross using hbad
  let x : F.support i → PlanarPoint := fun v => F.edgePoints (e v) (!(b v))
  have hEdge : ∀ v : F.support i, (e v).val ≠ i := by
    intro v hh
    apply hi
    rw [← hh]
    exact (e v).property
  have hseg : ∀ v : F.support i,
      segment ℝ v.val (x v) = F.hull (e v).val := by
    intro v
    rw [F.hull_edge_eq (e v) (b v), he v]
  have hsource : ∀ v : F.support i, v.val ∈ F.hull (e v).val := by
    intro v
    rw [← hseg v]
    exact left_mem_segment ℝ _ _
  have havoid : ∀ v w : F.support i, v ≠ w → w.val ∉ segment ℝ v.val (x v) := by
    intro v w hvw hw
    rw [hseg v] at hw
    have heq := F.eq_of_mem_pair (hEdge v) hw (F.mem_hull w.property)
      (F.mem_transversal w.property) (hsource v) (F.mem_hull v.property)
      (F.mem_transversal v.property)
    exact hvw (Subtype.ext heq.symm)
  have hdistinct : ∀ v w : F.support i, v ≠ w → (e v).val ≠ (e w).val := by
    intro v w hvw heq
    apply havoid v w hvw
    rw [hseg v, heq]
    exact hsource w
  have hmeet : ∀ v w : F.support i, v ≠ w → ∃ q, q ∈ segment ℝ v.val (x v) ∧
      q ∈ segment ℝ w.val (x w) ∧ q ∉ F.hull i := by
    intro v w hvw
    obtain ⟨q, hqv, hqw, hqW⟩ := F.intersection_point (hdistinct v w hvw)
    refine ⟨q, by rwa [hseg v], by rwa [hseg w], ?_⟩
    intro hqi
    have heq := F.eq_of_mem_pair (hEdge v) hqv hqi hqW (hsource v)
      (F.mem_hull v.property) (F.mem_transversal v.property)
    apply havoid w v (Ne.symm hvw)
    rw [hseg w]
    exact heq ▸ hqw
  have hn : (F.support i).Nonempty :=
    Finset.card_pos.mp (by have := F.support_card i; omega)
  let : Nonempty (F.support i) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  obtain ⟨v, hv⟩ := exists_supporting_ray (convex_convexHull ℝ (F.support i : Set PlanarPoint))
    (fun v : F.support i => v.val) x (fun v => F.mem_hull v.property) havoid hmeet
  have hne : v ≠ ⟨u v, hu v⟩ := by
    intro hh
    exact hune v (congrArg Subtype.val hh).symm
  have hpos := hv ⟨u v, hu v⟩ hne
  exact (not_lt_of_ge (hbadcross v)) hpos

end ReayThrackles.PlanarHullFamily
