module

public import TopComb.Polytopes.PointedPolyhedra
public import TopComb.Polytopes.StepBoundEstimates

/-!
# Chapter 5: Paths in the graph of a polyhedron

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.3, p. 93.
-/

public section

open Set Convex TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

/-- **Kalai's bound** (p. 93). Let `P` be a convex polyhedron of dimension `d ≥ 1` with `n` facets,
and let `c` be a linear function that is bounded above on `P`.
From every vertex of `P` there is a path in the graph of `P` to a vertex at which `c` is maximal,
such that `c` increases along the path and the path has at most
`2 n binom (d + ⌊log₂ n⌋ - 1) (d - 1) ≤ 2 n ^ (log₂ d + 1)` edges. Any two vertices are joined by a
path with at most this number of edges. -/
theorem page_93_kalai_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) {d n : ℕ}
    (hd : affineDim P = d) (hd1 : 1 ≤ d) (hn : {H | IsFacet P H}.ncard = n) :
    (∀ c : E →ₗ[ℝ] ℝ, BddAbove (c '' P) → ∀ v : P.extremePoints ℝ,
      ∃ w : P.extremePoints ℝ, (∀ x ∈ P, c x ≤ c w) ∧ ∃ p : (graph P).Walk v w,
        p.IsIncreasing (fun x : P.extremePoints ℝ => c x) ∧
          p.length ≤ 2 * n * (d + Nat.log 2 n - 1).choose (d - 1)) ∧
    (∀ u v : P.extremePoints ℝ, ∃ p : (graph P).Walk u v,
      p.length ≤ 2 * n * (d + Nat.log 2 n - 1).choose (d - 1)) ∧
    ((P.extremePoints ℝ).Nonempty →
      ((2 * n * (d + Nat.log 2 n - 1).choose (d - 1) : ℕ) : ℝ) ≤
        2 * (n : ℝ) ^ (Real.logb 2 d + 1)) := by
  have hfin := finite_facets_of_isConvexPolyhedron hP
  have h1 : ∀ v ∈ P.extremePoints ℝ, 1 ≤ n := fun v hv => by
    have h := affineDim_le_ncard_facets_of_mem_extremePoints hP hv
    have h' := ncard_le_ncard (fun H hH => hH.1 : {H | IsFacet P H ∧ v ∈ H} ⊆ _) hfin
    omega
  subst hd
  refine ⟨fun c hc v => ?_, fun u v => ?_, fun ⟨v, hv⟩ => two_mul_choose_le_rpow hd1 (h1 v hv)⟩
  · obtain ⟨m, hm, p, hp, hl⟩ := exists_isIncreasing_walk hP hc v
      ((ncard_le_ncard (fun H hH => hH.1 : {H | IsFacet P H ∧ _} ⊆ _) hfin).trans hn.le)
    exact ⟨m, hm, p, hp, hl.trans (stepBound_le_choose hd1 (h1 v v.2))⟩
  · obtain ⟨p, hp⟩ := exists_walk_length_le_stepBound hP u v hn.le
    exact ⟨p, hp.trans (stepBound_le_choose hd1 (h1 v v.2))⟩

end LecturesOnDiscreteGeometry
