module

public import TopComb.Combinatorics.Fisher
public import TopComb.Convex.Trace
public import ReayThrackles.PlanarDefs

@[expose] public section

/-!
# Incidence bounds for convex thrackles

The distinct-trace version of Theorem 4.4 of arXiv:1608.04279 and its consequence when the
transversal consists of the prescribed vertices.
-/

noncomputable section

namespace ReayThrackles

/-- Theorem 4.4 of arXiv:1608.04279 for at least two sets with pairwise distinct traces. -/
theorem theorem_4_4 {α : Type*} {m : ℕ} (C : Fin m → Set α) (W : Finset α) (hm : 2 ≤ m)
    (hpair : ∀ i j, i ≠ j → (C i ∩ C j ∩ (W : Set α)).ncard = 1)
    (hdist : ∀ i j, i ≠ j → C i ∩ (W : Set α) ≠ C j ∩ (W : Set α)) : m ≤ W.card := by
  classical
  let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have hinj : Function.Injective (fun i => C i ∩ (W : Set α)) := by
    intro i j hij
    by_contra hne
    exact hdist i j hne hij
  simpa only [Fintype.card_fin] using TopComb.card_le_of_distinct_traces C W hpair hinj

/-- The consequence after Theorem 4.4 of arXiv:1608.04279: Conjecture 4.1 when `W = V`. -/
theorem theorem_4_4_vertices {m : ℕ} {V : Finset PlanarPoint}
    {S : Fin m → Finset PlanarPoint} (h : Conj41Hyp V V S) : m ≤ V.card := by
  classical
  by_cases hm0 : m = 0
  · simp [hm0]
  by_cases hm1 : m = 1
  · obtain ⟨v, hv⟩ := h.nonempty ⟨0, by omega⟩
    have := Finset.card_pos.mpr ⟨v, h.support_subset _ hv⟩
    omega
  have hm : 2 ≤ m := by omega
  apply theorem_4_4 (fun i => planarHull (S i)) V hm h.pairwise_trace
  intro i j hij heq
  have htrace := TopComb.injective_convexHull_inter
    (fun i => (show (S i : Set PlanarPoint) ⊆ (V : Set PlanarPoint) from h.support_subset i))
    h.distinct
  exact hij (htrace heq)

/-- A common prescribed vertex gives the bound in Conjecture 4.1
(the common-point reduction of Theorem 4.3 of arXiv:1608.04279). -/
theorem Conj41Hyp.card_le_of_common_vertex {m : ℕ} {W V : Finset PlanarPoint}
    {S : Fin m → Finset PlanarPoint} (h : Conj41Hyp W V S) {v : PlanarPoint}
    (hv : v ∈ V) (hcommon : ∀ i, v ∈ planarHull (S i)) : m ≤ V.card := by
  apply theorem_4_4_vertices
  refine ⟨Finset.Subset.refl _, h.support_subset, h.nonempty, h.distinct, ?_⟩
  intro i j hij
  apply Set.ncard_eq_one.mpr
  refine ⟨v, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    exact Set.mem_singleton_iff.mpr (h.eq_of_mem_inter hij hx.1.1 hx.1.2
      (h.vertices_subset hx.2) (hcommon i) (hcommon j) (h.vertices_subset hv))
  · intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨⟨hcommon i, hcommon j⟩, hv⟩

end ReayThrackles
