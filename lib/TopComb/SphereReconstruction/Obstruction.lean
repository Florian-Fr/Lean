module

public import TopComb.SphereReconstruction.Data
public import TopComb.SphereReconstruction.Facets
public import TopComb.SphereReconstruction.Restrictions

/-!
# A shelling without the deletion property

`Prunable` asks that each tail of a shelling can be reduced to the star of the restriction
face by deletions of free vertices. In the order of
`TopComb.SphereReconstruction.Example.facet`, take the eighth facet. Its restriction edge
has five incident facets, and the tail contains seventeen. For each facet in the tail, every
face it shares with all of its remaining neighbors has already occurred by the eighth facet.
Thus the tail has no free vertex. The shelling and sphere proofs are in `Example`. The
reverse order, treated in `Reverse`, determines all stars.
-/

@[expose] public section

open Set

namespace TopComb.SphereReconstruction.Example

/-- The graph on the facet indices. -/
def graph : SimpleGraph (Fin 24) where
  Adj := Adj
  symm := ⟨fun i j h => by unfold Adj; rw [Finset.inter_comm]; exact h⟩
  loopless := ⟨by change ∀ i, ¬ Adj i i; decide +kernel⟩

instance : DecidableRel graph.Adj := fun i j => inferInstanceAs (Decidable (Adj i j))

/-- Initial vertex set of the deletion procedure, using indices from zero. -/
def tailSet : Set (Fin 24) := {i | 7 ≤ i.val}

/-- The restriction edge at index 7. -/
def edge : Finset (Fin 9) := {5, 7}

theorem restriction_edge : Restriction graph Fin.val 7 (star facet edge) := by
  refine ⟨mem_star.mpr (by decide +kernel), ?_⟩
  apply Set.ext
  change ∀ j : Fin 24, Adj 7 j ∧ edge ⊆ facet j ↔ Adj 7 j ∧ (7 : Fin 24).val < j.val
  decide +kernel

theorem tail_and_star :
    star facet edge ⊂ tailSet ∧ tailSet.ncard = 17 ∧ (star facet edge).ncard = 5 := by
  have ht : tailSet = ↑(Finset.univ.filter fun i : Fin 24 => 7 ≤ i.val) := by
    ext i
    simp [tailSet]
  have hs : star facet edge = ↑(Finset.univ.filter fun i => edge ⊆ facet i) := by
    ext i
    simp [mem_star]
  refine ⟨⟨?_, fun h => ?_⟩, ?_, ?_⟩
  · change ∀ ⦃i : Fin 24⦄, edge ⊆ facet i → 7 ≤ i.val
    decide +kernel
  · have hx : edge ⊆ facet 10 := h (show (10 : Fin 24) ∈ tailSet from by
      change 7 ≤ (10 : Fin 24).val
      decide)
    exact (by decide +kernel : ¬ edge ⊆ facet 10) hx
  · rw [ht, Set.ncard_coe_finset]
    decide +kernel
  · rw [hs, Set.ncard_coe_finset]
    decide +kernel

/-- For each remaining facet, a witness in the prefix containing the vertices
common to that facet and all its neighbors in the tail. -/
def witness : Fin 24 → Fin 24
  | 7 => 7
  | 8 | 9 | 11 | 15 => 3
  | 12 | 20 => 2
  | 13 | 14 => 4
  | 16 | 17 | 22 | 23 => 6
  | _ => 0

theorem witness_spec (v : Fin 24) (hv : 7 ≤ v.val) :
    (witness v).val ≤ 7 ∧ ∀ x : Fin 9, x ∈ facet v → x ∉ facet (witness v) →
      ∃ w : Fin 24, 7 ≤ w.val ∧ Adj v w ∧ x ∉ facet w := by
  constructor
  · revert hv v; decide +kernel
  · revert hv v; decide +kernel


/-- No face of a later shelling interval meets condition (C2) at any tail facet.
The additional condition (C1) is not needed for the contradiction. -/
theorem no_free_vertex (v : Fin 24) (hv : v ∈ tailSet) (U : Set (Fin 24))
    (hU : U ∈ stars facet) (hu : ∀ u ∈ U, (7 : Fin 24).val < u.val)
    (hvu : v ∈ U) : ¬ graph.neighborSet v ∩ tailSet ⊆ U := by
  rintro h
  obtain ⟨-, σ, rfl⟩ := hU
  obtain ⟨hle, hcover⟩ := witness_spec v hv
  apply (hu (witness v) _).not_ge hle
  intro x hx
  by_contra hn
  obtain ⟨w, hw, hadj, hwx⟩ := hcover x (mem_star.mp hvu hx) hn
  exact hwx (mem_star.mp (h ⟨hadj, hw⟩) hx)

/-- The order `facet` is not `Prunable`: the tail at the eighth facet has no free vertex
and strictly contains the restriction star. -/
theorem not_prunable : ¬ Prunable graph (stars facet) Fin.val := by
  intro hp
  obtain ⟨v, hv, U, hU, hu, hvu, hsub⟩ :=
    hp _ _ (mem_stars restriction_edge.1) restriction_edge _ tail_and_star.1 (fun _ hx => hx)
  exact no_free_vertex v hv U hU hu hvu hsub

end TopComb.SphereReconstruction.Example
