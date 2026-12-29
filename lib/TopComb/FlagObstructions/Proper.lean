module

public import TopComb.FlagObstructions.Alternating
public import TopComb.FlagObstructions.Cycle

/-!
# Proper induced subgraphs of a cycle

An induced cycle in a cycle has the same vertices. At each vertex, the pair of its neighbors
must consist exactly of the two neighbors in the ambient cycle. Connectedness then gives the
claim, as needed for Theorem 18 of arXiv:0810.0311.
-/

@[expose] public section

open SimpleGraph Finset

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n m : ℕ}
  (e : cycleGraph n ↪g G)

private theorem two_neighbors (hn : 3 ≤ n) (i : Fin n) :
    #((cycleGraph n).neighborFinset i) = 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

/-- An induced subcycle is the entire cycle. -/
theorem points_eq_of_subset (hn : 3 ≤ n) {f : cycleGraph m ↪g G} (hm : 3 ≤ m)
    (h : points f ⊆ points e) : points f = points e := by
  have step (u v) (hu : e u ∈ points f) (hv : (cycleGraph n).Adj u v) : e v ∈ points f := by
    obtain ⟨i,-,hi⟩ := mem_image.mp hu
    have he : ((cycleGraph m).neighborFinset i).image f =
        ((cycleGraph n).neighborFinset u).image e := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨w,-,hw⟩ := mem_image.mp (h (mem_points f j))
        refine mem_image.mpr ⟨w,?_,hw⟩
        rw [mem_neighborFinset,← e.map_rel_iff,← hi,hw,f.map_rel_iff]
        exact (mem_neighborFinset _ _ _).mp hj
      · rw [card_image_of_injective _ e.injective,card_image_of_injective _ f.injective,
          two_neighbors hn,two_neighbors hm]
    have hv' : e v ∈ ((cycleGraph m).neighborFinset i).image f := he.symm ▸
      mem_image_of_mem e ((mem_neighborFinset _ _ _).mpr hv)
    exact image_subset_image (subset_univ _) hv'
  refine Subset.antisymm h ?_
  intro x hx
  obtain ⟨u,-,rfl⟩ := mem_image.mp hx
  obtain ⟨i⟩ : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  obtain ⟨v,-,hv⟩ := mem_image.mp (h (mem_points f i))
  have hp := ((cycleGraph n).reachable_iff_reflTransGen v u).mp (preconnected_cycleGraph v u)
  induction hp with
  | refl => rw [hv]; exact mem_points _ _
  | @tail a b _ hab ih => exact step a b (ih (mem_points _ _)) hab

theorem proper_allowed (hn : 3 ≤ n) {B : Finset V} (h : B ⊂ points e) : Allowed G B := by
  intro m hm f hf
  have hs : points f ⊆ B := image_subset_iff.mpr fun i _ => hf i
  have he := points_eq_of_subset e hn (by omega : 3 ≤ m) (hs.trans h.1)
  exact (h.2 (he ▸ hs)).elim

theorem allowed_cycle (hn : n = 3 ∨ n = 5) : Allowed G (points e) := by
  intro m hm f hf
  have hs : points f ⊆ points e := image_subset_iff.mpr fun i _ => hf i
  have he := congrArg card (points_eq_of_subset e (by omega) (by omega : 3 ≤ m) hs)
  rw [card_points,card_points] at he
  omega

end TopComb.FlagObstructions
