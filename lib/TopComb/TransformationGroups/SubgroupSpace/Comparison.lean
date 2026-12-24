module

public import TopComb.TransformationGroups.SubgroupSpace.Classes
public import TopComb.AdditiveInvariant.GComplex.Invariant

/-!
# The space of conjugacy classes and the types of orbit types

The points of `ψ(G) = S(G)/G` (`SubgroupClassSpace G`) are the conjugacy classes of closed
subgroups. `SubgroupClassSpace.toOrbitType` embeds this set in `OrbitType G`, the set of conjugacy
classes of all subgroups. Its image is the subtype `ClosedOrbitType G`. This module also compares
convergence to `G` in `S(G)` with `LowerConverges`.

* `SubgroupClassSpace.equivClosedOrbitType : SubgroupClassSpace G ≃ ClosedOrbitType G`;
* `SubgroupSpace.tendsto_top_iff_lowerConverges`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction

namespace TopComb

namespace SubgroupClassSpace

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`ψ(G)` and the orbit types with closed isotropy groups**: the conjugacy classes of closed
subgroups are the elements of `ClosedOrbitType G`. -/
def equivClosedOrbitType : SubgroupClassSpace G ≃ ClosedOrbitType G :=
  Equiv.ofBijective
    (fun c => ⟨c.toOrbitType, by
      induction c using ind with | h H => ?_
      exact (ClosedOrbitType.mk H.toSubgroup H.isClosed).2⟩)
    ⟨fun _ _ h => toOrbitType_injective (congrArg Subtype.val h), fun o =>
      ⟨mk (SubgroupSpace.mk o.1.out o.2), Subtype.ext (Quotient.out_eq _)⟩⟩

@[simp]
theorem equivClosedOrbitType_mk (H : SubgroupSpace G) :
    equivClosedOrbitType (mk H) = ClosedOrbitType.mk H.toSubgroup H.isClosed :=
  rfl

end

end SubgroupClassSpace

/-- **Convergence to `G`** in `S(G)` is the condition `LowerConverges` for the set `G`: every
neighborhood of every point of `G` meets `K i` for all large `i`. -/
theorem SubgroupSpace.tendsto_top_iff_lowerConverges {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {K : ℕ → SubgroupSpace G} :
    Tendsto K atTop (𝓝 ⊤) ↔ LowerConverges (fun i => (K i).toSubgroup) univ := by
  rw [tendsto_top_iff_inter_nonempty]
  refine ⟨fun h g _ W hW => ?_, fun h W hW ⟨g, hg⟩ => h g (mem_univ g) W (hW.mem_nhds hg)⟩
  filter_upwards [h _ isOpen_interior ⟨g, mem_interior_iff_mem_nhds.2 hW⟩] with i hi
  exact hi.mono (inter_subset_inter_right _ interior_subset)

end TopComb
