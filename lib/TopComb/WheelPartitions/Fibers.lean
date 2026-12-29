module

public import TopComb.WheelPartitions.Quarters
public import TopComb.MassPartition.HalfSpace
public import TopComb.PowerDiagrams.Cells

/-!
# Connected sets of parameters

Compact graphs with connected fibers permit interval-valued choices
of bisectors in the cobweb problem of arXiv:2612.18899.
-/

@[expose] public section

open Set

namespace TopComb.WheelPartitions.Cobweb

/-- Compactness allows a separation of the total space to descend to the base. -/
theorem connected_fibers {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {S : Set (X × Y)} (hc : IsCompact S) (hb : IsConnected (Prod.fst '' S))
    (hf : ∀ x, IsPreconnected {y | (x,y) ∈ S}) : IsConnected S := by
  refine ⟨hb.1.of_image, isPreconnected_closed_iff.mpr ?_⟩
  rintro U V hu hv hs ⟨p, hp, hpu⟩ ⟨q, hq, hqv⟩
  have hsub : Prod.fst '' S ⊆ Prod.fst '' (S ∩ U) ∪ Prod.fst '' (S ∩ V) := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hs ha).imp (fun h => ⟨a, ⟨ha, h⟩, rfl⟩) (fun h => ⟨a, ⟨ha, h⟩, rfl⟩)
  obtain ⟨x, _, ⟨⟨u,y⟩, ⟨hy, hy'⟩, rfl⟩, ⟨⟨v,z⟩, ⟨hz, hz'⟩, he⟩⟩ :=
    isPreconnected_closed_iff.mp hb.2 _ _
      (((hc.inter_right hu).image continuous_fst).isClosed)
      (((hc.inter_right hv).image continuous_fst).isClosed) hsub
      ⟨_, ⟨p, hp, rfl⟩, p, ⟨hp,hpu⟩, rfl⟩ ⟨_, ⟨q,hq,rfl⟩, q, ⟨hq,hqv⟩, rfl⟩
  change v = u at he
  subst v
  obtain ⟨w, hw, hw₁, hw₂⟩ := isPreconnected_closed_iff.mp (hf u) _ _
    (hu.preimage (Continuous.prodMk_right u)) (hv.preimage (Continuous.prodMk_right u))
    (fun _ h => hs h) ⟨y, hy, hy'⟩ ⟨z, hz, hz'⟩
  exact ⟨(u,w), hw, hw₁, hw₂⟩

/-- A closed family of intervals over a compact connected parameter space. -/
theorem connected_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [ConnectedSpace X] {S : Set (X × Y)}
    (hc : IsCompact S) (hf : ∀ x, IsConnected {y | (x,y) ∈ S}) : IsConnected S := by
  refine connected_fibers hc ?_ fun x => (hf x).2
  have hu : Prod.fst '' S = univ := eq_univ_of_forall fun x => by
    obtain ⟨y, hy⟩ := (hf x).1
    exact ⟨(x,y),hy,rfl⟩
  rw [hu]
  exact isConnected_univ

end TopComb.WheelPartitions.Cobweb
