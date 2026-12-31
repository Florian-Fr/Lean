module

public import TopComb.GraphConstancy.Inclusion

/-!
# Discarding exceptional heights outside the radial range

The image of the graph under its distance function is compact.
Each realized regular height lies in its interior. An interval that
avoids realized exceptional heights therefore either has no point
in the radial range or consists entirely of regular heights.
-/

@[expose] public section

noncomputable section

open Set TopComb.GraphDiagrams TopComb.ThinBands TopComb.ZigzagDistance
open CategoryTheory AlgebraicTopology TauCeti
open scoped ContinuousMap Classical

universe u

namespace TopComb.GraphConstancy

variable (G : Network.{u}) (v : G.Space)

open Filter Topology

/-- The exceptional set may be clipped to the ambient diameter interval. -/
def cuts := G.exceptional v ∩ Icc 0 (Metric.diam (univ : Set G.Space))

theorem cuts_finite : (cuts G v).Finite := (G.exceptional_finite v).subset inter_subset_left

theorem interior_of_regular {y : ℝ} (hy : y ∈ range (fun x => dist x v))
    (he : y ∉ G.exceptional v) : y ∈ interior (range (fun x => dist x v)) := by
  obtain ⟨a,b,hy',h⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((G.exceptional_finite v).isClosed.isOpen_compl.mem_nhds he)
  have hd : Disjoint (Ioo a b) (G.exceptional v) := disjoint_left.mpr fun _ hx => h hx
  refine mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (isOpen_Ioo.mem_nhds hy') ?_)
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨p,_⟩ := G.covered v hd x hy'
  exact fun t ht => ⟨_,G.all_levels v isPreconnected_Ioo hd p t ht⟩

theorem radial_range (x : G.Space) :
    dist x v ∈ Icc 0 (Metric.diam (univ : Set G.Space)) :=
  ⟨dist_nonneg,Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ v)⟩

theorem avoid {J : Set ℝ} (hJ : _root_.IsPreconnected J) (hd : Disjoint J (cuts G v))
    (x : G.Space) (hx : dist x v ∈ J) : Disjoint J (G.exceptional v) := by
  let U := range (fun z => dist z v)
  have hu : IsClosed U := (isCompact_range (continuous_id.dist
    (continuous_const (y := v)))).isClosed
  have interior_at {r : ℝ} (hr : r ∈ J) (hu' : r ∈ U) : r ∈ interior U := by
    obtain ⟨y,rfl⟩ := hu'
    exact interior_of_regular G v ⟨y,rfl⟩ (fun h => disjoint_left.mp hd hr
      ⟨h,radial_range G v y⟩)
  have h : J ⊆ interior U := by
    apply hJ.subset_of_closure_inter_subset isOpen_interior
      ⟨dist x v,hx,interior_at hx ⟨x,rfl⟩⟩
    intro r hr
    exact interior_at hr.2 (closure_minimal interior_subset hu hr.1)
  refine disjoint_left.mpr fun y hy he => ?_
  obtain ⟨z,rfl⟩ := interior_subset (h hy)
  exact disjoint_left.mp hd hy ⟨he,radial_range G v z⟩

end TopComb.GraphConstancy
