module

public import TopComb.BorsukPartition.Number
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Data.Set.Finite.Lemmas

/-! # Extending a finite Borsuk partition to a convex hull -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Metric TopComb.BorsukPartition
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Finite ι] {p : ι → E} {n : ℕ}

theorem diameter_endpoint {x y : E} (hx : x ∈ convexHull ℝ (range p))
    (hy : y ∈ convexHull ℝ (range p)) (hd : dist x y = diam (convexHull ℝ (range p))) :
    x ∈ range p := by
  have hsub : convexHull ℝ (range p) ⊆ closedBall y (dist x y) := by
    intro z hz
    rw [mem_closedBall,hd]
    exact dist_le_diam_of_mem ((finite_range p).isCompact_convexHull ℝ).isBounded hz hy
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset hsub
      ⟨hx,StrictConvexSpace.sphere_subset_extremePoints_closedBall _ _ rfl⟩)

omit [InnerProductSpace ℝ E] in
theorem compact_diam_lt {S : Set E} {d : ℝ} (hs : IsCompact S) (hd : 0 < d)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y < d) : diam S < d := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hd
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := (hs.prod hs).exists_isMaxOn (hne.prod hne)
    (show ContinuousOn (fun z : E × E => dist z.1 z.2) _ from
      (continuous_fst.dist continuous_snd).continuousOn)
  exact (diam_le_of_forall_dist_le dist_nonneg
    (fun u hu v hv => hm (show (u,v) ∈ S ×ˢ S from ⟨hu,hv⟩))).trans_lt (h x hx y hy)

/-- The union of closed nearest-site regions with a given color is compact
within the hull. Any pair at full diameter would consist of two of the
sites themselves, both of that color. -/
theorem cover_convexHull [Nonempty ι] (c : ι → Fin n)
    (hc : ∀ i j, c i = c j → dist (p i) (p j) < diam (range p)) :
    IsCoveredBySmaller (convexHull ℝ (range p)) n := by
  let K := convexHull ℝ (range p)
  have hk : IsCompact K := (finite_range p).isCompact_convexHull ℝ
  let V (i) := ⋂ j, {x : E | dist x (p i) ≤ dist x (p j)}
  let U (a) := K ∩ ⋃ i : {i // c i = a}, V i.val
  have hus (a) : U a ⊆ K := inter_subset_left
  have huc (a) : IsCompact (U a) := hk.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_iInter fun j =>
      isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
  have hp : 0 < diam K := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    unfold K
    rw [convexHull_diam]
    exact dist_nonneg.trans_lt (hc i i rfl)
  have hsite (x) (a) (hx : x ∈ U a) (h : x ∈ range p) : ∃ i, c i = a ∧ x = p i := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    obtain ⟨j,rfl⟩ := h
    have hle : dist (p j) (p i.val) ≤ dist (p j) (p j) := mem_iInter.mp hi j
    rw [dist_self] at hle
    exact ⟨i.val,i.property,dist_le_zero.mp hle⟩
  refine ⟨U,fun x hx => ?_,fun a => ?_⟩
  · obtain ⟨i,_,hi⟩ := Set.exists_min_image univ (fun i => dist x (p i))
      finite_univ univ_nonempty
    exact mem_iUnion.mpr ⟨c i, hx, mem_iUnion.mpr
      ⟨⟨i,rfl⟩, mem_iInter.mpr fun j => hi j (mem_univ _)⟩⟩
  · apply (diam_lt_diam_iff hk.isBounded (huc a).isBounded).mp
    apply compact_diam_lt (huc a) hp
    intro x hx y hy
    refine lt_of_le_of_ne (dist_le_diam_of_mem hk.isBounded (hus a hx) (hus a hy)) ?_
    intro h
    obtain ⟨i,hi,rfl⟩ := hsite x a hx (diameter_endpoint (hus a hx) (hus a hy) h)
    obtain ⟨j,hj,rfl⟩ := hsite y a hy
      (diameter_endpoint (hus a hy) (hus a hx) ((dist_comm _ _).trans h))
    exact (hc i j (hi.trans hj.symm)).ne (h.trans (convexHull_diam _))

end TopComb.MatroidBorsuk
