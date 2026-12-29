module

public import TopComb.MatroidBorsuk.Polytope
public import TopComb.MatroidBorsuk.ConvexHull

/-! # Geometric interpretation of the matroid Borsuk number -/

@[expose] public section

namespace TopComb.MatroidBorsuk

open Set Matroid Metric TopComb.BorsukPartition Convex
open scoped Classical

variable {α : Type*} [Fintype α] {M : Matroid α} {n : ℕ}

theorem point_dist_lt {A B C D : Bases M} :
    dist (point A) (point B) < dist (point C) (point D) ↔ distance A B < distance C D := by
  rw [← sq_lt_sq₀ dist_nonneg dist_nonneg, point_dist_sq, point_dist_sq, Nat.cast_lt]

theorem split_iff_partition :
    Split M n ↔ IsPartitionedIntoSmaller (polytope M) n := by
  let p : Bases M → EuclideanSpace ℝ α := point
  have hK := (finite_range p).isCompact_convexHull ℝ
  have hmem (A) : point A ∈ polytope M :=
    subset_convexHull ℝ _ (mem_range_self A)
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨B,hB⟩ := M.exists_isBase
    have : Nonempty (Bases M) := ⟨⟨B,hB⟩⟩
    apply (isPartitionedIntoSmaller_iff_isCoveredBySmaller hK.isBounded).mpr
    refine cover_convexHull c fun A D he => ?_
    obtain ⟨X,Y,hxy⟩ := hc A D he
    exact (point_dist_lt.mpr hxy).trans_le
      (dist_le_diam_of_mem (finite_range p).isBounded (mem_range_self X) (mem_range_self Y))
  · rintro ⟨P,hP,_,hd⟩
    choose c hc using fun A => mem_iUnion.mp (hP.symm.subset (hmem A))
    refine ⟨c,fun A B he => ?_⟩
    have hb : Bornology.IsBounded (P (c A)) :=
      hK.isBounded.subset ((subset_iUnion P _).trans hP.subset)
    have hlt := (dist_le_diam_of_mem hb (hc A)
      (show point B ∈ P (c A) by rw [he]; exact hc B)).trans_lt (hd (c A))
    rw [polytope, convexHull_diam] at hlt
    by_contra! h
    apply hlt.not_ge
    refine diam_le_of_forall_dist_le dist_nonneg ?_
    rintro _ ⟨X,rfl⟩ _ ⟨Y,rfl⟩
    exact le_of_not_gt fun hh => (h X Y).not_gt (point_dist_lt.mp hh)

/-- Proposition 2.2 for positive diameter. In the single-basis case
`split_iff_partition` still applies and no finite partition exists. -/
theorem number_eq_borsukNumber (h : Nontrivial (Bases M)) :
    number M = (borsukNumber (polytope M) : ℕ∞) := by
  obtain ⟨A,B,hne⟩ := h.exists_pair_ne
  have hk : IsCompact (polytope M) := (finite_range point).isCompact_convexHull ℝ
  have hp : 0 < diam (polytope M) := by
    have hd := point_dist_lt.mpr (show distance A A < distance A B by
      rw [distance_self]; exact distance_pos hne)
    rw [dist_self] at hd
    rw [polytope, convexHull_diam]
    exact hd.trans_le (dist_le_diam_of_mem (finite_range point).isBounded
      (mem_range_self A) (mem_range_self B))
  have he (k) : number M ≤ (k : ℕ) ↔ borsukNumber (polytope M) ≤ k := by
    rw [number_le, split_iff_partition, borsukNumber_le_iff hp,
      isPartitionedIntoSmaller_iff_isCoveredBySmaller hk.isBounded]
  refine le_antisymm ((he _).mpr le_rfl) ?_
  unfold number
  split
  · rename_i h
    exact_mod_cast (he _).mp (number_le.mpr (Nat.find_spec h))
  · exact le_top

/-- Proposition 2.3, including zero-dimensional polytopes. -/
theorem property_iff_polytope : HasProperty M ↔
    IsPartitionedIntoSmaller (polytope M) (affineDim (polytope M) + 1) := by
  rw [HasProperty, number_le, budget_eq, split_iff_partition]

end TopComb.MatroidBorsuk
