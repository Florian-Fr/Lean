module

public import TopComb.MatroidGeometry.MatroidPolytope
public import TopComb.MatroidGeometry.NestedSetFan

/-!
# Initial matroids

The initial matroid of a matroid `M` with respect to a weight vector `w` is the matroid whose bases
are the bases of `M` of maximal weight (`TopComb.MatroidGeometry.initialMatroid`).

* `TopComb.MatroidGeometry.matroidPolytope_initialMatroid`: its polytope is the face of the matroid
  polytope of `M` on which `w` is maximal.
* `TopComb.MatroidGeometry.mem_bergmanFan_iff_loopless`: **the Bergman fan consists of the vectors
  whose initial matroid has no loops**, if the ground set of `M` is `univ`.
* `TopComb.MatroidGeometry.initialMatroid_eq_of_support_eq`: the initial matroid is constant on the
  relative interiors of the cones of every nested set fan.

## References

* F. Ardila and C. J. Klivans, *The Bergman complex of a matroid and phylogenetic trees*, 2006.
* E. M. Feichtner and B. Sturmfels, *Matroid polytopes, nested sets and Bergman fans*, 2005.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} [Fintype α] {M : Matroid α} {w : α → ℝ} {B : Set α}

/-- **The initial matroid** of `M` with respect to `w`: its bases are the bases of `M` of maximal
weight. Its ground set is `univ`, so the elements outside of `M.E` are loops. -/
noncomputable def initialMatroid (M : Matroid α) (w : α → ℝ) : Matroid α :=
  (exists_matroid_isMaxWeightBase M w).choose

theorem initialMatroid_ground : (initialMatroid M w).E = univ :=
  (exists_matroid_isMaxWeightBase M w).choose_spec.1

theorem isBase_initialMatroid : (initialMatroid M w).IsBase B ↔ IsMaxWeightBase M w B :=
  (exists_matroid_isMaxWeightBase M w).choose_spec.2.1 B

/-- The polytope of the initial matroid is the face of the matroid polytope on which `w` is maximal.
-/
theorem matroidPolytope_initialMatroid : matroidPolytope (initialMatroid M w) =
    {x ∈ matroidPolytope M | ∀ y ∈ matroidPolytope M, ∑ a, w a * y a ≤ ∑ a, w a * x a} :=
  (exists_matroid_isMaxWeightBase M w).choose_spec.2.2

/-- **A vector is in the Bergman fan if and only if its initial matroid has no loops**, for a
matroid with ground set `univ`. -/
theorem mem_bergmanFan_iff_loopless (hE : M.E = univ) :
    w ∈ bergmanFan M ↔ (initialMatroid M w).Loopless := by
  rw [mem_bergmanFan_iff_exists_isMaxWeightBase, loopless_iff_forall_isNonloop, hE,
    initialMatroid_ground]
  refine forall₂_congr fun e _ => ?_
  rw [← indep_singleton, indep_iff]
  simp only [isBase_initialMatroid, singleton_subset_iff]

/-- **The initial matroid is constant on the relative interiors of the cones of a nested set fan.**
-/
theorem initialMatroid_eq_of_support_eq [M.Loopless] [DecidableEq (Flats M)] {G : Set (Flats M)}
    (hG : IsLatticeBuildingSet G) (htop : ⊤ ∈ G) {x y : Flats M →₀ ℝ}
    (hx : IsConePoint (nestedSetComplex G) x) (hy : IsConePoint (nestedSetComplex G) y)
    (hxy : x.support = y.support) :
    initialMatroid M (Finsupp.linearCombination ℝ (flatVec M) x) =
      initialMatroid M (Finsupp.linearCombination ℝ (flatVec M) y) :=
  ext_isBase (initialMatroid_ground.trans initialMatroid_ground.symm) fun B _ => by
    rw [isBase_initialMatroid, isBase_initialMatroid,
      isMaxWeightBase_iff_of_support_eq hG htop hx hy hxy]

end TopComb.MatroidGeometry
