module

public import TopComb.Polytopes.AffineCubes
public import TopComb.Polytopes.GeneralPositionLines

/-!
# Distances in the graphs of 0/1-polytopes

A 0/1-polytope is the convex hull of vectors with entries `0` and `1`. The diameter of its graph is
at most its dimension, also for increasing edge paths, and equality holds only for cubes.

* `TopComb.Polytopes.IsZeroOnePolytope P`.
* `TopComb.Polytopes.IsZeroOnePolytope.exists_isIncreasing_walk`: **increasing walks**:
  if a linear functional has its largest value on a face `F` only at the vertex `u`, then from every
  vertex of `F` an increasing walk of length at most `dim F` leads to `u`.
* `TopComb.Polytopes.IsZeroOnePolytope.forall_affineDim_le_length_iff`: if the smallest value is
  taken only at the vertex `v`, then **all increasing walks from `v` to `u` have length at least
  `dim P` if and only if `P` is an affine cube**.
* `TopComb.Polytopes.IsZeroOnePolytope.diam_graph_le`: **the diameter is at most the dimension**
  (D. Naddef), with equality only for affine cubes:
  `TopComb.Polytopes.IsZeroOnePolytope.diam_graph_eq_iff`.
* `TopComb.Polytopes.IsZeroOnePolytope.diam_graph_add_affineDim_le`: hence the diameter is at most
  the number of facets minus the dimension.

The proofs use neither the symmetries of the cube nor coordinate projections. For the bound let `w`
be a neighbor of `v` with a larger value. It agrees with `u` in some coordinate in which `v` and `u`
differ, so that `w` and `u` lie on a face of smaller dimension. If equality holds, then the sets of
coordinates in which the neighbors of `v` differ from `v` are pairwise disjoint, and by induction
the polytope contains all 0/1-vectors in its affine hull.

## References

* D. Naddef, *The Hirsch conjecture is true for (0,1)-polytopes*, Math. Programming 45 (1989),
  109–110.
* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Theorem 3.11.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

variable {ι : Type*} {P F G : Set (ι → ℝ)}

/-- A **0/1-polytope**: the convex hull of a set of vectors with the entries `0` and `1`. -/
def IsZeroOnePolytope (P : Set (ι → ℝ)) : Prop :=
  ∃ V : Set (ι → ℝ), (∀ v ∈ V, ∀ i, v i = 0 ∨ v i = 1) ∧ P = convexHull ℝ V

/-- The vertices of a 0/1-polytope are vectors with the entries `0` and `1`. -/
theorem IsZeroOnePolytope.apply_eq (hP : IsZeroOnePolytope P) {v : ι → ℝ}
    (hv : v ∈ P.extremePoints ℝ) (i : ι) : v i = 0 ∨ v i = 1 := by
  obtain ⟨V, hV, rfl⟩ := hP
  exact hV v (extremePoints_convexHull_subset hv) i

theorem IsZeroOnePolytope.mem_Icc (hP : IsZeroOnePolytope P) {x : ι → ℝ} (hx : x ∈ P) (i : ι) :
    0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨V, hV, rfl⟩ := hP
  have h : convexHull ℝ V ⊆ Icc 0 1 := convexHull_min (fun v hv => by
    constructor <;> intro i <;> rcases hV v hv i with h | h <;> simp [h]) (convex_Icc 0 1)
  exact ⟨(h hx).1 i, (h hx).2 i⟩

variable [Fintype ι]

theorem IsZeroOnePolytope.isPolytope (hP : IsZeroOnePolytope P) : IsPolytope P := by
  obtain ⟨V, hV, rfl⟩ := hP
  have hfin : V.Finite := (Finite.pi' fun _ : ι => (toFinite ({0, 1} : Set ℝ))).subset
    fun v hv i => hV v hv i
  exact ⟨hfin.toFinset, by rw [hfin.coe_toFinset]⟩

/-- The faces of a 0/1-polytope are 0/1-polytopes. -/
theorem IsZeroOnePolytope.of_isFace (hP : IsZeroOnePolytope P) (hF : IsFace P F) :
    IsZeroOnePolytope F :=
  ⟨F.extremePoints ℝ, fun _ hv i => hP.apply_eq ((mem_extremePoints_face hF).1 hv).1 i,
    (hP.isPolytope.of_isFace hF).convexHull_extremePoints⟩

/-- The points of a face with a given coordinate `0` or `1` form a face. -/
theorem IsZeroOnePolytope.isFace_sep (hP : IsZeroOnePolytope P) (hF : IsFace P F) (i : ι) {a : ℝ}
    (ha : a = 0 ∨ a = 1) : IsFace P {x ∈ F | x i = a} := by
  refine hF.trans hP.isPolytope ?_
  have hF' := fun x (hx : x ∈ F) => hP.mem_Icc (hF.subset hx) i
  let l : StrongDual ℝ (ι → ℝ) := ContinuousLinearMap.proj i
  rcases ha with rfl | rfl
  · have h := isFace_setOf_eq_zero (P := F) (functionalSub (-l) 0)
      fun x hx => by simpa [l] using (hF' x hx).1
    simpa [l] using h
  · have h := isFace_setOf_eq_zero (P := F) (functionalSub l 1)
      fun x hx => by simpa [l] using (hF' x hx).2
    simpa [l, sub_eq_zero] using h

/-! ### The bound for increasing walks -/

/-- **Short increasing walks in 0/1-polytopes**: let `F` be a face of a 0/1-polytope, and let the
vertex `u` be the only point of `F` at which the linear functional `c` is maximal on `F`. From every
vertex `v` of `F` there is an increasing walk of length at most `dim F` to `u`. -/
theorem IsZeroOnePolytope.exists_isIncreasing_walk (hP : IsZeroOnePolytope P) (hF : IsFace P F)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} {u : P.extremePoints ℝ} (hu : (u : ι → ℝ) ∈ F)
    (hmax : ∀ x ∈ F, x ≠ u → c x < c u) (v : P.extremePoints ℝ) (hv : (v : ι → ℝ) ∈ F) :
    ∃ p : (graph P).Walk v u, p.IsIncreasing (fun w : P.extremePoints ℝ => c w) ∧
      p.length ≤ affineDim F := by
  have hP' := hP.isPolytope
  induction hk : affineDim F using Nat.strong_induction_on generalizing F v with
  | _ k ih =>
    subst hk
    have hdim : ∀ i, ∀ x ∈ F, x i ≠ u.1 i → affineDim {x ∈ F | x i = u.1 i} < affineDim F :=
      fun i x hx hxi => affineDim_lt_of_isFace_ne (hP'.of_isFace hF).convex
        (isFace_of_subset (hP.isFace_sep hF i (hP.apply_eq u.2 i)) hF (sep_subset _ _))
        ⟨u, hu, rfl⟩ fun h => hxi (h.ge hx).2
    by_cases hall : ∀ x ∈ F, ∀ i, v.1 i = u.1 i → x i = u.1 i
    · rcases eq_or_ne v u with rfl | hvu
      · exact ⟨.nil, SimpleGraph.Walk.isIncreasing_nil, Nat.zero_le _⟩
      obtain ⟨w, hw, hvw⟩ := exists_adj_lt (hP'.of_isFace hF)
        ((mem_extremePoints_face hF).2 ⟨v.2, hv⟩) c hu
        (hmax v hv fun h => hvu (Subtype.ext h))
      rw [neighbors_face hP' hF hv] at hw
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ v.1 j := Function.ne_iff.1 hw.1.2.1
      have hvj : v.1 j ≠ u.1 j := fun h => hj ((hall w hw.2 j h).trans h.symm)
      have hwj : w j = u.1 j := by
        rcases hP.apply_eq hw.1.1 j with h1 | h1 <;> rcases hP.apply_eq u.2 j with h2 | h2 <;>
          rcases hP.apply_eq v.2 j with h3 | h3 <;> simp_all
      obtain ⟨p, hp, hpl⟩ := ih _ (hdim j v hv hvj) (hP.isFace_sep hF j (hP.apply_eq u.2 j))
        ⟨hu, rfl⟩ (fun x hx => hmax x hx.1) ⟨w, hw.1.1⟩ ⟨hw.2, hwj⟩ rfl
      refine ⟨.cons (graph_adj_iff_mem_neighbors.2 hw.1) p,
        SimpleGraph.Walk.isIncreasing_cons_iff.2 ⟨hvw, hp⟩, ?_⟩
      rw [SimpleGraph.Walk.length_cons]
      exact (Nat.succ_le_succ hpl).trans (hdim j v hv hvj)
    · push Not at hall
      obtain ⟨x, hx, i, hvi, hxi⟩ := hall
      obtain ⟨p, hp, hpl⟩ := ih _ (hdim i x hx hxi) (hP.isFace_sep hF i (hP.apply_eq u.2 i))
        ⟨hu, rfl⟩ (fun x hx => hmax x hx.1) v ⟨hv, hvi⟩ rfl
      exact ⟨p, hp, hpl.trans (hdim i x hx hxi).le⟩

/-- Two vertices of a face `F` of a 0/1-polytope have distance at most `dim F`. -/
theorem IsZeroOnePolytope.dist_graph_le (hP : IsZeroOnePolytope P) (hF : IsFace P F)
    {u v : P.extremePoints ℝ} (hu : (u : ι → ℝ) ∈ F) (hv : (v : ι → ℝ) ∈ F) :
    (graph P).dist v u ≤ affineDim F := by
  obtain ⟨l, hl⟩ := exists_strict_max (hP.isPolytope.of_isFace hF)
    ((mem_extremePoints_face hF).2 ⟨u.2, hu⟩)
  obtain ⟨p, -, hp⟩ := hP.exists_isIncreasing_walk hF (c := l.toLinearMap) hu hl v hv
  exact (SimpleGraph.dist_le p).trans hp

/-- **The diameter of the graph of a 0/1-polytope** is at most its dimension. -/
theorem IsZeroOnePolytope.diam_graph_le (hP : IsZeroOnePolytope P) :
    (graph P).diam ≤ affineDim P :=
  (diam_graph_le_iff hP.isPolytope).2 fun u v =>
    hP.dist_graph_le (isFace_self P) (u := v) (v := u) v.2.1 u.2.1

/-- **The bound in terms of the facets**: for two vertices of a face `F` of a 0/1-polytope the
distance plus `dim F` is at most the number of facets of `F`. -/
theorem IsZeroOnePolytope.dist_graph_add_affineDim_le (hP : IsZeroOnePolytope P) (hF : IsFace P F)
    {u v : P.extremePoints ℝ} (hu : (u : ι → ℝ) ∈ F) (hv : (v : ι → ℝ) ∈ F) :
    (graph P).dist u v + affineDim F ≤ {H | IsFacet F H}.ncard := by
  have hP' := hP.isPolytope
  induction hk : affineDim F using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    subst hk
    rcases lt_or_ge {H | IsFacet F H}.ncard (2 * affineDim F) with hn | hn
    · have hF' := hP'.of_isFace hF
      obtain ⟨H, hH, huH, hvH⟩ := exists_isFacet_mem_mem hF' hn
        ((mem_extremePoints_face hF).2 ⟨u.2, hu⟩) ((mem_extremePoints_face hF).2 ⟨v.2, hv⟩)
      have h1 := hH.2.2.2
      have h2 := ih _ (by omega) (hF.trans hP' hH.1) huH hvH rfl
      have h3 := ncard_facets_lt_of_isFacet hF' hH
      omega
    · have := hP.dist_graph_le hF hv hu
      omega

/-- **0/1-polytopes satisfy the bound of Hirsch**: the diameter of the graph is at most the number
of facets minus the dimension. -/
theorem IsZeroOnePolytope.diam_graph_add_affineDim_le (hP : IsZeroOnePolytope P)
    (hne : P.Nonempty) : (graph P).diam + affineDim P ≤ {H | IsFacet P H}.ncard := by
  obtain ⟨v, hv, -⟩ := exists_vertex_max hP.isPolytope hne 0
  have : Nonempty (P.extremePoints ℝ) := ⟨⟨v, hv⟩⟩
  obtain ⟨u, w, h⟩ := (graph P).exists_dist_eq_diam
  rw [← h]
  exact hP.dist_graph_add_affineDim_le (isFace_self P) u.2.1 w.2.1

/-! ### The case of equality -/

/-- The face `F` has the vertex `v` with the smallest and the vertex `u` with the largest value of
`c`, and no increasing walk from `v` to `u` is shorter than `dim F`. -/
private structure IsExtremal (P F : Set (ι → ℝ)) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (v u : P.extremePoints ℝ) :
    Prop where
  mem_u : (u : ι → ℝ) ∈ F
  mem_v : (v : ι → ℝ) ∈ F
  lt_u : ∀ x ∈ F, x ≠ u → c x < c u
  v_lt : ∀ x ∈ F, x ≠ v → c v < c x
  length : ∀ p : (graph P).Walk v u, p.IsIncreasing (fun w : P.extremePoints ℝ => c w) →
    affineDim F ≤ p.length

namespace IsExtremal

variable {c : (ι → ℝ) →ₗ[ℝ] ℝ} {u v : P.extremePoints ℝ}

/-- A face of `F` that contains `v` and `u` has the dimension of `F`. -/
private theorem affineDim_le (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hG : IsFace P G) (hGF : G ⊆ F) (hu : (u : ι → ℝ) ∈ G) (hv : (v : ι → ℝ) ∈ G) :
    affineDim F ≤ affineDim G := by
  obtain ⟨p, hp, hpl⟩ := hP.exists_isIncreasing_walk hG hu (fun x hx => h.lt_u x (hGF hx)) v hv
  exact (h.length p hp).trans hpl

/-- All points of `F` agree with `u` in the coordinates in which `u` and `v` agree. -/
private theorem apply_eq (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P) (hF : IsFace P F)
    {x : ι → ℝ} (hx : x ∈ F) {i : ι} (hi : v.1 i = u.1 i) : x i = u.1 i := by
  by_contra hxi
  have hG := hP.isFace_sep hF i (hP.apply_eq u.2 i)
  have h1 := h.affineDim_le hP hG (sep_subset _ _) ⟨h.mem_u, rfl⟩ ⟨h.mem_v, hi⟩
  exact h1.not_gt (affineDim_lt_of_isFace_ne (hP.isPolytope.of_isFace hF).convex
    (isFace_of_subset hG hF (sep_subset _ _)) ⟨u, h.mem_u, rfl⟩ fun h => hxi (h.ge hx).2)

/-- A neighbor of `v` agrees with `u` in the coordinates in which it differs from `v`. -/
private theorem neighbor_apply (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w : ι → ℝ} (hw : w ∈ neighbors F v) {j : ι} (hj : w j ≠ v.1 j) :
    w j = u.1 j ∧ v.1 j ≠ u.1 j := by
  have hw' := (mem_extremePoints_face hF).1 hw.1
  have hvj : v.1 j ≠ u.1 j := fun h1 => hj ((h.apply_eq hP hF hw'.2 h1).trans h1.symm)
  refine ⟨?_, hvj⟩
  rcases hP.apply_eq hw'.1 j with h1 | h1 <;> rcases hP.apply_eq u.2 j with h2 | h2 <;>
    rcases hP.apply_eq v.2 j with h3 | h3 <;> simp_all

/-- An increasing walk from a neighbor of `v` to `u` has length at least `dim F - 1`. -/
private theorem length_neighbor (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w : P.extremePoints ℝ} (hw : (w : ι → ℝ) ∈ neighbors F v)
    (p : (graph P).Walk w u) (hp : p.IsIncreasing (fun w : P.extremePoints ℝ => c w)) :
    affineDim F ≤ p.length + 1 := by
  have hw' := hw
  rw [neighbors_face hP.isPolytope hF h.mem_v] at hw'
  have h1 := h.length (.cons (graph_adj_iff_mem_neighbors.2 hw'.1) p)
    (SimpleGraph.Walk.isIncreasing_cons_iff.2 ⟨h.v_lt w hw'.2 hw.2.1, hp⟩)
  rwa [SimpleGraph.Walk.length_cons] at h1

/-- A face of `F` that contains a neighbor of `v` and `u` has at least the dimension `dim F - 1`. -/
private theorem affineDim_le_add_one (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w : ι → ℝ} (hw : w ∈ neighbors F v) (hG : IsFace P G) (hGF : G ⊆ F)
    (hwG : w ∈ G) (hu : (u : ι → ℝ) ∈ G) : affineDim F ≤ affineDim G + 1 := by
  have hw' := (mem_extremePoints_face hF).1 hw.1
  obtain ⟨p, hp, hpl⟩ := hP.exists_isIncreasing_walk hG hu (fun x hx => h.lt_u x (hGF hx))
    ⟨w, hw'.1⟩ hwG
  exact (h.length_neighbor hP hF hw p hp).trans (Nat.succ_le_succ hpl)

/-- The coordinate `j`, in which a neighbor of `v` differs from `v`, defines a facet of `F`. -/
private theorem isFacet_sep (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w : ι → ℝ} (hw : w ∈ neighbors F v) {j : ι} (hj : w j ≠ v.1 j) :
    IsFacet F {x ∈ F | x j = u.1 j} := by
  obtain ⟨h1, h2⟩ := h.neighbor_apply hP hF hw hj
  have hw' := (mem_extremePoints_face hF).1 hw.1
  have hG := hP.isFace_sep hF j (hP.apply_eq u.2 j)
  have hGF := isFace_of_subset hG hF (sep_subset _ _)
  have hne : {x ∈ F | x j = u.1 j} ≠ F := fun h3 => h2 (h3.ge h.mem_v).2
  have h3 := h.affineDim_le_add_one hP hF hw hG (sep_subset _ _) ⟨hw'.2, h1⟩ ⟨h.mem_u, rfl⟩
  have h4 := affineDim_lt_of_isFace_ne (hP.isPolytope.of_isFace hF).convex hGF ⟨u, h.mem_u, rfl⟩
    hne
  exact ⟨hGF, ⟨u, h.mem_u, rfl⟩, hne, by omega⟩

/-- **Different neighbors of `v` differ from `v` in disjoint sets of coordinates.** -/
private theorem neighbor_unique (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w w' : ι → ℝ} (hw : w ∈ neighbors F v) (hw' : w' ∈ neighbors F v) {j : ι}
    (hj : w j ≠ v.1 j) (hj' : w' j ≠ v.1 j) : w = w' := by
  have key : ∀ {w w' : ι → ℝ}, w ∈ neighbors F v → w' ∈ neighbors F v → w j ≠ v.1 j →
      w' j ≠ v.1 j → ∀ i, w' i ≠ v.1 i → w i ≠ v.1 i := by
    intro w w' hw hw' hj hj' i hi
    obtain ⟨h1, -⟩ := h.neighbor_apply hP hF hw hj
    obtain ⟨h2, -⟩ := h.neighbor_apply hP hF hw' hj'
    obtain ⟨h3, h4⟩ := h.neighbor_apply hP hF hw' hi
    have hA := h.isFacet_sep hP hF hw hj
    have hAP := hP.isFace_sep hF j (hP.apply_eq u.2 j)
    have hB := hAP.inter (hP.isFace_sep hF i (hP.apply_eq u.2 i))
    have hw1 := ((mem_extremePoints_face hF).1 hw'.1).2
    have h5 := h.affineDim_le_add_one hP hF hw' hB (fun x hx => hx.1.1)
      ⟨⟨hw1, h2⟩, hw1, h3⟩ ⟨⟨h.mem_u, rfl⟩, h.mem_u, rfl⟩
    by_contra hwi
    have h6 := affineDim_lt_of_isFace_ne (hP.isPolytope.of_isFace hAP).convex
      (isFace_of_subset hB hAP inter_subset_left) ⟨u, ⟨h.mem_u, rfl⟩, h.mem_u, rfl⟩ fun h7 => by
        have h8 : w ∈ {x ∈ F | x j = u.1 j} := ⟨((mem_extremePoints_face hF).1 hw.1).2, h1⟩
        exact h4 (hwi ▸ (h7.ge h8).2.2)
    have := hA.2.2.2
    omega
  have hP1 := hP.apply_eq ((mem_extremePoints_face hF).1 hw.1).1
  have hP2 := hP.apply_eq ((mem_extremePoints_face hF).1 hw'.1).1
  funext i
  have h1 := key hw hw' hj hj' i
  have h2 := key hw' hw hj' hj i
  rcases hP1 i with h3 | h3 <;> rcases hP2 i with h4 | h4 <;> rcases hP.apply_eq v.2 i with h5 | h5
    <;> simp_all

/-- The coordinates of the points `v + ∑ t_w (w - v)`, where `w` runs through the neighbors. -/
private theorem combo_apply (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) [Fintype (neighbors F v)] (t : neighbors F v → ℝ) (w : neighbors F v) {j : ι}
    (hj : w.1 j ≠ v.1 j) :
    (v.1 + ∑ w, t w • (w.1 - v.1)) j = v.1 j + t w * (u.1 j - v.1 j) := by
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single w]
  · rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, (h.neighbor_apply hP hF w.2 hj).1]
  · intro w' _ hne
    have h1 : w'.1 j = v.1 j := by
      by_contra h1
      exact hne (Subtype.ext (h.neighbor_unique hP hF w'.2 w.2 h1 hj))
    rw [Pi.smul_apply, Pi.sub_apply, h1, sub_self, smul_zero]
  · exact fun h1 => absurd (Finset.mem_univ w) h1

/-- The points of the affine hull of `F` in terms of the neighbors of `v`. -/
private theorem exists_combo (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) [Fintype (neighbors F v)] {x : ι → ℝ} (hx : x ∈ affineSpan ℝ F) :
    ∃ t : neighbors F v → ℝ, x = v.1 + ∑ w, t w • (w.1 - v.1) := by
  have h1 : x - v.1 ∈ vectorSpan ℝ F := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ F h.mem_v)
  rw [← span_neighbors (hP.isPolytope.of_isFace hF)
    ((mem_extremePoints_face hF).2 ⟨v.2, h.mem_v⟩), image_eq_range,
    Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨t, ht⟩ := h1
  exact ⟨t, by rw [ht, add_sub_cancel]⟩

/-- The coefficients of the points of `F` are in `[0, 1]`. -/
private theorem coeff_mem_Icc (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) [Fintype (neighbors F v)] {t : neighbors F v → ℝ}
    (hx : v.1 + ∑ w, t w • (w.1 - v.1) ∈ F) (w : neighbors F v) : 0 ≤ t w ∧ t w ≤ 1 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 w.2.2.1
  have h1 := hP.mem_Icc (hF.subset hx) j
  rw [h.combo_apply hP hF t w hj] at h1
  have h2 := (h.neighbor_apply hP hF w.2 hj).2
  rcases hP.apply_eq v.2 j with h3 | h3 <;> rcases hP.apply_eq u.2 j with h4 | h4 <;>
    rw [h3, h4] at h1 h2
  · exact absurd rfl h2
  · constructor <;> linarith
  · constructor <;> linarith
  · exact absurd rfl h2

/-- The situation is inherited by the facet that belongs to a neighbor of `v`. -/
private theorem facet (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {w : P.extremePoints ℝ} (hw : w.1 ∈ neighbors F v) {j : ι}
    (hj : w.1 j ≠ v.1 j) : IsExtremal P {x ∈ F | x j = u.1 j} c w u := by
  classical
  have := ((finite_neighbors (hP.isPolytope.of_isFace hF) v.1)).fintype
  obtain ⟨h1, h2⟩ := h.neighbor_apply hP hF hw hj
  have hwF := ((mem_extremePoints_face hF).1 hw.1).2
  refine ⟨⟨h.mem_u, rfl⟩, ⟨hwF, h1⟩, fun x hx => h.lt_u x hx.1, fun x hx hxw => ?_,
    fun p hp => ?_⟩
  · obtain ⟨t, rfl⟩ := h.exists_combo hP hF (subset_affineSpan ℝ F hx.1)
    have ht := h.coeff_mem_Icc hP hF hx.1
    let w₀ : neighbors F v := ⟨w, hw⟩
    have ht0 : t w₀ = 1 := by
      have h3 := h.combo_apply hP hF t w₀ hj
      rw [hx.2] at h3
      have h4 : (t w₀ - 1) * (u.1 j - v.1 j) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h2.symm))
    obtain ⟨w₁, hw₁, ht₁⟩ : ∃ w₁, w₁ ≠ w₀ ∧ t w₁ ≠ 0 := by
      by_contra! hcon
      refine hxw ?_
      rw [Finset.sum_eq_single w₀ (fun w' _ hw' => by rw [hcon w' hw', zero_smul])
        fun h3 => absurd (Finset.mem_univ _) h3, ht0, one_smul]
      exact add_sub_cancel _ _
    have hpos : ∀ w' : neighbors F v, 0 < c w'.1 - c v := fun w' =>
      sub_pos.2 (h.v_lt _ ((mem_extremePoints_face hF).1 w'.2.1).2 w'.2.2.1)
    have h3 : 0 < ∑ w' ∈ Finset.univ.erase w₀, t w' * (c w'.1 - c v) :=
      Finset.sum_pos' (fun w' _ => mul_nonneg (ht w').1 (hpos w').le)
        ⟨w₁, Finset.mem_erase.2 ⟨hw₁, Finset.mem_univ _⟩,
          mul_pos ((ht w₁).1.lt_of_ne' ht₁) (hpos w₁)⟩
    have h4 := Finset.add_sum_erase Finset.univ (fun w' => t w' * (c w'.1 - c v))
      (Finset.mem_univ w₀)
    rw [ht0, one_mul] at h4
    have h5 : c (v.1 + ∑ w, t w • (w.1 - v.1)) = c v + ∑ w', t w' * (c w'.1 - c v) := by
      rw [map_add, map_sum]
      simp only [map_smul, map_sub, smul_eq_mul]
    rw [h5, ← h4]
    change c w < c v + (c w - c v + _)
    linarith
  · have h3 := h.length_neighbor hP hF hw p hp
    have h4 := (h.isFacet_sep hP hF hw hj).2.2.2
    omega

/-- **All 0/1-vectors in the affine hull of `F` belong to `F`.** -/
private theorem mem_of_mem_affineSpan (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P)
    (hF : IsFace P F) {x : ι → ℝ} (hx : x ∈ affineSpan ℝ F) (hx01 : ∀ i, x i = 0 ∨ x i = 1) :
    x ∈ F := by
  induction hk : affineDim F using Nat.strong_induction_on generalizing F v with
  | _ k ih =>
    subst hk
    have := ((finite_neighbors (hP.isPolytope.of_isFace hF) v.1)).fintype
    by_cases hxv : x = v
    · exact hxv ▸ h.mem_v
    obtain ⟨t, ht⟩ := h.exists_combo hP hF hx
    obtain ⟨w, hw⟩ : ∃ w, t w ≠ 0 := by
      by_contra! hcon
      refine hxv ?_
      rw [ht]
      simp [hcon]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 w.2.2.1
    obtain ⟨h1, h2⟩ := h.neighbor_apply hP hF w.2 hj
    have hxj : x j = u.1 j := by
      have h3 : x j ≠ v.1 j := by
        rw [ht, h.combo_apply hP hF t w hj]
        intro h3
        exact (mul_ne_zero hw (sub_ne_zero.2 h2.symm)) (by linarith)
      rcases hx01 j with h4 | h4 <;> rcases hP.apply_eq u.2 j with h5 | h5 <;>
        rcases hP.apply_eq v.2 j with h6 | h6 <;> simp_all
    have hfacet := h.isFacet_sep hP hF w.2 hj
    have hw' := (mem_extremePoints_face hF).1 w.2.1
    refine (ih _ ?_ (h.facet hP hF (w := ⟨w, hw'.1⟩) w.2 hj)
      (hP.isFace_sep hF j (hP.apply_eq u.2 j)) ?_ rfl).1
    · have := hfacet.2.2.2
      omega
    · exact (mem_affineSpan_facet_iff (l := ContinuousLinearMap.proj j) hfacet).2 ⟨hx, hxj⟩

end IsExtremal

/-- The image of a cube with an arbitrary finite set of coordinates is an affine cube. -/
theorem isAffineCube_of_eq_image {E κ : Type*} [AddCommGroup E] [Module ℝ E] [Finite κ]
    {f : (κ → ℝ) →ᵃ[ℝ] E} (hf : Function.Injective f) {Q : Set E} (hQ : Q = f '' Icc 0 1) :
    IsAffineCube Q := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let L : (Fin k → ℝ) ≃ₗ[ℝ] (κ → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  have hL : ∀ x i, L x i = x (e i) := fun _ _ => rfl
  refine ⟨k, f.comp L.toLinearMap.toAffineMap, hf.comp L.injective, ?_⟩
  rw [hQ, AffineMap.coe_comp, image_comp]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨L.symm x, ⟨fun i => ?_, fun i => ?_⟩, L.apply_symm_apply x⟩ <;>
      obtain ⟨i, rfl⟩ := e.surjective i <;> rw [← hL (L.symm x) i, L.apply_symm_apply]
    · exact hx.1 i
    · exact hx.2 i
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i => hy.1 (e i), fun i => hy.2 (e i)⟩

private theorem IsExtremal.isAffineCube {c : (ι → ℝ) →ₗ[ℝ] ℝ} {u v : P.extremePoints ℝ}
    (h : IsExtremal P F c v u) (hP : IsZeroOnePolytope P) (hF : IsFace P F) : IsAffineCube F := by
  classical
  have := ((finite_neighbors (hP.isPolytope.of_isFace hF) v.1)).fintype
  let L : (neighbors F v → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    ∑ w, (LinearMap.proj w : (neighbors F v → ℝ) →ₗ[ℝ] ℝ).smulRight (w.1 - v.1)
  let f : (neighbors F v → ℝ) →ᵃ[ℝ] (ι → ℝ) := AffineMap.const ℝ _ v.1 + L.toAffineMap
  have hf : ∀ t, f t = v.1 + ∑ w, t w • (w.1 - v.1) := fun t => by
    change v.1 + L t = _
    simp [L]
  refine isAffineCube_of_eq_image (f := f) (fun s t hst => ?_) (Subset.antisymm ?_ ?_)
  · funext w
    obtain ⟨j, hj⟩ := Function.ne_iff.1 w.2.2.1
    have h1 := congrFun hst j
    rw [hf, hf, h.combo_apply hP hF s w hj, h.combo_apply hP hF t w hj, add_right_inj] at h1
    exact mul_right_cancel₀ (sub_ne_zero.2 (h.neighbor_apply hP hF w.2 hj).2.symm) h1
  · intro x hx
    obtain ⟨t, rfl⟩ := h.exists_combo hP hF (subset_affineSpan ℝ F hx)
    have ht := h.coeff_mem_Icc hP hF hx
    exact ⟨t, ⟨fun w => (ht w).1, fun w => (ht w).2⟩, hf t⟩
  · have hconv : Icc (0 : neighbors F v → ℝ) 1 ⊆
        convexHull ℝ (univ.pi fun _ => ({0, 1} : Set ℝ)) := fun t ht =>
      mem_convexHull_pi fun w _ => by
        rw [convexHull_pair, segment_eq_Icc zero_le_one]
        exact ⟨ht.1 w, ht.2 w⟩
    refine (image_mono hconv).trans ?_
    rw [AffineMap.image_convexHull]
    refine convexHull_min ?_ (hP.isPolytope.of_isFace hF).convex
    rintro _ ⟨t, ht, rfl⟩
    have ht' : ∀ w, t w = 0 ∨ t w = 1 := fun w => ht w (mem_univ w)
    refine h.mem_of_mem_affineSpan hP hF ?_ fun j => ?_
    · rw [hf, add_comm]
      refine AffineSubspace.vadd_mem_of_mem_direction (Submodule.sum_mem _ fun w _ =>
        Submodule.smul_mem _ _ ?_) (subset_affineSpan ℝ F h.mem_v)
      exact AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ F ((mem_extremePoints_face hF).1 w.2.1).2)
        (subset_affineSpan ℝ F h.mem_v)
    · rw [hf]
      by_cases hj : ∃ w : neighbors F v, w.1 j ≠ v.1 j
      · obtain ⟨w, hw⟩ := hj
        rw [h.combo_apply hP hF t w hw]
        rcases ht' w with h1 | h1 <;> rw [h1]
        · simpa using hP.apply_eq v.2 j
        · simpa using hP.apply_eq u.2 j
      · push Not at hj
        have h1 : (∑ w, t w • (w.1 - v.1)) j = 0 := by
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun w _ => by
            rw [Pi.smul_apply, Pi.sub_apply, hj w, sub_self, smul_zero]
        rw [Pi.add_apply, h1, add_zero]
        exact hP.apply_eq v.2 j

/-- **Equality in the bound for increasing walks**: let the linear functional `c` have its smallest
value on the 0/1-polytope `P` only at the vertex `v` and its largest value only at the vertex `u`.
All increasing walks from `v` to `u` have length at least `dim P` if and only if `P` is an affine
cube. -/
theorem IsZeroOnePolytope.forall_affineDim_le_length_iff (hP : IsZeroOnePolytope P)
    {c : (ι → ℝ) →ₗ[ℝ] ℝ} {u v : P.extremePoints ℝ} (hv : ∀ x ∈ P, x ≠ v → c v < c x)
    (hu : ∀ x ∈ P, x ≠ u → c x < c u) :
    (∀ p : (graph P).Walk v u, p.IsIncreasing (fun w : P.extremePoints ℝ => c w) →
      affineDim P ≤ p.length) ↔ IsAffineCube P :=
  ⟨fun h => IsExtremal.isAffineCube (c := c) (u := u) (v := v) ⟨u.2.1, v.2.1, hu, hv, h⟩ hP
    (isFace_self P), fun h p _ => h.affineDim_le_length hv hu p⟩

/-- **Equality in the bound for the diameter** (D. Naddef): the diameter of the graph of a nonempty
0/1-polytope is equal to its dimension if and only if the polytope is an affine cube. -/
theorem IsZeroOnePolytope.diam_graph_eq_iff (hP : IsZeroOnePolytope P) (hne : P.Nonempty) :
    (graph P).diam = affineDim P ↔ IsAffineCube P := by
  refine ⟨fun h => ?_, fun h => le_antisymm hP.diam_graph_le h.affineDim_le_diam⟩
  obtain ⟨z, hz, -⟩ := exists_vertex_max hP.isPolytope hne 0
  have : Nonempty (P.extremePoints ℝ) := ⟨⟨z, hz⟩⟩
  obtain ⟨v, u, hvu⟩ := (graph P).exists_dist_eq_diam
  rw [h] at hvu
  -- all points of `P` agree with `u` in the coordinates in which `u` and `v` agree
  have hagree : ∀ x ∈ P, ∀ i, v.1 i = u.1 i → x i = u.1 i := by
    intro x hx i hi
    by_contra hxi
    have hG := hP.isFace_sep (isFace_self P) i (hP.apply_eq u.2 i)
    have h1 := hP.dist_graph_le hG (u := u) (v := v) ⟨u.2.1, rfl⟩ ⟨v.2.1, hi⟩
    rw [hvu] at h1
    exact h1.not_gt (affineDim_lt_of_isFace_ne hP.isPolytope.convex hG ⟨u, u.2.1, rfl⟩
      fun h => hxi (h.ge hx).2)
  let c : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, (u.1 i - v.1 i) • LinearMap.proj i
  have hc : ∀ x y, c x - c y = ∑ i, (u.1 i - v.1 i) * (x i - y i) := fun x y => by
    rw [← map_sub]
    simp [c]
  refine (hP.forall_affineDim_le_length_iff (c := c) (u := u) (v := v) (fun x hx hxv => ?_)
    fun x hx hxu => ?_).1 fun p _ => hvu ▸ SimpleGraph.dist_le p
  · refine sub_pos.1 ?_
    rw [hc]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxv
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have h1 := hP.mem_Icc hx i
      rcases hP.apply_eq u.2 i with h2 | h2 <;> rcases hP.apply_eq v.2 i with h3 | h3 <;>
        rw [h2, h3] <;> linarith
    · have h1 := hP.mem_Icc hx j
      have h4 := hagree x hx j
      have h5 := sub_ne_zero.2 hj
      rcases hP.apply_eq u.2 j with h2 | h2 <;> rcases hP.apply_eq v.2 j with h3 | h3 <;>
        rw [h2, h3] at h4 <;> rw [h3] at h5 <;> rw [h2, h3]
      · exact absurd (by rw [h4 rfl, sub_self]) h5
      · have : x j - 1 < 0 := lt_of_le_of_ne (by linarith) h5
        linarith
      · have : 0 < x j - 0 := lt_of_le_of_ne (by linarith) h5.symm
        linarith
      · exact absurd (by rw [h4 rfl, sub_self]) h5
  · refine sub_pos.1 ?_
    rw [hc]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hxu
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · have h1 := hP.mem_Icc hx i
      rcases hP.apply_eq u.2 i with h2 | h2 <;> rcases hP.apply_eq v.2 i with h3 | h3 <;>
        rw [h2, h3] <;> linarith
    · have h1 := hP.mem_Icc hx j
      have h4 := hagree x hx j
      have h5 := sub_ne_zero.2 (Ne.symm hj)
      rcases hP.apply_eq u.2 j with h2 | h2 <;> rcases hP.apply_eq v.2 j with h3 | h3 <;>
        rw [h2, h3] at h4 <;> rw [h2] at h5 <;> rw [h2, h3]
      · exact absurd (by rw [h4 rfl, sub_self]) h5
      · have : 0 - x j < 0 := lt_of_le_of_ne (by linarith) h5
        linarith
      · have : 0 < 1 - x j := lt_of_le_of_ne (by linarith) h5.symm
        linarith
      · exact absurd (by rw [h4 rfl, sub_self]) h5

end TopComb.Polytopes
