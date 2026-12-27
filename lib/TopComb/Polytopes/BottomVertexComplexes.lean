module

public import TopComb.Polytopes.BottomVertexTriangulations
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

@[expose] public section

/-!
# The simplicial complex of the bottom-vertex triangulation

The simplices of the bottom-vertex triangulation of a polytope and their faces form a geometric
simplicial complex, if every face of the polytope has only one lowest vertex.

* `TopComb.Polytopes.IsBottomVertexSimplex.convexHull_inter_of_subset`: the intersection property
  for the faces of the simplices.
* `TopComb.Polytopes.bottomVertexComplex`: **the simplicial complex**, and
  `TopComb.Polytopes.space_bottomVertexComplex`: its space is the polytope.
* `TopComb.Polytopes.vertices_bottomVertexComplex`: its vertices are the vertices of the polytope.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  p. 160.
-/

open Set Convex Module

namespace TopComb.Polytopes

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LinearOrder W] {r : E → W} {P : Set E} {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Points in the hull of a part of a finite family are combinations with weights on this part. -/
private theorem exists_weights {ι : Type*} [Fintype ι] {v : ι → E} {s : Set E} (hs : s ⊆ range v)
    {x : E} (hx : x ∈ convexHull ℝ s) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • v i = x ∧ ∀ i, v i ∉ s → a i = 0 := by
  classical
  have h1 : s = range fun i : {i // v i ∈ s} => v i := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := hs hy
      exact ⟨⟨i, hy⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  rw [h1, mem_convexHull_range_iff_exists] at hx
  obtain ⟨a, ha, ha1, hax⟩ := hx
  have hz : ∀ i ∉ range (Subtype.val : {i // v i ∈ s} → ι), v i ∉ s :=
    fun i hi h => hi ⟨⟨i, h⟩, rfl⟩
  refine ⟨fun i => if h : v i ∈ s then a ⟨i, h⟩ else 0, fun i => ?_, ?_, ?_, fun i hi => ?_⟩
  · by_cases h : v i ∈ s
    · simpa [h] using ha _
    · simp [h]
  · rw [← ha1]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · simp [hz i hi]
    · simp [i.2]
  · rw [← hax]
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · simp [hz i hi]
    · simp [i.2]
  · simp [hi]

/-- **The intersection property for the faces of the simplices**: the hulls of `s` and `t` meet in
the hull of `s ∩ t`, if `s` and `t` consist of vertices of simplices. -/
theorem IsBottomVertexSimplex.convexHull_inter_of_subset (hr : HasUniqueBottoms r P)
    (hP : IsPolytope P) {v w : Fin (n + 1) → E} (hv : IsBottomVertexSimplex r n P v)
    (hw : IsBottomVertexSimplex r n P w) {s t : Set E} (hs : s ⊆ range v) (ht : t ⊆ range w) :
    convexHull ℝ s ∩ convexHull ℝ t = convexHull ℝ (s ∩ t) := by
  classical
  refine Subset.antisymm ?_ (subset_inter (convexHull_mono inter_subset_left)
    (convexHull_mono inter_subset_right))
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, ha, ha1, hax, has⟩ := exists_weights hs hx
  obtain ⟨b, hb, hb1, hbx, hbt⟩ := exists_weights ht hx'
  have key := hv.sum_ite_eq hr (isFace_self P) (isFace_self P) hP hw ha hb (ha1.trans hb1.symm)
    (hax.trans hbx.symm)
  have h0 : ∀ i, a i ≠ 0 → v i ∈ s ∩ t := fun i hi => by
    refine ⟨by_contra fun h => hi (has i h), ?_⟩
    have h1 : 0 < ∑ j, if v j = v i then a j else 0 :=
      Finset.sum_pos' (fun j _ => by split_ifs <;> simp [ha j])
        ⟨i, Finset.mem_univ i, by simpa using (ha i).lt_of_ne' hi⟩
    rw [key] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
    by_cases hij : w j = v i
    · rw [← hij]
      by_contra h
      exact hj (by rw [hbt j h, ite_self])
    · exact absurd (ite_eq_right hij) hj
  rw [← hax, ← Finset.sum_filter_of_ne (p := fun i => a i ≠ 0) fun i _ hi h =>
    hi (by rw [h, zero_smul])]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) ?_ fun i hi => ?_
  · rw [Finset.sum_filter_of_ne fun i _ hi => hi, ha1]
  · exact subset_convexHull ℝ _ (h0 i (Finset.mem_filter.1 hi).2)

/-- **The simplicial complex of the bottom-vertex triangulation** of a polytope of dimension `n`:
its faces are the nonempty sets of vertices of the simplices. -/
def bottomVertexComplex (hr : HasUniqueBottoms r P) (hP : IsPolytope P) (n : ℕ) :
    Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ v, IsBottomVertexSimplex r n P v ∧ (s : Set E) ⊆ range v}
  isRelLowerSet_faces := by
    rintro s ⟨hs, v, hv, hsv⟩
    exact ⟨hs, fun t hts ht => ⟨ht, v, hv, (Finset.coe_subset.2 hts).trans hsv⟩⟩
  indep := by
    rintro s ⟨-, v, hv, hsv⟩
    exact hv.affineIndependent.range.mono hsv
  inter_subset_convexHull := by
    rintro s t ⟨-, v, hv, hsv⟩ ⟨-, w, hw, htw⟩
    exact (hv.convexHull_inter_of_subset hr hP hw hsv htw).subset

theorem mem_faces_bottomVertexComplex {hr : HasUniqueBottoms r P} {hP : IsPolytope P}
    {s : Finset E} : s ∈ (bottomVertexComplex hr hP n).faces ↔
      s.Nonempty ∧ ∃ v, IsBottomVertexSimplex r n P v ∧ (s : Set E) ⊆ range v :=
  Iff.rfl

/-- **The bottom-vertex triangulation is a triangulation of the polytope.** -/
theorem space_bottomVertexComplex (hr : HasUniqueBottoms r P) (hP : IsPolytope P)
    (hn : affineDim P = n) : (bottomVertexComplex hr hP n).space = P := by
  classical
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, ⟨-, v, hv, hsv⟩, hx⟩
    refine convexHull_min (hsv.trans ?_) hP.convex hx
    rintro _ ⟨i, rfl⟩
    exact hv.mem_self i
  · intro hx
    obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex r hP hn hx
    exact ⟨Finset.univ.image v, ⟨by simp, v, hv, by simp⟩, by simpa using hxv⟩

/-- **The triangulation has no additional vertices.** -/
theorem vertices_bottomVertexComplex (hr : HasUniqueBottoms r P) (hP : IsPolytope P)
    (hn : affineDim P = n) : (bottomVertexComplex hr hP n).vertices = P.extremePoints ℝ := by
  classical
  ext x
  constructor
  · rintro ⟨-, v, hv, hxv⟩
    obtain ⟨i, rfl⟩ : x ∈ range v := hxv (by simp)
    exact hv.mem i
  · intro hx
    obtain ⟨v, hv, hxv⟩ := exists_isBottomVertexSimplex r hP hn (extremePoints_subset hx)
    refine ⟨by simp, v, hv, ?_⟩
    have h1 : convexHull ℝ (range v) ⊆ P :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv.mem_self i) hP.convex
    have h2 := extremePoints_convexHull_subset
      (inter_extremePoints_subset_extremePoints_of_subset h1 ⟨hxv, hx⟩)
    simpa using h2

end TopComb.Polytopes
