module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TopComb.Arrangement.PlaneSegments.CellEdges
public import TopComb.Arrangement.PlaneSegments.FaceNumbers
public import TopComb.DavenportSchinzel.InverseAckermannBound

@[expose] public section

/-!
# Arrangements of segments in the plane

Let `E` be a real normed space of dimension `2`, and let `a i`, `b i`, `i : ι`, be the ends of `n`
segments in `E`. The segments are arbitrary: they may overlap, have common ends, and consist of one
point. The faces of the arrangement are the connected components of the classes of points that lie
in the same segments (`TopComb.SetArrangement`); the cells are the components of the complement of
the segments.

## Main results

* `TopComb.SegmentArrangement.ncard_faces_le`: there are at most `4 n ^ 2 + 3 n + 1` faces.
* `TopComb.SegmentArrangement.ncard_boundaryFaces_le_maxLength`: at most `3 λ₃(4 n) + 38 n` vertices
  and edges are on the boundary of a cell, where `λ₃` is the maximal length of a Davenport–Schinzel
  sequence of order `3`.
* `TopComb.SegmentArrangement.ncard_boundaryFaces_le`: **the complexity of a cell of `n` segments is
  at most `2558 n α(n)`**, with the inverse Ackermann function `α`.
* `TopComb.SegmentArrangement.ncard_boundaryEdges_le`: a cell with `v` vertices on the boundary has
  at most `3 (v + 2 n)` edges on the boundary.

The bound for a cell is a theorem of R. Pollack, M. Sharir and S. Sifrony. The proof here finds the
Davenport–Schinzel sequence from the cyclic order of the directions in which a point of the cell
sees the sides on the boundary after a deformation of the cell, so that a boundary with several
components needs no separate treatment.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 6.2 and 7.2.
-/

noncomputable section

open Set Complex Module

namespace TopComb

/-- `α(4 n) ≤ α(n) + 2` for the inverse Ackermann function. -/
theorem inverseAckermann_four_mul_le (n : ℕ) :
    inverseAckermann (4 * n) ≤ inverseAckermann n + 2 := by
  rw [inverseAckermann_le_iff (by omega)]
  set k := inverseAckermann n
  have h1 : n ≤ ackermannHierarchy k k := le_ackermannDiagonal_inverseAckermann n
  have h2 := two_mul_ackermannHierarchy_le_succ (k := k + 2) (by omega) k
  have h3 : 2 * ackermannHierarchy (k + 2) (k + 1) ≤ ackermannHierarchy (k + 2) (k + 2) :=
    two_mul_ackermannHierarchy_le_succ (by omega) (k + 1)
  have h4 := ackermannHierarchy_mono_left k (show k ≤ k + 2 by omega)
  simp only at h4
  change 4 * n ≤ ackermannHierarchy (k + 2) (k + 2)
  omega

namespace GraphSegment

/-- Two points that are equal or have different real parts are the ends of a segment that is a
graph. -/
theorem exists_toSet_eq_segment {p q : ℂ} (h : p = q ∨ p.re ≠ q.re) :
    ∃ T : GraphSegment, T.toSet = segment ℝ p q := by
  have key {p q : ℂ} (h : p = q ∨ p.re < q.re) : ∃ T : GraphSegment, T.toSet = segment ℝ p q := by
    set m := (q.im - p.im) / (q.re - p.re) with hm
    have hle : p.re ≤ q.re := h.elim (fun h => by rw [h]) le_of_lt
    let T : GraphSegment := ⟨p.re, q.re, m, p.im - m * p.re, hle⟩
    have hp : p ∈ T.toSet := ⟨le_rfl, hle, by simp [T, eval]⟩
    have hq : q ∈ T.toSet := by
      refine ⟨hle, le_rfl, ?_⟩
      rcases h with rfl | h
      · simp [T, eval]
      · have h1 : m * (q.re - p.re) = q.im - p.im := div_mul_cancel₀ _ (sub_pos.2 h).ne'
        simp only [T, eval]
        linarith
    refine ⟨T, Subset.antisymm (fun z hz => ?_) ((convex_toSet T).segment_subset hp hq)⟩
    exact mem_segment_of_re_mem_uIcc (S := fun _ : Unit => T) (i := ()) hp hq hz
      (mem_uIcc.2 (Or.inl ⟨hz.1, hz.2.1⟩))
  rcases h with h | h
  · exact key (Or.inl h)
  · rcases h.lt_or_gt with h | h
    · exact key (Or.inr h)
    · rw [segment_symm]
      exact key (Or.inr h)

end GraphSegment

namespace SegmentArrangement

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ι → E} {C F : Set E} {x : E}

/-- The segments with the ends `a i` and `b i`. -/
abbrev segments (a b : ι → E) (i : ι) : Set E := segment ℝ (a i) (b i)

theorem isCompact_segment (p q : E) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem isClosed_segments (a b : ι → E) (i : ι) : IsClosed (segments a b i) :=
  (isCompact_segment _ _).isClosed

/-- **Coordinates in which no segment is vertical.** -/
theorem exists_homeomorph [Finite ι] (hE : finrank ℝ E = 2) (a b : ι → E) :
    ∃ (h : E ≃ₜ ℂ) (S : ι → GraphSegment),
      (fun i => h '' segments a b i) = GraphSegment.sets S := by
  have _ : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let ψ : E ≃ₗ[ℝ] ℂ := LinearEquiv.ofFinrankEq _ _ (by rw [hE, Complex.finrank_real_complex])
  obtain ⟨t, ht⟩ := (finite_range fun i => (ψ (b i - a i)).re / (ψ (b i - a i)).im).exists_notMem
  have hu : (1 + (t : ℂ) * I) ≠ 0 := fun h => by simpa using congrArg re h
  let e : E ≃ₗ[ℝ] ℂ := ψ.trans ((LinearEquiv.smulOfNeZero ℂ ℂ _ hu).restrictScalars ℝ)
  have he (v : E) : (e v).re = (ψ v).re - t * (ψ v).im := by
    simp [e]
  have hseg (i : ι) : ∃ T : GraphSegment, T.toSet = segment ℝ (e (a i)) (e (b i)) := by
    refine GraphSegment.exists_toSet_eq_segment ?_
    by_contra! h
    have h1 : (e (b i - a i)).re = 0 := by rw [map_sub, sub_re, h.2, sub_self]
    rw [he] at h1
    have h2 : (ψ (b i - a i)).im ≠ 0 := by
      intro h3
      rw [h3, mul_zero, sub_zero] at h1
      have h4 : ψ (b i - a i) = 0 := Complex.ext h1 h3
      rw [map_eq_zero_iff ψ ψ.injective, sub_eq_zero] at h4
      exact h.1 (by rw [h4])
    exact ht ⟨i, by rw [div_eq_iff h2]; linarith⟩
  choose S hS using hseg
  refine ⟨e.toContinuousLinearEquiv.toHomeomorph, S, funext fun i => ?_⟩
  rw [GraphSegment.sets, hS]
  exact image_segment ℝ e.toLinearMap.toAffineMap (a i) (b i)

/-- **The number of faces** of an arrangement of `n` segments in the plane, of all dimensions
together, is at most `4 n ^ 2 + 3 n + 1`. -/
theorem ncard_faces_le [Fintype ι] (hE : finrank ℝ E = 2) (a b : ι → E) :
    (SetArrangement.faces (segments a b)).Finite ∧
      (SetArrangement.faces (segments a b)).ncard ≤
        4 * Fintype.card ι ^ 2 + 3 * Fintype.card ι + 1 := by
  obtain ⟨h, S, hS⟩ := exists_homeomorph hE a b
  have h1 := GraphSegment.ncard_faces_le S
  rw [← hS, SetArrangement.faces_image, ncard_image_of_injective _ h.injective.image_injective,
    finite_image_iff h.injective.image_injective.injOn] at h1
  exact h1

/-- **The number of cells** of an arrangement of `n` segments in the plane is at most
`C(n, 2) + n + 1`. -/
theorem ncard_cells_le [Fintype ι] (hE : finrank ℝ E = 2) (a b : ι → E) :
    (SetArrangement.cells (segments a b)).ncard ≤
      (Fintype.card ι).choose 2 + Fintype.card ι + 1 := by
  obtain ⟨h, S, hS⟩ := exists_homeomorph hE a b
  have h1 := (GraphSegment.ncard_cells_le S).2
  rwa [← hS, SetArrangement.cells_image,
    ncard_image_of_injective _ h.injective.image_injective] at h1

/-- A face that contains a point of the closure of a cell is contained in the closure. -/
theorem subset_closure_of_mem [Finite ι] (hE : finrank ℝ E = 2)
    (hC : C ∈ SetArrangement.cells (segments a b)) (hF : F ∈ SetArrangement.faces (segments a b))
    (hx : x ∈ F) (hxC : x ∈ closure C) : F ⊆ closure C := by
  have _ : LocallyConnectedSpace E := inferInstance
  by_cases hxS : x ∈ ⋃ i, segments a b i
  · obtain ⟨h, S, hS⟩ := exists_homeomorph hE a b
    have hC' : GraphSegment.IsCell S (h '' C) := by
      rw [GraphSegment.isCell_iff_mem_cells, ← hS, SetArrangement.cells_image]
      exact mem_image_of_mem _ hC
    have hF' : h '' F ∈ SetArrangement.faces (GraphSegment.sets S) := by
      rw [← hS, SetArrangement.faces_image]
      exact mem_image_of_mem _ hF
    have h1 := GraphSegment.subset_closure_of_mem hC' hF' (mem_image_of_mem h hx) (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxS
      exact GraphSegment.mem_carrier.2 ⟨i, (congrFun hS i).le (mem_image_of_mem h hi)⟩) (by
      rw [← h.image_closure]
      exact mem_image_of_mem h hxC)
    rwa [← h.image_closure, image_subset_image_iff h.injective] at h1
  · have hF' : F ∈ SetArrangement.cells (segments a b) :=
      SetArrangement.eq_face_of_mem hF hx ▸ SetArrangement.face_mem_cells hxS
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hxC F
      (SetArrangement.isOpen_of_mem_cells (isClosed_segments a b) hF') hx
    exact SetArrangement.eq_of_mem_of_mem hF hC.1 hy hy' ▸ subset_closure

/-- **The complexity of a cell** of `n` segments in the plane is at most `3 λ₃(4 n) + 38 n`. -/
theorem ncard_boundaryFaces_le_maxLength [Fintype ι] (hE : finrank ℝ E = 2)
    (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryFaces (segments a b) C).ncard ≤
      3 * DavenportSchinzel.maxLength 3 (4 * Fintype.card ι) + 38 * Fintype.card ι := by
  obtain ⟨h, S, hS⟩ := exists_homeomorph hE a b
  have hC' : GraphSegment.IsCell S (h '' C) := by
    rw [GraphSegment.isCell_iff_mem_cells, ← hS, SetArrangement.cells_image]
    exact mem_image_of_mem _ hC
  have h1 := (GraphSegment.ncard_boundaryFaces_le hC').2
  rwa [← hS, SetArrangement.boundaryFaces_image,
    ncard_image_of_injective _ h.injective.image_injective] at h1

/-- **The complexity of a cell of `n` segments in the plane is `O(n α(n))`** (Pollack, Sharir and
Sifrony): at most `2558 n α(n)` vertices and edges of the arrangement are on its boundary. -/
theorem ncard_boundaryFaces_le [Fintype ι] (hE : finrank ℝ E = 2)
    (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryFaces (segments a b) C).ncard ≤
      2558 * Fintype.card ι * inverseAckermann (Fintype.card ι) := by
  refine (ncard_boundaryFaces_le_maxLength hE hC).trans ?_
  set n := Fintype.card ι
  have h1 := DavenportSchinzel.maxLength_three_le_inverseAckermann (4 * n)
  have h2 := inverseAckermann_four_mul_le n
  have h3 := one_le_inverseAckermann n
  have h4 : inverseAckermann (4 * n) ≤ 3 * inverseAckermann n := by omega
  have h5 : 70 * (4 * n) * inverseAckermann (4 * n) ≤ 70 * (4 * n) * (3 * inverseAckermann n) :=
    Nat.mul_le_mul_left _ h4
  have h6 : n * 1 ≤ n * inverseAckermann n := Nat.mul_le_mul_left _ h3
  have h7 : 70 * (4 * n) * (3 * inverseAckermann n) = 840 * (n * inverseAckermann n) := by ring
  have h8 : 2558 * n * inverseAckermann n = 2558 * (n * inverseAckermann n) := by ring
  omega

/-- **Edges and vertices on the boundary of a cell**: if `v` vertices are on the boundary of a cell
of `n` segments in the plane, then at most `3 (v + 2 n)` edges are on the boundary. -/
theorem ncard_boundaryEdges_le [Fintype ι] (hE : finrank ℝ E = 2)
    (hC : C ∈ SetArrangement.cells (segments a b)) :
    (SetArrangement.boundaryEdges (segments a b) C).ncard ≤
      3 * ((SetArrangement.boundaryVertices (segments a b) C).ncard + 2 * Fintype.card ι) := by
  obtain ⟨h, S, hS⟩ := exists_homeomorph hE a b
  have hC' : GraphSegment.IsCell S (h '' C) := by
    rw [GraphSegment.isCell_iff_mem_cells, ← hS, SetArrangement.cells_image]
    exact mem_image_of_mem _ hC
  have h1 := GraphSegment.ncard_boundaryEdges_le hC'
  rwa [← hS, SetArrangement.boundaryEdges_image, SetArrangement.boundaryVertices_image,
    ncard_image_of_injective _ h.injective.image_injective,
    ncard_image_of_injective _ h.injective.image_injective] at h1

end SegmentArrangement

end TopComb
