module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import TopComb.DavenportSchinzel.InverseAckermannBound
public import TopComb.LowerEnvelopes.TriangleEnvelopes

/-!
# Chapter 7: Lower envelopes of triangles in space

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.5, pp. 182–186. The number `σ(n)` is
`maxSegmentPieces n`, the largest number of pieces of the lower envelope of `n` segments in the
plane.

The space is `(ℝ × ℝ) × ℝ`, where the last coordinate is the height. The triangles have the corners
`p i 0`, `p i 1`, `p i 2`, and `H` is a finite set of indices. No triangle is vertical, that is, the
projections of its corners to the plane do not lie on a line. The projection of the lower envelope
is described by the function that assigns to a point of the plane the set of the lowest triangles
above it.
-/

public section

open Finset TopComb TopComb.DavenportSchinzel TopComb.LowerEnvelopes
open TopComb.LowerEnvelopes.PolygonFamily

namespace LecturesOnDiscreteGeometry

variable {ι : Type*}

/-- The lowest triangles above the point `x` of the plane (p. 182): the indices `i ∈ H` for which
the lowest point of the union of the triangles on the vertical line through `x` belongs to the
triangle `i`. -/
@[expose]
def lowestTriangles (p : ι → Fin 3 → (ℝ × ℝ) × ℝ) (H : Finset ι) (x : ℝ × ℝ) : Set ι :=
  {i | i ∈ H ∧ ∃ z, (x, z) ∈ convexHull ℝ (Set.range (p i)) ∧
    ∀ j ∈ H, ∀ z', (x, z') ∈ convexHull ℝ (Set.range (p j)) → z ≤ z'}

/-- **The combinatorial complexity of the lower envelope** (p. 182): the number of all vertices,
edges and polygons of its projection to the plane. A point is in the interior of a polygon if the
set of the lowest triangles is constant close to the point, and it is a vertex if this set is not
constant close to the point in any direction. The other points form the edges. The complexity is the
number of the vertices and of the connected components of the two other sets. -/
@[expose]
noncomputable def envelopeComplexity (p : ι → Fin 3 → (ℝ × ℝ) × ℝ) (H : Finset ι) : ℕ :=
  (PlanarDiagram.faces (lowestTriangles p H)).ncard

/-- **The vertices of level `k`** (p. 183): the points `v` in which the planes of the triangles
through `v` have only the point `v` in common, and for which exactly `k` triangles meet the open
vertical ray that goes downwards from `v`. -/
@[expose]
def verticesOfLevel (p : ι → Fin 3 → (ℝ × ℝ) × ℝ) (H : Finset ι) (k : ℕ) : Set ((ℝ × ℝ) × ℝ) :=
  {v | (⋂ i ∈ {i | i ∈ H ∧ v ∈ convexHull ℝ (Set.range (p i))},
      (affineSpan ℝ (Set.range (p i)) : Set ((ℝ × ℝ) × ℝ))) = {v} ∧
    {i | i ∈ H ∧ ∃ z < v.2, (v.1, z) ∈ convexHull ℝ (Set.range (p i))}.ncard = k}

/-- **General position** for Section 7.5 (p. 183): no point belongs to four of the triangles, and a
point in which the planes of the triangles through this point have only one common point is not
above a line that contains the projection of an edge. -/
@[expose]
def TrianglesInGeneralPosition (p : ι → Fin 3 → (ℝ × ℝ) × ℝ) (H : Finset ι) : Prop :=
  (∀ v, {i | i ∈ H ∧ v ∈ convexHull ℝ (Set.range (p i))}.ncard ≤ 3) ∧
  ∀ v, (⋂ i ∈ {i | i ∈ H ∧ v ∈ convexHull ℝ (Set.range (p i))},
      (affineSpan ℝ (Set.range (p i)) : Set ((ℝ × ℝ) × ℝ))) = {v} →
    ∀ i ∈ H, ∀ k l, k ≠ l → v.1 ∉ affineSpan ℝ {(p i k).1, (p i l).1}

variable {p : ι → Fin 3 → (ℝ × ℝ) × ℝ} (hp : ∀ i, AffineIndependent ℝ fun k => (p i k).1)
  {H : Finset ι}

include hp

private theorem lowestTriangles_eq : lowestTriangles p H = (triangleFamily p hp).lowest H :=
  funext fun x => (lowest_triangleFamily_eq p hp H x).symm

private theorem through_eq (v : (ℝ × ℝ) × ℝ) :
    {i | i ∈ H ∧ v ∈ convexHull ℝ (Set.range (p i))} = (triangleFamily p hp).through H v := by
  ext i
  simp only [convexHull_eq_triangleFamily p hp, Set.mem_ofPred_eq, through]
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

private theorem below_eq (v : (ℝ × ℝ) × ℝ) :
    {i | i ∈ H ∧ ∃ z < v.2, (v.1, z) ∈ convexHull ℝ (Set.range (p i))} =
      (triangleFamily p hp).below H v := by
  ext i
  simp only [convexHull_eq_triangleFamily p hp, Set.mem_ofPred_eq, below]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h.2, h.1, rfl⟩⟩
  rintro ⟨z, hz, h1, h2⟩
  exact ⟨h1, h2 ▸ hz⟩

private theorem iInter_eq_iff (v : (ℝ × ℝ) × ℝ) :
    (⋂ i ∈ {i | i ∈ H ∧ v ∈ convexHull ℝ (Set.range (p i))},
      (affineSpan ℝ (Set.range (p i)) : Set ((ℝ × ℝ) × ℝ))) = {v} ↔
    Spread (triangleFamily p hp).slope ((triangleFamily p hp).through H v) := by
  rw [through_eq hp v]
  exact iInter_affineSpan_eq_iff p hp fun i hi => hi.2.2.symm

private theorem offWalls_of_notMem {x : ℝ × ℝ}
    (hx : ∀ i ∈ H, ∀ k l, k ≠ l → x ∉ affineSpan ℝ {(p i k).1, (p i l).1}) :
    (triangleFamily p hp).OffWalls H x := fun i hi e h => by
  obtain ⟨l, m, hlm, h1⟩ := mem_affineSpan_of_wall_eq_zero p hp h
  exact hx i hi l m hlm h1

private theorem verticesOfLevel_eq (hH : TrianglesInGeneralPosition p H) (k : ℕ) :
    verticesOfLevel p H k = (triangleFamily p hp).levelVertices H k := by
  ext v
  simp only [verticesOfLevel, levelVertices, Set.mem_ofPred_eq]
  rw [below_eq hp v]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨offWalls_of_notMem hp (hH.2 v h1), (iInter_eq_iff hp v).1 h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨(iInter_eq_iff hp v).2 h1, h2⟩

private theorem TrianglesInGeneralPosition.mono (hH : TrianglesInGeneralPosition p H)
    {H' : Finset ι} (h : H' ⊆ H) : TrianglesInGeneralPosition p H' := by
  refine ⟨fun v => ?_, fun v hv i hi => ?_⟩
  · have h1 := hH.1 v
    rw [through_eq hp] at h1 ⊢
    have h2 : (triangleFamily p hp).through H' v ⊆ (triangleFamily p hp).through H v :=
      fun i hi => ⟨h hi.1, hi.2⟩
    exact (Set.ncard_le_ncard h2 finite_through).trans h1
  refine hH.2 v ?_ i (h hi)
  rw [iInter_eq_iff hp] at hv ⊢
  exact hv.mono fun i hi => ⟨h hi.1, hi.2⟩

private theorem through_le (hH : TrianglesInGeneralPosition p H) (v : (ℝ × ℝ) × ℝ) :
    ((triangleFamily p hp).through H v).ncard ≤ 3 := through_eq hp v ▸ hH.1 v

/-- **The vertices of the projection** (p. 183). A point `x` that is on no line through the
projection of an edge is a vertex of the projection of the lower envelope if and only if it is the
projection of a vertex of level `0`. The other vertices are the boundary vertices. No condition of
general position is needed. -/
theorem page_183_inner_vertices {x : ℝ × ℝ}
    (hx : ∀ i ∈ H, ∀ k l, k ≠ l → x ∉ affineSpan ℝ {(p i k).1, (p i l).1}) :
    x ∈ PlanarDiagram.vertices (lowestTriangles p H) ↔ ∃ v ∈ verticesOfLevel p H 0, v.1 = x := by
  have hx' := offWalls_of_notMem hp hx
  rw [lowestTriangles_eq hp, mem_vertices_iff hx']
  constructor
  · intro h
    have h1 : x ∈ (triangleFamily p hp).innerVertices H := ⟨hx', h⟩
    rw [← image_fst_levelVertices_zero] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    exact ⟨v, ⟨(iInter_eq_iff hp v).2 hv.2.1, below_eq hp v ▸ hv.2.2⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    rw [below_eq hp v] at h2
    have h3 : v.1 ∈ (triangleFamily p hp).innerVertices H := by
      rw [← image_fst_levelVertices_zero]
      exact ⟨v, ⟨hx', (iInter_eq_iff hp v).1 h1, h2⟩, rfl⟩
    exact h3.2

/-- **The boundary vertices** (p. 183). At most `36 n σ(n)` vertices of the projection of the lower
envelope of `n` triangles lie on projections of edges. No condition of general position is
needed. -/
theorem page_183_boundary_vertices :
    {x | x ∈ PlanarDiagram.vertices (lowestTriangles p H) ∧
      ∃ i ∈ H, ∃ k l, k ≠ l ∧ x ∈ segment ℝ (p i k).1 (p i l).1}.Finite ∧
    {x | x ∈ PlanarDiagram.vertices (lowestTriangles p H) ∧
      ∃ i ∈ H, ∃ k l, k ≠ l ∧ x ∈ segment ℝ (p i k).1 (p i l).1}.ncard ≤
        36 * (#H * maxSegmentPieces #H) := by
  obtain ⟨h1, h2⟩ := ncard_boundaryVertices_le (F := triangleFamily p hp) (S := H)
  have h3 : {x | x ∈ PlanarDiagram.vertices (lowestTriangles p H) ∧
      ∃ i ∈ H, ∃ k l, k ≠ l ∧ x ∈ segment ℝ (p i k).1 (p i l).1} ⊆
        (triangleFamily p hp).boundaryVertices H := by
    rintro x ⟨hx, i, hi, k, l, -, h⟩
    rw [lowestTriangles_eq hp] at hx
    obtain ⟨m, hm⟩ := exists_wall_eq_zero_of_mem_segment p hp h
    exact ⟨hx, i, hi, m, hm⟩
  refine ⟨h1.subset h3, (Set.ncard_le_ncard h3 h1).trans (h2.trans ?_)⟩
  rw [Fintype.card_fin]
  calc #H * 3 * (#H * 3 + 9 * maxSegmentPieces #H)
      ≤ #H * 3 * (maxSegmentPieces #H * 3 + 9 * maxSegmentPieces #H) := by
        gcongr
        exact le_maxSegmentPieces _
    _ = _ := by ring

/-- **The complexity is controlled by the vertices** (p. 182). For `n ≥ 1` triangles in general
position the complexity of the lower envelope is at most `24 f₀(H) + 189 n σ(n)`, where `f₀(H)` is
the number of the vertices of level `0`. -/
theorem page_182_complexity_from_vertices (hH : TrianglesInGeneralPosition p H) (h0 : H.Nonempty) :
    envelopeComplexity p H ≤
      24 * (verticesOfLevel p H 0).ncard + 189 * (#H * maxSegmentPieces #H) := by
  have h1 := (ncard_faces_le (F := triangleFamily p hp) h0).2
  rw [ncard_germs_eq (through_le hp hH), Fintype.card_fin, ← verticesOfLevel_eq hp hH,
    ← lowestTriangles_eq hp] at h1
  have h2 : 7 * (#H * 3) + 39 * maxSegmentPieces #H + 3 ≤ 63 * maxSegmentPieces #H := by
    have := le_maxSegmentPieces #H
    have := h0.card_pos
    omega
  have h3 := Nat.mul_le_mul_left (#H * 3) h2
  rw [envelopeComplexity]
  calc _ ≤ _ := h1
    _ ≤ 8 * (3 * (verticesOfLevel p H 0).ncard) + #H * 3 * (63 * maxSegmentPieces #H) := by omega
    _ = _ := by ring

/-- **Lemma 7.5.2** (p. 184). Let `f_k(H)` be the number of the vertices of level `k` of `n ≥ 1`
triangles in general position, and suppose that `f₀(H ∖ {h}) ≤ M` for every `h ∈ H`, for example
that `M` is the largest number of vertices of level `0` of `n - 1` triangles in general position.
Then `(n - 3) / n · f₀(H) ≤ M - f₁(H) / n`. -/
theorem lemma_7_5_2 [DecidableEq ι] (hH : TrianglesInGeneralPosition p H) (h0 : H.Nonempty) {M : ℕ}
    (hM : ∀ h ∈ H, (verticesOfLevel p (H.erase h) 0).ncard ≤ M) :
    ((#H : ℝ) - 3) / #H * (verticesOfLevel p H 0).ncard ≤
      M - (verticesOfLevel p H 1).ncard / #H := by
  have h1 := card_mul_ncard_levelVertices_zero_add_le (F := triangleFamily p hp) (S := H)
  rw [← verticesOfLevel_eq hp hH, ← verticesOfLevel_eq hp hH] at h1
  have h2 : ∑ h ∈ H, ((triangleFamily p hp).levelVertices (H.erase h) 0).ncard ≤ #H * M := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun h hh => ?_
    rw [← verticesOfLevel_eq hp (hH.mono hp (erase_subset h H))]
    exact hM h hh
  have h3 : (#H : ℝ) * (verticesOfLevel p H 0).ncard + (verticesOfLevel p H 1).ncard ≤
      #H * M + 3 * (verticesOfLevel p H 0).ncard := by exact_mod_cast h1.trans (by omega)
  have hn : (0 : ℝ) < #H := by exact_mod_cast h0.card_pos
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hn]
  linarith

/-- **The vertices of level `0` are charged to the vertices of level `1`** (pp. 184–186). For `n`
triangles in general position one has `f₀(H) ≤ f₁(H) + 96 n σ(n)`. -/
theorem page_184_charging (hH : TrianglesInGeneralPosition p H) :
    (verticesOfLevel p H 0).ncard ≤
      (verticesOfLevel p H 1).ncard + 96 * (#H * maxSegmentPieces #H) := by
  classical
  have h1 := ncard_levelVertices_zero_le (F := triangleFamily p hp) (through_le hp hH)
  rw [← verticesOfLevel_eq hp hH, ← verticesOfLevel_eq hp hH, Fintype.card_fin] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **The recurrence (7.1)** (p. 184). If `f₀(H ∖ {h}) ≤ M` for every `h` in a set `H` of `n ≥ 1`
triangles in general position, then `(n - 2) / n · f₀(H) ≤ M + 96 σ(n)`. -/
theorem page_184_recurrence [DecidableEq ι] (hH : TrianglesInGeneralPosition p H)
    (h0 : H.Nonempty) {M : ℕ} (hM : ∀ h ∈ H, (verticesOfLevel p (H.erase h) 0).ncard ≤ M) :
    ((#H : ℝ) - 2) / #H * (verticesOfLevel p H 0).ncard ≤ M + 96 * maxSegmentPieces #H := by
  have h1 := lemma_7_5_2 hp hH h0 hM
  have h2 : ((verticesOfLevel p H 0).ncard : ℝ) ≤
      (verticesOfLevel p H 1).ncard + 96 * (#H * maxSegmentPieces #H) := by
    exact_mod_cast page_184_charging hp hH
  have hn : (0 : ℝ) < #H := by exact_mod_cast h0.card_pos
  rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ hn] at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hn]
  linarith

/-- **Proposition 7.5.1** (p. 183). The combinatorial complexity of the lower envelope of `n ≥ 2`
triangles in space is at most `14100 n σ(n) ln n`, and at most `987000 n² α(n) ln n`, where `α` is
the inverse Ackermann function. The triangles are in arbitrary position, except that none of them
is vertical. In particular the numbers of the vertices, edges and polygons are finite. -/
theorem proposition_7_5_1 (hn : 2 ≤ #H) :
    (PlanarDiagram.faces (lowestTriangles p H)).Finite ∧
    (envelopeComplexity p H : ℝ) ≤ 14100 * (#H * maxSegmentPieces #H) * Real.log #H ∧
    (envelopeComplexity p H : ℝ) ≤ 987000 * (#H ^ 2 * inverseAckermann #H) * Real.log #H := by
  obtain ⟨h1, h2⟩ := ncard_faces_le_mul_log (F := triangleFamily p hp) (S := H)
    (card_pos.1 (by omega))
  rw [← lowestTriangles_eq hp] at h1 h2
  rw [Fintype.card_fin] at h2
  have h3 : (0.69 : ℝ) ≤ Real.log #H :=
    (by linarith [Real.log_two_gt_d9] : (0.69 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log two_pos (by exact_mod_cast hn))
  have h4 : (envelopeComplexity p H : ℝ) ≤
      14100 * (#H * maxSegmentPieces #H) * Real.log #H := by
    refine h2.trans ?_
    push_cast
    have h5 : (0 : ℝ) ≤ #H * maxSegmentPieces #H := by positivity
    nlinarith [mul_nonneg h5 (sub_nonneg.2 h3)]
  refine ⟨h1, h4, h4.trans ?_⟩
  have h6 : (maxSegmentPieces #H : ℝ) ≤ 70 * #H * inverseAckermann #H := by
    exact_mod_cast (maxSegmentPieces_le_maxLength #H).trans (maxLength_three_le_inverseAckermann _)
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) #H)
  linarith

omit hp

/-! ### Exercise 7.5.2 -/

private theorem mem_segment_iff {a b : ℝ × ℝ} (h : a.1 < b.1) (x y : ℝ) :
    (x, y) ∈ segment ℝ a b ↔ x ∈ Set.Icc a.1 b.1 ∧
      y = (b.2 - a.2) / (b.1 - a.1) * x + (a.2 - (b.2 - a.2) / (b.1 - a.1) * a.1) := by
  rw [← PlaneSegment.toSet_ofPoints a b h]
  rfl

private theorem mem_openSegment_iff {a b : ℝ × ℝ} (h : a.1 < b.1) (x y : ℝ) :
    (x, y) ∈ openSegment ℝ a b ↔ x ∈ Set.Ioo a.1 b.1 ∧
      y = (b.2 - a.2) / (b.1 - a.1) * x + (a.2 - (b.2 - a.2) / (b.1 - a.1) * a.1) := by
  have h' := sub_pos.2 h
  constructor
  · intro hxy
    refine ⟨?_, ((mem_segment_iff h x y).1 (openSegment_subset_segment ℝ a b hxy)).2⟩
    obtain ⟨s, t, hs, ht, hst, hxy⟩ := hxy
    have h1 : s * a.1 + t * b.1 = x := congrArg Prod.fst hxy
    obtain rfl : s = 1 - t := by linarith
    constructor <;> nlinarith
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨(b.1 - x) / (b.1 - a.1), (x - a.1) / (b.1 - a.1), div_pos (by linarith) h',
      div_pos (by linarith) h', by field_simp; ring, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [h3]
      field_simp
      ring

/-- **Exercise 7.5.2** (p. 186). In the arrangement of `n` segments in the plane, none of them
vertical, let a crossing be a point in which two segments without their ends have exactly one common
point. For `k < n` at most `12 (k + 1)² σ(⌊n / (k + 1)⌋)` crossings have at most `k` segments
strictly below them. The segments may overlap. -/
theorem exercise_7_5_2 {n k : ℕ} (hk : k < n) (a b : Fin n → ℝ × ℝ) (h : ∀ i, (a i).1 < (b i).1) :
    {v : ℝ × ℝ | (∃ i j, openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j) = {v}) ∧
      {m | ∃ z < v.2, (v.1, z) ∈ segment ℝ (a m) (b m)}.ncard ≤ k}.ncard ≤
        12 * (k + 1) ^ 2 * maxSegmentPieces (n / (k + 1)) := by
  let F : SegmentFamily (Fin n) :=
    { a := fun i => ((b i).2 - (a i).2) / ((b i).1 - (a i).1)
      b := fun i => (a i).2 - ((b i).2 - (a i).2) / ((b i).1 - (a i).1) * (a i).1
      l := fun i => (a i).1
      r := fun i => (b i).1 }
  have h1 := F.ncard_crossings_le (k := k) (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at h1
  refine (Set.ncard_le_ncard ?_ (F.finite_crossings k)).trans h1
  rintro ⟨x, y⟩ ⟨⟨i, j, hij⟩, hlev⟩
  have hv : (x, y) ∈ openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j) := hij ▸ rfl
  obtain ⟨hi, hi'⟩ := (mem_openSegment_iff (h i) x y).1 hv.1
  obtain ⟨hj, hj'⟩ := (mem_openSegment_iff (h j) x y).1 hv.2
  refine ⟨⟨i, j, fun hs => ?_, hi, hj, hi'.symm, hj'.symm⟩, ?_⟩
  · -- parallel segments with a common inner point overlap
    obtain ⟨x', hx', hx''⟩ := exists_between (lt_min hi.2 hj.2)
    have h2 : (x', F.val i x') ∈ openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j) := by
      refine ⟨(mem_openSegment_iff (h i) _ _).2 ⟨⟨hi.1.trans hx', hx''.trans_le (min_le_left _ _)⟩,
        rfl⟩, (mem_openSegment_iff (h j) _ _).2 ⟨⟨hj.1.trans hx',
        hx''.trans_le (min_le_right _ _)⟩, ?_⟩⟩
      change F.a i * x' + F.b i = F.a j * x' + F.b j
      change y = F.a i * x + F.b i at hi'
      change y = F.a j * x + F.b j at hj'
      rw [hs] at hi' ⊢
      linarith
    rw [hij] at h2
    exact hx'.ne' (congrArg Prod.fst (Set.mem_singleton_iff.1 h2))
  · refine le_trans (le_of_eq (congrArg Set.ncard (Set.ext fun m => ?_))) hlev
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨F.val m x, h3, (mem_segment_iff (h m) _ _).2 ⟨h2, rfl⟩⟩
    · rintro ⟨z, hz, h2⟩
      obtain ⟨h3, h4⟩ := (mem_segment_iff (h m) _ _).1 h2
      exact ⟨h3, h4.symm.trans_lt hz⟩

end LecturesOnDiscreteGeometry
