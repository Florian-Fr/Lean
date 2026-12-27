module

public import TopComb.DavenportSchinzel.DeletionBound
public import TopComb.LowerEnvelopes.SegmentVertices
public import TopComb.LowerEnvelopes.Vertices

/-!
# Chapter 7: Lower envelopes of segments and curves

J. Matoušek, *Lectures on Discrete Geometry*, Section 7.1, pp. 165–168, and Section 7.6, p. 187.
The number `σ(n)` is `maxSegmentPieces n`, and `λ_s(n)` is `maxLength s n`.

The pieces of a lower envelope are described by witness points. A sequence of indices belongs to the
envelope if adjacent indices are different and there are points `x_1 < … < x_ℓ` such that above
`x_k` the curve or segment with the `k`-th index is the only lowest one.
-/

public section

open Set Filter Topology TopComb TopComb.DavenportSchinzel TopComb.LowerEnvelopes

namespace LecturesOnDiscreteGeometry

private theorem mem_segment_iff (p q : ℝ × ℝ) (h : p.1 < q.1) (x y : ℝ) :
    (x, y) ∈ segment ℝ p q ↔
      x ∈ (PlaneSegment.ofPoints p q h).dom ∧ y = (PlaneSegment.ofPoints p q h).eval x := by
  rw [← PlaneSegment.toSet_ofPoints p q h]
  rfl

private theorem isSegmentEnvelopeWord_iff {ι : Type*} {p q : ι → ℝ × ℝ}
    (h : ∀ i, (p i).1 < (q i).1) (w : List ι) :
    IsSegmentEnvelopeWord (fun i => PlaneSegment.ofPoints (p i) (q i) (h i)) w ↔
      w.IsChain (· ≠ ·) ∧ ∃ x : Fin w.length → ℝ, StrictMono x ∧
        ∀ k, ∃ y, (x k, y) ∈ segment ℝ (p (w.get k)) (q (w.get k)) ∧
          ∀ j, j ≠ w.get k → ∀ z, (x k, z) ∈ segment ℝ (p j) (q j) → y < z := by
  refine isEnvelopeWord_iff.trans (and_congr_right fun _ => exists_congr fun x =>
    and_congr_right fun _ => forall_congr' fun k => ?_)
  simp only [mem_segment_iff _ _ (h _)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, rfl⟩, fun j hj z hz => hz.2 ▸ h2 j hj hz.1⟩
  · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
    exact ⟨h1, fun j hj hx => h2 j hj _ ⟨hx, rfl⟩⟩

private theorem ofPoints_ends (S : PlaneSegment) :
    PlaneSegment.ofPoints (S.left, S.eval S.left) (S.right, S.eval S.right) S.left_lt_right =
      S := by
  have h := (sub_pos.2 S.left_lt_right).ne'
  ext
  · rfl
  · rfl
  · simp only [PlaneSegment.ofPoints, PlaneSegment.eval]
    field_simp
    ring
  · simp only [PlaneSegment.ofPoints, PlaneSegment.eval]
    field_simp
    ring

/-- **The lower envelope of segments** (p. 166). The number `σ(n)` is the largest number of pieces
of the lower envelope of `n` segments in the plane that are not vertical: it is the largest length
of a sequence of indices of the segments `[p_i, q_i]` such that adjacent indices are different and
there are points `x_1 < … < x_ℓ` for which the segment with the `k`-th index is the only lowest
one above `x_k`. -/
theorem page_166_lower_envelope (n : ℕ) :
    IsGreatest {ℓ | ∃ p q : Fin n → ℝ × ℝ, (∀ i, (p i).1 < (q i).1) ∧ ∃ w : List (Fin n),
      (w.IsChain (· ≠ ·) ∧ ∃ x : Fin w.length → ℝ, StrictMono x ∧
        ∀ k, ∃ y, (x k, y) ∈ segment ℝ (p (w.get k)) (q (w.get k)) ∧
          ∀ j, j ≠ w.get k → ∀ z, (x k, z) ∈ segment ℝ (p j) (q j) → y < z) ∧ w.length = ℓ}
      (maxSegmentPieces n) := by
  constructor
  · obtain ⟨S, w, hw, h⟩ := exists_length_eq_maxSegmentPieces n
    refine ⟨fun i => ((S i).left, (S i).eval (S i).left),
      fun i => ((S i).right, (S i).eval (S i).right), fun i => (S i).left_lt_right, w,
      (isSegmentEnvelopeWord_iff (p := fun i => ((S i).left, (S i).eval (S i).left))
        (q := fun i => ((S i).right, (S i).eval (S i).right))
        (fun i => (S i).left_lt_right) w).1 ?_, h⟩
    simpa only [ofPoints_ends] using hw
  · rintro _ ⟨p, q, h, w, hw, rfl⟩
    exact ((isSegmentEnvelopeWord_iff h w).2 hw).length_le_maxSegmentPieces (by simp)

/-- **Vertices and pieces** (p. 165). For `n` segments that are not vertical and of which any two
have at most one common point, the number of the points of the lower envelope that belong to at
least two of the segments is at most `3 σ(n)`. -/
theorem page_165_vertices (n : ℕ) (p q : Fin n → ℝ × ℝ) (h : ∀ i, (p i).1 < (q i).1)
    (hpq : ∀ i j, i ≠ j → (segment ℝ (p i) (q i) ∩ segment ℝ (p j) (q j)).Subsingleton) :
    {v : ℝ × ℝ | ∃ i j, i ≠ j ∧ v ∈ segment ℝ (p i) (q i) ∧ v ∈ segment ℝ (p j) (q j) ∧
      ∀ k z, (v.1, z) ∈ segment ℝ (p k) (q k) → v.2 ≤ z}.ncard ≤ 3 * maxSegmentPieces n := by
  set S : Fin n → PlaneSegment := fun i => .ofPoints (p i) (q i) (h i)
  have hS : ∀ i j, i ≠ j →
      {x ∈ (S i).dom ∩ (S j).dom | (S i).eval x = (S j).eval x}.Subsingleton := by
    rintro i j hij x ⟨⟨h1, h2⟩, h3⟩ y ⟨⟨h4, h5⟩, h6⟩
    exact congrArg Prod.fst (@hpq i j hij
      (x, (S i).eval x) ⟨(mem_segment_iff _ _ (h i) _ _).2 ⟨h1, rfl⟩,
        (mem_segment_iff _ _ (h j) _ _).2 ⟨h2, h3⟩⟩
      (y, (S i).eval y) ⟨(mem_segment_iff _ _ (h i) _ _).2 ⟨h4, rfl⟩,
        (mem_segment_iff _ _ (h j) _ _).2 ⟨h5, h6⟩⟩)
  refine (Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_ (finite_segmentVertices hS)).trans
    (by simpa using ncard_segmentVertices_le hS)
  · rintro ⟨x, y⟩ ⟨i, j, hij, h1, h2, h3⟩
    obtain ⟨h4, rfl⟩ := (mem_segment_iff _ _ (h i) _ _).1 h1
    obtain ⟨h5, h6⟩ := (mem_segment_iff _ _ (h j) _ _).1 h2
    exact ⟨i, j, hij, h4, h5, h6, fun k hk =>
      h3 k _ ((mem_segment_iff _ _ (h k) _ _).2 ⟨hk, rfl⟩)⟩
  · rintro ⟨x, y⟩ ⟨i, -, -, h1, -, h3⟩ ⟨x', y'⟩ ⟨i', -, -, h1', -, h3'⟩ hxx
    obtain rfl : x = x' := hxx
    exact Prod.ext rfl (le_antisymm (h3 i' y' h1') (h3' i y h1))

/-- **Lower envelopes of curves give Davenport–Schinzel sequences** (p. 166). Let `f_1, …, f_n` be
continuous functions on the line such that the graphs of any two of them have at most `s` common
points. Then the sequence of the indices along the lower envelope is a Davenport–Schinzel sequence
of order `s`. -/
theorem page_166_curves {n s : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ i, Continuous (f i))
    (h : ∀ i j, i ≠ j → {x | f i x = f j x}.encard ≤ s) (w : List (Fin n))
    (hw : w.IsChain (· ≠ ·)) (x : Fin w.length → ℝ) (hx : StrictMono x)
    (hlow : ∀ k j, j ≠ w.get k → f (w.get k) (x k) < f j (x k)) : IsDavenportSchinzel s w :=
  IsEnvelopeWord.isDavenportSchinzel ⟨hw, x, hx, fun k => ⟨mem_univ _, fun j hj _ =>
    hlow k j hj⟩⟩ hf h

/-- **Partially defined functions** (p. 167). If the functions `f_1, …, f_n` are defined and
continuous on intervals and the graphs of any two of them have at most `s` common points, then the
sequence of the indices along the lower envelope is a Davenport–Schinzel sequence of order
`s + 2`. -/
theorem page_167_partial_functions {n s : ℕ} (I : Fin n → Set ℝ) (hI : ∀ i, (I i).OrdConnected)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) (I i))
    (h : ∀ i j, i ≠ j → {x ∈ I i ∩ I j | f i x = f j x}.encard ≤ s) (w : List (Fin n))
    (hw : w.IsChain (· ≠ ·)) (x : Fin w.length → ℝ) (hx : StrictMono x)
    (hlow : ∀ k, x k ∈ I (w.get k) ∧
      ∀ j, j ≠ w.get k → x k ∈ I j → f (w.get k) (x k) < f j (x k)) :
    IsDavenportSchinzel (s + 2) w :=
  IsEnvelopeWord.isDavenportSchinzel_add_two ⟨hw, x, hx, hlow⟩ hI hf h

/-- **Lower envelopes of segments give Davenport–Schinzel sequences of order `3`** (p. 167). For
segments `[p_i, q_i]` in the plane that are not vertical, the sequence of the indices along the
lower envelope contains no `a b a b a`. The segments may overlap. -/
theorem page_167_segments {n : ℕ} (p q : Fin n → ℝ × ℝ) (h : ∀ i, (p i).1 < (q i).1)
    (w : List (Fin n)) (hw : w.IsChain (· ≠ ·)) (x : Fin w.length → ℝ) (hx : StrictMono x)
    (hlow : ∀ k, ∃ y, (x k, y) ∈ segment ℝ (p (w.get k)) (q (w.get k)) ∧
      ∀ j, j ≠ w.get k → ∀ z, (x k, z) ∈ segment ℝ (p j) (q j) → y < z) :
    IsDavenportSchinzel 3 w :=
  ((isSegmentEnvelopeWord_iff h w).2 ⟨hw, x, hx, hlow⟩).isDavenportSchinzel

/-- **Proposition 7.1.1** (p. 167): `σ(n) ≤ λ_3(n) ≤ 2 n ln n + 3 n`. -/
theorem proposition_7_1_1 (n : ℕ) : maxSegmentPieces n ≤ maxLength 3 n ∧
    (maxLength 3 n : ℝ) ≤ 2 * n * Real.log n + 3 * n :=
  ⟨maxSegmentPieces_le_maxLength n, maxLength_three_le_log n⟩

/-- **Proposition 7.6.1** (p. 187). For all `s` and `ε > 0` there is a constant `C` such that the
following holds. If `f_1, …, f_n` are continuous functions on the line and the graphs of any two of
them have at most `s` common points, then the lower envelope has at most `C n^(1 + ε)` vertices,
that is, points that belong to at least two of the graphs. The curves need not cross at the common
points, and more than two curves may have a common point. -/
theorem proposition_7_6_1 (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ (n : ℕ) (f : Fin n → ℝ → ℝ),
    (∀ i, Continuous (f i)) → (∀ i j, i ≠ j → {x | f i x = f j x}.encard ≤ s) →
      ({x | ∃ i j, i ≠ j ∧ f i x = f j x ∧ ∀ k, f i x ≤ f k x}.ncard : ℝ) ≤
        C * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨C, -, h⟩ := exists_ncard_envelopeVertices_le_rpow s hε
  exact ⟨C, h⟩

/-- **The bound by Davenport–Schinzel sequences for 7.6.1** (p. 187). For `n ≥ 1` continuous
functions on the line of which any two have at most `s` common points, the lower envelope has at
most `λ_{2s}(n)` vertices. If the curves cross at the common points, then the number of vertices is
at most `λ_s(n) - 1`. -/
theorem page_187_davenport_schinzel {n s : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (h : ∀ i j, i ≠ j → {x | f i x = f j x}.encard ≤ s) :
    {x | ∃ i j, i ≠ j ∧ f i x = f j x ∧ ∀ k, f i x ≤ f k x}.ncard ≤ maxLength (2 * s) n ∧
    ((∀ i j x, i ≠ j → f i x = f j x → ∃ᶠ y in 𝓝 x, f i y < f j y) →
      {x | ∃ i j, i ≠ j ∧ f i x = f j x ∧ ∀ k, f i x ≤ f k x}.ncard + 1 ≤ maxLength s n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 := ncard_envelopeVertices_le_maxLength hf h
  have h2 := ncard_envelopeVertices_add_one_le hf h
  rw [Fintype.card_fin] at h1 h2
  exact ⟨h1, h2⟩

end LecturesOnDiscreteGeometry
