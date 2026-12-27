module

public import TopComb.DavenportSchinzel.SuperlinearLength
public import TopComb.LowerEnvelopes.FanSegmentComposition
public import TopComb.LowerEnvelopes.FanSegmentSeparation

/-!
# Lower envelopes of segments with a superlinear number of pieces

The fan words `fanWord k m` are realized by segments in the plane: `f_k(m)` fans of `m` segments,
where the slopes in each fan increase at least by an arbitrary given factor. Hence the word is read
along the lower envelope of `m f_k(m)` segments. It follows that the largest number `σ(n)` of
pieces of the lower envelope of `n` segments satisfies `σ(n) ≥ n α(n) / 2 - 2 n`, where `α` is the
inverse Ackermann function, and that `σ(n) / n` tends to infinity.

## Main results

* `TopComb.LowerEnvelopes.isRealizable_fanWord`: the words `fanWord k m` are realized by segments.
* `TopComb.LowerEnvelopes.exists_isSegmentEnvelopeWord_fanWord`: the segments and the word along
  their lower envelope.
* `TopComb.LowerEnvelopes.mul_inverseAckermann_le_maxSegmentPieces`: `n α(n) ≤ 2 σ(n) + 4 n`.
* `TopComb.LowerEnvelopes.tendsto_maxSegmentPieces_div`: `σ(n) / n` tends to infinity.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Sections 7.2 and 7.3.
-/

@[expose] public section

open List Filter TopComb.DavenportSchinzel TopComb.DavenportSchinzel.FanToken

namespace TopComb.LowerEnvelopes

/-- **The words `fanWord k m` are realized by segments**, with an arbitrary factor for the slopes in
the fans. This is the construction for Theorem 7.2.1 of J. Matoušek, *Lectures on Discrete
Geometry*. -/
theorem isRealizable_fanWord (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsRealizable (fanCount k m) m (fanWord k m) :=
  fanWord_induction (P := IsRealizable) (fun m _ => isRealizable_singleFan m)
    (fun _ _ _ hW h => h.separate hW)
    (fun _ _ _ _ _ _ hM hm hV hW h1 h2 => .compose hM hm hV hW h1 h2) k m hm

/-- **The lower envelope of fans of segments.** There are `f_k(m)` fans of `m` segments with the
following properties. The segments of a fan have the same left end, and all segments of other fans
that are defined there are above it. The slopes are positive, and they increase in each fan at least
by the factor `r`. The word `fanWord k m` is read along the lower envelope. -/
theorem exists_isSegmentEnvelopeWord_fanWord (k : ℕ) {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    ∃ S : Fin (fanCount k m) × Fin m → PlaneSegment,
      (∀ F i j, (S (F, i)).left = (S (F, j)).left ∧
        (S (F, i)).eval (S (F, i)).left = (S (F, j)).eval (S (F, j)).left) ∧
      (∀ x y, x.1 ≠ y.1 → (S x).left ∈ (S y).dom →
        (S x).eval (S x).left < (S y).eval (S x).left) ∧
      (∀ x, 0 < (S x).slope) ∧
      (∀ F i j, i < j → r * (S (F, i)).slope ≤ (S (F, j)).slope) ∧
      ∃ w : List (Fin (fanCount k m) × Fin m), IsSegmentEnvelopeWord S w ∧
        w.map (fun x => ((x.1 : ℕ), (x.2 : ℕ))) = (fanWord k m).map read := by
  obtain ⟨S, L, h1, h2⟩ := isRealizable_fanWord k hm (max r 2)
  have hL := isFanWord_fanWord k hm
  rw [← h1] at hL ⊢
  obtain ⟨w, h3, h4⟩ := h2.exists_isSegmentEnvelopeWord (lt_max_of_lt_right one_lt_two) hL hm
  -- the left ends
  have h5 : ∀ F < fanCount k m, ∃ y, IsFanWitness (fanCount k m) m S (start F)
      (S (F, 0)).left y := fun F hF => by
    obtain ⟨x, hx⟩ := IsFanRealization.exists_start hL hF
    rw [h2.left_eq _ hx F 0 hm rfl]
    exact h2.exists_isFanWitness _ hx
  refine ⟨_, fun F i j => ?_, fun x y hxy hx => ?_, fun x => h2.slope_pos _ x.1.2 x.2.2,
    fun F i j hij => ?_, w, h4, h3⟩
  · have h6 : ∀ i < m, (S (F, i)).left = (S (F, 0)).left := fun i hi =>
      h2.left_eq_left hL F.2 hi
    obtain ⟨y, hy⟩ := h5 F F.2
    refine ⟨(h6 i i.2).trans (h6 j j.2).symm, ?_⟩
    simp only [FanSegment.eval_toPlaneSegment]
    simp only [FanSegment.toPlaneSegment, h6 i i.2, h6 j j.2]
    exact (((hy (F, i) F.2 i.2).1 rfl).2.2).trans ((hy (F, j) F.2 j.2).1 rfl).2.2.symm
  · have h6 : (S (x.1, x.2)).left = (S (x.1, 0)).left := h2.left_eq_left hL x.1.2 x.2.2
    obtain ⟨z, hz⟩ := h5 x.1 x.1.2
    simp only [FanSegment.eval_toPlaneSegment]
    simp only [PlaneSegment.mem_dom, FanSegment.toPlaneSegment, h6] at hx ⊢
    rw [((hz (x.1, x.2) x.1.2 x.2.2).1 rfl).2.2]
    exact (hz (y.1, y.2) y.1.2 y.2.2).2 (fun h => hxy (Fin.ext h.symm)) hx.1 hx.2
  · exact (mul_le_mul_of_nonneg_right (le_max_left r 2) (h2.slope_pos _ F.2 i.2).le).trans
      (h2.mul_slope_le F i j F.2 hij j.2)

/-- `e_k(m) ≤ σ(m f_k(m))`. -/
theorem length_fanWord_le_maxSegmentPieces (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (fanWord k m).length ≤ maxSegmentPieces (fanCount k m * m) := by
  obtain ⟨S, -, -, -, -, w, h, hw⟩ := exists_isSegmentEnvelopeWord_fanWord k hm 1
  have h1 := congrArg length hw
  simp only [length_map] at h1
  rw [← h1]
  exact h.length_le_maxSegmentPieces (by simp)

/-- **The lower bound for the number of pieces of the lower envelope of segments**:
`σ(n) ≥ n α(n) / 2 - 2 n`. See Theorem 7.2.1 and Section 7.3 of J. Matoušek, *Lectures on Discrete
Geometry*. -/
theorem mul_inverseAckermann_le_maxSegmentPieces (n : ℕ) :
    n * inverseAckermann n ≤ 2 * maxSegmentPieces n + 4 * n :=
  mul_inverseAckermann_le_of_superadditive maxSegmentPieces_add_le le_maxSegmentPieces
    (fun k => by simpa using length_fanWord_le_maxSegmentPieces k (le_refl 1)) n

/-- `σ(n) ≥ n α(n) / 6`. -/
theorem mul_inverseAckermann_le_six_mul_maxSegmentPieces (n : ℕ) :
    n * inverseAckermann n ≤ 6 * maxSegmentPieces n := by
  have h1 := mul_inverseAckermann_le_maxSegmentPieces n
  have h2 := le_maxSegmentPieces n
  omega

/-- **The number of pieces of the lower envelope of segments is superlinear**: `σ(n) / n` tends to
infinity. This is Theorem 7.2.1 of J. Matoušek, *Lectures on Discrete Geometry*. -/
theorem tendsto_maxSegmentPieces_div :
    Tendsto (fun n : ℕ => (maxSegmentPieces n : ℝ) / n) atTop atTop :=
  tendsto_div_of_mul_inverseAckermann_le mul_inverseAckermann_le_maxSegmentPieces

end TopComb.LowerEnvelopes
