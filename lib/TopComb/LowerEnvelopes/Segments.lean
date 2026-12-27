module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import TopComb.DavenportSchinzel.MaximalLengths
public import TopComb.LowerEnvelopes.Basic

/-!
# Lower envelopes of segments in the plane

A segment in the plane that is not vertical is the graph of an affine function on a compact
interval. Two such functions have at most one common point or coincide on an interval, and the
functions are not defined everywhere. So the word of the segments along the lower envelope is a
Davenport–Schinzel sequence of order `3`. The largest number of pieces of the lower envelope of `n`
segments is denoted by `σ(n)`.

The number of pieces is defined by witness points: it is the largest `ℓ` for which there are points
`x_1 < … < x_ℓ` such that above every `x_k` exactly one segment is lowest and the lowest segments
above `x_k` and `x_{k+1}` are different. Segments may overlap; a part of the envelope that belongs
to two segments is not counted.

## Main definitions

* `TopComb.LowerEnvelopes.PlaneSegment`: a segment that is not vertical, given by the interval, the
  slope and the intercept; `TopComb.LowerEnvelopes.PlaneSegment.ofPoints` is the segment with given
  ends.
* `TopComb.LowerEnvelopes.IsSegmentEnvelopeWord S w`: the word `w` is read along the lower envelope
  of the segments `S i`.
* `TopComb.LowerEnvelopes.maxSegmentPieces n`: the number `σ(n)`.

## Main results

* `TopComb.LowerEnvelopes.IsSegmentEnvelopeWord.isDavenportSchinzel`: order `3`.
* `TopComb.LowerEnvelopes.maxSegmentPieces_le_maxLength`: `σ(n) ≤ λ_3(n)`.
* `TopComb.LowerEnvelopes.IsSegmentEnvelopeWord.length_le_maxSegmentPieces`: the number of pieces is
  at most `σ(n)` for every finite type of indices with at most `n` elements.
* `TopComb.LowerEnvelopes.maxSegmentPieces_mono`,
  `TopComb.LowerEnvelopes.maxSegmentPieces_add_le`, `TopComb.LowerEnvelopes.le_maxSegmentPieces`:
  the function `σ` is monotone and superadditive, and `n ≤ σ(n)`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.1.
-/

@[expose] public section

open List TopComb.DavenportSchinzel

namespace TopComb.LowerEnvelopes

variable {ι κ : Type*}

/-! ### Segments -/

/-- **A segment in the plane that is not vertical**, as the graph of the function
`x ↦ slope * x + intercept` on the interval from `left` to `right`. -/
@[ext]
structure PlaneSegment where
  /-- The first coordinate of the left end. -/
  left : ℝ
  /-- The first coordinate of the right end. -/
  right : ℝ
  /-- The slope. -/
  slope : ℝ
  /-- The value at `0` of the affine function. -/
  intercept : ℝ
  /-- The segment is not vertical and not a point. -/
  left_lt_right : left < right

namespace PlaneSegment

/-- The interval above which the segment lies. -/
def dom (S : PlaneSegment) : Set ℝ := Set.Icc S.left S.right

/-- The affine function whose graph contains the segment. -/
def eval (S : PlaneSegment) (x : ℝ) : ℝ := S.slope * x + S.intercept

theorem mem_dom {S : PlaneSegment} {x : ℝ} : x ∈ S.dom ↔ S.left ≤ x ∧ x ≤ S.right := Iff.rfl

theorem continuous_eval (S : PlaneSegment) : Continuous S.eval :=
  (continuous_const.mul continuous_id).add continuous_const

/-- The segment as a set of points of the plane. -/
def toSet (S : PlaneSegment) : Set (ℝ × ℝ) := {p | p.1 ∈ S.dom ∧ p.2 = S.eval p.1}

/-- The segment is the convex hull of its two ends. -/
theorem toSet_eq_segment (S : PlaneSegment) :
    S.toSet = segment ℝ (S.left, S.eval S.left) (S.right, S.eval S.right) := by
  have h := sub_pos.2 S.left_lt_right
  ext ⟨x, y⟩
  rw [segment_eq_image']
  simp only [toSet, mem_dom, eval, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc, Prod.mk_sub_mk,
    Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨(x - S.left) / (S.right - S.left), ⟨div_nonneg (sub_nonneg.2 h1) h.le,
      (div_le_one h).2 (by linarith)⟩, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨t, ⟨h1, h2⟩, rfl, rfl⟩
    exact ⟨⟨by nlinarith, by nlinarith⟩, by ring⟩

/-- The segment with the ends `p` and `q`, where `p` is on the left of `q`. -/
noncomputable def ofPoints (p q : ℝ × ℝ) (h : p.1 < q.1) : PlaneSegment where
  left := p.1
  right := q.1
  slope := (q.2 - p.2) / (q.1 - p.1)
  intercept := p.2 - (q.2 - p.2) / (q.1 - p.1) * p.1
  left_lt_right := h

theorem toSet_ofPoints (p q : ℝ × ℝ) (h : p.1 < q.1) : (ofPoints p q h).toSet = segment ℝ p q := by
  have h' := sub_pos.2 h
  rw [toSet_eq_segment]
  congr 1
  · ext <;> simp [ofPoints, eval]
  · ext
    · rfl
    · simp only [ofPoints, eval]
      field_simp
      ring

/-- The segment translated to the right by `t`. -/
def shift (S : PlaneSegment) (t : ℝ) : PlaneSegment where
  left := S.left + t
  right := S.right + t
  slope := S.slope
  intercept := S.intercept - S.slope * t
  left_lt_right := by linarith [S.left_lt_right]

@[simp]
theorem add_mem_dom_shift {S : PlaneSegment} {t x : ℝ} : x + t ∈ (S.shift t).dom ↔ x ∈ S.dom := by
  simp [mem_dom, shift]

@[simp]
theorem eval_shift_add (S : PlaneSegment) (t x : ℝ) : (S.shift t).eval (x + t) = S.eval x := by
  simp only [eval, shift]
  ring

end PlaneSegment

/-! ### Words along the lower envelope -/

/-- **The words along the lower envelope of the segments `S i`**: adjacent letters are different,
and there are points `x_1 < … < x_ℓ` such that above `x_k` the `k`-th segment of the word is the
only lowest one. -/
def IsSegmentEnvelopeWord (S : ι → PlaneSegment) (w : List ι) : Prop :=
  IsEnvelopeWord (fun i => (S i).dom) (fun i => (S i).eval) w

theorem not_alternates_eval (S T : PlaneSegment) (U : Set ℝ) :
    ¬ Alternates S.eval T.eval U 3 := by
  rintro ⟨y, hy, h⟩
  have h0 := (h 0).2
  have h1 := (h 1).2
  have h2 := (h 2).2
  have e0 : Even ((0 : Fin 3) : ℕ) := ⟨0, rfl⟩
  have e1 : ¬ Even ((1 : Fin 3) : ℕ) := by decide
  have e2 : Even ((2 : Fin 3) : ℕ) := ⟨1, rfl⟩
  rw [ite_eq_left e0] at h0
  rw [ite_eq_right e1] at h1
  rw [ite_eq_left e2] at h2
  have h3 : y 0 < y 1 := hy (by decide)
  have h4 : y 1 < y 2 := hy (by decide)
  simp only [PlaneSegment.eval] at h0 h1 h2
  nlinarith [mul_pos (sub_pos.2 h0) (sub_pos.2 h4), mul_pos (sub_pos.2 h2) (sub_pos.2 h3),
    mul_pos (sub_pos.2 h1) (sub_pos.2 (h3.trans h4))]

/-- **The words along the lower envelope of segments are Davenport–Schinzel sequences of order
`3`.** The segments may overlap. -/
theorem IsSegmentEnvelopeWord.isDavenportSchinzel {S : ι → PlaneSegment} {w : List ι}
    (h : IsSegmentEnvelopeWord S w) : IsDavenportSchinzel 3 w :=
  IsEnvelopeWord.isDavenportSchinzel_add_two_of_not_alternates (s := 1) h
    (fun _ => Set.ordConnected_Icc) fun _ _ _ => not_alternates_eval _ _ _

theorem IsSegmentEnvelopeWord.map_equiv {S : ι → PlaneSegment} {w : List ι}
    (h : IsSegmentEnvelopeWord S w) (e : ι ≃ κ) :
    IsSegmentEnvelopeWord (S ∘ e.symm) (w.map e) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(isChain_map e).2 (h1.imp fun a b hab => e.injective.ne hab), ?_⟩
  obtain ⟨l, hl, h3⟩ := hasWitnesses_iff_exists_forall₂.1 h2
  refine hasWitnesses_iff_exists_forall₂.2 ⟨l, hl, forall₂_map_left_iff.2 (h3.imp ?_)⟩
  rintro i x ⟨h4, h5⟩
  refine ⟨by simpa using h4, fun j hj hx => ?_⟩
  simpa using h5 (e.symm j) (fun h => hj (by simp [← h])) hx

/-- **Two families of segments beside each other**: the second family can be translated so far to
the right that the words along the two lower envelopes follow each other. -/
theorem IsSegmentEnvelopeWord.exists_sum [Finite ι] [Finite κ] {S : ι → PlaneSegment}
    {T : κ → PlaneSegment} {v : List ι} {w : List κ} (hv : IsSegmentEnvelopeWord S v)
    (hw : IsSegmentEnvelopeWord T w) :
    ∃ t : ℝ, IsSegmentEnvelopeWord (Sum.elim S fun k => (T k).shift t)
      (v.map Sum.inl ++ w.map Sum.inr) := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun i => (S i).right).bddAbove
  obtain ⟨L, hL⟩ := (Set.finite_range fun k => (T k).left).bddBelow
  replace hR : ∀ i, (S i).right ≤ R := fun i => hR ⟨i, rfl⟩
  replace hL : ∀ k, L ≤ (T k).left := fun k => hL ⟨k, rfl⟩
  refine ⟨R - L + 1, isChain_append.2 ⟨(isChain_map _).2 (hv.1.imp fun a b hab =>
    Sum.inl_injective.ne hab), (isChain_map _).2 (hw.1.imp fun a b hab =>
    Sum.inr_injective.ne hab), fun x hx y hy hxy => ?_⟩, ?_⟩
  · obtain ⟨a, -, rfl⟩ := mem_map.1 (mem_of_mem_getLast? hx)
    obtain ⟨b, -, h⟩ := mem_map.1 (mem_of_mem_head? hy)
    exact Sum.inr_ne_inl (h.trans hxy.symm)
  obtain ⟨l, hl, h1⟩ := hasWitnesses_iff_exists_forall₂.1 hv.2
  obtain ⟨m, hm, h2⟩ := hasWitnesses_iff_exists_forall₂.1 hw.2
  have hlR : ∀ x ∈ l, x ≤ R := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := getElem_of_mem hx
    exact ((forall₂_iff_get.1 h1).2 n (h1.length_eq ▸ hn) hn).1.2.trans (hR _)
  have hmL : ∀ x ∈ m, L ≤ x := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := getElem_of_mem hx
    exact (hL _).trans ((forall₂_iff_get.1 h2).2 n (h2.length_eq ▸ hn) hn).1.1
  refine hasWitnesses_iff_exists_forall₂.2 ⟨l ++ m.map (· + (R - L + 1)), pairwise_append.2
    ⟨hl, pairwise_map.2 (hm.imp fun h => by linarith), fun x hx y hy => ?_⟩, rel_append ?_ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
    linarith [hlR x hx, hmL z hz]
  · refine forall₂_map_left_iff.2 (h1.imp ?_)
    rintro i x ⟨h4, h5⟩
    refine ⟨h4, ?_⟩
    rintro (j | k) hj hx
    · exact h5 j (fun h => hj (h ▸ rfl)) hx
    · exfalso
      have h6 := hx.1
      simp only [Sum.elim_inr, PlaneSegment.shift] at h6
      linarith [hL k, h4.2, hR i]
  · refine forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (h2.imp ?_))
    rintro i x ⟨h4, h5⟩
    refine ⟨PlaneSegment.add_mem_dom_shift.2 h4, ?_⟩
    rintro (j | k) hj hx
    · exfalso
      have h6 : x + (R - L + 1) ≤ (S j).right := hx.2
      linarith [hL i, h4.1, hR j]
    · simp only [Sum.elim_inr, PlaneSegment.eval_shift_add]
      exact h5 k (fun h => hj (h ▸ rfl)) (PlaneSegment.add_mem_dom_shift.1 hx)

/-! ### The largest number of pieces -/

/-- **The number `σ(n)`**: the largest number of pieces of the lower envelope of `n` segments in
the plane. -/
noncomputable def maxSegmentPieces (n : ℕ) : ℕ :=
  sSup {ℓ | ∃ (S : Fin n → PlaneSegment) (w : List (Fin n)),
    IsSegmentEnvelopeWord S w ∧ w.length = ℓ}

private theorem bddAbove_pieces (n : ℕ) : BddAbove {ℓ | ∃ (S : Fin n → PlaneSegment)
    (w : List (Fin n)), IsSegmentEnvelopeWord S w ∧ w.length = ℓ} := by
  refine ⟨maxLength 3 n, ?_⟩
  rintro _ ⟨S, w, hw, rfl⟩
  simpa using hw.isDavenportSchinzel.length_le_maxLength_card

private def unitSegment : PlaneSegment := ⟨0, 1, 0, 0, one_pos⟩

private theorem IsSegmentEnvelopeWord.nil (S : ι → PlaneSegment) : IsSegmentEnvelopeWord S [] :=
  ⟨isChain_nil, HasWitnesses.nil⟩

/-- The number `σ(n)` is attained. -/
theorem exists_length_eq_maxSegmentPieces (n : ℕ) : ∃ (S : Fin n → PlaneSegment)
    (w : List (Fin n)), IsSegmentEnvelopeWord S w ∧ w.length = maxSegmentPieces n := by
  have h : {ℓ | ∃ (S : Fin n → PlaneSegment) (w : List (Fin n)),
      IsSegmentEnvelopeWord S w ∧ w.length = ℓ}.Nonempty :=
    ⟨0, fun _ => unitSegment, [], .nil _, rfl⟩
  exact Nat.sSup_mem h (bddAbove_pieces n)

/-- **`σ(n) ≤ λ_3(n)`.** -/
theorem maxSegmentPieces_le_maxLength (n : ℕ) : maxSegmentPieces n ≤ maxLength 3 n := by
  obtain ⟨S, w, hw, h⟩ := exists_length_eq_maxSegmentPieces n
  rw [← h]
  simpa using hw.isDavenportSchinzel.length_le_maxLength_card

/-- **The number of pieces of the lower envelope of at most `n` segments is at most `σ(n)`**, for
every finite type of indices. -/
theorem IsSegmentEnvelopeWord.length_le_maxSegmentPieces [Fintype ι] {S : ι → PlaneSegment}
    {w : List ι} (h : IsSegmentEnvelopeWord S w) {n : ℕ} (hn : Fintype.card ι ≤ n) :
    w.length ≤ maxSegmentPieces n := by
  obtain ⟨t, h1⟩ := h.exists_sum
    (IsSegmentEnvelopeWord.nil fun _ : Fin (n - Fintype.card ι) => unitSegment)
  have e : ι ⊕ Fin (n - Fintype.card ι) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  exact le_csSup (bddAbove_pieces n) ⟨_, _, h1.map_equiv e, by simp⟩

/-- The function `σ` is monotone. -/
theorem maxSegmentPieces_mono : Monotone maxSegmentPieces := by
  intro m n h
  obtain ⟨S, w, hw, h1⟩ := exists_length_eq_maxSegmentPieces m
  rw [← h1]
  exact hw.length_le_maxSegmentPieces (by simpa using h)

/-- **Superadditivity**: `σ(m) + σ(n) ≤ σ(m + n)`. -/
theorem maxSegmentPieces_add_le (m n : ℕ) :
    maxSegmentPieces m + maxSegmentPieces n ≤ maxSegmentPieces (m + n) := by
  obtain ⟨S, v, hv, h1⟩ := exists_length_eq_maxSegmentPieces m
  obtain ⟨T, w, hw, h2⟩ := exists_length_eq_maxSegmentPieces n
  obtain ⟨t, h⟩ := hv.exists_sum hw
  simpa [h1, h2] using h.length_le_maxSegmentPieces (n := m + n) (by simp)

@[simp]
theorem maxSegmentPieces_zero : maxSegmentPieces 0 = 0 :=
  Nat.le_zero.1 ((maxSegmentPieces_le_maxLength 0).trans (maxLength_zero_right 3).le)

@[simp]
theorem maxSegmentPieces_one : maxSegmentPieces 1 = 1 := by
  refine le_antisymm ((maxSegmentPieces_le_maxLength 1).trans (maxLength_one_right 3).le) ?_
  have h : IsSegmentEnvelopeWord (fun _ : Fin 1 => unitSegment) [0] :=
    ⟨isChain_singleton _, hasWitnesses_iff_exists_forall₂.2 ⟨[0], pairwise_singleton _ _,
      Forall₂.cons ⟨⟨le_rfl, zero_le_one⟩, fun j hj => absurd (Subsingleton.elim j 0) hj⟩
        Forall₂.nil⟩⟩
  simpa using h.length_le_maxSegmentPieces (n := 1) (by simp)

/-- `n ≤ σ(n)`: segments beside each other. -/
theorem le_maxSegmentPieces (n : ℕ) : n ≤ maxSegmentPieces n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := maxSegmentPieces_add_le n 1
    rw [maxSegmentPieces_one] at this
    omega

/-- `n σ(j) ≤ 2 j σ(n)` for `1 ≤ j ≤ n`: the quotient `σ(n) / n` is nondecreasing up to a factor
`2`. -/
theorem mul_maxSegmentPieces_le {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    n * maxSegmentPieces j ≤ 2 * j * maxSegmentPieces n :=
  mul_le_two_mul_of_superadditive maxSegmentPieces_add_le hj hjn

end TopComb.LowerEnvelopes
