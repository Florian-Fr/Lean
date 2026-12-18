module

public import MetricReconstruction.PersistenceTameDecoratedRecovery
public import MetricReconstruction.PersistenceTameFiniteDiagram

@[expose] public section

/-!
# Decorated finite diagrams at the initial scale

The same padding that includes birth-zero points in the undecorated diagram
also transports decorated multiplicities and exact rank rectangle counts.
-/

noncomputable section

open CategoryTheory
open scoped NNReal BigOperators Classical

namespace MetricReconstruction

variable {k : Type*} [Field k] (V : ℝ≥0 ⥤ ModuleCat k)

/-- Finite decorated multiplicity including points born at zero. -/
def persistenceFiniteDecoratedPointMultiplicity (p : ℝ≥0 × ℝ≥0)
    (birth death : PersistenceEndpointSide) : ℕ :=
  persistenceDecoratedPointMultiplicity (persistencePadAtZero V) (p.1 + 1, p.2 + 1) birth death

/-- The four decorations exhaust the undecorated finite multiplicity, including at birth zero. -/
theorem persistenceFinitePointMultiplicity_eq_add_decorations (hV : IsQTamePersistenceModule V)
    (p : ℝ≥0 × ℝ≥0) :
    persistenceFinitePointMultiplicity V p =
      (persistenceFiniteDecoratedPointMultiplicity V p .before .before +
        persistenceFiniteDecoratedPointMultiplicity V p .before .after) +
      (persistenceFiniteDecoratedPointMultiplicity V p .after .before +
        persistenceFiniteDecoratedPointMultiplicity V p .after .after) :=
  persistencePointMultiplicity_eq_add_decorations (persistencePadAtZero V) hV.padAtZero _

/-- The total multiplicity of the decorations selected by a cell at finite coordinates. -/
def persistenceFiniteDecoratedContribution (p : ℝ≥0 × ℝ≥0)
    (owns : PersistenceEndpointSide → PersistenceEndpointSide → Prop) : ℕ :=
  ((if owns .before .before then persistenceFiniteDecoratedPointMultiplicity V p .before .before else 0) +
    (if owns .before .after then persistenceFiniteDecoratedPointMultiplicity V p .before .after else 0)) +
  ((if owns .after .before then persistenceFiniteDecoratedPointMultiplicity V p .after .before else 0) +
    (if owns .after .after then persistenceFiniteDecoratedPointMultiplicity V p .after .after else 0))

namespace PersistenceDiagramRectangle

/-- The rectangle obtained by translating both coordinates to the padded scale. -/
def paddedOrdinary (R : PersistenceDiagramRectangle) : PersistenceDiagramRectangle :=
  ⟨R.left + 1, R.right + 1, R.bottom + 1, R.top + 1, add_le_add_left R.left_le_right 1,
    add_lt_add_left R.right_lt_bottom 1, add_le_add_left R.bottom_le_top 1⟩

theorem paddedOrdinary_left_pos (R : PersistenceDiagramRectangle) : 0 < R.paddedOrdinary.left :=
  zero_lt_one.trans_le (le_add_of_nonneg_left zero_le)

private theorem count_paddedOrdinary (R : PersistenceDiagramRectangle) :
    R.paddedOrdinary.count (persistencePadAtZero V) = R.count V := by
  unfold count persistenceRectangleCount
  change ((persistenceRank (persistencePadAtZero V) (add_le_add_left R.right_lt_bottom.le 1) : ℤ) +
    persistenceRank (persistencePadAtZero V) (add_le_add_left
      ((R.left_le_right.trans R.right_lt_bottom.le).trans R.bottom_le_top) 1) -
    persistenceRank (persistencePadAtZero V) (add_le_add_left (R.left_le_right.trans R.right_lt_bottom.le) 1) -
    persistenceRank (persistencePadAtZero V) (add_le_add_left (R.right_lt_bottom.le.trans R.bottom_le_top) 1)).toNat = _
  rw [persistenceRank_padAtZero_add_one V R.right_lt_bottom.le,
    persistenceRank_padAtZero_add_one V ((R.left_le_right.trans R.right_lt_bottom.le).trans R.bottom_le_top),
    persistenceRank_padAtZero_add_one V (R.left_le_right.trans R.right_lt_bottom.le),
    persistenceRank_padAtZero_add_one V (R.right_lt_bottom.le.trans R.bottom_le_top)]

/-- Padding representation of the first birth cell `[0,b]` and the death cell `(c,d]`. -/
def paddedFromZero {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) : PersistenceDiagramRectangle :=
  ⟨1 / 2, b + 1, c + 1, d + 1, (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans
    (le_add_of_nonneg_left zero_le), add_lt_add_left hbc 1, add_le_add_left hcd 1⟩

theorem paddedFromZero_left_pos {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) :
    0 < (paddedFromZero hbc hcd).left := by
  norm_num [paddedFromZero]

private theorem count_paddedFromZero {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) :
    (paddedFromZero hbc hcd).count (persistencePadAtZero V) =
      persistenceRectangleCountFromZero V hbc hcd := by
  unfold count persistenceRectangleCount persistenceRectangleCountFromZero
  have ha (t : ℝ≥0) : (1 / 2 : ℝ≥0) ≤ t + 1 :=
    (by norm_num : (1 / 2 : ℝ≥0) ≤ 1).trans (le_add_of_nonneg_left zero_le)
  change ((persistenceRank (persistencePadAtZero V) (add_le_add_left hbc.le 1) : ℤ) +
    persistenceRank (persistencePadAtZero V) (ha d) - persistenceRank (persistencePadAtZero V) (ha c) -
    persistenceRank (persistencePadAtZero V) (add_le_add_left (hbc.le.trans hcd) 1)).toNat = _
  rw [persistenceRank_padAtZero_add_one V hbc.le,
    persistenceRank_padAtZero_of_lt V (ha d) (by norm_num),
    persistenceRank_padAtZero_of_lt V (ha c) (by norm_num),
    persistenceRank_padAtZero_add_one V (hbc.le.trans hcd)]
  omega

/-- Removing the padding from a finite diagram coordinate pair. -/
def unpaddedPoint (p : ℝ≥0 × ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  (p.1 - 1, p.2 - 1)

private theorem unpaddedPoint_add_one {p : ℝ≥0 × ℝ≥0}
    (hp : 0 < persistencePointMultiplicity (persistencePadAtZero V) p) :
    ((unpaddedPoint p).1 + 1 = p.1) ∧ ((unpaddedPoint p).2 + 1 = p.2) :=
  persistenceFiniteDiagramPoint_add_one V ⟨⟨p, hp⟩, ⟨0, hp⟩⟩

private theorem eq_finiteDecoratedContribution (R : PersistenceDiagramRectangle)
    {p : ℝ≥0 × ℝ≥0} (hp : 0 < persistencePointMultiplicity (persistencePadAtZero V) p)
    (owns : PersistenceEndpointSide → PersistenceEndpointSide → Prop)
    (h : ∀ b d, R.ContainsDecorated p b d ↔ owns b d) :
    R.decoratedContribution (persistencePadAtZero V) p =
      persistenceFiniteDecoratedContribution V (unpaddedPoint p) owns := by
  obtain ⟨hb, hd⟩ := unpaddedPoint_add_one V hp
  simp only [decoratedContribution, persistenceFiniteDecoratedContribution,
    persistenceFiniteDecoratedPointMultiplicity, hb, hd, h]

private theorem inCell_add_one (side : PersistenceEndpointSide) (a b x : ℝ≥0) :
    side.InCell (a + 1) (b + 1) (x + 1) ↔ side.InCell a b x := by
  cases side <;> simp [PersistenceEndpointSide.InCell, add_lt_add_iff_right, add_le_add_iff_right]

/-- Exact recovery of an arbitrary separated rank rectangle from the finite
decorated diagram, including when the left edge is zero. -/
theorem count_eq_sum_finiteDecoratedContribution (hV : IsQTamePersistenceModule V)
    (R : PersistenceDiagramRectangle) :
    R.count V =
      ∑ p ∈ (R.paddedOrdinary.finite_pointSupport hV.padAtZero R.paddedOrdinary_left_pos).toFinset,
        persistenceFiniteDecoratedContribution V (unpaddedPoint p)
          (R.ContainsDecorated (unpaddedPoint p)) := by
  rw [← count_paddedOrdinary V R,
    R.paddedOrdinary.count_eq_sum_decoratedContribution hV.padAtZero R.paddedOrdinary_left_pos]
  apply Finset.sum_congr rfl
  intro p hp
  have hm := ((R.paddedOrdinary.finite_pointSupport hV.padAtZero R.paddedOrdinary_left_pos).mem_toFinset.mp hp).2
  refine eq_finiteDecoratedContribution V R.paddedOrdinary hm _ ?_
  intro b d
  obtain ⟨hb, hd⟩ := unpaddedPoint_add_one V hm
  change b.InCell (R.left + 1) (R.right + 1) p.1 ∧
    d.InCell (R.bottom + 1) (R.top + 1) p.2 ↔
    b.InCell R.left R.right (unpaddedPoint p).1 ∧ d.InCell R.bottom R.top (unpaddedPoint p).2
  rw [← hb, ← hd, inCell_add_one, inCell_add_one]

/-- Ownership of a birth by the first cell. The left end at zero is included. -/
def firstBirthCell (b : ℝ≥0) (side : PersistenceEndpointSide) (x : ℝ≥0) : Prop :=
  match side with
  | .before => x ≤ b
  | .after => x < b

/-- Exact recovery from the finite decorated diagram of a rectangle with initial
birth cell `[0,b]`, with no restriction on points lying on its cuts. -/
theorem countFromZero_eq_sum_finiteDecoratedContribution (hV : IsQTamePersistenceModule V)
    {b c d : ℝ≥0} (hbc : b < c) (hcd : c ≤ d) :
    persistenceRectangleCountFromZero V hbc hcd =
      ∑ p ∈ ((paddedFromZero hbc hcd).finite_pointSupport hV.padAtZero
        (paddedFromZero_left_pos hbc hcd)).toFinset,
        persistenceFiniteDecoratedContribution V (unpaddedPoint p)
          (fun birth death => firstBirthCell b birth (unpaddedPoint p).1 ∧
            death.InCell c d (unpaddedPoint p).2) := by
  rw [← count_paddedFromZero V hbc hcd,
    (paddedFromZero hbc hcd).count_eq_sum_decoratedContribution hV.padAtZero (paddedFromZero_left_pos hbc hcd)]
  apply Finset.sum_congr rfl
  intro p hp
  have hm := (((paddedFromZero hbc hcd).finite_pointSupport hV.padAtZero
    (paddedFromZero_left_pos hbc hcd)).mem_toFinset.mp hp).2
  refine eq_finiteDecoratedContribution V (paddedFromZero hbc hcd) hm _ ?_
  intro birth death
  obtain ⟨hb, hd⟩ := unpaddedPoint_add_one V hm
  have h₁ : (1 / 2 : ℝ≥0) < (unpaddedPoint p).1 + 1 :=
    (by norm_num : (1 / 2 : ℝ≥0) < 1).trans_le (le_add_of_nonneg_left zero_le)
  change birth.InCell (1 / 2) (b + 1) p.1 ∧ death.InCell (c + 1) (d + 1) p.2 ↔ _
  rw [← hb, ← hd, inCell_add_one]
  cases birth
  · simp only [PersistenceEndpointSide.InCell, firstBirthCell, h₁, true_and, add_le_add_iff_right]
  · simp only [PersistenceEndpointSide.InCell, firstBirthCell, h₁.le, true_and, add_lt_add_iff_right]

end PersistenceDiagramRectangle
end MetricReconstruction
