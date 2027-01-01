module

public import TopComb.PuzzleStability.Board
public import Mathlib.Topology.Connected.PathConnected

/-!
# Segments of square configurations

A segment lies in the square space if, for each pair of labels,
the same signed separation holds at both endpoints.
-/

@[expose] public section

noncomputable section

open Finset unitInterval

namespace TopComb.PuzzleStability

variable {n w h : ℕ}

/-- A common signed separation for both placements of a pair. -/
def Agrees (u v x y : ℝ × ℝ) :=
  (1 ≤ u.1 - v.1 ∧ 1 ≤ x.1 - y.1) ∨ (1 ≤ v.1 - u.1 ∧ 1 ≤ y.1 - x.1) ∨
  (1 ≤ u.2 - v.2 ∧ 1 ≤ x.2 - y.2) ∨ (1 ≤ v.2 - u.2 ∧ 1 ≤ y.2 - x.2)

theorem gap_iff {u v : ℝ × ℝ} :
    1 ≤ gap u v ↔ 1 ≤ u.1-v.1 ∨ 1 ≤ v.1-u.1 ∨ 1 ≤ u.2-v.2 ∨ 1 ≤ v.2-u.2 := by
  simp only [gap,abs_eq_max_neg,neg_sub,le_max_iff,or_assoc]

/-- Affine interpolation of two scalar coordinates. -/
def blend (t : I) (x y : ℝ) := (1 - (t:ℝ)) * x + t.val * y

theorem blend_inside (t : I) {x y : ℝ} (hx : Inside w x) (hy : Inside w y) :
    Inside w (blend t x y) := by
  have ht := sub_nonneg.mpr t.property.2
  unfold Inside blend
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.1 ht,mul_le_mul_of_nonneg_left hy.1 t.property.1]
  linarith [mul_le_mul_of_nonneg_left hx.2 ht,mul_le_mul_of_nonneg_left hy.2 t.property.1]

theorem blend_step (t : I) {u v x y : ℝ} (h : 1 ≤ u-v ∧ 1 ≤ x-y) :
    1 ≤ blend t u x - blend t v y := by
  unfold blend
  linarith [mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr t.property.2),
    mul_le_mul_of_nonneg_left h.2 t.property.1]

/-- Affine interpolation at all labels. -/
def segment (t : I) (p q : Layout n) : Layout n := fun i =>
  (blend t (p i).1 (q i).1,blend t (p i).2 (q i).2)

theorem segment_fits (t : I) (p q : Squares n w h)
    (ha : ∀ i j, i ≠ j → Agrees (p.val i) (p.val j) (q.val i) (q.val j)) :
    Fits w h (segment t p.val q.val) := by
  refine ⟨fun i => ⟨blend_inside t (p.property.1 i).1 (q.property.1 i).1,
    blend_inside t (p.property.1 i).2 (q.property.1 i).2⟩,fun i j hij => gap_iff.mpr ?_⟩
  rcases ha i j hij with hs|hs|hs|hs
  · exact .inl (blend_step t hs)
  · exact .inr (.inl (blend_step t hs))
  · exact .inr (.inr (.inl (blend_step t hs)))
  exact .inr (.inr (.inr (blend_step t hs)))

theorem straight (p q : Squares n w h)
    (ha : ∀ i j, i ≠ j → Agrees (p.val i) (p.val j) (q.val i) (q.val j)) :
    Joined p q := by
  refine ⟨⟨⟨fun t => ⟨_,segment_fits t p q ha⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    unfold segment blend
    fun_prop
  · exact Subtype.ext (by funext i; simp [segment,blend])
  exact Subtype.ext (by funext i; simp [segment,blend])

end TopComb.PuzzleStability
