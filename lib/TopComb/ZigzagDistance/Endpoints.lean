module

public import TopComb.ZigzagDistance.Restriction
public import Mathlib.Algebra.Order.Group.MinMax

/-!
# Diagonal costs and projected endpoints

The coordinates used in Definition 1 of arXiv:1903.08298. A pair `(b,d)`
is encoded by `Ico b d` for bottleneck matching. A diagonal point costs
zero to omit and coincident off-diagonal points retain distinct indices.
-/

@[expose] public section

noncomputable section

open Set TopComb.PersistenceModules
open scoped Classical NNReal ENNReal

namespace TopComb.ZigzagDistance

/-- A point of a persistence diagram, possibly on the diagonal. -/
structure Point where
  /-- Birth coordinate. -/
  birth : ℝ
  /-- Death coordinate. -/
  death : ℝ
  ordered : birth ≤ death

namespace Point

variable (p q : Point)

/-- Interval encoding of a pair of real endpoints for bottleneck matching. -/
def bar := Ico p.birth p.death

/-- The cost of leaving a point unmatched. -/
def diagonal := (p.death - p.birth) / 2

/-- Cost of matching two points. -/
def cost := max |p.birth - q.birth| |p.death - q.death|

theorem cost_nonneg : 0 ≤ p.cost q := (abs_nonneg _).trans (le_max_left _ _)

theorem diagonal_min (t : ℝ) : p.diagonal ≤ max |p.birth - t| |p.death - t| := by
  unfold diagonal
  have h₁ := (neg_le_abs (p.birth - t)).trans (le_max_left _ |p.death - t|)
  have h₂ := (le_abs_self (p.death - t)).trans (le_max_right |p.birth - t| _)
  linarith

theorem diagonal_midpoint :
    ∃ t : ℝ, max |p.birth - t| |p.death - t| = p.diagonal := by
  refine ⟨(p.birth + p.death)/2, le_antisymm ?_ (p.diagonal_min _)⟩
  unfold diagonal
  have := p.ordered
  rw [max_le_iff, abs_le, abs_le]
  constructor <;> constructor <;> linarith

theorem short_iff {δ : ℝ} (hδ : 0 ≤ δ) : IsShort δ p.bar ↔ p.diagonal ≤ δ := by
  unfold bar diagonal
  rcases p.ordered.eq_or_lt with hp | hp
  · rw [hp, sub_self, zero_div, Ico_self]
    exact iff_of_true (fun t ht => False.elim ht) hδ
  rw [isShort_Ico_iff hp hδ]
  constructor <;> intro h <;> linarith

theorem close_iff (hp : p.birth < p.death) (hq : q.birth < q.death) (δ : ℝ) :
    IsClose δ p.bar q.bar ↔ p.cost q ≤ δ := by
  rw [bar, bar, isClose_Ico_iff hp hq, cost, max_le_iff]

/-- Definition 1 of arXiv:1903.08298. The two ends are clipped inside the
original bar, giving the nearest endpoint diagonally for a disjoint window. -/
def project (w : Point) : Point where
  birth := max p.birth (min p.death w.birth)
  death := min p.death (max p.birth w.death)
  ordered := max_le (le_min p.ordered (le_max_left _ _))
    (le_min (min_le_left _ _) ((min_le_right _ _).trans (w.ordered.trans (le_max_right _ _))))

/-- The six-case projection is nonexpansive in the max norm,
Lemma 3 of arXiv:1903.08298. -/
theorem project_cost (w : Point) : (p.project w).cost (q.project w) ≤ p.cost q := by
  have hx : |p.birth - q.birth| ≤ p.cost q := le_max_left _ _
  have hy : |p.death - q.death| ≤ p.cost q := le_max_right _ _
  refine max_le ((abs_max_sub_max_le_max _ _ _ _).trans (max_le hx ?_))
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le hy ?_))
  · exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le hy (by simpa using p.cost_nonneg q))
  · exact (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le hx (by simpa using p.cost_nonneg q))

theorem project_diagonal (w : Point) : (p.project w).diagonal ≤ p.diagonal :=
  div_le_div_of_nonneg_right (sub_le_sub (min_le_left _ _) (le_max_left _ _)) zero_le_two

theorem bar_project (w : Point) : (p.project w).bar = p.bar ∩ w.bar := by
  ext x
  simp only [bar, project, mem_Ico, max_le_iff, min_le_iff, lt_min_iff, lt_max_iff,
    mem_inter_iff]
  constructor
  · rintro ⟨⟨hx, hd | hr⟩, ht, hy⟩
    · exact (ht.not_ge hd).elim
    exact ⟨⟨hx, ht⟩, hr, hy.resolve_left hx.not_gt⟩
  · rintro ⟨⟨hx, ht⟩, hr, hy⟩
    exact ⟨⟨hx, .inr hr⟩, ht, .inr hy⟩

theorem bar_connected : p.bar.OrdConnected := ordConnected_Ico

end Point

/-- Bottleneck distance with max-norm cost and half-length diagonal cost. -/
def distance {A B : Type*} (X : A → Point) (Y : B → Point) : ℝ≥0∞ :=
  bottleneckDist (fun a => (X a).bar) (fun b => (Y b).bar)

/-- Theorem 2 of arXiv:1903.08298 in the endpoint coordinates of Definition 1. -/
theorem distance_project {A B : Type*} (X : A → Point) (Y : B → Point) (w : Point) :
    distance (fun a => (X a).project w) (fun b => (Y b).project w) ≤ distance X Y := by
  simp only [distance, Point.bar_project]
  exact bottleneck_cut (X := fun a => (X a).bar) (Y := fun b => (Y b).bar)
    (fun a => (X a).bar_connected) (fun b => (Y b).bar_connected) w.bar_connected

end TopComb.ZigzagDistance
