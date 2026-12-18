module

public import GeodesicComplexity.OctaMin
public import GeodesicComplexity.OctaGlue
public import Mathlib.Data.Fintype.List

@[expose] public section

/-! # A common shortest unfolding for pairs with the same pattern

For Section 3.3.3 of arXiv:2508.19362, fix the signs of the endpoints and all comparisons of
the unfolded distances. A single order of the sign changes works throughout this set, since
both the admissible lists and their cost comparisons are constant.
-/

noncomputable section

namespace GeodesicComplexity.Octahedron

/-- All ordered subsets of the three coordinate indices, including the empty list. -/
def allOrders : Finset (List (Fin 3)) :=
  Finset.univ.image (fun l : {l : List (Fin 3) // l.Nodup} => l.val)

lemma mem_allOrders {l : List (Fin 3)} : l ∈ allOrders ↔ l.Nodup := by
  constructor
  · intro hl
    obtain ⟨⟨_, hn⟩, _, rfl⟩ := Finset.mem_image.mp hl
    exact hn
  · intro hn
    exact Finset.mem_image.mpr ⟨⟨l, hn⟩, Finset.mem_univ _, rfl⟩

private lemma pos_iff_pos {a b : ℝ} (hn : a < 0 ↔ b < 0) (hz : a = 0 ↔ b = 0) :
    0 < a ↔ 0 < b := by
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, hn, hz]

lemma Pattern.flips_iff {L : Finset (List (Fin 3))} {x y : Surface × Surface}
    (h : Pattern L y x) (i : Fin 3) : flips y.1 y.2 i ↔ flips x.1 x.2 i := by
  obtain ⟨ha, ha', hb, hb'⟩ := h.1 i
  simp only [flips, mul_neg_iff, ha, hb, pos_iff_pos ha ha', pos_iff_pos hb hb']

/-- One admissible crossing order realizes a cost bounded by the intrinsic distance for
every pair with the given pattern, for the planner of Section 3.3.3 of arXiv:2508.19362. -/
theorem exists_pattern_order (x : Surface × Surface) :
    ∃ l : List (Fin 3), l.Nodup ∧ ∀ y, Pattern allOrders y x →
      (∀ i, i ∈ l ↔ flips y.1 y.2 i) ∧ cost l y ≤ dist y.1 y.2 := by
  classical
  let S := allOrders.filter fun l => ∀ i, i ∈ l ↔ flips x.1 x.2 i
  have hS : S.Nonempty := by
    obtain ⟨l, hn, hl, _⟩ := exists_short_order x.1 x.2
    exact ⟨l, Finset.mem_filter.mpr ⟨mem_allOrders.mpr hn, hl⟩⟩
  obtain ⟨l, hl, hmin⟩ := S.exists_min_image (fun l => cost l x) hS
  obtain ⟨hl', hs⟩ := Finset.mem_filter.mp hl
  refine ⟨l, mem_allOrders.mp hl', fun y hy => ⟨fun i => (hs i).trans (hy.flips_iff i).symm, ?_⟩⟩
  obtain ⟨k, hn, hk, hd⟩ := exists_short_order y.1 y.2
  have hk' := mem_allOrders.mpr hn
  have hks : k ∈ S := Finset.mem_filter.mpr ⟨hk', fun i => (hk i).trans (hy.flips_iff i)⟩
  exact ((hy.2 l hl' k hk').mpr (hmin k hks)).trans hd

end GeodesicComplexity.Octahedron
