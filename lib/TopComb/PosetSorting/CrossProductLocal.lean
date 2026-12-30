module

public import TopComb.PosetSorting.CrossProductConverse
public import TopComb.PosetSorting.CrossProductTransfer

/-!
# Thin and flat orders at three marked points

The displacement bounds of Chan–Pak–Panova, §4.1, involve six numbers.
Thinness bounds the set of points crossed by the displaced label, and
flatness bounds the set of points comparable to the mark.
-/

@[expose] public section
open Finset Function
open scoped Classical

namespace TopComb.PosetSorting
variable {X : Type*} [Fintype X] {r s : X → X → Prop} {x y z : X} {k l b : ℕ}

/-- Each unmarked point is incomparable to at most `b` points. -/
def GapThin (r : X → X → Prop) (x y z : X) (b : ℕ) : Prop :=
  ∀ u, u ≠ x → u ≠ y → u ≠ z → #{a | ¬ r u a ∧ ¬ r a u} ≤ b

/-- Each marked point is comparable to at most `b` points including itself,
as in the formula `b(u) + b*(u) ≤ b+1` in §4.1. -/
def GapFlat (r : X → X → Prop) (x y z : X) (b : ℕ) : Prop :=
  ∀ a, a = x ∨ a = y ∨ a = z → #{u | r u a ∨ r a u} ≤ b

theorem GapThin.mono (h : GapThin r x y z b) (hr : ∀ u v, r u v → s u v) :
    GapThin s x y z b := by
  intro u hx hy hz
  refine le_trans (card_le_card ?_) (h u hx hy hz)
  intro a ha
  simp only [mem_filter_univ] at ha ⊢
  exact ⟨mt (hr _ _) ha.1, mt (hr _ _) ha.2⟩

theorem GapThin.chainOrder (h : GapThin r x y z b) :
    GapThin (chainOrder r x y z) x y z b :=
  h.mono fun _ _ h' => .inl (.inl h')

private theorem factor_of_thin [IsPartialOrder X r] (h : GapThin r x y z b)
    (hxy : r x y) (hyz : r y z) (hb : 0 < b)
    (a : X) (ha : a = x ∨ a = y ∨ a = z) : downFactor r a ≤ b := by
  unfold downFactor
  apply max_le hb
  apply Finset.sup_le
  intro u hu
  simp only [mem_filter_univ] at hu
  have hun : ¬ (u = x ∨ u = y ∨ u = z) := by
    intro h'
    have hcomp : r a u ∨ r u a := by
      rcases ha with rfl|rfl|rfl <;> rcases h' with rfl|rfl|rfl <;>
        first | exact .inl (refl_of r _) | exact .inl hxy | exact .inr hxy |
          exact .inl hyz | exact .inr hyz | exact .inl (trans_of r hxy hyz) |
          exact .inr (trans_of r hxy hyz)
    exact hcomp.elim hu.1 hu.2
  rw [not_or, not_or] at hun
  refine le_trans (card_le_card ?_) (h u hun.1 hun.2.1 hun.2.2)
  intro v hv
  rw [mem_filter_univ] at hv ⊢
  exact hv.2

/-- Thinness bounds both directions of each slide at a marked chain. -/
theorem GapThin.factors [IsPartialOrder X r] (h : GapThin r x y z b)
    (hxy : r x y) (hyz : r y z) (hb : 0 < b) :
    GapFactors r x y z b := by
  have : IsPartialOrder X (swap r) := partial_swap
  have h' : GapThin (swap r) z y x b := by
    intro u hz hy hx
    refine le_trans (card_le_card ?_) (h u hx hy hz)
    intro a ha
    rw [mem_filter_univ] at ha ⊢
    exact ha.symm
  intro a ha
  exact ⟨factor_of_thin h hxy hyz hb a ha, factor_of_thin h' hyz hxy hb a (by tauto)⟩

/-- Flatness bounds the same six displacements directly. -/
theorem GapFlat.factors (h : GapFlat r x y z b) (hb : 0 < b) : GapFactors r x y z b := by
  intro a ha
  constructor
  · unfold downFactor
    apply max_le hb
    refine Finset.sup_le fun u _ => le_trans (card_le_card ?_) (h a ha)
    intro v hv
    rw [mem_filter_univ] at hv ⊢
    exact .inl hv.1
  · unfold downFactor
    apply max_le hb
    refine Finset.sup_le fun u _ => le_trans (card_le_card ?_) (h a ha)
    intro v hv
    rw [mem_filter_univ] at hv ⊢
    exact .inr hv.1

end TopComb.PosetSorting
