module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossings of steep and flat segments

Let finitely many segments between points of a finite set `W` in the plane be given, and also rays
from points of `W`, which are cut off at the abscissas `-M` and `M`. Every segment of a set `E₁` is
flatter than every segment of a set `E₂`. For a segment of `E₁` and a segment of `E₂` let `δ` be the
difference of their heights, which is an increasing function. If the segments have a common interval
of abscissas, then they cross in the interior if and only if `δ` is negative at the left end and
positive at the right end of this interval.

So the number of crossing pairs is at least the number of the pairs with `δ > 0` at the right end
minus the number of the pairs with `δ ≥ 0` at the left end. The ends are grouped by the points of
`W`. If at every point the numbers of the segments of `E₁` to the left and to the right are almost
equal, and the same holds for `E₂`, then almost all contributions cancel. It remains the
contribution of the pairs of rays to the right.

## Main results

* `TopComb.KSets.card_mul_card_le_card_crossings`: **a lower bound for the number of crossings**.

## References

* M. Sharir, S. Smorodinsky, G. Tardos, *An improved bound for k-sets in three dimensions*, Discrete
  Comput. Geom. 26 (2001), 195–204.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 11.4.
-/

public section

open Finset

namespace TopComb.KSets

variable {ε κ : Type*} {E₁ E₂ : Finset ε} {W : Finset κ} {X Y : κ → ℝ} {s c l r : ε → ℝ} {M : ℝ}
  {N : ℕ}

/-- **A lower bound for the number of crossings.** The segments `e` are the graphs of
`x ↦ s e * x + c e` on the intervals `[l e, r e]`. The ends are points of `W` or have the abscissas
`-M` and `M`. The segments of `E₁` are flatter than the segments of `E₂`, and no segment contains a
point of `W` in its interior. At each point of `W` at most one more segment of `E₁` begins than
ends, and the same holds for `E₂`. The set `C` contains all pairs that cross in the interior. -/
theorem card_mul_card_le_card_crossings (hX : Set.InjOn X W) (hW : ∀ w ∈ W, -M < X w ∧ X w < M)
    (hl1 : ∀ e ∈ E₁, l e < r e ∧ (l e = -M ∨ ∃ w ∈ W, l e = X w ∧ s e * X w + c e = Y w) ∧
      (r e = M ∨ ∃ w ∈ W, r e = X w ∧ s e * X w + c e = Y w))
    (hl2 : ∀ e ∈ E₂, l e < r e ∧ (l e = -M ∨ ∃ w ∈ W, l e = X w ∧ s e * X w + c e = Y w) ∧
      (r e = M ∨ ∃ w ∈ W, r e = X w ∧ s e * X w + c e = Y w))
    (hs : ∀ e ∈ E₁, ∀ e' ∈ E₂, s e < s e' ∧ s e' * -M + c e' < s e * -M + c e ∧
      s e * M + c e < s e' * M + c e')
    (hne1 : ∀ e ∈ E₁, ∀ w ∈ W, l e < X w → X w < r e → s e * X w + c e ≠ Y w)
    (hne2 : ∀ e ∈ E₂, ∀ w ∈ W, l e < X w → X w < r e → s e * X w + c e ≠ Y w)
    (h1 : ∀ w ∈ W, #{e ∈ E₁ | l e = X w} ≤ #{e ∈ E₁ | r e = X w} + 1)
    (h2 : ∀ w ∈ W, #{e ∈ E₂ | l e = X w} ≤ #{e ∈ E₂ | r e = X w} + 1)
    (hN : ∀ w ∈ W, #{e ∈ E₂ | l e = X w} ≤ N) (hWN : #W ≤ N)
    {C : Finset (ε × ε)} (hC : ∀ e ∈ E₁, ∀ e' ∈ E₂, (∃ x, max (l e) (l e') < x ∧
      x < min (r e) (r e') ∧ s e * x + c e = s e' * x + c e') → (e, e') ∈ C) :
    #{e ∈ E₁ | r e = M} * #{e ∈ E₂ | r e = M} ≤ #C + N * (2 * #E₁ + #E₂) := by
  classical
  -- the segments that begin, end, or pass at a point
  let L₁ : κ → Finset ε := fun w => {e ∈ E₁ | l e = X w}
  let L₂ : κ → Finset ε := fun w => {e ∈ E₂ | l e = X w}
  let R₁ : κ → Finset ε := fun w => {e ∈ E₁ | r e = X w}
  let R₂ : κ → Finset ε := fun w => {e ∈ E₂ | r e = X w}
  let P₁ : κ → Finset ε := fun w => {e ∈ E₁ | l e < X w ∧ X w < r e ∧ s e * X w + c e < Y w}
  let P₂ : κ → Finset ε := fun w => {e ∈ E₂ | l e < X w ∧ X w < r e ∧ Y w < s e * X w + c e}
  -- the pairs with a common interval and the sign at the right or the left end
  let A : Finset (ε × ε) := {a ∈ E₁ ×ˢ E₂ | max (l a.1) (l a.2) < min (r a.1) (r a.2) ∧
    s a.1 * min (r a.1) (r a.2) + c a.1 < s a.2 * min (r a.1) (r a.2) + c a.2}
  let B : Finset (ε × ε) := {a ∈ E₁ ×ˢ E₂ | max (l a.1) (l a.2) < min (r a.1) (r a.2) ∧
    s a.1 * max (l a.1) (l a.2) + c a.1 ≤ s a.2 * max (l a.1) (l a.2) + c a.2}
  have hAB : #A ≤ #C + #B := by
    refine (card_le_card fun a ha => ?_).trans (card_union_le C B)
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 ha
    rw [mem_union, or_iff_not_imp_right]
    intro h6
    have h6 : ¬ s a.1 * max (l a.1) (l a.2) + c a.1 ≤ s a.2 * max (l a.1) (l a.2) + c a.2 :=
      fun h7 => h6 (mem_filter.2 ⟨h3, h4, h7⟩)
    obtain ⟨h7, h8⟩ := mem_product.1 h3
    have h9 := sub_pos.2 (hs _ h7 _ h8).1
    refine hC _ h7 _ h8 ⟨(c a.1 - c a.2) / (s a.2 - s a.1), ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ h9]
      linarith
    · rw [div_lt_iff₀ h9]
      linarith
    · field_simp
      ring
  -- the lower bound for the right ends
  have hA : #{e ∈ E₁ | r e = M} * #{e ∈ E₂ | r e = M} +
      (∑ w ∈ W, #(R₁ w) * #(P₂ w) + ∑ w ∈ W, #(P₁ w) * #(R₂ w)) ≤ #A := by
    have h3 : (W : Set κ).PairwiseDisjoint fun w => R₁ w ×ˢ P₂ w := fun w hw w' hw' hww =>
      disjoint_left.2 fun a ha ha' => hww (hX hw hw'
        ((mem_filter.1 (mem_product.1 ha).1).2.symm.trans (mem_filter.1 (mem_product.1 ha').1).2))
    have h4 : (W : Set κ).PairwiseDisjoint fun w => P₁ w ×ˢ R₂ w := fun w hw w' hw' hww =>
      disjoint_left.2 fun a ha ha' => hww (hX hw hw'
        ((mem_filter.1 (mem_product.1 ha).2).2.symm.trans (mem_filter.1 (mem_product.1 ha').2).2))
    simp only [← card_product]
    rw [← card_biUnion h3, ← card_biUnion h4, ← card_union_of_disjoint, ← card_union_of_disjoint]
    · refine card_le_card fun a ha => ?_
      rw [mem_union, mem_union, mem_biUnion, mem_biUnion] at ha
      rcases ha with ha | ⟨w, hw, ha⟩ | ⟨w, hw, ha⟩
      · obtain ⟨ha1, ha2⟩ := mem_product.1 ha
        obtain ⟨h5, h6⟩ := mem_filter.1 ha1
        obtain ⟨h7, h8⟩ := mem_filter.1 ha2
        have h9 := (hl1 _ h5).1
        have h10 := (hl2 _ h7).1
        refine mem_filter.2 ⟨mem_product.2 ⟨h5, h7⟩, ?_, ?_⟩
        · rw [h6] at h9 ⊢
          rw [h8] at h10 ⊢
          rw [min_self]
          exact max_lt h9 h10
        · rw [h6, h8, min_self]
          exact (hs _ h5 _ h7).2.2
      · obtain ⟨ha1, ha2⟩ := mem_product.1 ha
        obtain ⟨h5, h6⟩ := mem_filter.1 ha1
        obtain ⟨h7, h8, h9, h10⟩ := mem_filter.1 ha2
        have h11 := (hl1 _ h5).1
        refine mem_filter.2 ⟨mem_product.2 ⟨h5, h7⟩, ?_, ?_⟩
        · rw [h6] at h11 ⊢
          rw [min_eq_left h9.le]
          exact max_lt h11 h8
        · rw [h6, min_eq_left h9.le]
          rcases (hl1 _ h5).2.2 with h12 | ⟨w', hw', h12, h13⟩
          · exact absurd (h12.symm.trans h6) (hW w hw).2.ne'
          · rw [hX hw hw' (h6.symm.trans h12), h13, ← hX hw hw' (h6.symm.trans h12)]
            exact h10
      · obtain ⟨ha1, ha2⟩ := mem_product.1 ha
        obtain ⟨h5, h8, h9, h10⟩ := mem_filter.1 ha1
        obtain ⟨h7, h6⟩ := mem_filter.1 ha2
        have h11 := (hl2 _ h7).1
        refine mem_filter.2 ⟨mem_product.2 ⟨h5, h7⟩, ?_, ?_⟩
        · rw [h6] at h11 ⊢
          rw [min_eq_right h9.le]
          exact max_lt h8 h11
        · rw [h6, min_eq_right h9.le]
          rcases (hl2 _ h7).2.2 with h12 | ⟨w', hw', h12, h13⟩
          · exact absurd (h12.symm.trans h6) (hW w hw).2.ne'
          · rw [hX hw hw' (h6.symm.trans h12), h13, ← hX hw hw' (h6.symm.trans h12)]
            exact h10
    · rw [disjoint_left]
      intro a ha ha'
      have h5 := (mem_filter.1 (mem_product.1 ha).1).2
      have h6 := (mem_filter.1 (mem_product.1 ha).2).2
      rw [mem_union, mem_biUnion, mem_biUnion] at ha'
      rcases ha' with ⟨w, hw, h7⟩ | ⟨w, hw, h7⟩
      · linarith [(mem_filter.1 (mem_product.1 h7).1).2, (hW w hw).2]
      · linarith [(mem_filter.1 (mem_product.1 h7).2).2, (hW w hw).2]
    · rw [disjoint_left]
      intro a ha ha'
      obtain ⟨w, hw, h5⟩ := mem_biUnion.1 ha
      obtain ⟨w', hw', h6⟩ := mem_biUnion.1 ha'
      have h7 := (mem_filter.1 (mem_product.1 h5).1).2
      have h8 := (mem_filter.1 (mem_product.1 h5).2).2.2.1
      have h9 := (mem_filter.1 (mem_product.1 h6).1).2.2.1
      have h10 := (mem_filter.1 (mem_product.1 h6).2).2
      linarith
  -- the upper bound for the left ends
  have hB : #B ≤ ∑ w ∈ W, #(L₁ w) * #(L₂ w) + (∑ w ∈ W, #(L₁ w) * #(P₂ w) +
      ∑ w ∈ W, #(P₁ w) * #(L₂ w)) := by
    simp only [← card_product]
    refine (card_le_card (t := W.biUnion (fun w => L₁ w ×ˢ L₂ w) ∪
      (W.biUnion (fun w => L₁ w ×ˢ P₂ w) ∪ W.biUnion fun w => P₁ w ×ˢ L₂ w)) fun a ha => ?_).trans
        ((card_union_le _ _).trans (add_le_add card_biUnion_le
          ((card_union_le _ _).trans (add_le_add card_biUnion_le card_biUnion_le))))
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 ha
    obtain ⟨h6, h7⟩ := mem_product.1 h3
    simp only [mem_union, mem_biUnion]
    have h8 := hl1 _ h6
    have h9 := hl2 _ h7
    obtain ⟨h10, h11⟩ := max_lt_iff.1 h4
    obtain ⟨h12, h13⟩ := lt_min_iff.1 h10
    obtain ⟨h14, h15⟩ := lt_min_iff.1 h11
    rcases lt_trichotomy (l a.1) (l a.2) with h16 | h16 | h16
    · rw [max_eq_right h16.le] at h5
      rcases h9.2.1 with h17 | ⟨w, hw, h17, h18⟩
      · rcases h8.2.1 with h19 | ⟨w, hw, h19, -⟩
        · linarith
        · linarith [(hW w hw).1]
      · refine .inr (.inr ⟨w, hw, mem_product.2 ⟨mem_filter.2 ⟨h6, ?_, ?_, ?_⟩,
          mem_filter.2 ⟨h7, h17⟩⟩⟩)
        · rwa [← h17]
        · rwa [← h17]
        · rw [h17, h18] at h5
          exact h5.lt_of_ne (hne1 _ h6 w hw (by rwa [← h17]) (by rwa [← h17]))
    · rcases h8.2.1 with h17 | ⟨w, hw, h17, -⟩
      · rw [← h16, max_self, h17] at h5
        exact absurd h5 (hs _ h6 _ h7).2.1.not_ge
      · exact .inl ⟨w, hw, mem_product.2 ⟨mem_filter.2 ⟨h6, h17⟩,
          mem_filter.2 ⟨h7, h16.symm.trans h17⟩⟩⟩
    · rw [max_eq_left h16.le] at h5
      rcases h8.2.1 with h17 | ⟨w, hw, h17, h18⟩
      · rcases h9.2.1 with h19 | ⟨w, hw, h19, -⟩
        · linarith
        · linarith [(hW w hw).1]
      · refine .inr (.inl ⟨w, hw, mem_product.2 ⟨mem_filter.2 ⟨h6, h17⟩,
          mem_filter.2 ⟨h7, ?_, ?_, ?_⟩⟩⟩)
        · rwa [← h17]
        · rwa [← h17]
        · rw [h17, h18] at h5
          exact h5.lt_of_ne (hne2 _ h7 w hw (by rwa [← h17]) (by rwa [← h17])).symm
  -- the comparison
  have h3 : ∑ w ∈ W, #(L₁ w) * #(P₂ w) ≤ ∑ w ∈ W, #(R₁ w) * #(P₂ w) + N * #E₂ := by
    have h4 : ∑ w ∈ W, #(P₂ w) ≤ N * #E₂ :=
      (sum_le_card_nsmul _ _ _ fun w _ => card_filter_le _ _).trans (Nat.mul_le_mul_right _ hWN)
    refine le_trans ?_ (Nat.add_le_add_left h4 _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun w hw => ?_
    calc _ ≤ (#(R₁ w) + 1) * #(P₂ w) := Nat.mul_le_mul_right _ (h1 w hw)
      _ = _ := by ring
  have h4 : ∑ w ∈ W, #(P₁ w) * #(L₂ w) ≤ ∑ w ∈ W, #(P₁ w) * #(R₂ w) + N * #E₁ := by
    have h4 : ∑ w ∈ W, #(P₁ w) ≤ N * #E₁ :=
      (sum_le_card_nsmul _ _ _ fun w _ => card_filter_le _ _).trans (Nat.mul_le_mul_right _ hWN)
    refine le_trans ?_ (Nat.add_le_add_left h4 _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun w hw => ?_
    calc _ ≤ #(P₁ w) * (#(R₂ w) + 1) := Nat.mul_le_mul_left _ (h2 w hw)
      _ = _ := by ring
  have h5 : ∑ w ∈ W, #(L₁ w) * #(L₂ w) ≤ N * #E₁ := by
    have h6 : (W : Set κ).PairwiseDisjoint L₁ := fun w hw w' hw' hww =>
      disjoint_left.2 fun a ha ha' => hww (hX hw hw'
        ((mem_filter.1 ha).2.symm.trans (mem_filter.1 ha').2))
    have h7 : ∑ w ∈ W, #(L₁ w) ≤ #E₁ := by
      rw [← card_biUnion h6]
      exact card_le_card (biUnion_subset.2 fun w _ => filter_subset _ _)
    refine le_trans ?_ (Nat.mul_le_mul_left N h7)
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (hN w hw)
  have h6 : N * (2 * #E₁ + #E₂) = N * #E₁ + N * #E₁ + N * #E₂ := by ring
  omega

end TopComb.KSets
