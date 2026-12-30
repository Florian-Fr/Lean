module

public import TopComb.PosetSorting.GeneralizedCrossProduct

/-!
# Relabeling the three marked elements in a linear extension

Swapping two of the marked points turns the generalized cross-product inequality into
one of the two variants (CPC1) and (CPC2). Reversing a linear extension interchanges the
two variants. The two-by-three table of the width-three examples gives a strict violation
of (CPC2) at positive gaps, and the dual examples violate (CPC1).

## References

* S. H. Chan, I. Pak, G. Panova, *On the cross-product conjecture for the number of linear
  extensions*, arXiv:2306.09240, Propositions 7.1 and 7.2.
-/

@[expose] public section

open Finset Function

namespace TopComb.PosetSorting

variable {X : Type*} [Fintype X] {r : X → X → Prop} {x y z : X}

/-- The adjacent two-by-two inequality (CPC). The conjecture concerns positive gaps. -/
def CrossProductInequality (r : X → X → Prop) (x y z : X) (k l : ℤ) : Prop :=
  signedGapCount r x y z k l * signedGapCount r x y z (k + 1) (l + 1) ≤
    signedGapCount r x y z (k + 1) l * signedGapCount r x y z k (l + 1)

/-- The first variant (CPC1) in Theorem 1.7. -/
def CrossProductOne (r : X → X → Prop) (x y z : X) (k l : ℤ) : Prop :=
  signedGapCount r x y z (k + 2) l * signedGapCount r x y z k (l + 1) ≤
    signedGapCount r x y z (k + 1) l * signedGapCount r x y z (k + 1) (l + 1)

/-- The second variant (CPC2) in Theorem 1.7. -/
def CrossProductTwo (r : X → X → Prop) (x y z : X) (k l : ℤ) : Prop :=
  signedGapCount r x y z k (l + 2) * signedGapCount r x y z (k + 1) l ≤
    signedGapCount r x y z k (l + 1) * signedGapCount r x y z (k + 1) (l + 1)

/-- Swap the first two marked points. -/
theorem signedGapCount_swap_left (r : X → X → Prop) (x y z : X) (a b : ℤ) :
    signedGapCount r y x z a b = signedGapCount r x y z (-a) (a + b) := by
  unfold signedGapCount
  congr 1
  refine filter_congr fun s _ => ?_
  omega

/-- Swap the last two marked points. -/
theorem signedGapCount_swap_right (r : X → X → Prop) (x y z : X) (a b : ℤ) :
    signedGapCount r x z y a b = signedGapCount r x y z (a + b) (-b) := by
  unfold signedGapCount
  congr 1
  refine filter_congr fun s _ => ?_
  omega

/-- Conjecture 1.5 specializes to the ordinary adjacent inequality. -/
theorem GeneralizedCrossProduct.cpc (h : GeneralizedCrossProduct r x y z) (k l : ℤ) :
    CrossProductInequality r x y z k l :=
  h k l (k + 1) (l + 1) (by omega) (by omega)

/-- Proposition 7.2 for the first variant, using a swap of the last two marks. -/
theorem GeneralizedCrossProduct.cpc1 (h : GeneralizedCrossProduct r x z y) (k l : ℤ) :
    CrossProductOne r x y z k l := by
  have h' := h (k + l + 1) (-(l + 1)) (k + l + 2) (-l) (by omega) (by omega)
  simp only [signedGapCount_swap_right r x y z, neg_neg,
    show k + l + 1 + -(l + 1) = k by omega, show k + l + 2 + -l = k + 2 by omega,
    show k + l + 2 + -(l + 1) = k + 1 by omega, show k + l + 1 + -l = k + 1 by omega] at h'
  rwa [mul_comm, mul_comm (signedGapCount r x y z (k + 1) (l + 1))] at h'

/-- Proposition 7.2. Apply the generalized inequality with a negative first gap. -/
theorem GeneralizedCrossProduct.cpc2 (h : GeneralizedCrossProduct r y x z) (k l : ℤ) :
    CrossProductTwo r x y z k l := by
  have h' := h (-(k + 1)) (k + l + 1) (-k) (k + l + 2) (by omega) (by omega)
  simp only [signedGapCount_swap_left r x y z, neg_neg,
    show -(k + 1) + (k + l + 1) = l by omega, show -k + (k + l + 2) = l + 2 by omega,
    show -k + (k + l + 1) = l + 1 by omega, show -(k + 1) + (k + l + 2) = l + 1 by omega] at h'
  rwa [mul_comm] at h'

/-- The common reduction in Corollary 7.3. It suffices to have (GCPC) for all distinct
triples in the poset under consideration. -/
theorem crossProductVariants_of_generalized
    (h : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → GeneralizedCrossProduct r a b c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (k l : ℤ) :
    CrossProductOne r x y z k l ∧ CrossProductTwo r x y z k l :=
  ⟨(h x z y hxz hxy hyz.symm).cpc1 k l, (h y x z hxy.symm hyz hxz).cpc2 k l⟩

omit [Fintype X] in
/-- The converse of a partial order is a partial order. -/
theorem partial_swap [IsPartialOrder X r] : IsPartialOrder X (swap r) where
  refl := refl_of r
  trans _ _ _ h₁ h₂ := trans_of r h₂ h₁
  antisymm _ _ h₁ h₂ := antisymm_of r h₂ h₁

omit [Fintype X] in
private theorem linear_swap [IsLinearOrder X r] : IsLinearOrder X (swap r) where
  toIsPartialOrder := partial_swap
  total a b := total_of r b a

/-- The two ranks of an element in mutually reversed orders sum to the size plus one. -/
theorem position_add_swap (s : X → X → Prop) [IsLinearOrder X s] (a : X) :
    position s a + position (swap s) a = Fintype.card X + 1 := by
  classical
  unfold position
  rw [← card_union_add_card_inter]
  have hu : (univ.filter fun b => s b a) ∪ (univ.filter fun b => swap s b a) = (univ : Finset X) :=
    eq_univ_of_forall fun b => mem_union.2 ((total_of s b a).imp
      (fun h => by simpa using h) (fun h => by simpa [swap] using h))
  have hi : (univ.filter fun b => s b a) ∩ (univ.filter fun b => swap s b a) = {a} := by
    ext b
    simp only [mem_inter, mem_filter_univ, mem_singleton, swap]
    exact ⟨fun h => antisymm_of s h.1 h.2, by rintro rfl; exact ⟨refl_of s _, refl_of s _⟩⟩
  rw [hu, hi, card_univ, card_singleton]

/-- Reversing both orders preserves extension. -/
theorem swap_extension {s : X → X → Prop} (hs : s ∈ linearExtensions r) :
    swap s ∈ linearExtensions (swap r) := by
  obtain ⟨hlin, hs⟩ := mem_linearExtensions.1 hs
  exact mem_linearExtensions.2 ⟨linear_swap, fun _ _ h => hs _ _ h⟩

/-- Duality of the joint gap distribution, reversing both the order and the marked triple. -/
theorem signedGapCount_dual (r : X → X → Prop) (x y z : X) (k l : ℤ) :
    signedGapCount (swap r) z y x l k = signedGapCount r x y z k l := by
  unfold signedGapCount
  refine card_bij' (fun s _ => swap s) (fun s _ => swap s) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals
    intro s hs
    obtain ⟨hs, hgap⟩ := mem_filter.1 hs
    have := (mem_linearExtensions.1 hs).1
    refine mem_filter.2 ⟨swap_extension hs, ?_⟩
    have hx := position_add_swap s x
    have hy := position_add_swap s y
    have hz := position_add_swap s z
    omega

/-- The first variant on the dual order is the second variant on the original order. -/
theorem crossProductOne_dual (r : X → X → Prop) (x y z : X) (k l : ℤ) :
    CrossProductOne (swap r) z y x l k ↔ CrossProductTwo r x y z k l := by
  simp only [CrossProductOne, CrossProductTwo, signedGapCount_dual]

omit [Fintype X] in
theorem HasWidth.dual {w : ℕ} (h : HasWidth r w) : HasWidth (swap r) w := by
  obtain ⟨⟨A, hA, hw⟩, h⟩ := h
  exact ⟨⟨A, hA.swap, hw⟩, fun B hB => h B hB.swap⟩

/-- Proposition 7.1. There is a width-three counterexample to (CPC2) for every size at
least six. In each case the marked points form a chain. -/
theorem exists_width_three_not_crossProductTwo (n : ℕ) :
    ∃ (r : (Fin 6 ⊕ Fin n) → (Fin 6 ⊕ Fin n) → Prop) (x y z : Fin 6 ⊕ Fin n),
      IsPartialOrder _ r ∧ HasWidth r 3 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ r x y ∧ r y z ∧
      ¬ CrossProductTwo r x y z 1 2 := by
  obtain ⟨r, y, x, z, hr, hw, hyx, hyz, hxz, hxy, hyz', _, h24, h25, _, h14, h15⟩ :=
    exists_width_three_signedGap_table n
  refine ⟨r, x, y, z, hr, hw, hyx.symm, hxz, hyz, hxy, hyz', fun h => ?_⟩
  simp only [signedGapCount_swap_left r x y z] at h24 h25 h14 h15
  unfold CrossProductTwo at h
  change signedGapCount r x y z 2 2 = 2 at h24
  change signedGapCount r x y z 2 3 = 2 at h25
  change signedGapCount r x y z 1 3 = 4 at h14
  change signedGapCount r x y z 1 4 = 6 at h15
  change signedGapCount r x y z 1 4 * signedGapCount r x y z 2 2 ≤
    signedGapCount r x y z 1 3 * signedGapCount r x y z 2 3 at h
  rw [h24, h25, h14, h15] at h
  exact (by decide : ¬ 6 * 2 ≤ 4 * 2) h

/-- The dual family violates (CPC1) at the positive gaps `2, 1`. -/
theorem exists_width_three_not_crossProductOne (n : ℕ) :
    ∃ (r : (Fin 6 ⊕ Fin n) → (Fin 6 ⊕ Fin n) → Prop) (x y z : Fin 6 ⊕ Fin n),
      IsPartialOrder _ r ∧ HasWidth r 3 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ r x y ∧ r y z ∧
      ¬ CrossProductOne r x y z 2 1 := by
  obtain ⟨r, x, y, z, hr, hw, hxy, hxz, hyz, h₁, h₂, h⟩ :=
    exists_width_three_not_crossProductTwo n
  exact ⟨swap r, z, y, x, partial_swap, hw.dual, hyz.symm, hxz.symm, hxy.symm, h₂, h₁,
    fun hc => h ((crossProductOne_dual r x y z 1 2).1 hc)⟩

end TopComb.PosetSorting
