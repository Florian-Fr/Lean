module

public import TopComb.KSets.BalancedLines
public import Mathlib.Data.Set.Card
import TopComb.KSets.OrientationForms
import TopComb.KSets.Planar

/-!
# Chapter 11: Balanced lines

J. Matoušek, *Lectures on Discrete Geometry*, p. 280 and Exercise 11.3.4, p. 281.

A line in the plane is given as the set of zeros of an affine function `f` that is not constant, and
its two sides are the sets `f > 0` and `f < 0`. -/

@[expose] public section

open Finset TopComb.Incidences TopComb.KSets

namespace LecturesOnDiscreteGeometry

variable {R B : Finset (EuclideanSpace ℝ (Fin 2))}

open scoped Classical in
/-- **Balanced lines** (p. 280). Let `R` and `B` be finite sets of red and blue points in the plane.
A line `ℓ` is balanced if it contains exactly one red and exactly one blue point, and if on each of
its two sides the number of the red points is equal to the number of the blue points. -/
def IsBalancedLine (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ℓ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ ℓ = {x | f x = 0} ∧
    #{r ∈ R | f r = 0} = 1 ∧ #{b ∈ B | f b = 0} = 1 ∧
    #{r ∈ R | 0 < f r} = #{b ∈ B | 0 < f b} ∧ #{r ∈ R | f r < 0} = #{b ∈ B | f b < 0}

private theorem card_neg_add_card_pos {X : Finset (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ X)
    (h : ∀ x ∈ X, f x = 0 ↔ x = p) :
    open scoped Classical in #{x ∈ X | f x = 0} = 1 ∧
      #{x ∈ X | f x < 0} + #{x ∈ X | 0 < f x} + 1 = #X := by
  classical
  have h1 : {x ∈ X | f x = 0} = {p} := by
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h1 => (h x h1.1).1 h1.2, fun h1 => ⟨h1 ▸ hp, (h x (h1 ▸ hp)).2 h1⟩⟩
  have h2 : {x ∈ X | f x < 0 ∨ 0 < f x} = X.erase p := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨fun h4 => h3.elim (fun h5 => h5.ne ((h x h2).2 h4)) fun h5 => h5.ne' ((h x h2).2 h4),
        h2⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3, lt_or_gt_of_ne fun h4 => h2 ((h x h3).1 h4)⟩
  refine ⟨by convert card_singleton p, ?_⟩
  have h3 := card_erase_add_one hp
  rw [← h2, filter_or, card_union_of_disjoint (disjoint_filter.2 fun x _ h3 h4 => h3.asymm h4)]
    at h3
  convert h3

/-- **At least `n` balanced lines** (p. 280 and Exercise 11.3.4 (d), p. 281), Pach and Pinchasi. For
disjoint sets `R` and `B` of `n` points each in the plane, such that no three points of `R ∪ B` are
on a line, there are at least `n` balanced lines. -/
theorem page_280_balanced_lines {n : ℕ} (hRB : Disjoint R B) (hR : #R = n) (hB : #B = n)
    (h : open scoped Classical in ∀ x ∈ R ∪ B, ∀ y ∈ R ∪ B, ∀ z ∈ R ∪ B, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ {x, y, z}) :
    (n : ℕ∞) ≤ {ℓ | IsBalancedLine R B ℓ}.encard := by
  classical
  have h1 := card_le_card_balanced hRB (hB.trans hR.symm) h
  rw [hR] at h1
  have hzero : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ p ∈ R, ∀ q ∈ B, x ∈ R ∪ B →
      (signedArea p q x = 0 ↔ x = p ∨ x = q) := fun x p hp q hq hx => by
    constructor
    · intro h2
      by_contra! h3
      have hpq : p ≠ q := fun h4 => disjoint_left.1 hRB hp (h4 ▸ hq)
      exact h p (mem_union_left _ hp) q (mem_union_right _ hq) x hx hpq h3.1.symm h3.2.symm
        (collinear_of_signedArea_eq_zero hpq h2)
    · rintro (rfl | rfl) <;> simp only [signedArea] <;> ring
  refine (Nat.cast_le.2 h1).trans ?_
  rw [← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := fun e => {x | signedArea e.1 e.2 x = 0}) ?_ ?_
  · rintro ⟨p, q⟩ he
    obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 he)
    obtain ⟨hp, hq⟩ := mem_product.1 h2
    dsimp only at hp hq h3
    have hpq : p ≠ q := fun h4 => disjoint_left.1 hRB hp (h4 ▸ hq)
    have hf : (orientationForm ![p, q]).linear ≠ 0 :=
      (linear_orientationForm_ne_zero_iff two_pos).2 (affineIndependent_of_ne ℝ hpq)
    obtain ⟨h4, h5⟩ := card_neg_add_card_pos (f := signedArea p q) hp fun x hx =>
      (hzero x p hp q hq (mem_union_left _ hx)).trans
        (or_iff_left fun h6 => disjoint_left.1 hRB hx (h6 ▸ hq))
    obtain ⟨h6, h7⟩ := card_neg_add_card_pos (f := signedArea p q) hq fun x hx =>
      (hzero x p hp q hq (mem_union_right _ hx)).trans
        (or_iff_right fun h6 => disjoint_left.1 hRB hp (h6 ▸ hx))
    refine ⟨orientationForm ![p, q], hf, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [orientationForm_plane]
    · convert h4
    · convert h6
    · convert h3
    · have h8 : #{x ∈ R | signedArea p q x < 0} = #{x ∈ B | signedArea p q x < 0} := by
        rw [h3] at h5
        omega
      convert h8
  · rintro ⟨p, q⟩ he ⟨p', q'⟩ he' hee
    obtain ⟨hp, hq⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 he)).1
    obtain ⟨hp', hq'⟩ := mem_product.1 (mem_filter.1 (mem_coe.1 he')).1
    dsimp only at hp hq hp' hq' hee
    have h2 : p' ∈ {x | signedArea p q x = 0} := by
      rw [hee]
      exact (hzero p' p' hp' q' hq' (mem_union_left _ hp')).2 (.inl rfl)
    have h3 : q' ∈ {x | signedArea p q x = 0} := by
      rw [hee]
      exact (hzero q' p' hp' q' hq' (mem_union_right _ hq')).2 (.inr rfl)
    have h4 := ((hzero p' p hp q hq (mem_union_left _ hp')).1 h2).resolve_right
      fun h6 => disjoint_left.1 hRB hp' (h6 ▸ hq)
    have h5 := ((hzero q' p hp q hq (mem_union_right _ hq')).1 h3).resolve_left
      fun h6 => disjoint_left.1 hRB hp (h6 ▸ hq')
    rw [h4, h5]

end LecturesOnDiscreteGeometry
