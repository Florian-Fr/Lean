module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import TopComb.Incidences.Curves

@[expose] public section

/-!
# Sums and products

For a finite set `A` of real numbers let `A + A` be the set of sums and `A * A` the set of products
of two elements of `A`. By a theorem of G. Elekes these sets cannot both be small:

* `TopComb.Incidences.card_pow_five_le`: `|A|⁵ ≤ 512 (|A + A| |A * A|)²`;
* `TopComb.Incidences.rpow_card_le_max`: hence one of the two sets has at least
  `|A|^(5/4) / 512^(1/4)` elements.

The proof counts the points of `(A + A) × (A * A)` on the lines `y = a (x - b)`, `a, b ∈ A`, `a ≠
0`. Such a line contains the points `(b + c, a c)`, `c ∈ A`, and the theorem of Szemerédi and
Trotter in the form `TopComb.Incidences.card_mul_pow_three_le_of_forall_le` gives the bound.

## References

* G. Elekes, *On the number of sums and products*, Acta Arith. 81 (1997), 365–367.
-/

noncomputable section

open Finset
open scoped Pointwise

namespace TopComb.Incidences

/-- The line `y = a (x - b)`. -/
private def slopeLine (q : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t, q.1 * (t - q.2)]

private theorem slopeLine_zero (q : ℝ × ℝ) (t : ℝ) : slopeLine q t 0 = t := rfl

private theorem slopeLine_one (q : ℝ × ℝ) (t : ℝ) : slopeLine q t 1 = q.1 * (t - q.2) := rfl

/-- **Elekes's theorem on sums and products** (*On the number of sums and products*, 1997), with an
explicit constant: `|A|⁵ ≤ 512 (|A + A| |A * A|)²` for every finite set `A` of real numbers. -/
theorem card_pow_five_le (A : Finset ℝ) : #A ^ 5 ≤ 512 * (#(A + A) * #(A * A)) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos #A with h0 | h0
  · simp [h0]
  obtain ⟨r, hr⟩ : ∃ r, #A = r + 1 := ⟨#A - 1, by omega⟩
  set S := #(A + A) * #(A * A) with hS
  have hS0 : 0 < S := by
    have hA : A.Nonempty := card_pos.1 h0
    exact Nat.mul_pos (hA.add hA).card_pos (hA.mul hA).card_pos
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · rw [hr, hr0]
    exact (Nat.mul_le_mul (show 1 ≤ 512 by norm_num) (Nat.pow_le_pow_left hS0 2)).trans' (by simp)
  -- the points and the lines
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := ((A + A) ×ˢ (A * A)).image fun q => !₂[q.1, q.2]
  have hP : #P ≤ S := card_image_le.trans_eq (card_product _ _)
  let L := (A.erase 0) ×ˢ A
  have hL : r * #A ≤ #L := by
    rw [card_product]
    refine Nat.mul_le_mul_right _ ?_
    have := pred_card_le_card_erase (s := A) (a := 0)
    omega
  have hm : MeetAtMostOnce fun q : L => slopeLine q := by
    intro ⟨q, hq⟩ ⟨q', hq'⟩ hne x hx y hy
    obtain ⟨⟨t, rfl⟩, t', ht⟩ := hx
    obtain ⟨⟨s, rfl⟩, s', hs⟩ := hy
    have ht0 : t' = t := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    have hs0 : s' = s := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hs
    have ht1 : q'.1 * (t' - q'.2) = q.1 * (t - q.2) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    have hs1 : q'.1 * (s' - q'.2) = q.1 * (s - q.2) :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hs
    subst ht0 hs0
    have h1 : (q'.1 - q.1) * (t' - s') = 0 := by linear_combination ht1 - hs1
    rcases mul_eq_zero.1 h1 with h1 | h1
    · refine (hne (Subtype.ext (Prod.ext (sub_eq_zero.1 h1).symm ?_))).elim
      have h2 : q.1 ≠ 0 := (mem_erase.1 (mem_product.1 hq).1).1
      rw [sub_eq_zero.1 h1] at ht1
      have := mul_left_cancel₀ h2 ht1
      change q.2 = q'.2
      linarith
    · rw [sub_eq_zero.1 h1]
  have key := card_mul_pow_three_le_of_forall_le euclideanPlaneHomeomorph
    (γ := fun q : L => slopeLine q)
    (fun q => by unfold slopeLine; fun_prop)
    (fun q t t' h => congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h) hm P (r := r) (by
      rintro ⟨q, hq⟩
      rw [← hr]
      refine card_le_card_of_injOn (fun c => slopeLine q (q.2 + c)) (fun c hc => ?_)
        fun c _ c' _ h => add_left_cancel (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h)
      have hq := mem_product.1 hq
      refine mem_filter.2 ⟨mem_image.2 ⟨(q.2 + c, q.1 * c), mem_product.2
        ⟨add_mem_add hq.2 hc, mul_mem_mul (mem_of_mem_erase hq.1) hc⟩, ?_⟩, ⟨_, rfl⟩⟩
      simp [slopeLine])
  rw [Fintype.card_coe] at key
  rw [hr] at hL ⊢
  have h2 : r + 1 ≤ 2 * r := by omega
  rcases key with h | h
  · -- `n³ ≤ 16 |P|`
    have h3 : r * (r + 1) * r ≤ 4 * S :=
      (Nat.mul_le_mul_right r hL).trans (h.trans (Nat.mul_le_mul_left 4 hP))
    have h4 : (r + 1) ^ 3 ≤ 16 * S := by nlinarith
    calc (r + 1) ^ 5 ≤ (r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((r + 1) ^ 3) ^ 2 := by ring
      _ ≤ (16 * S) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ _ := by nlinarith
  · have h3 : r * (r + 1) * r ^ 3 ≤ 32 * S ^ 2 :=
      (Nat.mul_le_mul_right _ hL).trans
        (h.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hP 2)))
    calc (r + 1) ^ 5 = (r + 1) * (r + 1) ^ 4 := by ring
      _ ≤ (r + 1) * (2 * r) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)
      _ = 16 * (r * (r + 1) * r ^ 3) := by ring
      _ ≤ _ := by linarith

/-- **Elekes's theorem on sums and products**: for a finite set `A` of real numbers one of the sets
`A + A`, `A * A` has at least `|A|^(5/4) / 512^(1/4)` elements. -/
theorem rpow_card_le_max (A : Finset ℝ) :
    (#A : ℝ) ^ (5 / 4 : ℝ) / (512 : ℝ) ^ (1 / 4 : ℝ) ≤ max #(A + A) #(A * A) := by
  set M := max #(A + A) #(A * A) with hM
  have h1 : #A ^ 5 ≤ 512 * M ^ 4 := by
    refine (card_pow_five_le A).trans (Nat.mul_le_mul_left _ ?_)
    calc (#(A + A) * #(A * A)) ^ 2 ≤ (M * M) ^ 2 :=
          Nat.pow_le_pow_left (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)) 2
      _ = M ^ 4 := by ring
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ (four_ne_zero) (by positivity) ?_
  have h2 (x a : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ 4 = x ^ (a * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  rw [mul_pow, h2 _ _ (Nat.cast_nonneg _), h2 _ _ (by norm_num)]
  norm_num
  rw [mul_comm]
  exact_mod_cast h1

end TopComb.Incidences
