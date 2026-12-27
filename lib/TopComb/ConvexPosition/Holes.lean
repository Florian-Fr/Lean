module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Holes in sets of points

A hole of a set `X` of points in a real vector space is a convex independent subset `Y ⊆ X` whose
convex hull contains no other points of `X`. A `k`-hole is a hole with `k` points. In the plane the
points of a finite hole are the vertices of a convex polygon that contains no other points of `X`.

## Main results

* `TopComb.ConvexPosition.IsHole`: the definition.
* `TopComb.ConvexPosition.IsHole.mono`: every subset of a hole is a hole. So a set with a `k`-hole
  has `j`-holes for all `j ≤ k`.
* `TopComb.ConvexPosition.mem_of_mem_convexHull_of_subset`: if a point of a convex independent set
  `H` lies in the convex hull of a subset `A` of the convex hull of `H`, then it belongs to `A`.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 3.2.
-/

@[expose] public section

open Set

namespace TopComb.ConvexPosition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {X Y A H : Set E}

/-- The set `Y` is a **hole** in `X`: it is a convex independent subset of `X`, and its convex hull
contains no other points of `X`. -/
structure IsHole (X Y : Set E) : Prop where
  subset : Y ⊆ X
  convexIndependent : ConvexIndependent ℝ ((↑) : Y → E)
  convexHull_inter : convexHull ℝ Y ∩ X = Y

/-- A convex independent subset is a hole if its convex hull contains no other points. -/
theorem IsHole.of_forall_mem (h : Y ⊆ X) (hc : ConvexIndependent ℝ ((↑) : Y → E))
    (hY : ∀ x ∈ X, x ∈ convexHull ℝ Y → x ∈ Y) : IsHole X Y :=
  ⟨h, hc, Subset.antisymm (fun x hx => hY x hx.2 hx.1) fun _ hx => ⟨subset_convexHull ℝ _ hx, h hx⟩⟩

/-- Every subset of a hole is a hole. -/
theorem IsHole.mono (h : IsHole X Y) (hA : A ⊆ Y) : IsHole X A := by
  refine .of_forall_mem (hA.trans h.subset) (h.convexIndependent.mono hA) fun x hx hx' => ?_
  have hxY : x ∈ Y := h.convexHull_inter.subset ⟨convexHull_mono hA hx', hx⟩
  exact convexIndependent_set_iff_inter_convexHull_subset.1 h.convexIndependent A hA ⟨hxY, hx'⟩

/-- A hole in `X` that lies in a subset is a hole in the subset. -/
theorem IsHole.of_subset (h : IsHole X Y) (hAX : A ⊆ X) (hYA : Y ⊆ A) : IsHole A Y :=
  .of_forall_mem hYA h.convexIndependent fun _ hx hx' => h.convexHull_inter.subset ⟨hx', hAX hx⟩

/-- **Points of a convex independent set are extreme.** If a point `x` of a convex independent set
`H` lies in the convex hull of a set `A` that is contained in the convex hull of `H`, then `x ∈ A`.
-/
theorem mem_of_mem_convexHull_of_subset (hH : ConvexIndependent ℝ ((↑) : H → E))
    (hA : A ⊆ convexHull ℝ H) {x : E} (hx : x ∈ H) (hxA : x ∈ convexHull ℝ A) : x ∈ A := by
  by_contra hxA'
  have hxC : x ∉ convexHull ℝ (H \ {x}) :=
    convexIndependent_set_iff_notMem_convexHull_sdiff.1 hH x hx
  -- the open rays from `x` through the convex hull of the other points
  have hD : Convex ℝ {z | ∃ r : ℝ, 0 < r ∧ ∃ c ∈ convexHull ℝ (H \ {x}), z = x + r • (c - x)} := by
    rintro _ ⟨r, hr, c, hc, rfl⟩ _ ⟨s, hs, d, hd, rfl⟩ α β hα hβ hαβ
    have h0 : 0 < α * r + β * s := by
      rcases hα.eq_or_lt with rfl | hα
      · rw [zero_add] at hαβ
        simp [hαβ, hs]
      · exact add_pos_of_pos_of_nonneg (mul_pos hα hr) (mul_nonneg hβ hs.le)
    refine ⟨_, h0, _, convex_convexHull ℝ _ hc hd (div_nonneg (mul_nonneg hα hr.le) h0.le)
      (div_nonneg (mul_nonneg hβ hs.le) h0.le) (by rw [← add_div, div_self h0.ne']), ?_⟩
    have h1 : (α * r + β * s) • ((α * r / (α * r + β * s)) • c + (β * s / (α * r + β * s)) • d) =
        (α * r) • c + (β * s) • d := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
    rw [smul_sub (α * r + β * s), h1]
    obtain rfl : α = 1 - β := by linarith
    module
  have h1 : A ⊆ {z | ∃ r : ℝ, 0 < r ∧ ∃ c ∈ convexHull ℝ (H \ {x}), z = x + r • (c - x)} := by
    intro z hz
    have hzx : z ≠ x := fun h => hxA' (h ▸ hz)
    have h2 := hA hz
    rw [← insert_sdiff_self_of_mem hx] at h2
    rcases (H \ {x}).eq_empty_or_nonempty with h0 | h0
    · rw [h0] at h2
      simp [hzx] at h2
    rw [convexHull_insert h0, convexJoin_singleton_left] at h2
    simp only [mem_iUnion] at h2
    obtain ⟨c, hc, h3⟩ := h2
    rw [segment_eq_image'] at h3
    obtain ⟨r, hr, rfl⟩ := h3
    refine ⟨r, lt_of_le_of_ne hr.1 fun h => hzx ?_, c, hc, rfl⟩
    simp [← h]
  obtain ⟨r, hr, c, hc, h2⟩ := convexHull_min h1 hD hxA
  have h3 : r • (c - x) = 0 := by simpa using h2
  rw [smul_eq_zero, sub_eq_zero] at h3
  exact hxC (h3.resolve_left hr.ne' ▸ hc)

end TopComb.ConvexPosition
