module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import TauCeti.Analysis.Convex.Caratheodory

/-!
# Chapter 1: Strict separation and intersections of half-spaces

J. Matoušek, *Lectures on Discrete Geometry*, Section 1.2, p. 6.

A closed half-space of `ℝ^d` is a set `{x | ⟪a, x⟫ ≤ b}` with `a ≠ 0`.
-/

public section

open scoped RealInnerProductSpace

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

/-- **Theorem 1.2.4** (p. 6), strict separation. Let `C` and `D` be nonempty disjoint closed convex
sets in `ℝ^d`, one of them bounded. Then there is a hyperplane `⟪a, x⟫ = b` with a unit vector `a`
such that `C` lies in one of its open half-spaces and `D` in the other. -/
theorem theorem_1_2_4_strict {C D : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hD : Convex ℝ D) (hCD : C ∩ D = ∅) (hCc : IsClosed C) (hDc : IsClosed D)
    (hb : Bornology.IsBounded C ∨ Bornology.IsBounded D) (hCn : C.Nonempty) (hDn : D.Nonempty) :
    ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖a‖ = 1 ∧ (∀ x ∈ C, b < ⟪a, x⟫) ∧
      ∀ x ∈ D, ⟪a, x⟫ < b := by
  have key : ∀ (C D : Set (EuclideanSpace ℝ (Fin d))), Convex ℝ C → Convex ℝ D → C ∩ D = ∅ →
      IsCompact C → IsClosed D → C.Nonempty → D.Nonempty →
      ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖a‖ = 1 ∧ (∀ x ∈ C, ⟪a, x⟫ < b) ∧
        ∀ x ∈ D, b < ⟪a, x⟫ := by
    rintro C D hC hD hCD hCc hDc ⟨y, hy⟩ ⟨z, hz⟩
    obtain ⟨f, u, v, h1, huv, h2⟩ := geometric_hahn_banach_compact_closed hC hCc hD hDc
      (Set.disjoint_iff_inter_eq_empty.2 hCD)
    let a := (InnerProductSpace.toDual ℝ _).symm f
    have ha : ∀ x, ⟪a, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
    have h0 : 0 < ‖a‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have h3 := h1 y hy
      have h4 := h2 z hz
      rw [← ha, h, inner_zero_left] at h3 h4
      linarith
    refine ⟨‖a‖⁻¹ • a, ‖a‖⁻¹ * u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'],
      fun x hx => ?_, fun x hx => ?_⟩ <;>
      rw [real_inner_smul_left, ha]
    · exact mul_lt_mul_of_pos_left (h1 x hx) (inv_pos.2 h0)
    · exact mul_lt_mul_of_pos_left (huv.trans (h2 x hx)) (inv_pos.2 h0)
  obtain hb | hb := hb
  · obtain ⟨a, b, ha, h1, h2⟩ := key C D hC hD hCD (Metric.isCompact_of_isClosed_isBounded hCc hb)
      hDc hCn hDn
    exact ⟨-a, -b, by rwa [norm_neg], fun x hx => by simpa using h1 x hx,
      fun x hx => by simpa using h2 x hx⟩
  · obtain ⟨a, b, ha, h1, h2⟩ := key D C hD hC (by rwa [Set.inter_comm])
      (Metric.isCompact_of_isClosed_isBounded hDc hb) hCc hDn hCn
    exact ⟨a, b, ha, h2, h1⟩

/-- **Intersections of half-spaces** (p. 6), for `d ≥ 1`. The closure of the convex hull of a set
`X ⊆ ℝ^d` is the intersection of all closed half-spaces that contain `X`. In particular this holds
for a closed convex set in place of the closure of the hull, and by `page_6_halfspaces_compact` for
the convex hull of a compact set. -/
theorem page_6_halfspaces (hd : 1 ≤ d) (X : Set (EuclideanSpace ℝ (Fin d))) :
    closure (convexHull ℝ X) =
      ⋂₀ {H | X ⊆ H ∧ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ H = {x | ⟪a, x⟫ ≤ b}} := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro x hx _ ⟨hX, a, b, -, rfl⟩
    exact closure_minimal (convexHull_min hX (convex_halfSpace_le (innerₗ _ a).isLinear b))
      (isClosed_le (by fun_prop) continuous_const) hx
  · by_contra hx'
    have hX := subset_closure.trans' (subset_convexHull ℝ X)
    obtain hX0 | hX0 := X.eq_empty_or_nonempty
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      obtain ⟨a, ha⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      have h := hx {y | ⟪a, y⟫ ≤ ⟪a, x⟫ - 1} ⟨by simp [hX0], a, _, ha, rfl⟩
      simp only [Set.mem_ofPred_eq] at h
      linarith
    · obtain ⟨a, b, ha, h1, h2⟩ := theorem_1_2_4_strict (convex_singleton x)
        (convex_convexHull ℝ X).closure (Set.singleton_inter_eq_empty.2 hx') isClosed_singleton
        isClosed_closure (.inl Bornology.isBounded_singleton) (Set.singleton_nonempty x)
        (hX0.mono hX)
      have h := hx {y | ⟪a, y⟫ ≤ b} ⟨fun y hy => (h2 y (hX hy)).le, a, b,
        fun h => by simp [h] at ha, rfl⟩
      exact (h1 x rfl).not_ge h

/-- **Closed convex sets and hulls of compact sets** (p. 6), for `d ≥ 1`. A closed convex set, and
the convex hull of a compact set `X`, is the intersection of the closed half-spaces that contain it,
or `X`, respectively. -/
theorem page_6_halfspaces_compact (hd : 1 ≤ d) (X : Set (EuclideanSpace ℝ (Fin d))) :
    (IsClosed X → Convex ℝ X → X =
      ⋂₀ {H | X ⊆ H ∧ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ H = {x | ⟪a, x⟫ ≤ b}}) ∧
    (IsCompact X → convexHull ℝ X =
      ⋂₀ {H | X ⊆ H ∧ ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), a ≠ 0 ∧ H = {x | ⟪a, x⟫ ≤ b}}) := by
  rw [← page_6_halfspaces hd X]
  exact ⟨fun h1 h2 => by rw [h2.convexHull_eq, h1.closure_eq],
    fun h => (h.convexHull.isClosed.closure_eq).symm⟩

end LecturesOnDiscreteGeometry
