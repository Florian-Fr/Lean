module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Quadrangles whose diagonals meet

Let `a`, `b`, `c`, `d` be points of a real vector space such that the diagonals `[a, c]` and
`[b, d]` have a common point `x`. Then the convex hull of the four points is the union of the
triangles `a b c` and `a c d` (`convexHull_quadrangle`), and every segment from a point of one
triangle to a point of the other meets the diagonal `[a, c]` (`exists_mem_segment_diagonal`).
-/

@[expose] public section

open Set

namespace TopComb.FlatQuadrangles

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c d x p q : V}

/-- Barycentric coordinates in a triangle, which may be degenerate. -/
theorem mem_convexHull_triple : p ∈ convexHull ℝ {a, b, c} ↔
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ α • a + β • b + γ • c = p := by
  constructor
  · intro h
    rw [convexHull_insert ⟨b, by simp⟩, convexHull_pair, mem_convexJoin] at h
    obtain ⟨_, rfl, y, ⟨s, t, hs, ht, hst, rfl⟩, ⟨u, v, hu, hv, huv, rfl⟩⟩ := h
    refine ⟨u, v * s, v * t, hu, mul_nonneg hv hs, mul_nonneg hv ht, ?_, by module⟩
    linear_combination huv + v * hst
  · rintro ⟨α, β, γ, h1, h2, h3, h4, rfl⟩
    have hs : ∀ y ∈ ({a, b, c} : Set V), y ∈ convexHull ℝ {a, b, c} := subset_convexHull ℝ _
    have := (convex_convexHull ℝ ({a, b, c} : Set V)).sum_mem (t := Finset.univ)
      (w := ![α, β, γ]) (z := ![a, b, c]) (by simp [Fin.forall_fin_succ, h1, h2, h3])
      (by simpa [Fin.sum_univ_succ, add_assoc] using h4)
      (by simp only [Finset.mem_univ, true_imp_iff, Fin.forall_fin_succ]
          exact ⟨hs a (by simp), hs b (by simp), hs c (by simp), by simp⟩)
    simpa [Fin.sum_univ_succ, add_assoc] using this

/-- A point of a segment divides it into two segments. -/
theorem segment_subset_union {y : V} (h : y ∈ segment ℝ p q) :
    segment ℝ p q ⊆ segment ℝ p y ∪ segment ℝ y q := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨t, ht, rfl⟩ := h
  have h0 : AffineMap.lineMap p q (0 : ℝ) = p := AffineMap.lineMap_apply_zero p q
  have h1 : AffineMap.lineMap p q (1 : ℝ) = q := AffineMap.lineMap_apply_one p q
  intro z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  rcases le_total u t with h | h
  · refine .inl ?_
    have : AffineMap.lineMap p q u ∈ AffineMap.lineMap p q '' segment ℝ 0 t :=
      mem_image_of_mem _ (segment_eq_Icc ht.1 ▸ ⟨hu.1, h⟩)
    rwa [image_segment, h0] at this
  · refine .inr ?_
    have : AffineMap.lineMap p q u ∈ AffineMap.lineMap p q '' segment ℝ t 1 :=
      mem_image_of_mem _ (segment_eq_Icc ht.2 ▸ ⟨h, hu.2⟩)
    rwa [image_segment, h1] at this

/-- **A segment between the two triangles crosses the diagonal.** Suppose that the diagonals `[a,
c]` and `[b, d]` meet. If `p` is a point of the triangle `a b c`, and `q` one of the triangle `a c
d`, then the segment from `p` to `q` meets `[a, c]`. -/
theorem exists_mem_segment_diagonal (h1 : x ∈ segment ℝ a c) (h2 : x ∈ segment ℝ b d)
    (hp : p ∈ convexHull ℝ {a, b, c}) (hq : q ∈ convexHull ℝ {a, c, d}) :
    ∃ y ∈ segment ℝ a c, y ∈ segment ℝ p q := by
  obtain ⟨r, r', hr, hr', hrr, rfl⟩ := h1
  obtain ⟨s', s, hs', hs, hss, hx⟩ := h2
  obtain ⟨α, β, γ, h1, h2, h3, h4, rfl⟩ := mem_convexHull_triple.1 hp
  obtain ⟨α', γ', δ, h1', h3', h2', h4', rfl⟩ := mem_convexHull_triple.1 hq
  have h5 : 0 ≤ β * s := mul_nonneg h2 hs
  have h6 : 0 ≤ δ * s' := mul_nonneg h2' hs'
  rcases (add_nonneg h5 h6).eq_or_lt with h0 | h0
  · have h7 : β * s = 0 := by linarith
    have h8 : δ * s' = 0 := by linarith
    have : β = 0 ∨ δ = 0 := by
      by_contra! h
      have h9 := (mul_eq_zero.1 h7).resolve_left h.1
      have h10 := (mul_eq_zero.1 h8).resolve_left h.2
      linarith
    rcases this with rfl | rfl
    · exact ⟨_, ⟨α, γ, h1, h3, by linarith, by module⟩, left_mem_segment ℝ _ _⟩
    · exact ⟨_, ⟨α', γ', h1', h3', by linarith, by module⟩, right_mem_segment ℝ _ _⟩
  · set D := β * s + δ * s' with hD
    refine ⟨(δ * s' / D) • (α • a + β • b + γ • c) + (β * s / D) • (α' • a + γ' • c + δ • d), ?_,
      ⟨δ * s' / D, β * s / D, by positivity, by positivity, by
        rw [← add_div, div_eq_one_iff_eq h0.ne', hD, add_comm], rfl⟩⟩
    refine ⟨δ * s' / D * α + β * s / D * α' + β * δ / D * r,
      δ * s' / D * γ + β * s / D * γ' + β * δ / D * r', by positivity, by positivity, ?_, ?_⟩
    · have e1 : α + γ = 1 - β := by linarith
      have e2 : α' + γ' = 1 - δ := by linarith
      have e3 : δ * s' / D * α + β * s / D * α' + β * δ / D * r +
          (δ * s' / D * γ + β * s / D * γ' + β * δ / D * r') =
          (δ * s' * (α + γ) + β * s * (α' + γ') + β * δ * (r + r')) / D := by ring
      rw [e3, e1, e2, hrr, div_eq_one_iff_eq h0.ne', hD]
      linear_combination -β * δ * hss
    · have e : (β * δ / D) • (r • a + r' • c) = (β * δ / D) • (s' • b + s • d) := by rw [hx]
      linear_combination (norm := module) e

/-- **A quadrangle whose diagonals meet is the union of two triangles.** -/
theorem convexHull_quadrangle (h1 : x ∈ segment ℝ a c) (h2 : x ∈ segment ℝ b d) :
    convexHull ℝ {a, b, c, d} = convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, c, d} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) (union_subset (convexHull_mono ?_)
    (convexHull_mono ?_))
  · rintro y (rfl | rfl | rfl | rfl)
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inl (subset_convexHull ℝ _ (by simp))
    · exact .inr (subset_convexHull ℝ _ (by simp))
  · have hac : segment ℝ a c ⊆ convexHull ℝ {a, b, c} := segment_subset_convexHull (by simp)
      (by simp)
    have hac' : segment ℝ a c ⊆ convexHull ℝ {a, c, d} := segment_subset_convexHull (by simp)
      (by simp)
    -- the segments between the two triangles
    have key {p q : V} (hp : p ∈ convexHull ℝ {a, b, c}) (hq : q ∈ convexHull ℝ {a, c, d}) :
        segment ℝ p q ⊆ convexHull ℝ {a, b, c} ∪ convexHull ℝ {a, c, d} := by
      obtain ⟨y, hy, hy'⟩ := exists_mem_segment_diagonal h1 h2 hp hq
      exact (segment_subset_union hy').trans (union_subset_union
        ((convex_convexHull ℝ _).segment_subset hp (hac hy))
        ((convex_convexHull ℝ _).segment_subset (hac' hy) hq))
    refine convex_iff_segment_subset.2 ?_
    rintro p (hp | hp) q (hq | hq)
    · exact ((convex_convexHull ℝ _).segment_subset hp hq).trans subset_union_left
    · exact key hp hq
    · rw [segment_symm]
      exact key hq hp
    · exact ((convex_convexHull ℝ _).segment_subset hp hq).trans subset_union_right
  · rintro y (rfl | rfl | rfl) <;> simp
  · rintro y (rfl | rfl | rfl) <;> simp

end TopComb.FlatQuadrangles
