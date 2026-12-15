module

public import TopComb.MassPartition.MomentCurve.Curve

/-!
# Hyperplanes cross the moment curve

Lemma 1.6.4 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003): a hyperplane
`⟪u, y⟫ = b` (`u ≠ 0`) meets the moment curve `γ(t) = (t, t², …, t^d)` of `ℝ^d` in at most `d`
points (`card_le_of_mem_hyperplane`), and if it meets it in `d` points, then `γ` crosses it from one
open side to the other at each of them (`crosses_of_card_eq`). The value `⟪u, γ(t)⟫ - b` is a
nonzero polynomial of degree at most `d` (`curvePoly`); with `d` distinct roots every root is
simple, and a polynomial changes sign at a simple root.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped RealInnerProductSpace

namespace TopComb.MassPartition

variable {d : ℕ}

/-- The parameters of the points of the moment curve on the hyperplane `⟪u, y⟫ = b` are roots of
the nonzero polynomial `curvePoly u b`. -/
theorem subset_roots_curvePoly {u : E d} (hu : u ≠ 0) {b : ℝ} {T : Finset ℝ}
    (hT : ∀ t ∈ T, ⟪u, momentCurve d t⟫ = b) : T.val ≤ (curvePoly u b).roots := by
  rw [Multiset.le_iff_subset T.nodup]
  intro t ht
  rw [mem_roots (curvePoly_ne_zero (Or.inl hu)), IsRoot, eval_curvePoly, hT t ht, sub_self]

/-- A hyperplane meets the moment curve of `ℝ^d` in at most `d` points (Lemma 1.6.4 of
J. Matoušek, *Using the Borsuk–Ulam Theorem*, first sentence). -/
theorem card_le_of_mem_hyperplane {u : E d} (hu : u ≠ 0) {b : ℝ} {T : Finset ℝ}
    (hT : ∀ t ∈ T, ⟪u, momentCurve d t⟫ = b) : T.card ≤ d :=
  (Multiset.card_le_card (subset_roots_curvePoly hu hT)).trans
    ((card_roots' _).trans (natDegree_curvePoly_le u b))

/-- If a hyperplane meets the moment curve of `ℝ^d` in `d` distinct points, then the curve
crosses it from one open half-space to the other at each of them (Lemma 1.6.4 of J. Matoušek,
*Using the Borsuk–Ulam Theorem*, third sentence): just before and just after each intersection
parameter `t₀`, the values of `⟪u, γ(t)⟫ - b` are nonzero and of opposite signs. -/
theorem crosses_of_card_eq {u : E d} (hu : u ≠ 0) {b : ℝ} {T : Finset ℝ}
    (hT : ∀ t ∈ T, ⟪u, momentCurve d t⟫ = b) (hcard : T.card = d) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ ε > 0, ∀ s ∈ Set.Ioo (t₀ - ε) t₀, ∀ s' ∈ Set.Ioo t₀ (t₀ + ε),
      (⟪u, momentCurve d s⟫ - b) * (⟪u, momentCurve d s'⟫ - b) < 0 := by
  classical
  set p := curvePoly u b with hp
  have hp0 : p ≠ 0 := curvePoly_ne_zero (Or.inl hu)
  have hroot : p.IsRoot t₀ := by rw [IsRoot, hp, eval_curvePoly, hT t₀ ht₀, sub_self]
  set q := p /ₘ (X - C t₀)
  have hpq : p = (X - C t₀) * q := (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm
  -- the root `t₀` is simple
  have hq : q.eval t₀ ≠ 0 := by
    intro hq0
    have hdvd : (X - C t₀) ^ 2 ∣ p := by
      obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hq0
      exact ⟨r, by rw [hpq, hr]; ring⟩
    have hmult : 2 ≤ p.roots.count t₀ := by
      rw [count_roots]
      exact (le_rootMultiplicity_iff hp0).mpr hdvd
    have hle : t₀ ::ₘ T.val ≤ p.roots := by
      rw [Multiset.le_iff_count]
      intro a
      have hsub := Multiset.le_iff_count.mp (subset_roots_curvePoly hu hT) a
      by_cases ha : a = t₀
      · subst ha
        rw [Multiset.count_cons_self, Multiset.count_eq_one_of_mem T.nodup ht₀]
        exact hmult
      · rw [Multiset.count_cons_of_ne ha]
        exact hsub
    have := (Multiset.card_le_card hle).trans ((card_roots' p).trans (natDegree_curvePoly_le u b))
    simp only [Multiset.card_cons, Finset.card_val, hcard] at this
    omega
  -- `q` keeps the sign of `q(t₀)` near `t₀`
  have hev : ∀ᶠ s in nhds t₀, 0 < q.eval s * q.eval t₀ := by
    have hc : Continuous fun s => q.eval s * q.eval t₀ := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr hq))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun s hs s' hs' => ?_⟩
  have hval : ∀ x, ⟪u, momentCurve d x⟫ - b = (x - t₀) * q.eval x := fun x => by
    rw [← eval_curvePoly, ← hp, hpq]
    simp
  have h1 := hball (show dist s t₀ < ε by rw [Real.dist_eq, abs_lt]; constructor <;>
    linarith [hs.1, hs.2])
  have h2 := hball (show dist s' t₀ < ε by rw [Real.dist_eq, abs_lt]; constructor <;>
    linarith [hs'.1, hs'.2])
  rw [hval, hval]
  have hpos : 0 < q.eval s * q.eval s' := by
    have := mul_pos h1 h2
    have hsq : 0 < q.eval t₀ * q.eval t₀ := mul_self_pos.mpr hq
    nlinarith
  have hneg : (s - t₀) * (s' - t₀) < 0 := mul_neg_of_neg_of_pos (by linarith [hs.2])
    (by linarith [hs'.1])
  nlinarith

end TopComb.MassPartition
