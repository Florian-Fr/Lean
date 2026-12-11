module

public import TopComb.Tverberg.Constraints.Barycentric
public import TopComb.Tverberg.Constraints.Crosspolytope

@[expose] public section

/-!
# Section 8: equal barycentric coordinates

These are Theorem 8.1, Corollary 8.2 and Theorem 8.3 in the paper's printed
numbering. Color masses are the sums of the actual simplex coordinates over
the corresponding color class, and the returned faces are rainbow.
-/

noncomputable section

open Set TopComb
open scoped BigOperators

namespace TverbergConstraints

/-- **Theorem 8.1**: topological Tverberg with equal barycentric coordinates. -/
theorem theorem_8_1 {r d N : ℕ} (hpp : IsPrimePow r)
    (hN : N = r * ((r - 1) * d + 1) - 1)
    (col : Fin (N + 1) → Fin ((r - 1) * d + 1))
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card = r)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hf : ContinuousOn f (Simplex N)) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, f (x i) = f (x j)) ∧
      (∀ i j k, (∑ v ∈ Finset.univ.filter (fun v => col v = k), x i v) =
        ∑ v ∈ Finset.univ.filter (fun v => col v = k), x j v) := by
  have hb : (r - 1) * (d + 1 + (r - 1) * d) ≤ N := by
    rw [hN]
    exact barycentric_dimension_bound (by have := hpp.two_le; omega)
  exact exists_equal_barycentric hpp hb col (fun k => (hcol k).le) f hf

/-- **Corollary 8.2**: Borsuk–Ulam on the boundary of the crosspolytope. -/
theorem corollary_8_2 {d : ℕ}
    (f : (Fin (d + 1) → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f {x | ∑ i, |x i| = 1}) :
    ∃ x, (∑ i, |x i| = 1) ∧ f x = f (-x) :=
  borsuk_ulam_crosspolytope f hf

/-- **Theorem 8.3** (Soberón): the affine equal-barycentric theorem for every
`r ≥ 2`, without a prime-power restriction. -/
theorem theorem_8_3 {r d N : ℕ} (hr : 2 ≤ r)
    (hN : N = r * ((r - 1) * d + 1) - 1)
    (col : Fin (N + 1) → Fin ((r - 1) * d + 1))
    (hcol : ∀ k, (Finset.univ.filter (fun v => col v = k)).card = r)
    (p : Fin (N + 1) → Fin d → ℝ) :
    ∃ (σ : Fin r → Finset (Fin (N + 1))) (x : Fin r → Fin (N + 1) → ℝ),
      (∀ i, (σ i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      (∀ i, Set.InjOn col (σ i : Set _)) ∧ (∀ i, x i ∈ face (σ i)) ∧
      (∀ i j, affMap p (x i) = affMap p (x j)) ∧
      (∀ i j k, (∑ v ∈ Finset.univ.filter (fun v => col v = k), x i v) =
        ∑ v ∈ Finset.univ.filter (fun v => col v = k), x j v) := by
  have hb : (r - 1) * (d + 1 + (r - 1) * d) ≤ N := by
    rw [hN]
    exact barycentric_dimension_bound (by omega)
  exact exists_affine_equal_barycentric (by omega) hb col (fun k => (hcol k).le) p

end TverbergConstraints
