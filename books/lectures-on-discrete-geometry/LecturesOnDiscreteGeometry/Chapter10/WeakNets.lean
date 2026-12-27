module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.Piercing.WeakNets

/-!
# Chapter 10: Weak epsilon nets

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.4, p. 253.
-/

@[expose] public section

open Finset TopComb

namespace LecturesOnDiscreteGeometry

variable {d : ℕ}

open scoped Classical in
/-- **Definition 10.4.1** (p. 253). Let `X` be a finite set of points in `ℝ^d`. A set `N` of points
of `ℝ^d`, not necessarily of `X`, is a weak `ε`-net for `X` if it meets every convex set that
contains at least `ε |X|` points of `X`. -/
def IsWeakNet (X : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (N : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → ε * #X ≤ #{x ∈ X | x ∈ C} → ∃ x ∈ N, x ∈ C

/-- **Theorem 10.4.2** (p. 253), the weak epsilon net theorem. For every `ε > 0` and every nonempty
finite set `X ⊆ ℝ^d` there is a weak `ε`-net of size at most `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)`,
a number that does not depend on `X`. -/
theorem theorem_10_4_2 {X : Finset (EuclideanSpace ℝ (Fin d))} (hX : X.Nonempty) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N, IsWeakNet X ε N ∧ (#N : ℝ) ≤ (2 * (d + 1)) ^ d / ε ^ (d + 1) := by
  obtain ⟨N, hN, h⟩ := Piercing.exists_weakNet_finset hX hε
  rw [finrank_euclideanSpace_fin] at hN
  exact ⟨N, fun C hC h' => h C hC (by convert h'), hN⟩

open scoped Classical in
/-- **Corollary 10.4.3** (p. 253). Let `μ` be a probability measure concentrated on finitely many
points of `ℝ^d`, given by the weights `w x ≥ 0` of the points `x ∈ X` with the sum `1`. For every `ε
> 0` there is a set of at most `f(d, ε) = (2 (d + 1))^d / ε^(d + 1)` points that meets every convex
set of measure at least `ε`. -/
theorem corollary_10_4_3 {X : Finset (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ x ∈ X, 0 ≤ w x) (hw1 : ∑ x ∈ X, w x = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)), (#N : ℝ) ≤ (2 * (d + 1)) ^ d / ε ^ (d + 1) ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ C → ε ≤ ∑ x ∈ X with x ∈ C, w x →
        ∃ x ∈ N, x ∈ C := by
  let v : EuclideanSpace ℝ (Fin d) →₀ ℝ := Finsupp.indicator X fun x _ => w x
  have hv : ∀ S : Set (EuclideanSpace ℝ (Fin d)), Piercing.mass v S = ∑ x ∈ X with x ∈ S, w x := by
    intro S
    rw [Piercing.mass_eq_sum (Finsupp.support_indicator_subset _ _), ← sum_filter]
    refine sum_congr rfl fun x hx => ?_
    simp [Finsupp.indicator_apply, (mem_filter.1 hx).1]
  obtain ⟨N, hN, h⟩ := Piercing.exists_weakNet_mass (w := v) (fun x => by
    simp only [v, Finsupp.indicator_apply]
    split_ifs with hx
    · exact hw x hx
    · simp) (by rw [hv]; simpa using hw1) hε
  rw [finrank_euclideanSpace_fin] at hN
  exact ⟨N, hN, fun C hC h' => h C hC (by rwa [hv])⟩

end LecturesOnDiscreteGeometry
