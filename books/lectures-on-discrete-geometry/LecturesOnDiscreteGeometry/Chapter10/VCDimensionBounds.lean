module

public import LecturesOnDiscreteGeometry.Chapter10.SetSystems
public import TopComb.VCDimension.ConvexSets
public import TopComb.VCDimension.Inequalities
public import TopComb.VCDimension.SetExpressions

/-!
# Chapter 10: Bounds for the Vapnik–Chervonenkis dimension

J. Matoušek, *Lectures on Discrete Geometry*, Sections 10.2 and 10.3, pp. 238–245.
-/

public section

open Finset MvPolynomial TopComb TopComb.AbstractConvexity TopComb.VCDimension

namespace LecturesOnDiscreteGeometry

/-- **Lemma 10.3.1** (p. 244). For `d ≥ 1` the system of the closed half-spaces of `ℝ^d` has the
Vapnik–Chervonenkis dimension `d + 1`: the dimension is at most `k` if and only if `d + 1 ≤ k`. A
closed half-space is a set `{x | φ(x) ≤ b}` for a linear functional `φ ≠ 0`. -/
theorem lemma_10_3_1 {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    HasVCDimLE {S | ∃ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin d))) (b : ℝ),
      φ ≠ 0 ∧ S = {x | φ x ≤ b}} k ↔ d + 1 ≤ k := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
  have h := vcDimLE_closedHalfspaces_iff (E := EuclideanSpace ℝ (Fin d)) (k := k)
  rw [finrank_euclideanSpace_fin] at h
  exact vcDimLE_iff.symm.trans h

/-- **Half-planes** (p. 238). The system of the closed half-planes has the Vapnik–Chervonenkis
dimension `3`. -/
theorem page_238_half_planes (k : ℕ) :
    HasVCDimLE {S | ∃ (φ : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2))) (b : ℝ),
      φ ≠ 0 ∧ S = {x | φ x ≤ b}} k ↔ 3 ≤ k :=
  lemma_10_3_1 one_le_two k

/-- **Convex sets in the plane** (p. 238). The system of all convex sets in the plane has infinite
Vapnik–Chervonenkis dimension. This holds already for the convex hulls of the finite sets, that is,
for the convex polygons with the degenerate cases. -/
theorem page_238_convex_sets (d : ℕ) :
    ¬ HasVCDimLE {S : Set (EuclideanSpace ℝ (Fin 2)) | Convex ℝ S} d ∧
    ¬ HasVCDimLE {S : Set (EuclideanSpace ℝ (Fin 2)) |
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), S = convexHull ℝ T} d :=
  ⟨fun h => not_vcDimLE_convex_plane d (vcDimLE_iff.2 h),
    fun h => not_vcDimLE_convexHulls_plane d (vcDimLE_iff.2 h)⟩

/-- **Proposition 10.3.2** (p. 244). The system of the sets `{x ∈ ℝ^d | p(x) ≥ 0}` for the
polynomials `p` of degree at most `D` in `d` variables has the Vapnik–Chervonenkis dimension at most
`C(d + D, d)`. -/
theorem proposition_10_3_2 (d D : ℕ) :
    HasVCDimLE {S : Set (Fin d → ℝ) | ∃ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ D ∧
      S = {x | 0 ≤ eval x p}} ((d + D).choose d) := by
  have h := vcDimLE_setOf_eval_nonneg (Fin d) D
  rw [Fintype.card_fin] at h
  exact vcDimLE_iff.1 h

/-- **Balls** (p. 245). The system of the closed balls in `ℝ^d` has the Vapnik–Chervonenkis
dimension at most `d + 2`, and in fact at most `d + 1`. -/
theorem page_245_balls (d : ℕ) :
    HasVCDimLE {S : Set (EuclideanSpace ℝ (Fin d)) |
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), S = Metric.closedBall c r} (d + 2) ∧
    HasVCDimLE {S : Set (EuclideanSpace ℝ (Fin d)) |
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), S = Metric.closedBall c r} (d + 1) := by
  have h := vcDimLE_closedBalls (E := EuclideanSpace ℝ (Fin d))
  rw [finrank_euclideanSpace_fin] at h
  exact ⟨vcDimLE_iff.1 (h.mono (Nat.le_succ _)), vcDimLE_iff.1 h⟩

/-- **Proposition 10.3.3** (p. 245). Let `k ≥ 2`, let `F_1, …, F_k` be systems of sets of dimension
at most `d`, and let `Φ` be a Boolean function of `k` variables. The sets
`{x | Φ(x ∈ S_1, …, x ∈ S_k)}`, `S_i ∈ F_i`, form a system of dimension at most `8 k d ln k`. This
includes all expressions with unions, intersections and differences. -/
theorem proposition_10_3_3 {X : Type*} {k d : ℕ} (hk : 2 ≤ k) (Φ : (Fin k → Prop) → Prop)
    {F : Fin k → Set (Set X)} (hF : ∀ i, HasVCDimLE (F i) d) :
    HasVCDimLE {T : Set X | ∃ S : Fin k → Set X, (∀ i, S i ∈ F i) ∧
      T = {x | Φ fun i => x ∈ S i}} ⌊8 * k * d * Real.log k⌋₊ := by
  have h := vcDimLE_setExpressions Φ (by rwa [Fintype.card_fin]) fun i => vcDimLE_iff.2 (hF i)
  rw [Fintype.card_fin] at h
  exact vcDimLE_iff.1 h

/-- **Semialgebraic sets of bounded description** (p. 245). Let `k ≥ 2`, and let `Φ` be a Boolean
function of `k` variables. The subsets of `ℝ^d` that are defined by `Φ` and `k` inequalities
`p_i(x) ≥ 0` with polynomials of degree at most `D` form a system of dimension at most
`8 k C(d + D, d) ln k`. -/
theorem page_245_semialgebraic {k : ℕ} (hk : 2 ≤ k) (d D : ℕ) (Φ : (Fin k → Prop) → Prop) :
    HasVCDimLE {S : Set (Fin d → ℝ) | ∃ p : Fin k → MvPolynomial (Fin d) ℝ,
      (∀ i, (p i).totalDegree ≤ D) ∧ S = {x | Φ fun i => 0 ≤ eval x (p i)}}
      ⌊8 * k * ((d + D).choose d : ℕ) * Real.log k⌋₊ := by
  have h := vcDimLE_booleanCombinations_eval (Fin d) D Φ (by rwa [Fintype.card_fin])
  simp only [Fintype.card_fin] at h
  exact vcDimLE_iff.1 h

end LecturesOnDiscreteGeometry
