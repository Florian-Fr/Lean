module

public import TopComb.PolytopeSections.SectionDegrees
public import TopComb.PolytopeSections.SlicingChambers

/-!
# Integrals over sections on the slicing chambers

Let `P` be a polytope of dimension `d` in `EuclideanSpace ℝ (Fin d)` and `f` a polynomial of total
degree `D`. On each slicing chamber the integral of `f` over the section of `P` is a rational
function `p / q` of the parameters of the hyperplane, and `q` has no zeros on the chamber. The
hyperplanes in a chamber give the vertices of `P` the same signs, so the statements follow from the
results of `TopComb.PolytopeSections.SectionDegrees`.

* `sectionIntegral_eq_div_of_mem_central`: hyperplanes through the origin, with the normal vector in
  an open chamber of the central arrangement.
* `sectionIntegral_eq_eval_of_mem_parallel`: parallel hyperplanes in an open chamber of the parallel
  arrangement; the integral is a polynomial of degree at most `D + d - 1`.
* `sectionIntegral_vadd_eq_div_of_mem_rotationalChamber`: the sections of `t + P` by the hyperplanes
  through the origin, for the pairs `(t, u)` in a rotational slicing chamber.
* `sectionIntegral_eq_div_of_mem_translationalChamber`: all hyperplanes `(u, β)` in a translational
  slicing chamber.

The last two hold for chambers of all dimensions. All degrees are bounded by the number `f₁(P)` of
the edges of `P`, which is `(graph P).edgeSet.ncard`.

## References

* M.-C. Brandenburg, J. A. De Loera, C. Meroni, *The Best Ways to Slice a Polytope*,
  arXiv:2304.14239, Theorem 1.1 (iii), Theorems 2.5, 2.12, 3.4, 3.10, Propositions 3.5, 3.11.
-/

public section

open Set Convex Module TopComb.Polytopes MvPolynomial TopComb.AffineArrangement
open scoped RealInnerProductSpace Pointwise

namespace TopComb.PolytopeSections

variable {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}

/-- **Rotation about the origin** (Theorem 2.5 of arXiv:2304.14239): let `u₀` lie on no hyperplane
of the central arrangement of `P`, and let `C` be the chamber of `u₀`, which is the connected
component of `u₀` in the complement of the hyperplanes. The integral of the polynomial `f` over the
section of `P` by the hyperplane orthogonal to `u` is a rational function `p(u) / q(u)` for the unit
vectors `u ∈ C`, and `q` is positive on `C`. The origin may be a vertex of `P`. -/
theorem sectionIntegral_eq_div_of_mem_central (hP : IsPolytope P) (hd : affineDim P = d)
    (f : MvPolynomial (Fin d) ℝ) {u₀ : EuclideanSpace ℝ (Fin d)}
    (hu₀ : u₀ ∈ complement (centralArrangement P 0)) :
    ∃ p q : MvPolynomial (Fin d) ℝ,
      p.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) + 1 ∧
      q.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) ∧
      ∀ u ∈ connectedComponentIn (complement (centralArrangement P 0)) u₀, 0 < eval u.ofLp q ∧
        (‖u‖ = 1 → sectionIntegral P u 0 f = eval u.ofLp p / eval u.ofLp q) := by
  obtain ⟨p, hp, h⟩ := exists_sectionIntegral_zero_eq_div hP hd (vertexSigns P (innerₗ _ u₀) 0) f
  have hq := totalDegree_sectionDenominator_le hP hd (s := vertexSigns P (innerₗ _ u₀) 0) rfl
    (f.totalDegree + d - 1)
  refine ⟨p, _, hp.trans (Nat.add_le_add_right hq 1), hq, fun u hu => ?_⟩
  rw [connectedComponentIn_complement hu₀] at hu
  have hs := vertexSigns_eq_of_signVector_central hu
  exact ⟨eval_sectionDenominator_pos hP hs _, fun hu1 => h u hu1 hs⟩

/-- **Translation in a fixed direction** (Theorem 2.12 of arXiv:2304.14239): let `u` be a unit
vector and let the hyperplane `{x | ⟪u, x⟫ = β₀}` contain no vertex of `P`. For all `β` in the
connected component of `β₀` in the complement of the numbers `⟪u, v⟫`, `v` a vertex of `P`, the
integral of the polynomial `f` over the section by `{x | ⟪u, x⟫ = β}` is given by one polynomial in
`β`, of degree at most `deg f + d - 1`. -/
theorem sectionIntegral_eq_eval_of_mem_parallel (hP : IsPolytope P) (hd : affineDim P = d)
    (f : MvPolynomial (Fin d) ℝ) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {β₀ : ℝ}
    (hβ₀ : β₀ ∈ complement (parallelArrangement P u)) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ f.totalDegree + d - 1 ∧
      ∀ β ∈ connectedComponentIn (complement (parallelArrangement P u)) β₀,
        sectionIntegral P u β f = p.eval β := by
  obtain ⟨p, hp, h⟩ :=
    exists_sectionIntegral_eq_polynomial_eval hP hd (vertexSigns P (innerₗ _ u) β₀) f hu
  refine ⟨p, hp, fun β hβ => h β ?_⟩
  rw [connectedComponentIn_complement hβ₀] at hβ
  exact hβ

/-- **Rotational slicing chambers** (Theorem 3.4 and Proposition 3.5 of arXiv:2304.14239): for the
pairs `(t, u)` in the rotational slicing chamber of `(t₀, u₀)`, with `‖u‖ = 1`, the integral of the
polynomial `f` over the section of `t + P` by the hyperplane orthogonal to `u` is a rational
function `p(t, u) / q(u)`. The polynomial `q` is positive on the chamber and does not depend on
`t`. With `D = deg f` the degree of `p` is at most `(f₁(P) - (d - 1)) (D + d - 1) + d (D + 1)`, and
the degree of `q` is at most `(f₁(P) - (d - 1)) (D + d - 1)`. The variables of `t` are `Sum.inl j`,
those of `u` are `Sum.inr j`. The chamber may have any dimension. -/
theorem sectionIntegral_vadd_eq_div_of_mem_rotationalChamber (hP : IsPolytope P)
    (hd : affineDim P = d) (f : MvPolynomial (Fin d) ℝ)
    (r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ (p : MvPolynomial (Fin d ⊕ Fin d) ℝ) (q : MvPolynomial (Fin d) ℝ),
      p.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) +
        d * (f.totalDegree + 1) ∧
      q.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) ∧
      ∀ t u : EuclideanSpace ℝ (Fin d), (t, u) ∈ rotationalChamber P r → 0 < eval u.ofLp q ∧
        (‖u‖ = 1 → sectionIntegral (t +ᵥ P) u 0 f =
          eval (Sum.elim t.ofLp u.ofLp) p / eval u.ofLp q) := by
  obtain ⟨p, hp, h⟩ :=
    exists_sectionIntegral_vadd_eq_div hP hd (vertexSigns P (innerₗ _ r.2) (-⟪r.2, r.1⟫)) f
  have hq := totalDegree_sectionDenominator_le hP hd
    (s := vertexSigns P (innerₗ _ r.2) (-⟪r.2, r.1⟫)) rfl (f.totalDegree + d - 1)
  have hs {t u : EuclideanSpace ℝ (Fin d)} (htu : (t, u) ∈ rotationalChamber P r) :
      vertexSigns P (innerₗ _ u) (-⟪u, t⟫) = vertexSigns P (innerₗ _ r.2) (-⟪r.2, r.1⟫) :=
    vertexSigns_eq_of_mem_rotationalChamber htu
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · refine ⟨0, _, by simp, hq, fun t u htu => ⟨eval_sectionDenominator_pos hP (hs htu) _,
      fun hu => ?_⟩⟩
    rw [Subsingleton.elim u 0, norm_zero] at hu
    exact absurd hu zero_ne_one
  · refine ⟨p, _, hp.trans (Nat.add_le_add hq ?_), hq, fun t u htu =>
      ⟨eval_sectionDenominator_pos hP (hs htu) _, fun hu => h t u hu (hs htu)⟩⟩
    have h1 := Nat.mul_le_mul_right f.totalDegree hpos
    rw [mul_add, mul_one]
    omega

/-- **Translational slicing chambers** (Theorem 3.10 and Proposition 3.11 of arXiv:2304.14239): for
the pairs `(u, β)` in the translational slicing chamber of `(u₀, β₀)`, with `‖u‖ = 1`, the integral
of the polynomial `f` over the section of `P` by the hyperplane `{x | ⟪u, x⟫ = β}` is a rational
function `p(u, β) / q(u)`. The polynomial `q` is positive on the chamber and does not depend on `β`.
With `D = deg f` the degree of `p` is at most `(f₁(P) - (d - 1)) (D + d - 1) + 1`, and the degree of
`q` is at most `(f₁(P) - (d - 1)) (D + d - 1)`. The variable of `β` is `none`, those of `u` are
`some j`. The chamber may have any dimension. -/
theorem sectionIntegral_eq_div_of_mem_translationalChamber (hP : IsPolytope P)
    (hd : affineDim P = d) (f : MvPolynomial (Fin d) ℝ) (r : EuclideanSpace ℝ (Fin d) × ℝ) :
    ∃ (p : MvPolynomial (Option (Fin d)) ℝ) (q : MvPolynomial (Fin d) ℝ),
      p.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) + 1 ∧
      q.totalDegree ≤ ((graph P).edgeSet.ncard - (d - 1)) * (f.totalDegree + d - 1) ∧
      ∀ (u : EuclideanSpace ℝ (Fin d)) (β : ℝ), (u, β) ∈ translationalChamber P r →
        0 < eval u.ofLp q ∧ (‖u‖ = 1 → sectionIntegral P u β f =
          eval (fun o : Option (Fin d) => o.elim β u.ofLp) p / eval u.ofLp q) := by
  obtain ⟨p, hp, h⟩ := exists_sectionIntegral_eq_div hP hd (vertexSigns P (innerₗ _ r.1) r.2) f
  have hq := totalDegree_sectionDenominator_le hP hd (s := vertexSigns P (innerₗ _ r.1) r.2) rfl
    (f.totalDegree + d - 1)
  refine ⟨p, _, hp.trans (Nat.add_le_add_right hq 1), hq, fun u β hu => ?_⟩
  have hs := ((mem_translationalChamber_iff hP.extremePoints_finite).1 hu).2
  exact ⟨eval_sectionDenominator_pos hP hs _, fun hu1 => h u β hu1 hs⟩

end TopComb.PolytopeSections
