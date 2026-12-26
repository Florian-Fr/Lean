module

public import TopComb.FlatStrips.Overview

/-!
# Chapter 9, Section 2: parallel lines and flat strips

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.2.4, pp. 336–338: Theorems
9.2.29 and 9.2.31.

A Hadamard space is a complete CAT(0) space (`TauCeti.IsCATZeroSpace`). A line is an isometric
embedding of `ℝ`. Two lines `γ` and `σ` are parallel if the distance of `γ t` and `σ t` is bounded;
this is written out in the hypotheses. Completeness is stated only where it is used.
-/

@[expose] public section

open Set TauCeti TopComb.LengthSpaces TopComb.SplittingTheorem TopComb.FlatStrips

universe u

namespace MetricGeometry

variable {X : Type u} [MetricSpace X] [IsCATZeroSpace X]

/-- **Theorem 9.2.29** (p. 336), part 1: two parallel lines `γ` and `σ` in a CAT(0) space coincide
or span a flat strip, that is, there are `w > 0` and an isometry `Φ` from the strip `ℝ × [0, w]` in
the Euclidean plane onto a convex subset of `X`, which takes the boundary lines of the strip to `γ`
and `σ`. -/
theorem theorem_9_2_29_1 {γ σ : ℝ → X} (hγ : Isometry γ) (hσ : Isometry σ)
    (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) :
    range γ = range σ ∨ ∃ (w : ℝ) (hw : 0 < w) (Φ : WithLp 2 (ℝ × Icc 0 w) → X),
      Isometry Φ ∧ IsGeodConvex (range Φ) ∧
      (range fun t => Φ (WithLp.toLp 2 (t, ⟨0, left_mem_Icc.2 hw.le⟩))) = range γ ∧
      (range fun t => Φ (WithLp.toLp 2 (t, ⟨w, right_mem_Icc.2 hw.le⟩))) = range σ := by
  obtain ⟨w, hw, a, Φ, hΦ, hc, h0, h1⟩ := exists_flatStrip hγ hσ h
  have e : (range fun t => σ (t + a)) = range σ := (add_right_surjective a).range_comp σ
  rcases hw.eq_or_lt with rfl | hw'
  · exact .inl ((congrArg range (funext fun t => (h0 t).symm.trans (h1 t))).trans e)
  · exact .inr ⟨w, hw', Φ, hΦ, hc, congrArg range (funext h0), (congrArg range (funext h1)).trans e⟩

/-- **Theorem 9.2.29** (p. 336), part 2: if moreover `X` has curvature at most `k` for some `k < 0`,
then parallel lines coincide. -/
theorem theorem_9_2_29_2 {k : ℝ} (hk : k < 0) [CurvatureLE k X] {γ σ : ℝ → X} (hγ : Isometry γ)
    (hσ : Isometry σ) (h : ∃ C, ∀ t, dist (γ t) (σ t) ≤ C) : range γ = range σ := by
  obtain ⟨a, ha⟩ := exists_eq_of_bounded hk hγ hσ h
  exact (congrArg range (funext ha)).trans ((add_right_surjective a).range_comp σ)

/-- **Theorem 9.2.31** (p. 337), part 1: let `γ` be a line in a CAT(0) space and `Y` a union of
lines parallel to `γ`. Then `Y` is isometric to a product `ℝ × Z` for a metric space `Z`. -/
theorem theorem_9_2_31_1 {γ : ℝ → X} (hγ : Isometry γ) {Y : Set X}
    (hY : ∀ p ∈ Y, ∃ l : ℝ → X, Isometry l ∧ (∃ C, ∀ t, dist (γ t) (l t) ≤ C) ∧ p ∈ range l ∧
      range l ⊆ Y) :
    ∃ (Z : Type u) (_ : MetricSpace Z), Nonempty (Y ≃ᵢ WithLp 2 (ℝ × Z)) :=
  ⟨_, _, nonempty_isometryEquiv_of_union hγ hY⟩

/-- **Theorem 9.2.31** (p. 337), part 2: if every point of a Hadamard space `X` is on a line
parallel to `γ`, then `X` is isometric to a product `ℝ × Z`, where `Z` is a Hadamard space. The line
`γ` corresponds to a line `ℝ × {z}`. -/
theorem theorem_9_2_31_2 [CompleteSpace X] {γ : ℝ → X} (hγ : Isometry γ)
    (h : ∀ p, ∃ l : ℝ → X, Isometry l ∧ (∃ C, ∀ t, dist (γ t) (l t) ≤ C) ∧ p ∈ range l) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompleteSpace Z) (_ : IsCATZeroSpace Z)
      (e : X ≃ᵢ WithLp 2 (ℝ × Z)) (z : Z), ∀ t, e (γ t) = WithLp.toLp 2 (t, z) :=
  exists_isometryEquiv_prod_of_parallelSet_eq_univ hγ (eq_univ_of_forall h)

end MetricGeometry
