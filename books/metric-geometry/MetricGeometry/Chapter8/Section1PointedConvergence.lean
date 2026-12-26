module

public import TopComb.PointedConvergence.Overview

/-!
# Chapter 8, Section 1: noncompact Gromov–Hausdorff limits

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 8.1, pp. 271–275.

A sequence of pointed metric spaces `(X n, p n)` is given by a family of types `X n` with metrics
and points `p : ∀ n, X n`. It converges to `(Y, q)` in the sense of Definition 8.1.1 if
`TendstoPointed p atTop q`. Boundedly compact spaces are proper spaces, `[ProperSpace X]`, and
Gromov–Hausdorff convergence is convergence of `correspondenceEGHDist` to zero.
-/

@[expose] public section

open Filter Metric Set Topology TauCeti TopComb.MetricConvergence TopComb.PointedConvergence
open scoped ENNReal

namespace MetricGeometry

variable {X : ℕ → Type*} [∀ n, MetricSpace (X n)] {p : ∀ n, X n}
  {Y : Type*} [MetricSpace Y] {q : Y}

/-- **Definition 8.1.1** (p. 272): the sequence `(X n, p n)` converges to `(Y, q)` if and only if
for all `r > 0` and `ε > 0` there is `n₀` such that for every `n > n₀` there is a map
`f : B_r(p n) → Y` with `f (p n) = q` and `dis f < ε` such that the `ε`-neighbourhood of the image
contains the ball `B_{r - ε}(q)`. -/
theorem definition_8_1_1 : TendstoPointed p atTop q ↔
    ∀ r > 0, ∀ ε > 0, ∃ n₀ : ℕ, ∀ n > n₀, ∃ f : ball (p n) r → Y,
      (∀ h, f ⟨p n, h⟩ = q) ∧ mapEDistortion f < ENNReal.ofReal ε ∧
        ball q (r - ε) ⊆ thickening ε (range f) := by
  rw [tendstoPointed_iff_ball]
  refine forall₄_congr fun r _ ε hε ↦ ?_
  rw [(atTop_basis_Ioi (α := ℕ)).eventually_iff]
  simp only [true_and, mem_Ioi]
  refine exists_congr fun n₀ ↦ forall₂_congr fun n _ ↦ exists_congr fun f ↦
    and_congr_right fun hf ↦ and_congr_left fun _ ↦ ⟨fun ⟨δ, hδ, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hr : 0 < r := by assumption
    have h0 : 0 ≤ δ := (abs_nonneg _).trans (h ⟨p n, mem_ball_self hr⟩ ⟨p n, mem_ball_self hr⟩)
    exact ((mapEDistortion_le_ofReal_iff h0).2 h).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 hδ)
  · refine ⟨(mapEDistortion f).toReal, (ENNReal.lt_ofReal_iff_toReal_lt h.ne_top).1 h, ?_⟩
    rw [← mapEDistortion_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h.ne_top]

/-- **Exercise 8.1.2, part 1** (p. 272), for compact spaces with uniformly bounded diameters:
convergence of pointed spaces implies Gromov–Hausdorff convergence. -/
theorem exercise_8_1_2_1 [∀ n, CompactSpace (X n)] [CompactSpace Y]
    (hD : ∃ D : ℝ, ∀ n, diam (univ : Set (X n)) ≤ D) (h : TendstoPointed p atTop q) :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) :=
  let ⟨_, hD⟩ := hD
  h.tendsto_correspondenceEGHDist (.of_forall fun n x ↦
    (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ _)).trans (hD n))

/-- **Exercise 8.1.2, part 1** (p. 272), for compact length spaces: here the diameters need not be
bounded by assumption. -/
theorem exercise_8_1_2_1_of_isLengthSpace [CompactSpace Y] [∀ n, IsLengthSpace (X n)]
    (h : TendstoPointed p atTop q) :
    Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) :=
  h.tendsto_correspondenceEGHDist_of_isLengthSpace (.of_forall fun _ ↦ inferInstance)

/-- **Exercise 8.1.2, part 1** (p. 272), the role of the diameters: the spaces with two points at
distance `n + 1` converge to a point as pointed spaces and do not converge to it for the
Gromov–Hausdorff distance. -/
theorem exercise_8_1_2_1_unbounded :
    TendstoPointed (fun n : ℕ ↦ toScaled ((n : ℝ) + 1) TwoPointSpace.zero) atTop PUnit.unit.{1} ∧
    ¬ Tendsto (fun n : ℕ ↦ correspondenceEGHDist (ScaledSpace ((n : ℝ) + 1) TwoPointSpace)
      PUnit.{1}) atTop (𝓝 0) :=
  tendstoPointed_two_points_apart

/-- **Exercise 8.1.2, part 2** (p. 272): if compact spaces `X n` converge to `Y` for the
Gromov–Hausdorff distance and `q ∈ Y`, then `(X n, p n)` converges to `(Y, q)` for suitable
points `p n`. -/
theorem exercise_8_1_2_2 [∀ n, CompactSpace (X n)] [∀ n, Nonempty (X n)] [CompactSpace Y]
    (h : Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0)) (q : Y) :
    ∃ p : ∀ n, X n, TendstoPointed p atTop q :=
  exists_tendstoPointed q h

/-- The **remark after Exercise 8.1.2** (p. 273): if `(X n, p n)` converges to `(Y, q)`, then for
large `n` the ball `B_r(p n)` has Gromov–Hausdorff distance at most `ε` from a set between the balls
of radius `r - ε` and `r + ε` about `q`. -/
theorem section_8_1_balls (h : TendstoPointed p atTop q) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ s : Set Y, closedBall q (r - ε) ⊆ s ∧ s ⊆ closedBall q (r + ε) ∧
      correspondenceEGHDist (closedBall (p n) r) s ≤ ENNReal.ofReal ε :=
  h.eventually_exists_set r hε

/-- **Exercise 8.1.3** (p. 273): if the limit is a length space, the balls `B_r(p n)` converge to
the closed ball of radius `r` about `q`. -/
theorem exercise_8_1_3 [IsLengthSpace Y] (h : TendstoPointed p atTop q) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ correspondenceEGHDist (ball (p n) r) (closedBall q r)) atTop (𝓝 0) :=
  h.tendsto_ball hr

/-- **Exercise 8.1.4** (p. 273): there are compact spaces `X n` that converge to a compact space `X`
such that no sequence of closed unit balls of the `X n` converges to a closed unit ball of `X`. -/
theorem exercise_8_1_4 : ∃ (X : ℕ → Type) (_ : ∀ n, MetricSpace (X n)) (Y : Type)
    (_ : MetricSpace Y), (∀ n, CompactSpace (X n)) ∧ CompactSpace Y ∧
      Tendsto (fun n ↦ correspondenceEGHDist (X n) Y) atTop (𝓝 0) ∧
      ∀ (x : ∀ n, X n) (y : Y),
        ¬ Tendsto (fun n ↦ correspondenceEGHDist (closedBall (x n) 1) (closedBall y 1)) atTop
          (𝓝 0) := by
  have hfin : Finite TwoPointSpace := Set.toFinite _
  have hc (n : ℕ) : NeZero (1 + 1 / ((n : ℝ) + 1)) := ⟨by positivity⟩
  exact ⟨fun n ↦ ScaledSpace (1 + 1 / ((n : ℝ) + 1)) TwoPointSpace, fun n ↦ inferInstance,
    TwoPointSpace, inferInstance, fun n ↦ inferInstance, inferInstance,
    not_tendsto_closedBall_example⟩

/-- **Exercise 8.1.5** (p. 273): there are a compact space `X` and two points `p`, `q` such that for
every `r > 0` the balls of radius `r` about `p` and `q` are isometric, but no isometry of `X` sends
`p` to `q`. -/
theorem exercise_8_1_5 : ∃ (X : Type) (_ : MetricSpace X) (p q : X), CompactSpace X ∧
    (∀ r > 0, Nonempty (ball p r ≃ᵢ ball q r)) ∧ ¬ ∃ e : X ≃ᵢ X, e p = q :=
  ⟨FivePointSpace, inferInstance, .pt 1, .pt 2, inferInstance,
    fun r _ ↦ FivePointSpace.nonempty_isometryEquiv_ball r, FivePointSpace.not_pointedIsometric⟩

/-- **Exercise 8.1.5, the consequence** (p. 273): for a compact space `X` with such points `p` and
`q`, the constant sequence `(X, q)` does not converge to `(X, p)`, although the balls of radius `r`
converge for every `r > 0`. -/
theorem exercise_8_1_5_consequence {X : Type*} [MetricSpace X] [CompactSpace X] {p q : X}
    (hball : ∀ r > 0, Nonempty (ball p r ≃ᵢ ball q r)) (hpq : ¬ ∃ e : X ≃ᵢ X, e p = q) :
    ¬ TendstoPointed (fun _ : ℕ ↦ q) atTop p ∧
      ∀ r > 0, Tendsto (fun _ : ℕ ↦ correspondenceEGHDist (ball q r) (ball p r)) atTop (𝓝 0) := by
  refine ⟨fun h ↦ hpq (h.pointedIsometric (tendstoPointed_const _ _)), fun r hr ↦ ?_⟩
  obtain ⟨e⟩ := hball r hr
  have h := e.symm.isApproxIsometry.correspondenceEGHDist_le
  simp only [mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h
  rw [h]
  exact tendsto_const_nhds

/-- The **remark before Definition 8.1.6** (p. 273): a sequence converges to a pointed space if and
only if it converges to the completion of the space. -/
theorem section_8_1_completion : TendstoPointed p atTop (q : UniformSpace.Completion Y) ↔
    TendstoPointed p atTop q :=
  tendstoPointed_completion_iff

/-- **Definition 8.1.6** (p. 273): the pointed spaces `(X, p)` and `(Y, q)` are isometric if there
is an isometry `X → Y` that sends `p` to `q`. -/
theorem definition_8_1_6 {X : Type*} [MetricSpace X] {p : X} :
    PointedIsometric p q ↔ ∃ e : X ≃ᵢ Y, e p = q := Iff.rfl

/-- **Theorem 8.1.7** (p. 273): let `(Y, q)` and `(Z, o)` be complete limits of a sequence of
pointed spaces, and let `Y` be boundedly compact. Then `(Y, q)` and `(Z, o)` are isometric as
pointed spaces. -/
theorem theorem_8_1_7 [ProperSpace Y] {Z : Type*} [MetricSpace Z] [CompleteSpace Z] {o : Z}
    (h : TendstoPointed p atTop q) (h' : TendstoPointed p atTop o) :
    ∃ e : Y ≃ᵢ Z, e q = o :=
  h.pointedIsometric h'

/-- **Exercise 8.1.8** (p. 274): a complete limit of boundedly compact spaces is boundedly
compact. -/
theorem exercise_8_1_8 [∀ n, ProperSpace (X n)] [CompleteSpace Y] (h : TendstoPointed p atTop q) :
    ProperSpace Y :=
  h.properSpace (.of_forall fun _ ↦ inferInstance)

/-- **Theorem 8.1.9** (p. 274): a complete limit of length spaces is a length space. -/
theorem theorem_8_1_9 [∀ n, IsLengthSpace (X n)] [CompleteSpace Y] (h : TendstoPointed p atTop q) :
    IsLengthSpace Y :=
  h.isLengthSpace (.of_forall fun _ ↦ inferInstance)

/-- **Theorem 8.1.10** (p. 274): let `(Z j, z j)` be a class of pointed metric spaces such that for
all `r > 0` and `ε > 0` the ball `B_r(z j)` has an `ε`-net of at most `N r ε` points, for all `j`.
Then every sequence of spaces in the class contains a subsequence that converges to a pointed metric
space, which can be taken boundedly compact. -/
theorem theorem_8_1_10 {J : Type*} {Z : J → Type*} [∀ j, MetricSpace (Z j)] (z : ∀ j, Z j)
    (N : ℝ → ℝ → ℕ) (h : ∀ r > 0, ∀ ε > 0, ∀ j, ∃ s : Finset (Z j), s.card ≤ N r ε ∧
      ∀ x ∈ ball (z j) r, ∃ y ∈ s, dist x y ≤ ε) (u : ℕ → J) :
    ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (q : Y),
      StrictMono φ ∧ TendstoPointed (fun n ↦ z (u (φ n))) atTop q := by
  refine UniformNets.exists_subseq_tendstoPointed (p := fun n ↦ z (u n)) fun r ε hε ↦
    ⟨N (max r 0 + 1) ε, .of_forall fun n ↦ ?_⟩
  obtain ⟨s, hs, hd⟩ := h (max r 0 + 1) (by positivity) ε hε (u n)
  exact ⟨s, hs, fun x hx ↦ hd x (closedBall_subset_ball (by linarith [le_max_left r 0]) hx)⟩

end MetricGeometry
