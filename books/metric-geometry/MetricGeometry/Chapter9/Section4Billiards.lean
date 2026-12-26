module

public import TopComb.Billiards.Overview

/-!
# Chapter 9, Section 4: semi-dispersing billiards

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, Section 9.4, pp. 341–349: Definition
9.4.1, Exercises 9.4.3 and 9.4.6, Theorem 9.4.4 for two walls, and the statements in the text on
systems of balls and on the development of trajectories.

The book considers a complete Riemannian manifold `M` of nonpositive curvature. Here `M` is a
Euclidean space, or more generally a real Hilbert space, `E`. The walls are a family `B` of convex
sets in `E`. The interval of times `I` may be infinite. Hypotheses of the book that are not used,
for instance that there are finitely many walls or that their boundaries are smooth, are stated only
where they are used.
-/

@[expose] public section

open Set Filter Topology TauCeti TopComb.Billiards
open scoped RealInnerProductSpace

universe u

namespace MetricGeometry

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} {B : ι → Set E}
  {γ : ℝ → E} {a b : ℝ}

/-- **Definition 9.4.1** (p. 343). The billiard table is the closure of the complement of the walls.
Let the walls be closed convex sets with interior points and smooth boundaries. A curve `γ` is a
billiard trajectory if it is in the table and near every time `t` it is straight on both sides of
`t`, with unit velocities `u` and `v`, where `u = v` or `γ t` is in the boundary of a wall and `u`
and `v` have equal projections onto the tangent plane of the wall. Trajectories that hit several
walls at the same time are not excluded. -/
theorem definition_9_4_1 [CompleteSpace E] {I : Set ℝ} (hI : I.OrdConnected)
    (hB : ∀ i, Convex ℝ (B i)) (hcl : ∀ i, IsClosed (B i)) (hne : ∀ i, (interior (B i)).Nonempty)
    (hsm : ∀ i, ∀ w ∈ frontier (B i), IsSmoothAt (B i) w) :
    IsTrajectoryOn B γ I ↔ (∀ t ∈ I, γ t ∈ closure (⋃ i, B i)ᶜ) ∧
      ∀ t ∈ I, ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        (∀ᶠ s in 𝓝[I ∩ Iic t] t, γ s = γ t + (s - t) • u) ∧
        (∀ᶠ s in 𝓝[I ∩ Ici t] t, γ s = γ t + (s - t) • v) ∧
        (u = v ∨ ∃ i, γ t ∈ frontier (B i) ∧ ∀ ν, IsOuterNormal (B i) (γ t) ν →
          (ℝ ∙ ν)ᗮ.starProjection u = (ℝ ∙ ν)ᗮ.starProjection v) := by
  rw [isTrajectoryOn_iff_of_isSmoothAt hI hB hcl hne hsm]
  simp only [HasVelocitiesAt, and_assoc, table]

/-- **Definition 9.4.1** (p. 343), smooth walls: a convex set with interior points that is given
near the boundary point `w` by an inequality `f ≤ f w`, where `f` has the gradient `g ≠ 0` at `w`,
has a unique unit outer normal at `w`, that is, a tangent plane. -/
theorem definition_9_4_1_smooth [CompleteSpace E] {C : Set E} (hC : Convex ℝ C)
    (hne : (interior C).Nonempty) {w g : E} (hw : w ∈ frontier C) {f : E → ℝ}
    (hf : HasGradientAt f g w) (hg : g ≠ 0) (hfC : ∀ᶠ z in 𝓝 w, z ∈ C ↔ f z ≤ f w) :
    ∃! ν, ‖ν‖ = 1 ∧ ∀ z ∈ C, ⟪ν, z - w⟫ ≤ 0 := by
  obtain ⟨ν, hν, h⟩ := isSmoothAt_of_hasGradientAt hC hne hw.2 hf hg
    (hfC.mono fun z hz h ↦ hz.2 h.le)
  exact ⟨ν, ⟨hν.1, hν.2⟩, fun ν' hν' ↦ h ν' ⟨hν'.1, hν'.2⟩⟩

/-- **Definition 9.4.1** (p. 343), addition: on a compact interval a trajectory is a broken line
with finitely many break points, and it has unit speed. -/
theorem definition_9_4_1_piecewise (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) :
    (collisionTimes γ (Icc a b)).Finite ∧ HasUnitSpeedOn γ (Icc a b) ∧
      ∃ (N : ℕ) (T : ℕ → ℝ) (C : ℕ → Set E) (u : ℕ → E), IsItinerary B γ a b N T C u :=
  ⟨h.finite_collisionTimes, h.hasUnitSpeedOn hab, h.exists_isItinerary hab⟩

/-- **Definition 9.4.1** (p. 343), addition: the law of reflection by lengths. A path runs from `x`
to the point `w` of the convex wall `C` with the velocity `u`, and from `w` to `y` with the velocity
`v`. Among the paths from `x` to `y` through a point of `C` it is a shortest one if and only if
`u = v` or it is reflected at `w`. -/
theorem definition_9_4_1_length {C : Set E} (hC : Convex ℝ C) {x y w u v : E} (hw : w ∈ C) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : w - x = r • u)
    (hy : y - w = s • v) :
    (∀ z ∈ C, dist x w + dist w y ≤ dist x z + dist z y) ↔ u = v ∨ ReflectsAt C w u v :=
  isMinOn_dist_add_dist_iff_reflectsAt hC hw hr hs hu hv hx hy

/-- Text on p. 342: **systems of balls as billiards.** For balls with masses `m i` and radii `r i`
in a Euclidean space `V` a configuration is a point in the space of all centers, with the scalar
product of the kinetic energy. The system moves with kinetic energy `1`, freely and with elastic
collisions of pairs of balls, if and only if this point is on a billiard trajectory outside the
cylinders `ballWall V m r (i, j)`. -/
theorem text_9_4_balls {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {m r : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    (∀ v w : Fin n → V, ⟪configPoint m v, configPoint m w⟫ = ∑ i, m i * ⟪v i, w i⟫) ∧
    (∀ (a : Fin n → V) (p : BallPair (Fin n)), configPoint m a ∈ ballWall V m r p ↔
      dist (a p.1.1) (a p.1.2) ≤ r p.1.1 + r p.1.2) ∧
    ∀ (a : ℝ → Fin n → V) (I : Set ℝ),
      IsTrajectoryOn (ballWall V m r) (fun t ↦ configPoint m (a t)) I ↔
        (∀ t ∈ I, ∀ i j, i < j → r i + r j ≤ dist (a t i) (a t j)) ∧ ∀ t ∈ I, ∃ v v' : Fin n → V,
          ∑ i, m i * ‖v i‖ ^ 2 = 1 ∧ ∑ i, m i * ‖v' i‖ ^ 2 = 1 ∧
          (∀ i, ∀ᶠ s in 𝓝[I ∩ Iic t] t, a s i = a t i + (s - t) • v i) ∧
          (∀ i, ∀ᶠ s in 𝓝[I ∩ Ici t] t, a s i = a t i + (s - t) • v' i) ∧
          (v = v' ∨ ∃ i j, i < j ∧ IsElasticCollision m r i j (a t) v v') :=
  ⟨inner_configPoint hm, fun _ _ ↦ configPoint_mem_ballWall_iff hm,
    fun _ _ ↦ isTrajectoryOn_configPoint_iff hm hr⟩

/-- Text on p. 342: the elastic collision of two balls is determined by the conservation of momentum
and energy, for a force in the direction of the line through the centers. -/
theorem text_9_4_collision {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {m r : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) {i j : Fin n} {a v v' : Fin n → V} :
    IsElasticCollision m r i j a v v' ↔ dist (a i) (a j) = r i + r j ∧
      ⟪v i - v j, a i - a j⟫ < 0 ∧ v i ≠ v' i ∧
      m i • v i + m j • v j = m i • v' i + m j • v' j ∧
      m i * ‖v i‖ ^ 2 + m j * ‖v j‖ ^ 2 = m i * ‖v' i‖ ^ 2 + m j * ‖v' j‖ ^ 2 ∧
      (∃ α : ℝ, v' i - v i = α • (a i - a j)) ∧ ∀ k, k ≠ i → k ≠ j → v' k = v k :=
  isElasticCollision_iff hm hr

/-- Text on p. 345, the **main construction**: a trajectory `γ` on `[a, b]` hits a sequence `C` of
walls. Copies of the space, glued in a row along these walls, form a complete CAT(0) space `X`. The
development `δ` of the trajectory, which changes to the next copy at every collision, is a shortest
path in `X`. -/
theorem text_9_4_development [CompleteSpace E] (hB : ∀ i, Convex ℝ (B i))
    (hcl : ∀ i, IsClosed (B i)) (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) :
    ∃ (N : ℕ) (T : ℕ → ℝ) (C : ℕ → Set E) (u : ℕ → E) (_ : IsItinerary B γ a b N T C u)
      (X : Type u) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : IsCATZeroSpace X) (j : ℕ → E → X)
      (_ : IsDevelopment C N j) (δ : ℝ → X),
      (∀ k ≤ N, ∀ s ∈ Icc (T k) (T (k + 1)), δ s = j k (γ s)) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, dist (δ s) (δ t) = |s - t| :=
  h.exists_development hB hcl hab

/-- Text on p. 348: the length `b - a` of a trajectory from `γ a` to `γ b` is at most the sum of the
distances of these points from any point `z` of the intersection of the walls. -/
theorem text_9_4_length (h : IsTrajectoryOn B γ (Icc a b)) (hab : a < b) {z : E}
    (hz : ∀ i, z ∈ B i) : eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a) ∧
      b - a ≤ dist (γ a) z + dist z (γ b) :=
  ⟨h.eVariationOn_eq hab, h.sub_le_dist_add_dist hab.le hz⟩

/-- **Exercise 9.4.3** (p. 347). The nondegeneracy condition holds for every system of balls in
`ℝ³`: there is a number `c` such that for all sufficiently small `ε` a point that is `ε`-close to
all walls in a set `J` is `c ε`-close to the intersection of these walls. -/
theorem exercise_9_4_3 {n : ℕ} {m r : Fin n → ℝ} (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i) :
    ∃ c ε₀ : ℝ, 0 < ε₀ ∧ ∀ J : Set (BallPair (Fin n)), J.Nonempty → ∀ ε, 0 < ε → ε < ε₀ → ∀ p,
      (∀ i ∈ J, ∃ y ∈ ballWall (EuclideanSpace ℝ (Fin 3)) m r i, dist p y ≤ ε) →
      ∃ z ∈ ⋂ i ∈ J, ballWall (EuclideanSpace ℝ (Fin 3)) m r i, dist p z ≤ c * ε :=
  isNondegenerate_ballWall hm hr

/-- **Theorem 9.4.4** (p. 347) for two walls. If two convex walls satisfy the nondegeneracy
condition then there is a number `P` such that every point `p` of the table has a neighborhood `U`
for which every trajectory segment in `U` has at most `P` collisions. -/
theorem theorem_9_4_4 {B₁ B₂ : Set E} (h₁ : Convex ℝ B₁) (h₂ : Convex ℝ B₂)
    (hnd : IsNondegenerate ![B₁, B₂]) :
    ∃ P : ℕ, ∀ p ∈ table ![B₁, B₂], ∃ U ∈ 𝓝 p, ∀ (γ : ℝ → E) (a b : ℝ),
      IsTrajectoryOn ![B₁, B₂] γ (Icc a b) → MapsTo γ (Icc a b) U →
        (collisionTimes γ (Icc a b)).encard ≤ P := by
  obtain ⟨P, hP⟩ := exists_nhds_encard_collisionTimes_le (B := ![B₁, B₂]) (by simp)
    (fun i ↦ by fin_cases i <;> assumption) hnd
  refine ⟨P, fun p _ ↦ ?_⟩
  obtain ⟨U, hU, h⟩ := hP p
  exact ⟨U, hU, fun γ a b ↦ h γ _ ordConnected_Icc⟩

/-- **Theorem 9.4.4** (p. 347) for two walls, with explicit constants. If the nondegeneracy
condition holds with the constant `c` for all `ε < ε₀`, then a trajectory at the times in an
interval `I` that stays in a ball with radius `ε₀ / 2` has at most `2 (c + 1)² + 4` collisions. -/
theorem theorem_9_4_4_explicit {B₁ B₂ : Set E} (h₁ : Convex ℝ B₁) (h₂ : Convex ℝ B₂) {c ε₀ : ℝ}
    (hnd : IsNondegenerateWith ![B₁, B₂] c ε₀) {I : Set ℝ} (hI : I.OrdConnected)
    (h : IsTrajectoryOn ![B₁, B₂] γ I) {p : E} (hU : ∀ t ∈ I, dist (γ t) p < ε₀ / 2) :
    (collisionTimes γ I).encard ≤ ⌊2 * (c + 1) ^ 2 + 4⌋₊ :=
  h.encard_collisionTimes_le_of_mapsTo_ball (by simp) (fun i ↦ by fin_cases i <;> assumption) hnd hI
    hU

/-- **Exercise 9.4.6** (p. 347), two balls in `ℝ³`, part 1: there is at most one collision in
infinite time. The masses and the radii are arbitrary. -/
theorem exercise_9_4_6_le {m r : Fin 2 → ℝ} {a : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3)}
    (h : IsTrajectoryOn (ballWall _ m r) (fun t ↦ configPoint m (a t)) univ) :
    (collisionTimes (fun t ↦ configPoint m (a t)) univ).encard ≤ 1 :=
  encard_collisionTimes_two_balls_le_one ordConnected_univ h

/-- **Exercise 9.4.6** (p. 347), two balls in `ℝ³`, part 2: for balls of equal masses `μ` and equal
radii `ρ` one collision is possible. -/
theorem exercise_9_4_6_exists {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ a : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 3),
      IsTrajectoryOn (ballWall _ (fun _ ↦ μ) fun _ ↦ ρ) (fun t ↦ configPoint (fun _ ↦ μ) (a t))
        univ ∧
      (collisionTimes (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ).encard = 1 := by
  obtain ⟨a, h1, h2⟩ := exists_isTrajectoryOn_two_balls (V := EuclideanSpace ℝ (Fin 3)) hμ hρ
  exact ⟨a, h1, by rw [h2, encard_singleton]⟩

/-- **Exercise 9.4.6** (p. 347), three balls in `ℝ³`: for balls of equal masses `μ` and equal radii
`ρ` four collisions are possible. That there are never more than four is not proved here. -/
theorem exercise_9_4_6_three {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ a : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3),
      IsTrajectoryOn (ballWall _ (fun _ ↦ μ) fun _ ↦ ρ) (fun t ↦ configPoint (fun _ ↦ μ) (a t))
        univ ∧
      (collisionTimes (fun t ↦ configPoint (fun _ ↦ μ) (a t)) univ).encard = 4 :=
  exists_isTrajectoryOn_three_balls (e := EuclideanSpace.single 0 1)
    (f := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) hμ hρ

end MetricGeometry
