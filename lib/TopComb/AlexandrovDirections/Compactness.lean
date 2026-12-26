module

public import TopComb.AlexandrovDirections.UniformAngles
public import TopComb.AlexandrovLimits.PointedCompactness
public import TopComb.TangentCones.ConeBase
import TopComb.QuasiIsometries.SeparatedNets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The space of directions of a finite-dimensional Alexandrov space is compact

In an Alexandrov space of curvature at least `κ` and dimension at most `n`, a ball of radius `r`
contains at most `C / ε ^ n` points with mutual distances at least `ε * r`. If shortest paths from
`p` form pairwise angles of at least `ε`, then their points at a small distance `r` from `p` have
mutual distances of at least `ε * r / 4`. So the number of such paths is bounded, and the space of
directions is totally bounded.

## Main results

* `totallyBounded_shortestFrom_iff`: the space of shortest paths from `p` with the angle as distance
  is totally bounded if and only if the space of directions is compact.
* `IsAlexandrov.compactSpace_spaceOfDirections`: **the space of directions is compact.**
* `IsAlexandrov.isTangentCone_apex`: **the pointed spaces `(λX, p)` converge for `λ → ∞` to the
  Euclidean cone over the space of directions.**
* `IsAlexandrov.exists_abs_dist_logMap_sub_le`: the logarithmic map is nearly isometric near `p`.
* `IsAlexandrov.nonempty_spaceOfDirections_isometryEquiv`: the space of directions is determined by
  the tangent cone.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Section 10.9.1.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.PointedConvergence
open TopComb.AlexandrovSpaces
open scoped Topology ENNReal

namespace TopComb.AlexandrovDirections

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {p : X}

theorem isometry_direction : Isometry (direction : ShortestFrom p → SpaceOfDirections p) :=
  Isometry.of_dist_eq fun γ η => by rw [dist_direction, ShortestFrom.dist_eq]

/-- The space of shortest paths from `p`, with the angle as distance, is totally bounded if and only
if its completion, the space of directions, is compact. -/
theorem totallyBounded_shortestFrom_iff :
    TotallyBounded (univ : Set (ShortestFrom p)) ↔ CompactSpace (SpaceOfDirections p) := by
  rw [← totallyBounded_image_iff (isometry_direction (p := p)).isUniformInducing, image_univ]
  refine ⟨fun h => ⟨?_⟩, fun _ => isCompact_univ.totallyBounded.subset (subset_univ _)⟩
  rw [← denseRange_direction.closure_range]
  exact h.closure.isCompact_of_isClosed isClosed_closure

end Pseudo

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ ε : ℝ} {n : ℕ}

/-- Half of the angle bounds the distance of two points of the cone at the distance `a` from the
apex. -/
theorem half_mul_le_dist_mk_mk {X : Type*} [PseudoMetricSpace X] {p : X} {a : ℝ} (ha : 0 ≤ a)
    (ξ ζ : SpaceOfDirections p) :
    a * dist ξ ζ / 2 ≤ dist (mk 0 a ξ : TangentCone p) (mk 0 a ζ) := by
  have hd := dist_spaceOfDirections_le ξ ζ
  have h1 := dist_mk_mk_sq ha ha ξ ζ
  rw [angDist_eq_dist hd] at h1
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [h1]
  have h2 := cos_le_one_sub_mul_cos_sq (x := dist ξ ζ) (by rwa [abs_of_nonneg dist_nonneg])
  have h3 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_pos, pi_le_four]
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (dist ξ ζ))
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (by linarith : _ ≤ 1 - cos (dist ξ ζ)))
    (sq_nonneg a)
  nlinarith

/-- **Shortest paths from a point form a totally bounded space**, with the angle as distance, in an
Alexandrov space of finite dimension. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.totallyBounded_shortestFrom
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) ≤ n) (p : X) :
    TotallyBounded (univ : Set (ShortestFrom p)) := by
  refine Metric.totallyBounded_iff.2 fun ε' hε' => ?_
  obtain ⟨ε, hε, hε1, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε' :=
    ⟨min ε' 1, lt_min hε' one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨S, hS, hnet⟩ := QuasiIsometries.exists_pairwise_le_dist (ShortestFrom p) hε
  refine ⟨S, ?_, fun γ _ => ?_⟩
  swap
  · obtain ⟨η, h1, h2⟩ := hnet γ
    exact mem_iUnion₂.2 ⟨η, h1, h2.trans_le hεε'⟩
  by_contra hinf
  -- more paths than a small ball admits separated points
  obtain ⟨N, hN⟩ := exists_nat_gt ((5 * cosh (√(-κ) * (5 / 2))) ^ n / (ε / 4) ^ n)
  obtain ⟨s, hsS, hsN⟩ := (show S.Infinite from hinf).exists_subset_card_eq N
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ ∈ s, IsShortestOn γ.toFun (Icc 0 r) ∧ ∀ η ∈ s,
      ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r, |dist (γ.toFun a) (η.toFun b) -
        dist (mk 0 a (direction γ) : TangentCone p) (mk 0 b (direction η))| ≤ ε / 8 * (a + b) :=
    (Filter.eventually_all_finset s).2 fun γ _ => (eventually_isShortestOn γ).and
      ((Filter.eventually_all_finset s).2 fun η _ => eventually_abs_dist_sub_dist_mk_le
        (hasAngle_dist_direction_of_curvatureGE κ γ η) (by positivity))
  obtain ⟨r, hr, hr0, hr1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hsep : ∀ γ ∈ s, ∀ η ∈ s, γ ≠ η → ε / 4 * r ≤ dist (γ.toFun r) (η.toFun r) := by
    intro γ hγ η hη hne
    have h1 := (hr γ hγ).2 η hη r ⟨hr0.le, le_rfl⟩ r ⟨hr0.le, le_rfl⟩
    have h2 := half_mul_le_dist_mk_mk hr0.le (direction γ) (direction η)
    have h3 : ε ≤ dist (direction γ) (direction η) := by
      rw [dist_direction, ← ShortestFrom.dist_eq]
      exact hS (hsS hγ) (hsS hη) hne
    have h4 := mul_le_mul_of_nonneg_left h3 hr0.le
    linarith [(abs_le.1 h1).1]
  classical
  have hinj : InjOn (fun γ : ShortestFrom p => γ.toFun r) s := fun γ hγ η hη h => by
    by_contra hne
    have h1 := hsep γ hγ η hη hne
    rw [show γ.toFun r = η.toFun r from h, dist_self] at h1
    exact h1.not_gt (by positivity)
  have hcard := H.card_le_of_dimH_le κ hn (p := p) hr0 (ε := ε / 4) (by positivity) (by linarith)
    (s.image fun γ => γ.toFun r)
    (Finset.forall_mem_image.2 fun γ hγ => by
      rw [dist_comm, dist_source (hr γ hγ).1 hr0.le])
    (Finset.forall_mem_image.2 fun γ hγ => Finset.forall_mem_image.2 fun η hη hne =>
      hsep γ hγ η hη fun h => hne (by rw [h]))
  rw [Finset.card_image_of_injOn hinj, hsN] at hcard
  refine (hN.trans_le hcard).not_ge ?_
  have h3 : cosh (√(-κ) * (5 * r / 2)) ≤ cosh (√(-κ) * (5 / 2)) := by
    have h4 : 0 ≤ √(-κ) * (5 * r / 2) := by positivity
    have h5 : √(-κ) * (5 * r / 2) ≤ √(-κ) * (5 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)
    rw [cosh_le_cosh, abs_of_nonneg h4, abs_of_nonneg (h4.trans h5)]
    exact h5
  gcongr

/-! ### Compactness and the tangent cone -/

private theorem exists_nat_of_ne_top [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) :
    ∃ n : ℕ, dimH (univ : Set X) ≤ n := by
  rcases H.exists_dimH_eq X κ with h | ⟨n, h⟩
  · exact absurd h hX
  · exact ⟨n, h.le⟩

variable (κ) in
/-- **The space of directions is compact** at every point of an Alexandrov space of finite dimension
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 10.9.1). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.compactSpace_spaceOfDirections
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    CompactSpace (SpaceOfDirections p) :=
  have ⟨_, hn⟩ := exists_nat_of_ne_top (κ := κ) hX
  totallyBounded_shortestFrom_iff.1 (H.totallyBounded_shortestFrom hn p)

private theorem isCBBOn_closedBall [H : IsAlexandrov κ X] (p : X) :
    IsCBBOn (min κ 0) (closedBall p 1) :=
  (H.anti_curvature (min_le_left κ 0)).isCBBOn_univ.mono (subset_univ _)

variable (κ) in
/-- **The tangent cone exists and is the cone over the space of directions**: for a point `p` of an
Alexandrov space `X` of finite dimension, the pointed spaces `(λX, p)` converge for `λ → ∞` to the
Euclidean cone over the space of directions at `p`, with the apex as base point (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.9.3). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isTangentCone_apex
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) :
    IsTangentCone p (apex : TangentCone p) :=
  have ⟨_, hn⟩ := exists_nat_of_ne_top (κ := κ) hX
  isTangentCone_of_totallyBounded (isCBBOn_closedBall (κ := κ) p) (min_le_right _ _) one_pos
    (H.totallyBounded_shortestFrom hn p)

variable (κ) in
/-- **The logarithmic map is nearly isometric near every point** of an Alexandrov space of finite
dimension: it changes the distance of `x` and `y` at most by `ε * (dist x p + dist y p)` (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 10.9.4). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_abs_dist_logMap_sub_le
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ,
      |dist (logMap p x) (logMap p y) - dist x y| ≤ ε * (dist x p + dist y p) := by
  obtain ⟨n, hn⟩ := exists_nat_of_ne_top (κ := κ) hX
  obtain ⟨ρ, hρ, h⟩ := AlexandrovDirections.exists_abs_dist_logMap_sub_le
    (isCBBOn_closedBall (κ := κ) p) (min_le_right _ _) one_pos
    (H.totallyBounded_shortestFrom hn p) hε
  exact ⟨ρ, hρ.1, h⟩

/-- **The tangent cone determines the space of directions**: if `(λX, p)` converges for `λ → ∞` to
the Euclidean cone over a complete space `A` with distances at most `π`, and `X` is an Alexandrov
space of finite dimension, then `A` is isometric to the space of directions at `p`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.nonempty_spaceOfDirections_isometryEquiv
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) {p : X} {A : Type*} [MetricSpace A]
    [CompleteSpace A] (hA : ∀ x y : A, dist x y ≤ π) (h : IsTangentCone p (apex : KCone 0 A)) :
    Nonempty (SpaceOfDirections p ≃ᵢ A) := by
  have := H.compactSpace_spaceOfDirections κ hX p
  exact (pointedIsometric_apex_iff dist_spaceOfDirections_le hA).1
    ((H.isTangentCone_apex κ hX p).pointedIsometric h)

end Alexandrov

end TopComb.AlexandrovDirections
