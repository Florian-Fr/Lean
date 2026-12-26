module

public import TopComb.Globalization.ExceptionalSpaces
public import TopComb.Globalization.Toponogov
import TopComb.AlexandrovSpaces.Hinge
import TopComb.Globalization.OneDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The diameter of spaces of positive curvature

Let `κ > 0`, and let `X` be a complete length space of curvature at least `κ`, in the local sense.

* `isExceptional_of_lt_dist`: if `X` has two points at a distance greater than `π / √κ`, then `X`
  is isometric to the line, to the half-line, to a segment longer than `π / √κ` or to a circle
  longer than `2π / √κ`. In all other cases the diameter is at most `π / √κ`.
* `perimeter_le_of_forall_nhds`: apart from these exceptions, the perimeters of all triangles are at
  most `2π / √κ`.
* `isAlexandrov_iff_curvatureGE`: **the local and the global definition of Alexandrov spaces
  agree**: a complete geodesic space is an Alexandrov space of curvature at least `κ` if and only if
  it has curvature at least `κ` in the local sense and is not one of the exceptional spaces.
* `isGeodesicSpace_of_isCBBSpace`: in a complete length space that satisfies the comparison in the
  large any two points are joined by a shortest path.

These are Theorem 10.4.1 and Corollary 10.4.2 in D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001. The curvature condition in the local sense is the quadruple condition near
every point. It follows from the class `CurvatureGE κ X`, which also requires shortest paths between
near points (`exists_quadrupleOn_of_curvatureGE`).
-/

public section

open Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [MetricSpace X] {κ : ℝ}

/-! ### Geodesic spaces -/

/-- The comparison with a point of a side, in terms of cosines. -/
private theorem cos_mul_sin_le [IsCBBSpace κ X] (hκ : 0 < κ) {x y z m : X}
    (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cos (√κ * dist z m) * sin (√κ * (dist x m + dist m y)) ≤
      sin (√κ * dist m y) * cos (√κ * dist z x) + sin (√κ * dist x m) * cos (√κ * dist z y) := by
  have hs := sqrt_pos.2 hκ
  rcases (add_nonneg (dist_nonneg (x := x) (y := m)) (dist_nonneg (x := m) (y := y))).eq_or_lt
    with h0 | h0
  · have h1 : dist x m = 0 := by
      linarith [dist_nonneg (x := x) (y := m), dist_nonneg (x := m) (y := y)]
    have h2 : dist m y = 0 := by linarith
    simp [h1, h2]
  have h1 : 2 * dist z m ≤ dist x y + dist y z + dist z x := by
    linarith [dist_triangle z x m, dist_triangle_right z m y, dist_comm y z]
  have h2 : √κ * dist z m ≤ π := by linarith [mul_le_mul_of_nonneg_left h1 hs.le]
  have h3 := (cevianDist_le_iff_stewart (isModelTriangle_dist_add hm hp) dist_nonneg dist_nonneg
    h0 dist_nonneg h2).1 ((IsCBBSpace.isCBBOn univ).le_dist (mem_univ _) (mem_univ _) (mem_univ _)
      hm hp)
  generalize dist x m = p at *
  generalize dist m y = q at *
  generalize dist z m = r at *
  generalize dist z x = a at *
  generalize dist z y = b at *
  have hk : κ = √κ ^ 2 := (sq_sqrt hκ.le).symm
  simp only [hav_eq_div hκ.ne', curvatureSine_of_pos hκ, curvatureCosine_of_pos hκ] at h3
  have e : sin (√κ * p) + sin (√κ * q) - sin (√κ * (p + q)) =
      4 * (sin (√κ * ((p + q) / 2)) * sin (√κ * (p / 2)) * sin (√κ * (q / 2))) := by
    have e1 : √κ * p = 2 * (√κ * (p / 2)) := by ring
    have e2 : √κ * q = 2 * (√κ * (q / 2)) := by ring
    have e3 : √κ * (p + q) = 2 * (√κ * (p / 2)) + 2 * (√κ * (q / 2)) := by ring
    have e4 : √κ * ((p + q) / 2) = √κ * (p / 2) + √κ * (q / 2) := by ring
    rw [e1, e2, e3, e4]
    generalize √κ * (p / 2) = u
    generalize √κ * (q / 2) = v
    rw [sin_add, sin_add, sin_two_mul, sin_two_mul, cos_two_mul, cos_two_mul]
    linear_combination -4 * sin u * cos u * sin_sq_add_cos_sq v -
      4 * sin v * cos v * sin_sq_add_cos_sq u
  have h4 : 0 < 2 * κ * √κ := by positivity
  have h5 := mul_le_mul_of_nonneg_left h3 h4.le
  set S := sin (√κ * ((p + q) / 2)) * sin (√κ * (p / 2)) * sin (√κ * (q / 2))
  have l : 2 * κ * √κ * (sin (√κ * q) / √κ * ((1 - cos (√κ * a)) / 2 / κ) +
      sin (√κ * p) / √κ * ((1 - cos (√κ * b)) / 2 / κ) - 2 * (sin (√κ * ((p + q) / 2)) / √κ *
        (sin (√κ * (p / 2)) / √κ) * (sin (√κ * (q / 2)) / √κ))) =
      sin (√κ * q) * (1 - cos (√κ * a)) + sin (√κ * p) * (1 - cos (√κ * b)) - 4 * S := by
    simp only [S]
    field_simp
    rw [sq_sqrt hκ.le]
    ring
  have r : 2 * κ * √κ * (sin (√κ * (p + q)) / √κ * ((1 - cos (√κ * r)) / 2 / κ)) =
      sin (√κ * (p + q)) * (1 - cos (√κ * r)) := by
    field_simp
  rw [l, r] at h5
  linarith

/-- Let `σ 0` be a point of a shortest path that is nearest to `z`, at least on one side, and let
`σ u` be a point on the other side at a distance `u` greater than `π / (2√κ)`. Then `z` is nearer to
`σ u` than `σ 0`. -/
private theorem dist_lt_of_nearest [IsCBBSpace κ X] (hκ : 0 < κ) {σ : ℝ → X} {s₀ u : ℝ} {z : X}
    (hs₀ : 0 < s₀) (hu : π / 2 < √κ * u) (hσ : IsShortestOn σ (Icc (-s₀) u))
    (hz : 0 < dist z (σ 0)) (hzu : √κ * (dist z (σ 0) + u) < π)
    (hmin : ∀ s ∈ Icc 0 s₀, dist z (σ 0) ≤ dist z (σ (-s))) : dist z (σ u) < u := by
  by_contra! hcon
  have hk := sqrt_pos.2 hκ
  have hu0 : 0 < u := pos_of_mul_pos_right (by linarith [pi_pos]) hk.le
  have hK : 0 < √κ * dist z (σ 0) := mul_pos hk hz
  rw [mul_add] at hzu
  set C := cos (√κ * dist z (σ 0))
  set S := sin (√κ * u)
  set D := cos (√κ * u)
  have hC0 : 0 ≤ C := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩
  have hC1 : C < 1 := by
    have := strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hK.le, by linarith⟩ hK
    rwa [cos_zero] at this
  have hD : D < 0 := cos_neg_of_pi_div_two_lt_of_lt hu (by linarith)
  have hS1 : S ≤ 1 := sin_le_one _
  have hS0 : 0 ≤ S := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hε : 0 < -D * (1 - C) := mul_pos (by linarith) (by linarith)
  -- a small parameter
  obtain ⟨θ, hθ, h1, h2, h3, h4⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ √κ * s₀ ∧ θ < -D * (1 - C) ∧
      √κ * dist z (σ 0) + √κ * u + θ < π := by
    have h5 : 0 < π - (√κ * dist z (σ 0) + √κ * u) := by linarith
    refine ⟨min (min 1 (√κ * s₀)) (min (-D * (1 - C)) (π - (√κ * dist z (σ 0) + √κ * u)) / 2),
      by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · refine (min_le_right _ _).trans_lt ?_
      linarith [min_le_left (-D * (1 - C)) (π - (√κ * dist z (σ 0) + √κ * u))]
    · have := min_le_right (min 1 (√κ * s₀))
        (min (-D * (1 - C)) (π - (√κ * dist z (σ 0) + √κ * u)) / 2)
      linarith [min_le_right (-D * (1 - C)) (π - (√κ * dist z (σ 0) + √κ * u))]
  set s := θ / √κ
  have hs : √κ * s = θ := mul_div_cancel₀ _ hk.ne'
  have hs0 : 0 < s := div_pos hθ hk
  have hss : s ≤ s₀ := by rw [← hs] at h2; exact le_of_mul_le_mul_left h2 hk
  have m0 : (0 : ℝ) ∈ Icc (-s₀) u := ⟨by linarith, hu0.le⟩
  have ms : -s ∈ Icc (-s₀) u := ⟨by linarith, by linarith⟩
  have mu : u ∈ Icc (-s₀) u := ⟨by linarith, le_rfl⟩
  have e1 : dist (σ (-s)) (σ 0) = s := by rw [hσ _ ms _ m0, sub_zero, abs_neg, abs_of_pos hs0]
  have e2 : dist (σ 0) (σ u) = u := by rw [hσ _ m0 _ mu, zero_sub, abs_neg, abs_of_pos hu0]
  have e3 : dist (σ (-s)) (σ u) = s + u := by
    rw [hσ _ ms _ mu, abs_sub_comm, abs_of_pos (by linarith)]; ring
  have t1 := dist_triangle z (σ 0) (σ (-s))
  have t2 := dist_triangle z (σ 0) (σ u)
  rw [dist_comm (σ 0) (σ (-s)), e1] at t1
  rw [e2] at t2
  have hp : √κ * (dist (σ (-s)) (σ u) + dist (σ u) z + dist z (σ (-s))) < 2 * π := by
    rw [e3, dist_comm (σ u) z]
    have : s + u + dist z (σ u) + dist z (σ (-s)) ≤ 2 * (dist z (σ 0) + u + s) := by linarith
    have := mul_le_mul_of_nonneg_left this hk.le
    linarith
  have key := cos_mul_sin_le hκ (z := z) (by rw [e1, e2, e3]) hp
  rw [e1, e2, mul_add, hs, sin_add] at key
  have k1 : cos (√κ * dist z (σ (-s))) ≤ C := by
    refine strictAntiOn_cos.antitoneOn ⟨hK.le, by linarith⟩ ⟨by positivity, ?_⟩
      (mul_le_mul_of_nonneg_left (hmin s ⟨hs0.le, hss⟩) hk.le)
    have := mul_le_mul_of_nonneg_left t1 hk.le
    rw [mul_add, hs] at this
    linarith [mul_pos hk hu0]
  have k2 : cos (√κ * dist z (σ u)) ≤ D := by
    refine strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by positivity, ?_⟩
      (mul_le_mul_of_nonneg_left hcon hk.le)
    have := mul_le_mul_of_nonneg_left t2 hk.le
    rw [mul_add] at this
    linarith
  have k3 : θ / 2 ≤ sin θ := by
    have := sin_gt_sub_cube hθ
    nlinarith [mul_pos hθ hθ, pow_pos hθ 3]
  have k4 : 1 - θ ^ 2 / 2 ≤ cos θ := one_sub_sq_div_two_le_cos
  have k5 : S * cos (√κ * dist z (σ (-s))) ≤ S * C := mul_le_mul_of_nonneg_left k1 hS0
  have k6 : sin θ * cos (√κ * dist z (σ u)) ≤ sin θ * D :=
    mul_le_mul_of_nonneg_left k2 (by linarith)
  -- `sin θ (-D) (1 - C) ≤ C S (1 - cos θ) ≤ θ ^ 2 / 2`
  have k7 : sin θ * (-D * (1 - C)) ≤ C * S * (1 - cos θ) := by
    change C * (sin θ * D + cos θ * S) ≤ _ at key
    linarith
  have k8 : C * S * (1 - cos θ) ≤ 1 * (θ ^ 2 / 2) :=
    mul_le_mul (by nlinarith) (by linarith) (by linarith [cos_le_one θ]) zero_le_one
  have k9 : θ / 2 * (-D * (1 - C)) ≤ sin θ * (-D * (1 - C)) :=
    mul_le_mul_of_nonneg_right k3 hε.le
  have k10 : θ / 2 * θ < θ / 2 * (-D * (1 - C)) := mul_lt_mul_of_pos_left h3 (by linarith)
  linarith

/-- **Geodesic CBB(κ) spaces with a large distance.** Let `κ > 0`. A geodesic CBB(κ) space with two
points at a distance greater than `π / √κ` is isometric to an interval of the line or to a circle.
The space need not be complete, and the interval need not be closed. -/
theorem exists_isometry_or_addCircle_of_lt_dist [IsGeodesicSpace X] [IsCBBSpace κ X] (hκ : 0 < κ)
    {x y : X} (h : π / √κ < dist x y) :
    (∃ f : X → ℝ, Isometry f ∧ (range f).OrdConnected) ∨
      ∃ ℓ : ℝ, 0 < ℓ ∧ Nonempty (X ≃ᵢ AddCircle ℓ) := by
  have hk := sqrt_pos.2 hκ
  set ϖ := π / √κ
  have hϖ : √κ * ϖ = π := mul_div_cancel₀ _ hk.ne'
  have hϖ0 : 0 < ϖ := div_pos pi_pos hk
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
  obtain ⟨γ, γ1, -, -, -⟩ := exists_isShortestOn hg
  set b := dist x y / 2
  have hb : ϖ / 2 < b := by simp only [b]; linarith
  -- the shortest path, with parameter from the midpoint
  set σ : ℝ → X := fun t => γ (b + t)
  have hσ : IsShortestOn σ (Icc (-b) b) := by
    intro s hs t ht
    have e : dist x y = 2 * b := by simp only [b]; ring
    rw [e] at γ1
    rw [γ1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1; ring
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, ϖ / 2 < u ∧ u < b ∧ u < ϖ := by
    obtain ⟨u, h1, h2⟩ := exists_between (lt_min hb (by linarith : ϖ / 2 < ϖ))
    exact ⟨u, h1, h2.trans_le (min_le_left _ _), h2.trans_le (min_le_right _ _)⟩
  set l := min (b - u) (ϖ - u) / 3
  have hl : 0 < l := by
    have := lt_min (sub_pos.2 hu2) (sub_pos.2 hu3)
    positivity
  have hl1 : 3 * l ≤ b - u := by simp only [l]; linarith [min_le_left (b - u) (ϖ - u)]
  have hl2 : 3 * l ≤ ϖ - u := by simp only [l]; linarith [min_le_right (b - u) (ϖ - u)]
  have hu0 : 0 < u := by linarith
  have m0 : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have hπ : π / 2 < √κ * u := by
    rw [← hϖ, mul_div_assoc]; exact mul_lt_mul_of_pos_left hu1 hk
  -- the ball of radius `l` about the midpoint is contained in the path
  have key (z : X) (hz : dist (σ 0) z ≤ l) :
      ∃ t, |t| = dist (σ 0) z ∧ σ t = z := by
    obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := -b) (b := b)).exists_isMinOn ⟨0, m0⟩
      ((continuous_const.dist continuous_id).comp_continuousOn hσ.continuousOn :
        ContinuousOn (fun t => dist z (σ t)) (Icc (-b) b))
    have hd : dist z (σ t) ≤ l := (hmin m0).trans ((dist_comm _ _).trans_le hz)
    have ht' : |t| ≤ 2 * l := by
      have h1 := hσ _ ht _ m0
      rw [sub_zero] at h1
      rw [← h1]
      linarith [dist_triangle_left (σ t) (σ 0) z, dist_comm z (σ 0)]
    rcases (dist_nonneg (x := z) (y := σ t)).eq_or_lt with h0 | h0
    · have h1 : z = σ t := dist_eq_zero.1 h0.symm
      refine ⟨t, ?_, h1.symm⟩
      rw [h1, hσ _ m0 _ ht, zero_sub, abs_neg]
    exfalso
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht'
    have hK : √κ * (dist z (σ t) + u) < π := by
      rw [← hϖ]; exact mul_lt_mul_of_pos_left (by linarith) hk
    have sh (s) (hs : s ∈ Icc (-u) u) : t + s ∈ Icc (-b) b :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have sh' (s) (hs : s ∈ Icc (-u) u) : t - s ∈ Icc (-b) b :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have a1 := dist_lt_of_nearest hκ (σ := fun s => σ (t + s)) (z := z) hu0 hπ
      (fun s hs s' hs' => by
        rw [hσ _ (sh s hs) _ (sh s' hs')]; congr 1; ring) (by simpa using h0) (by simpa using hK)
      (fun s hs => by simpa using hmin (sh (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    have a2 := dist_lt_of_nearest hκ (σ := fun s => σ (t - s)) (z := z) hu0 hπ
      (fun s hs s' hs' => by
        rw [hσ _ (sh' s hs) _ (sh' s' hs'), abs_sub_comm]; congr 1; ring) (by simpa using h0)
      (by simpa using hK)
      (fun s hs => by simpa using hmin (sh s ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have a3 := hσ _ (sh u ⟨by linarith, le_rfl⟩) _ (sh' u ⟨by linarith, le_rfl⟩)
    rw [show t + u - (t - u) = 2 * u by ring, abs_of_pos (by linarith)] at a3
    linarith [dist_triangle_left (σ (t + u)) (σ (t - u)) z]
  have ml : l ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  have ml' : -l ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
  refine exists_isometry_or_addCircle κ (c := σ 0) (e := σ l) (e' := σ (-l)) hl ?_ ?_ ?_ ?_
  · rw [hσ _ m0 _ ml, zero_sub, abs_neg, abs_of_pos hl]
  · rw [hσ _ m0 _ ml', zero_sub, neg_neg, abs_of_pos hl]
  · rw [hσ _ ml _ ml', sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := key z hz
    rw [← ht] at hz ⊢
    obtain ⟨ht1, ht2⟩ := abs_le.1 hz
    have mt : t ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    rcases le_total 0 t with h0 | h0
    · left
      rw [hσ _ mt _ ml, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (by linarith)]
    · right
      rw [hσ _ mt _ ml', abs_of_nonpos h0, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      ring

/-! ### Complete spaces -/

private theorem isExceptional_of_isometry [CompleteSpace X] (hκ : 0 < κ) {x y : X}
    (h : π / √κ < dist x y) {f : X → ℝ} (hf : Isometry f) (hr : (range f).OrdConnected) :
    IsExceptional κ X := by
  refine ⟨hκ, ?_⟩
  have hc : IsClosed (range f) := hf.isClosedEmbedding.isClosed_range
  have e := hf.isometryEquivOnRange
  have hd : dist (f x) (f y) = dist x y := hf.dist_eq x y
  have hϖ0 : 0 < π / √κ := div_pos pi_pos (sqrt_pos.2 hκ)
  -- the translation of an interval, with or without a reflection
  have shift (a : ℝ) (s : Set ℝ) (hs : ∀ t, t ∈ range f ↔ t - a ∈ s) : Nonempty (X ≃ᵢ s) := by
    refine ⟨e.trans ⟨⟨fun t => ⟨t - a, (hs t).1 t.2⟩, fun t => ⟨t + a, (hs _).2 (by
      rw [add_sub_cancel_right]; exact t.2)⟩, fun t => by simp, fun t => by simp⟩, ?_⟩⟩
    exact Isometry.of_dist_eq fun u v => by simp [Subtype.dist_eq]
  have refl (a : ℝ) (s : Set ℝ) (hs : ∀ t, t ∈ range f ↔ a - t ∈ s) : Nonempty (X ≃ᵢ s) := by
    refine ⟨e.trans ⟨⟨fun t => ⟨a - t, (hs t).1 t.2⟩, fun t => ⟨a - t, (hs _).2 (by
      rw [sub_sub_cancel]; exact t.2)⟩, fun t => by simp, fun t => by simp⟩, ?_⟩⟩
    exact Isometry.of_dist_eq fun u v => dist_sub_left a (u : ℝ) v
  have hne : (range f).Nonempty := ⟨f x, x, rfl⟩
  by_cases hb : BddBelow (range f) <;> by_cases ha : BddAbove (range f)
  · have h1 : range f = Icc (sInf (range f)) (sSup (range f)) :=
      (subset_Icc_csInf_csSup hb ha).antisymm
        (hr.out (hc.csInf_mem hne hb) (hc.csSup_mem hne ha))
    set A := sInf (range f)
    set B := sSup (range f)
    refine Or.inr (Or.inr (Or.inl ⟨B - A, ?_, ?_⟩))
    · have hx : f x ∈ Icc A B := h1 ▸ mem_range_self x
      have hy : f y ∈ Icc A B := h1 ▸ mem_range_self y
      rw [← hd] at h
      exact h.trans_le (Real.dist_le_of_mem_Icc hx hy)
    · refine shift A _ fun t => ?_
      rw [h1, mem_Icc, mem_Icc, sub_nonneg, sub_le_sub_iff_right]
  · refine Or.inr (Or.inl (shift (sInf (range f)) _ fun t => ?_))
    rw [mem_Ici, sub_nonneg]
    refine ⟨fun ht => csInf_le hb ht, fun ht => ?_⟩
    obtain ⟨v, hv, hv'⟩ := not_bddAbove_iff.1 ha t
    exact hr.out (hc.csInf_mem hne hb) hv ⟨ht, hv'.le⟩
  · refine Or.inr (Or.inl (refl (sSup (range f)) _ fun t => ?_))
    rw [mem_Ici, sub_nonneg]
    refine ⟨fun ht => le_csSup ha ht, fun ht => ?_⟩
    obtain ⟨v, hv, hv'⟩ := not_bddBelow_iff.1 hb t
    exact hr.out hv (hc.csSup_mem hne ha) ⟨hv'.le, ht⟩
  · have hsurj : Function.Surjective f := fun t => by
      obtain ⟨v, hv, hv'⟩ := not_bddBelow_iff.1 hb t
      obtain ⟨w, hw, hw'⟩ := not_bddAbove_iff.1 ha t
      exact hr.out hv hw ⟨hv'.le, hw'.le⟩
    exact Or.inl ⟨⟨Equiv.ofBijective f ⟨hf.injective, hsurj⟩, hf⟩⟩

private theorem isExceptional_of_lt_dist_aux [CompleteSpace X] [IsGeodesicSpace X] [IsCBBSpace κ X]
    (hκ : 0 < κ) {x y : X} (h : π / √κ < dist x y) : IsExceptional κ X := by
  rcases exists_isometry_or_addCircle_of_lt_dist hκ h with ⟨f, hf, hr⟩ | ⟨ℓ, hℓ, ⟨e⟩⟩
  · exact isExceptional_of_isometry hκ h hf hr
  · refine ⟨hκ, Or.inr (Or.inr (Or.inr ⟨ℓ, ?_, ⟨e⟩⟩))⟩
    have h1 : dist (e x) (e y) ≤ |ℓ| / 2 := by
      rw [dist_eq_norm]; exact AddCircle.norm_le_half_period ℓ hℓ.ne'
    rw [e.dist_eq, abs_of_pos hℓ] at h1
    linarith

/-- **The diameter of complete length spaces of curvature at least `κ > 0`.** If the quadruple
condition holds near every point and there are two points at a distance greater than `π / √κ`, then
the space is isometric to the line, to the half-line, to a segment longer than `π / √κ`, or to a
circle longer than `2π / √κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.4.1.) -/
theorem isExceptional_of_lt_dist [CompleteSpace X] [IsLengthSpace X] (hκ : 0 < κ)
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) {x y : X} (h : π / √κ < dist x y) :
    IsExceptional κ X := by
  have := isCBBSpace_ultrapower hX
  have hY : IsExceptional κ (Ultrapower X) := isExceptional_of_lt_dist_aux hκ
    (x := Ultrapower.of x) (y := Ultrapower.of y) (by rwa [Ultrapower.dist_of])
  -- the ultrapower is proper, so `X` is proper
  have := hY.properSpace
  have : ProperSpace X := by
    have hc := (Ultrapower.isometry_of (X := X)).isClosedEmbedding
    refine ⟨fun p r => ?_⟩
    rw [← (Ultrapower.isometry_of (X := X)).preimage_closedBall]
    exact hc.isCompact_preimage (isCompact_closedBall _ _)
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  have hq := quadrupleOn_univ_of_forall_nhds hX
  have : IsCBBSpace κ X := isCBBSpace_iff_quadruple.2 fun p a b c =>
    hq p (mem_univ _) a (mem_univ _) b (mem_univ _) c (mem_univ _)
  exact isExceptional_of_lt_dist_aux hκ h

/-- **The diameter of complete length spaces of curvature at least `κ > 0`**: unless the space is
one of the exceptional one-dimensional spaces, all distances are at most `π / √κ`. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.4.1.) -/
theorem dist_le_of_forall_nhds [CompleteSpace X] [IsLengthSpace X] (hκ : 0 < κ)
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) (h : ¬ IsExceptional κ X) (x y : X) :
    dist x y ≤ π / √κ :=
  not_lt.1 fun hxy => h (isExceptional_of_lt_dist hκ hX hxy)

/-- A complete length space of curvature at least `κ > 0`, in the local sense, has a point pair at a
distance greater than `π / √κ` if and only if it is one of the exceptional spaces. -/
theorem isExceptional_iff_exists_lt_dist [CompleteSpace X] [IsLengthSpace X] (hκ : 0 < κ)
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) :
    IsExceptional κ X ↔ ∃ x y : X, π / √κ < dist x y :=
  ⟨IsExceptional.exists_lt_dist, fun ⟨_, _, h⟩ => isExceptional_of_lt_dist hκ hX h⟩

/-- **The perimeter of triangles** in a complete length space of curvature at least `κ > 0`, in the
local sense, is at most `2π / √κ`, unless the space is one of the exceptional one-dimensional
spaces. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.4.2.) -/
theorem perimeter_le_of_forall_nhds [CompleteSpace X] [IsLengthSpace X] (hκ : 0 < κ)
    (hX : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) (h : ¬ IsExceptional κ X) (x y z : X) :
    dist x y + dist y z + dist z x ≤ 2 * π / √κ := by
  have hk := sqrt_pos.2 hκ
  have := isCBBSpace_ultrapower hX
  -- the distances in the ultrapower are limits of distances in `X`
  have hd : ∀ u v : Ultrapower X, dist u v ≤ π / √κ :=
    Ultrapower.dist_le fun u v => dist_le_of_forall_nhds hκ hX h u v
  have : IsAlexandrov κ (Ultrapower X) :=
    (isAlexandrov_iff_of_pos hκ).2 ⟨inferInstance, inferInstance, inferInstance, hd⟩
  have := IsAlexandrov.perimeter_le κ (Ultrapower.of x) (Ultrapower.of y) (Ultrapower.of z)
  rw [Ultrapower.dist_of, Ultrapower.dist_of, Ultrapower.dist_of] at this
  rwa [le_div_iff₀' hk]

/-! ### Existence of shortest paths -/

/-- **Shortest paths exist in complete length spaces with the comparison in the large.** The
definition of a CBB(κ) space contains the existence of shortest paths between points at a distance
less than `π / √κ`. In a complete length space they then exist between all points: a space with
larger distances is one-dimensional, and if the distance of two points is `π / √κ`, then every third
point lies between them. -/
theorem isGeodesicSpace_of_isCBBSpace (κ : ℝ) [CompleteSpace X] [IsLengthSpace X]
    [h : IsCBBSpace κ X] : IsGeodesicSpace X := by
  rcases le_or_gt κ 0 with hκ | hκ
  · exact IsCBBSpace.isGeodesicSpace hκ
  have hX (x : X) : ∃ U ∈ 𝓝 x, QuadrupleOn κ U :=
    ⟨univ, Filter.univ_mem, fun p _ a _ b _ c _ => IsCBBSpace.quadruple⟩
  by_cases hE : IsExceptional κ X
  · have := hE.properSpace
    exact isGeodesicSpace_of_completeSpace
  have hk := sqrt_pos.2 hκ
  have seg {x y : X} (hxy : dist x y < π / √κ) : ∃ γ : ℝ → X, IsGeodesicSegment γ x y :=
    h.isCBBOn_univ.exists_isGeodesicSegment (mem_univ _) (mem_univ _) ((lt_div_iff₀' hk).1 hxy)
  refine ⟨fun x y => ?_⟩
  rcases (dist_le_of_forall_nhds hκ hX hE x y).lt_or_eq with hxy | hxy
  · exact seg hxy
  have h0 : 0 < π / √κ := div_pos pi_pos hk
  obtain ⟨z, h1, h2⟩ := exists_approx_midpoint x y (ε := π / √κ / 4) (by positivity)
  have h3 := perimeter_le_of_forall_nhds hκ hX hE x y z
  rw [mul_div_assoc, dist_comm y z, dist_comm z x] at h3
  have h4 : dist x z + dist z y = dist x y :=
    le_antisymm (by linarith) (dist_triangle x z y)
  obtain ⟨g₁, hg₁⟩ := seg (x := x) (y := z) (by linarith)
  obtain ⟨g₂, hg₂⟩ := seg (x := z) (y := y) (by linarith)
  obtain ⟨σ, s1, -, sx, sy⟩ := exists_isShortestOn_through hg₁ hg₂ h4
  have s2 : IsShortestOn (fun t => σ (t - dist x z)) (Icc 0 (dist x y)) := by
    intro s hs t ht
    rw [s1 _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      sub_sub_sub_cancel_right]
  have s3 := s2.isGeodesicSegment dist_nonneg
  rw [zero_sub, sx, ← h4, add_sub_cancel_left, sy] at s3
  exact ⟨_, s3⟩

/-- **A lower curvature bound in the large implies the smaller ones**, for complete length spaces.
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.6.9.) -/
theorem isCBBSpace_anti_curvature_of_completeSpace {κ' : ℝ} [CompleteSpace X] [IsLengthSpace X]
    [IsCBBSpace κ X] (hκ : κ' ≤ κ) : IsCBBSpace κ' X :=
  have := isGeodesicSpace_of_isCBBSpace (X := X) κ
  isCBBSpace_anti_curvature hκ

/-! ### The local and the global definition -/

/-- **The local definition of Alexandrov spaces.** A complete geodesic space of curvature at least
`κ`, in the local sense, is an Alexandrov space of curvature at least `κ`, unless `κ > 0` and the
space is isometric to the line, to the half-line, to a segment longer than `π / √κ` or to a circle
longer than `2π / √κ`. -/
theorem isAlexandrov_of_curvatureGE [CompleteSpace X] [IsGeodesicSpace X] [CurvatureGE κ X]
    (h : ¬ IsExceptional κ X) : IsAlexandrov κ X := by
  have h1 : IsCBBSpace κ X := isCBBSpace_of_curvatureGE
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (isAlexandrov_iff_of_nonpos hκ).2 ⟨inferInstance, h1⟩
  · exact (isAlexandrov_iff_of_pos hκ).2 ⟨inferInstance, inferInstance, h1, fun x y =>
      not_lt.1 fun hxy => h (isExceptional_of_lt_dist_aux hκ hxy)⟩

/-- For `κ ≤ 0` a complete geodesic space of curvature at least `κ`, in the local sense, is an
Alexandrov space of curvature at least `κ`. There are no exceptions. -/
theorem isAlexandrov_of_curvatureGE_of_nonpos [CompleteSpace X] [IsGeodesicSpace X]
    [CurvatureGE κ X] (hκ : κ ≤ 0) : IsAlexandrov κ X :=
  isAlexandrov_of_curvatureGE fun h => h.1.not_ge hκ

/-- **The local and the global definition of Alexandrov spaces agree.** A complete geodesic space is
an Alexandrov space of curvature at least `κ`, with the comparison for all triangles and the bound
for the diameter, if and only if it has curvature at least `κ` in the local sense and is not one of
the exceptional one-dimensional spaces. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Chapter 10, p. 351, Theorems 10.3.1 and 10.4.1.) -/
theorem isAlexandrov_iff_curvatureGE [CompleteSpace X] [IsGeodesicSpace X] :
    IsAlexandrov κ X ↔ CurvatureGE κ X ∧ ¬ IsExceptional κ X :=
  ⟨fun h => ⟨inferInstance, fun h' => h'.not_isAlexandrov h⟩,
    fun ⟨_, h⟩ => isAlexandrov_of_curvatureGE h⟩

/-- **The local definition of Alexandrov spaces, for complete locally compact length spaces.** -/
theorem isAlexandrov_of_curvatureGE_of_locallyCompact [CompleteSpace X] [LocallyCompactSpace X]
    [IsLengthSpace X] [CurvatureGE κ X] (h : ¬ IsExceptional κ X) : IsAlexandrov κ X :=
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  isAlexandrov_of_curvatureGE h

end TopComb.Globalization
