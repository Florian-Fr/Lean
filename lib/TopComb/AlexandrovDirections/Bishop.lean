module

public import TopComb.AlexandrovDirections.Structure
public import TopComb.AlexandrovDirections.Logarithm
public import TopComb.AlexandrovVolume.SpaceFormVolume
public import TopComb.HyperbolicPlane.Area
public import TopComb.HyperbolicPlane.SphericalTriangles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bishop's inequality for Alexandrov spaces

Let `X` be an Alexandrov space of curvature at least `κ` and dimension `n`, and `p ∈ X`. The space
of constant curvature `κ` and dimension `n` is the `κ`-cone over the unit sphere of `ℝⁿ`.

* `IsAlexandrov.exists_dist_le_model`: **there is a noncontracting map from `X` to the space of
  constant curvature that preserves the distances from `p`.** It is the composition of the
  logarithmic map with the `κ`-cone over a noncontracting map from the space of directions to the
  sphere, which exists by induction on the dimension.
* `IsAlexandrov.measure_ball_le_modelVolume`: **Bishop's inequality**: the volume of a ball in `X`
  is at most the volume of a ball of the same radius in the space of constant curvature.
* `IsAlexandrov.measure_univ_le_sphere`: for `κ > 0` the volume of `X` is at most the volume of the
  sphere of curvature `κ`.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 10.6.8, Corollary
10.6.9 and Proposition 10.6.10.
-/

@[expose] public section

open Real Set Metric TauCeti MeasureTheory Measure TopComb.LengthSpaces TopComb.MetricCones
open TopComb.MetricAngles TopComb.MetricCones.KCone TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.AlexandrovVolume TopComb.Discontinuity TopComb.MetricConvergence
open TopComb.HyperbolicPlane
open scoped ENNReal

namespace TopComb.AlexandrovDirections

/-! ### Noncontracting maps -/

section Maps

variable {A B : Type*} [MetricSpace A] [MetricSpace B] {κ : ℝ}

/-- The cone over a noncontracting map is noncontracting. -/
theorem dist_mk_mk_le_of_dist_le (hB : ∀ x y : B, dist x y ≤ π) {g : A → B}
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) {r s : ℝ} (hr : 0 ≤ r) (hr' : √κ * r ≤ π)
    (hs : 0 ≤ s) (hs' : √κ * s ≤ π) (x y : A) :
    dist (mk κ r x) (mk κ s y) ≤ dist (mk κ r (g x)) (mk κ s (g y)) := by
  rw [dist_mk_mk hr hr' hs hs', dist_mk_mk hr hr' hs hs',
    angDist_eq_dist ((hg x y).trans (hB _ _)), angDist_eq_dist (hB _ _)]
  exact sideDist_le_sideDist hr hr' hs hs' dist_nonneg (hg x y) (hB _ _)

variable {X : Type*} [MetricSpace X] [H : IsAlexandrov κ X]

/-- A noncontracting map from the space of directions at `p` to a space `B` with distances at most
`π` gives a noncontracting map from an Alexandrov space to the `κ`-cone over `B`. It preserves the
distances from `p`. -/
theorem exists_dist_le_kCone (p : X) (hB : ∀ x y : B, dist x y ≤ π) {g : SpaceOfDirections p → B}
    (hg : ∀ x y, dist x y ≤ dist (g x) (g y)) :
    ∃ f : X → KCone κ B, f p = apex ∧ (∀ x, dist (f p) (f x) = dist p x) ∧
      ∀ x y, dist x y ≤ dist (f x) (f y) := by
  classical
  have := H.isGeodesicSpace
  obtain ⟨L, hL⟩ := exists_isLogMap κ p
  have h1 (x : X) (hx : x ≠ p) : ∃ ξ, L x = mk κ (dist p x) ξ :=
    let ⟨γ, _, h⟩ := hL.exists_eq_mk x hx
    ⟨_, h⟩
  choose ξ hξ using h1
  let f : X → KCone κ B := fun x => if hx : x = p then apex else mk κ (dist p x) (g (ξ x hx))
  have hp : f p = apex := dite_eq_left rfl
  have hf (x : X) (hx : x ≠ p) : f x = mk κ (dist p x) (g (ξ x hx)) := dite_eq_right hx
  have hr (x : X) : √κ * dist p x ≤ π := H.sqrt_mul_dist_le _ _
  have h2 (x : X) : dist (f p) (f x) = dist p x := by
    rw [hp, dist_apex_left]
    by_cases hx : x = p
    · rw [hx, hp, radius_apex, dist_self]
    · rw [hf x hx, radius_mk dist_nonneg (hr x)]
  refine ⟨f, hp, h2, fun x y => ?_⟩
  by_cases hx : x = p
  · rw [hx, h2]
  by_cases hy : y = p
  · rw [hy, dist_comm, dist_comm (f x), h2]
  refine (hL.dist_le x y).trans ?_
  rw [hξ x hx, hξ y hy, hf x hx, hf y hy]
  exact dist_mk_mk_le_of_dist_le hB hg dist_nonneg (hr x) dist_nonneg (hr y) _ _

end Maps

/-- The unit sphere of `ℝ¹` is a pair of points at distance `π`. -/
theorem isAntipodalPair_angSphere_one :
    IsAntipodalPair (AngSphere (EuclideanSpace ℝ (Fin 1))) := by
  have h : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  exact IsAntipodalPair.angSphere_real.of_isometryEquiv
    (AngSphere.mapEquiv ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr h)).repr)

universe u

private theorem exists_dist_le_aux (n : ℕ) : ∀ (X : Type u) [MetricSpace X] (κ : ℝ)
    [IsAlexandrov κ X], dimH (univ : Set X) = n → ∀ p : X,
    ∃ f : X → KCone κ (AngSphere (EuclideanSpace ℝ (Fin n))), f p = apex ∧
      (∀ x, dist (f p) (f x) = dist p x) ∧ ∀ x y, dist x y ≤ dist (f x) (f y) := by
  induction n with
  | zero =>
    intro X _ κ H hn p
    have := H.subsingleton_of_dimH_eq_zero (by simpa using hn)
    exact ⟨fun _ => apex, rfl, fun x => by rw [Subsingleton.elim x p, dist_self, dist_self],
      fun x y => by rw [Subsingleton.elim x y, dist_self, dist_self]⟩
  | succ n ih =>
    intro X _ κ H hn p
    have hX : dimH (univ : Set X) ≠ ⊤ := by rw [hn]; exact ENNReal.natCast_ne_top _
    suffices h : ∃ g : SpaceOfDirections p → AngSphere (EuclideanSpace ℝ (Fin (n + 1))),
        ∀ x y, dist x y ≤ dist (g x) (g y) from
      let ⟨_, hg⟩ := h
      exists_dist_le_kCone p AngSphere.dist_le_pi hg
    rcases n with _ | n
    · -- one or two directions
      rcases H.spaceOfDirections_of_dimH_eq_one (by simpa using hn) p with ⟨ξ, hξ⟩ | h
      · obtain ⟨x, -⟩ := isAntipodalPair_angSphere_one
        exact ⟨fun _ => x, fun ξ ζ => by rw [hξ ξ, hξ ζ, dist_self, dist_self]⟩
      · obtain ⟨e⟩ := h.nonempty_equiv isAntipodalPair_angSphere_one
        exact ⟨e, fun ξ ζ => (e.dist_eq ξ ζ).ge⟩
    · have h1 := H.isAlexandrov_spaceOfDirections κ hX
        (by rw [hn]; norm_cast; exact fun h => by omega) p
      obtain ⟨e⟩ := nonempty_suspension_sphere n
      rcases isEmpty_or_nonempty (SpaceOfDirections p) with h2 | ⟨⟨ξ⟩⟩
      · exact ⟨h2.elim, h2.elim⟩
      · obtain ⟨g, -, -, hg⟩ := ih (SpaceOfDirections p) 1 (H.dimH_spaceOfDirections hn p) ξ
        exact ⟨fun ζ => e (g ζ), fun ζ ζ' => (hg ζ ζ').trans (e.dist_eq _ _).ge⟩

end TopComb.AlexandrovDirections

namespace TopComb.AlexandrovSpaces.IsAlexandrov

open TopComb.AlexandrovDirections

variable {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X] {n : ℕ}
include H

/-- **A noncontracting map to the space of constant curvature** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 10.6.10): an `n`-dimensional Alexandrov space of curvature
at least `κ` has a noncontracting map to the `n`-dimensional space of constant curvature `κ` that
preserves the distances from a given point `p`. The space of constant curvature is the `κ`-cone over
the unit sphere of `ℝⁿ`, and `p` goes to the apex. -/
theorem exists_dist_le_model (hn : dimH (univ : Set X) = n) (p : X) :
    ∃ f : X → KCone κ (AngSphere (EuclideanSpace ℝ (Fin n))), f p = apex ∧
      (∀ x, dist (f p) (f x) = dist p x) ∧ ∀ x y, dist x y ≤ dist (f x) (f y) :=
  exists_dist_le_aux n X κ hn p

variable [MeasurableSpace X] [BorelSpace X]

variable (κ) in
/-- **Bishop's inequality** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.6.8): in an Alexandrov space of curvature at least `κ` and dimension at most `n` the
`n`-dimensional volume of a ball of radius `r` is at most the volume of a ball of radius `r` in the
`n`-dimensional space of constant curvature `κ`. -/
theorem measure_ball_le_modelVolume (hn : dimH (univ : Set X) ≤ n) (p : X) (r : ℝ) :
    μHE[n] (ball p r) ≤ modelVolume κ n r := by
  rcases hn.lt_or_eq with hn | hn
  · have h : μHE[n] (univ : Set X) = 0 := by
      have h1 := hausdorffMeasure_of_dimH_lt (d := (n : NNReal)) (by simpa using hn)
      rw [euclideanHausdorffMeasure_def, smul_apply]
      exact (congrArg _ h1).trans (smul_zero _)
    rw [measure_mono_null (subset_univ _) h]
    exact zero_le
  · obtain ⟨f, h0, h1, h2⟩ := H.exists_dist_le_model hn p
    have h := euclideanHausdorffMeasure_le_of_locally_dist_le (f := f) (s := ball p r)
      (t := ball (apex : KCone κ (AngSphere (EuclideanSpace ℝ (Fin n)))) r) (K := 1) n one_pos
      one_pos (fun x hx => by rwa [mem_ball', ← h0, h1, ← mem_ball'])
      fun x _ y _ _ => by simpa using h2 x y
    rwa [one_pow, ENNReal.ofReal_one, one_mul] at h

end TopComb.AlexandrovSpaces.IsAlexandrov

namespace TopComb.AlexandrovDirections

/-- For `κ > 0` a ball of radius at least `π / √κ` in the `n`-dimensional sphere of curvature `κ`
has the full volume, which is `√κ ^ n` times smaller than that of the unit sphere of `ℝⁿ⁺¹`. -/
theorem modelVolume_eq_sphere {κ r : ℝ} {n : ℕ} (hκ : 0 < κ) (hn : n ≠ 0) (hr : π ≤ √κ * r) :
    modelVolume κ n r = μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) /
      ENNReal.ofReal (√κ ^ n) := by
  have hs : 0 < √κ := sqrt_pos.2 hκ
  set c : ℝ := 1 / √κ with hc
  have hc0 : 0 < c := by positivity
  have : NeZero c := ⟨hc0.ne'⟩
  let E := EuclideanSpace ℝ (Fin n)
  have hE : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  -- a large ball
  have h1 : modelVolume κ n r = modelVolume (1 / c ^ 2) n (2 * π / √κ) := by
    rw [hc, one_div_pow, one_div_one_div, sq_sqrt hκ.le, modelVolume_of_pi_le hκ hn hr,
      modelVolume_of_pi_le hκ hn (r := 2 * π / √κ)
        (by rw [mul_div_cancel₀ _ hs.ne']; linarith [pi_pos])]
  let z : AngSphere (WithLp 2 (ℝ × E)) := KCone.sphereEquiv E apex
  have h2 : ball (toScaled c z) (2 * π / √κ) = toScaled c '' univ := by
    rw [image_univ, (toScaled c).surjective.range_eq, eq_univ_iff_forall]
    intro w
    obtain ⟨w, rfl⟩ := (toScaled c).surjective w
    rw [mem_ball, dist_toScaled, abs_of_pos hc0, hc, one_div_mul_eq_div]
    gcongr
    linarith [AngSphere.dist_le_pi w z, pi_pos]
  have h3 : Module.finrank ℝ (WithLp 2 (ℝ × E)) = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self, hE,
      add_comm]
  let e : AngSphere (WithLp 2 (ℝ × E)) ≃ᵢ AngSphere (EuclideanSpace ℝ (Fin (n + 1))) :=
    AngSphere.mapEquiv ((stdOrthonormalBasis ℝ _).reindex (finCongr h3)).repr
  have h4 := e.isometry.euclideanHausdorffMeasure_image (d := n) univ
  rw [image_univ, e.surjective.range_eq] at h4
  rw [h1, ← measure_ball_sphere hc0 hE hn (toScaled c z) (by positivity), h2,
    euclideanHausdorffMeasure_image_toScaled, h4, abs_of_pos hc0, hc, one_div,
    ENNReal.ofReal_inv_of_pos hs, ENNReal.ofReal_pow hs.le, ENNReal.div_eq_inv_mul,
    ENNReal.inv_pow]

end TopComb.AlexandrovDirections

namespace TopComb.AlexandrovSpaces.IsAlexandrov

open TopComb.AlexandrovDirections

variable {X : Type*} [MetricSpace X] {κ : ℝ} [H : IsAlexandrov κ X] {n : ℕ}
include H

variable [MeasurableSpace X] [BorelSpace X]

/-- **The volume of a space of positive curvature** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Corollary 10.6.9): the `n`-dimensional volume of an Alexandrov space of
curvature at least `κ > 0` and dimension at most `n ≠ 0` is at most the volume of the unit sphere of
`ℝⁿ⁺¹` divided by `√κ ^ n`. -/
theorem measure_univ_le_sphere (hκ : 0 < κ) (hn0 : n ≠ 0) (hn : dimH (univ : Set X) ≤ n) :
    μHE[n] (univ : Set X) ≤ μHE[n] (univ : Set (AngSphere (EuclideanSpace ℝ (Fin (n + 1))))) /
      ENNReal.ofReal (√κ ^ n) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · rw [univ_eq_empty_iff.2 hX, measure_empty]
    exact zero_le
  have hs : 0 < √κ := sqrt_pos.2 hκ
  have h1 : (univ : Set X) = ball p (2 * π / √κ) := by
    refine (eq_univ_of_forall fun x => ?_).symm
    rw [mem_ball, lt_div_iff₀' hs]
    linarith [H.sqrt_mul_dist_le x p, pi_pos]
  rw [h1, ← modelVolume_eq_sphere hκ hn0 (r := 2 * π / √κ)
    (by rw [mul_div_cancel₀ _ hs.ne']; linarith [pi_pos])]
  exact H.measure_ball_le_modelVolume κ hn p _

end TopComb.AlexandrovSpaces.IsAlexandrov
