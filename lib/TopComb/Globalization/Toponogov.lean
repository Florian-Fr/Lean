module

public import TopComb.Globalization.ComparisonFromHinges
public import TopComb.Globalization.Ultrapower
public import TopComb.LengthSpaces.HopfRinow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Toponogov's globalization theorem

A lower curvature bound is a local condition: the comparison with the plane of curvature `κ` is
required for small triangles. The globalization theorem says that in a complete length space the
comparison then holds for all triangles, for every real `κ` and without any topological hypothesis.

* `quadrupleOn_univ_of_forall_nhds`: **the globalization theorem** for complete length spaces, in
  terms of four points. The space need not be locally compact, and shortest paths need not exist.
* `cevianDist_le_dist_of_curvatureGE`: the comparison for all triangles in a complete length space
  of curvature at least `κ`.
* `isCBBSpace_of_curvatureGE`: a complete geodesic space of curvature at least `κ` is a CBB(κ)
  space; `isCBBSpace_of_curvatureGE_of_locallyCompact` is the version for complete locally compact
  length spaces, in which shortest paths exist by the theorem of Hopf, Rinow and Cohn-Vossen.
* `exists_quadrupleOn_anti_curvature`: a local lower bound implies the smaller ones. With the
  globalization theorem this gives the monotonicity in `κ` in the large, also for `κ > 0`
  (`quadrupleOn_univ_anti_curvature`, `isCBBSpace_anti_curvature`), without completeness.

For two-dimensional spaces the theorem is due to A. D. Alexandrov, for Riemannian manifolds to V. A.
Toponogov, and in general to G. Perelman; see D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 10.3.1. The proof here uses the lemma of U. Lang and V. Schroeder in
`TopComb.Globalization.HingeStep`. A space in which shortest paths need not exist is replaced by its
ultrapower, where they exist.
-/

public section

open Filter Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [MetricSpace X] {κ κ' ℓ r ρ : ℝ} {p x : X}

private theorem sqrt_mul_mul_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (h : √κ * ℓ ≤ π) :
    √κ * (c * ℓ) ≤ π := by
  rw [mul_left_comm]
  rcases le_total 0 (√κ * ℓ) with h' | h'
  · nlinarith
  · nlinarith [pi_pos]

/-! ### Geodesic spaces with a uniform local bound -/

/-- In a geodesic space, if the hinge comparison holds at all points for sides of total length less
than a fixed number `ρ > 0`, then it holds for sides of total length less than every `ℓ`, where
`ℓ ≤ π / √κ` if `κ > 0`. -/
theorem hingeAt_of_uniform [IsGeodesicSpace X] (hρ : 0 < ρ)
    (h : ∀ x : X, HingeAt κ ρ x ∧ AdjacentAt x) (hℓ : √κ * ℓ ≤ π) (x : X) : HingeAt κ ℓ x := by
  have key (n : ℕ) : ∀ ℓ, ℓ ≤ (3 / 2 : ℝ) ^ n * ρ → √κ * ℓ ≤ π → ∀ x : X, HingeAt κ ℓ x := by
    induction n with
    | zero => exact fun ℓ hℓ _ x => (h x).1.mono (by simpa using hℓ)
    | succ n ih =>
      intro ℓ hℓ hℓ' x
      refine hingeAt_of_forall_two_thirds hℓ' fun y _ => ⟨ih _ ?_ ?_ y, (h y).2⟩
      · rw [pow_succ] at hℓ; linarith
      · rw [show 2 * ℓ / 3 = 2 / 3 * ℓ by ring]
        exact sqrt_mul_mul_le (by norm_num) (by norm_num) hℓ'
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ℓ / ρ) (show (1 : ℝ) < 3 / 2 by norm_num)
  exact key n ℓ ((div_lt_iff₀ hρ).1 hn).le hℓ x

/-- A geodesic space with the hinge comparison for sides of total length less than a fixed positive
number is a CBB(κ) space. -/
theorem isCBBSpace_of_uniform [IsGeodesicSpace X] (hρ : 0 < ρ)
    (h : ∀ x : X, HingeAt κ ρ x ∧ AdjacentAt x) : IsCBBSpace κ X := by
  refine ⟨⟨fun _ _ _ => IsGeodesicSpace.exists_isGeodesicSegment _ _,
    fun {x y z m} _ _ _ hm hp => cevianDist_le_dist_of_hingeAt hm hp fun m hm => ⟨(h m).2, ?_⟩⟩⟩
  have h1 : 2 * dist z m ≤ dist x y + dist y z + dist z x := by
    linarith [dist_triangle z x m, dist_triangle_right z m y, dist_comm y z]
  have h2 : √κ * dist z m < π := by
    linarith [mul_le_mul_of_nonneg_left h1 (sqrt_nonneg κ)]
  obtain ⟨ℓ, hℓ, hℓ'⟩ : ∃ ℓ, dist z m < ℓ ∧ √κ * ℓ ≤ π := by
    rcases (sqrt_nonneg κ).eq_or_lt with h' | h'
    · exact ⟨dist z m + 1, by linarith, by rw [← h', zero_mul]; exact pi_pos.le⟩
    · exact ⟨π / √κ, by rwa [lt_div_iff₀' h'], by rw [mul_div_cancel₀ _ h'.ne']⟩
  exact ⟨ℓ, hℓ, hℓ', hingeAt_of_uniform hρ h hℓ' m⟩

/-! ### Doubling the radius -/

/-- In a geodesic space the quadruple condition in the balls of radius `r / 2` about all points near
`p` implies the condition in the ball of radius `r` about `p`. -/
private theorem quadrupleOn_ball_of_half_aux [IsGeodesicSpace X] (hr : 0 < r)
    (hκ : √κ * (7 * r) ≤ π) (h : ∀ y ∈ ball p (50 * r), QuadrupleOn κ (ball y (r / 2))) :
    QuadrupleOn κ (ball p r) := by
  have hle {c : ℝ} (hc : c ≤ 7 * r) : √κ * c ≤ π :=
    (mul_le_mul_of_nonneg_left hc (sqrt_nonneg κ)).trans hκ
  have hA (y) (hy : y ∈ ball p (50 * r)) : AdjacentAt y :=
    adjacentAt_of_quadrupleOn (ball_mem_nhds y (by positivity)) (h y hy)
  have key (k : ℕ) (hk : k ≤ 8) : ∀ y ∈ ball p (50 * r - 6 * ((3 / 2 : ℝ) ^ k * (r / 4))),
      HingeAt κ ((3 / 2 : ℝ) ^ k * (r / 4)) y := by
    induction k with
    | zero =>
      intro y hy
      rw [pow_zero, one_mul] at hy ⊢
      refine hingeAt_of_quadrupleOn ?_ (hle (by linarith))
      rw [show 2 * (r / 4) = r / 2 by ring]
      exact h y (ball_subset_ball (by linarith) hy)
    | succ k ih =>
      intro y hy
      have h8 : (3 / 2 : ℝ) ^ (k + 1) ≤ (3 / 2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) hk
      have h9 : (3 / 2 : ℝ) ^ (k + 1) * (r / 4) ≤ 7 * r := by
        have : (3 / 2 : ℝ) ^ 8 ≤ 28 := by norm_num
        nlinarith
      have h0 : 0 < (3 / 2 : ℝ) ^ k * (r / 4) := by positivity
      have h1 : (3 / 2 : ℝ) ^ (k + 1) * (r / 4) = 3 / 2 * ((3 / 2 : ℝ) ^ k * (r / 4)) := by ring
      refine hingeAt_of_forall_two_thirds (hle h9) fun z hz => ?_
      have hz' : z ∈ ball p (50 * r - 6 * ((3 / 2 : ℝ) ^ k * (r / 4))) := by
        rw [mem_ball] at hy ⊢
        linarith [dist_triangle z y p]
      refine ⟨?_, hA z (ball_subset_ball (by linarith) hz')⟩
      rw [h1, show 2 * (3 / 2 * ((3 / 2 : ℝ) ^ k * (r / 4))) / 3 = (3 / 2 : ℝ) ^ k * (r / 4) by
        ring]
      exact ih (by omega) z hz'
  refine quadrupleOn_ball_of_hingeAt (hle (by linarith)) fun m hm => ⟨?_, hA m ?_⟩
  · have h1 : (3 / 2 : ℝ) ^ 8 = 6561 / 256 := by norm_num
    have h2 := key 8 le_rfl
    rw [h1] at h2
    exact (h2 m (ball_subset_ball (by linarith) hm)).mono (by linarith)
  · exact ball_subset_ball (by linarith) hm

/-- In a length space the quadruple condition in the balls of radius `r / 2` about all points near
`p` implies the condition in the ball of radius `r` about `p`. For `κ > 0` it is assumed that
`7r ≤ π / √κ`. -/
theorem quadrupleOn_ball_of_half [IsLengthSpace X] (hr : 0 < r) (hκ : √κ * (7 * r) ≤ π)
    (h : ∀ y ∈ ball p (50 * r), QuadrupleOn κ (ball y (r / 2))) : QuadrupleOn κ (ball p r) := by
  have := Ultrapower.quadrupleOn_of
    (quadrupleOn_ball_of_half_aux (p := Ultrapower.of p) hr hκ (Ultrapower.quadrupleOn_ball h))
  rwa [Ultrapower.isometry_of.preimage_ball] at this

/-! ### The theorem -/

/-- In a complete length space with the quadruple condition near every point the condition holds in
all balls of radius `r`, where `7r ≤ π / √κ` if `κ > 0`. -/
theorem quadrupleOn_ball_of_forall_nhds [CompleteSpace X] [IsLengthSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) (hr : 0 < r) (hκ : √κ * (7 * r) ≤ π) (x : X) :
    QuadrupleOn κ (ball x r) := by
  by_contra hx
  -- a sequence of points with balls of radius `r / 2 ^ n` where the condition fails
  have step (n : ℕ) (y : {y : X // ¬ QuadrupleOn κ (ball y (r * (1 / 2) ^ n))}) :
      ∃ z : {z : X // ¬ QuadrupleOn κ (ball z (r * (1 / 2) ^ (n + 1)))},
        dist y.1 z.1 ≤ 50 * r * (1 / 2) ^ n := by
    by_contra! hcon
    refine y.2 (quadrupleOn_ball_of_half (by positivity) ?_ fun z hz => ?_)
    · rw [show 7 * (r * (1 / 2 : ℝ) ^ n) = (1 / 2) ^ n * (7 * r) by ring]
      exact sqrt_mul_mul_le (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hκ
    · by_contra hz'
      have := hcon ⟨z, by rwa [show r * (1 / 2 : ℝ) ^ (n + 1) = r * (1 / 2) ^ n / 2 by ring]⟩
      rw [mem_ball'] at hz
      linarith
  choose f hf using step
  let u (n : ℕ) : {y : X // ¬ QuadrupleOn κ (ball y (r * (1 / 2) ^ n))} :=
    Nat.rec ⟨x, by simpa using hx⟩ f n
  have hu : CauchySeq fun n => (u n).1 :=
    cauchySeq_of_le_geometric (1 / 2) (50 * r) (by norm_num) fun n => hf n (u n)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨U, hU, hUq⟩ := h y
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have h1 : Tendsto (fun n : ℕ => r * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul r
  obtain ⟨n, hn, hn'⟩ := ((hy.eventually (ball_mem_nhds y (half_pos hε))).and
    ((tendsto_order.1 h1).2 _ (half_pos hε))).exists
  refine (u n).2 (hUq.mono ((ball_subset_ball' ?_).trans hεU))
  linarith

/-- In a space of curvature at least `κ` the quadruple condition holds near every point. This is the
hypothesis of the following theorems. -/
theorem exists_quadrupleOn_of_curvatureGE (κ : ℝ) [CurvatureGE κ X] (x : X) :
    ∃ U ∈ 𝓝 x, QuadrupleOn κ U :=
  let ⟨r, hr, h⟩ := CurvatureGE.exists_quadrupleOn_ball (κ := κ) x
  ⟨ball x r, ball_mem_nhds x hr, h⟩

/-- A radius that satisfies the hypotheses of `quadrupleOn_ball_of_forall_nhds`. -/
private theorem exists_radius (κ : ℝ) : ∃ r > 0, √κ * (7 * r) ≤ π := by
  refine ⟨π / (7 * (√κ + 1)), by positivity, ?_⟩
  rw [show √κ * (7 * (π / (7 * (√κ + 1)))) = √κ * π / (√κ + 1) by field_simp]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pi_pos, sqrt_nonneg κ]

/-- **The ultrapower of a complete length space** in which the quadruple condition holds near every
point is a CBB(κ) space. It is complete and geodesic and contains the space isometrically. -/
theorem isCBBSpace_ultrapower [CompleteSpace X] [IsLengthSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) : IsCBBSpace κ (Ultrapower X) := by
  obtain ⟨r, hr, hκ⟩ := exists_radius κ
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · have : IsEmpty (Ultrapower X) := ⟨fun y => by
      obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
      exact hX.elim (y.seq 0)⟩
    exact ⟨⟨fun {x} => (this.elim x), fun {x} => (this.elim x)⟩⟩
  have hq (y : Ultrapower X) : QuadrupleOn κ (ball y r) :=
    Ultrapower.quadrupleOn_ball (p := p) (R := dist y (Ultrapower.of p) + 1)
      (fun z _ => quadrupleOn_ball_of_forall_nhds h hr hκ z) y (by rw [mem_ball]; linarith)
  refine isCBBSpace_of_uniform (half_pos hr) fun y =>
    ⟨hingeAt_of_quadrupleOn (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hq y) ?_,
      adjacentAt_of_quadrupleOn (ball_mem_nhds y hr) (hq y)⟩
  exact (mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)).trans hκ

/-- **Toponogov's globalization theorem** (V. A. Toponogov; in general G. Perelman). Let `X` be a
complete length space such that every point has a neighbourhood in which the quadruple condition for
curvature at least `κ` holds. Then the quadruple condition holds for all points of `X`. There is no
condition on `κ`, on compactness or on the topology, and shortest paths need not exist. (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.3.1.) -/
theorem quadrupleOn_univ_of_forall_nhds [CompleteSpace X] [IsLengthSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U) : QuadrupleOn κ (univ : Set X) := by
  have := isCBBSpace_ultrapower h
  exact Ultrapower.quadrupleOn_of (U := univ) fun p _ a _ b _ c _ =>
    isCBBSpace_iff_quadruple.1 this p a b c

/-- The globalization theorem as an equivalence between the local and the global condition. -/
theorem quadrupleOn_univ_iff_forall_nhds [CompleteSpace X] [IsLengthSpace X] :
    QuadrupleOn κ (univ : Set X) ↔ ∀ x : X, ∃ U ∈ 𝓝 x, QuadrupleOn κ U :=
  ⟨fun h _ => ⟨univ, univ_mem, h⟩, quadrupleOn_univ_of_forall_nhds⟩

/-- **The globalization theorem for triangles.** Let `X` be a complete length space of curvature at
least `κ`, in the local sense. If `m` is a point between `x` and `y`, and the triangle `x`, `y`, `z`
has perimeter less than `2π / √κ`, then the distance from `z` to `m` is at least that in the
triangle with the same sides in the plane of curvature `κ`. Shortest paths between points at a large
distance need not exist. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Theorem 10.3.1.) -/
theorem cevianDist_le_dist_of_curvatureGE [CompleteSpace X] [IsLengthSpace X] [CurvatureGE κ X]
    {x y z m : X} (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m := by
  have := isCBBSpace_ultrapower (X := X) (exists_quadrupleOn_of_curvatureGE κ)
  have key := (IsCBBSpace.isCBBOn (κ := κ) (univ : Set (Ultrapower X))).le_dist
    (mem_univ (Ultrapower.of x)) (mem_univ (Ultrapower.of y)) (mem_univ (Ultrapower.of z))
    (m := Ultrapower.of m)
  simp only [Ultrapower.dist_of] at key
  exact key hm hp

/-- **The globalization theorem for geodesic spaces**: a complete geodesic space of curvature at
least `κ`, in the local sense, satisfies the comparison for all triangles. (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.3.1.) -/
theorem isCBBSpace_of_curvatureGE [CompleteSpace X] [IsGeodesicSpace X] [CurvatureGE κ X] :
    IsCBBSpace κ X := by
  have := quadrupleOn_univ_of_forall_nhds (X := X) (exists_quadrupleOn_of_curvatureGE κ)
  exact isCBBSpace_iff_quadruple.2 fun p a b c =>
    this p (mem_univ _) a (mem_univ _) b (mem_univ _) c (mem_univ _)

/-- In complete geodesic spaces the local and the global lower curvature bounds agree. -/
theorem isCBBSpace_iff_curvatureGE [CompleteSpace X] [IsGeodesicSpace X] :
    IsCBBSpace κ X ↔ CurvatureGE κ X :=
  ⟨fun _ => inferInstance, fun _ => isCBBSpace_of_curvatureGE⟩

/-- **The globalization theorem for complete locally compact length spaces.** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.3.1.) -/
theorem isCBBSpace_of_curvatureGE_of_locallyCompact [CompleteSpace X] [LocallyCompactSpace X]
    [IsLengthSpace X] [CurvatureGE κ X] : IsCBBSpace κ X :=
  have : IsGeodesicSpace X := isGeodesicSpace_of_completeSpace
  isCBBSpace_of_curvatureGE

/-! ### Dependence on `κ` -/

/-- **A local lower curvature bound implies the smaller ones**, in terms of four points. -/
theorem exists_quadrupleOn_anti_curvature (hκ : κ' ≤ κ) (h : ∃ U ∈ 𝓝 x, QuadrupleOn κ U) :
    ∃ U ∈ 𝓝 x, QuadrupleOn κ' U := by
  obtain ⟨U, hU, hq⟩ := h
  obtain ⟨r, hr, hper⟩ := exists_ball_perimeter_lt κ x
  refine ⟨U ∩ ball x r, inter_mem hU (ball_mem_nhds x hr), ?_⟩
  intro p hp a ha b hb c hc hpa hpb hpc _ _ _
  have h1 := hper p hp.2 a ha.2 b hb.2
  have h2 := hper p hp.2 b hb.2 c hc.2
  have h3 := hper p hp.2 c hc.2 a ha.2
  have M {u v : X} (h : √κ * (dist p u + dist u v + dist v p) < 2 * π) :
      compAngle κ' (dist p u) (dist p v) (dist u v) ≤
        compAngle κ (dist p u) (dist p v) (dist u v) := by
    have h' := (isModelTriangle_dist h).swap
    rw [dist_comm v u, dist_comm v p] at h'
    exact compAngle_mono_curvature h' hκ
  exact (add_le_add (add_le_add (M h1) (M h2)) (M h3)).trans
    (hq p hp.1 a ha.1 b hb.1 c hc.1 hpa hpb hpc h1 h2 h3)

/-- **The quadruple condition in the large for `κ` implies the condition for the smaller numbers**,
in all length spaces and for all signs of `κ`. For `κ > 0` the smaller bound concerns more points
than the larger one. The space need not be complete. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 4.6.9.) -/
theorem quadrupleOn_univ_anti_curvature [IsLengthSpace X] (hκ : κ' ≤ κ)
    (h : QuadrupleOn κ (univ : Set X)) : QuadrupleOn κ' (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · exact fun x => hX.elim x
  refine Ultrapower.quadrupleOn_of (U := univ) (quadrupleOn_univ_of_forall_nhds fun y => ?_)
  exact exists_quadrupleOn_anti_curvature hκ ⟨ball y 1, ball_mem_nhds y one_pos,
    Ultrapower.quadrupleOn_ball (p := p) (R := dist y (Ultrapower.of p) + 1)
      (fun z _ => h.mono (subset_univ _)) y (by rw [mem_ball]; linarith)⟩

/-- **A lower curvature bound in the large implies the smaller ones**, for geodesic spaces and all
signs of `κ`. For `κ > 0` the smaller bound concerns more triangles than the larger one. The space
need not be complete, and there are no exceptions among one-dimensional spaces. (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 4.6.9.) For complete length spaces
see `TopComb.Globalization.isCBBSpace_anti_curvature_of_completeSpace`. -/
theorem isCBBSpace_anti_curvature [IsGeodesicSpace X] [IsCBBSpace κ X] (hκ : κ' ≤ κ) :
    IsCBBSpace κ' X := by
  have := quadrupleOn_univ_anti_curvature (X := X) hκ fun p _ a _ b _ c _ =>
    isCBBSpace_iff_quadruple.1 ‹_› p a b c
  exact isCBBSpace_iff_quadruple.2 fun p a b c =>
    this p (mem_univ _) a (mem_univ _) b (mem_univ _) c (mem_univ _)

end TopComb.Globalization
