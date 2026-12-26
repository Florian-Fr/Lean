module

public import TopComb.CurvatureComparison.TriangleInequality
public import TopComb.Globalization.HingeStep
import TopComb.AlexandrovSpaces.Hinge
import TopComb.LengthSpaces.AlexandrovLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Hinges, triangles and quadruples

This file compares three forms of the curvature bound `≥ κ` in a geodesic space, on sets of
controlled size: the hinge comparison `HingeAt κ ℓ x` with adjacent angles (`AdjacentAt x`), the
comparison of triangles, and the condition for four points.

* `hingeAt_of_quadrupleOn`, `adjacentAt_of_quadrupleOn`: from four points near `x` to hinges and
  adjacent angles at `x`.
* `cevianDist_le_dist_of_hingeAt`: the comparison for a triangle `x y z` of perimeter less than
  `2π / √κ` follows from the hinge comparison at the points of the side `[x, y]`, where one side of
  the hinge is short. The proof uses the differential inequality for the distance from `z`; so the
  points `x`, `y`, `z` need not be near to each other.
* `quadrupleOn_ball_of_hingeAt`: from hinges to four points in a ball.
-/

public section

open Filter Metric Real Set TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
  TopComb.CurvatureComparison
open scoped Topology

namespace TopComb.Globalization

variable {X : Type*} [MetricSpace X] {κ ℓ r : ℝ} {x y z : X}

/-! ### From four points to hinges -/

/-- The quadruple condition in the ball of radius `2r` about `x` implies the hinge comparison at `x`
for sides of total length less than `r`. For `κ > 0` it is assumed that `r ≤ π / √κ`. -/
theorem hingeAt_of_quadrupleOn [IsGeodesicSpace X] (h : QuadrupleOn κ (ball x (2 * r)))
    (hr : √κ * r ≤ π) : HingeAt κ r x := by
  intro γ η a b ha hb hab hγ hη h0 h0'
  have hs := sqrt_nonneg κ
  have h1 := hγ.dist_zero ⟨ha, le_rfl⟩
  have h2 := hη.dist_zero ⟨hb, le_rfl⟩
  rcases ha.eq_or_lt with rfl | ha
  · rw [h0, ← h0', h2]; simp
  rcases hb.eq_or_lt with rfl | hb
  · rw [h0', ← h0, dist_comm, h1]; simp
  have hB := h.isCBBOn_ball fun u _ v _ => IsGeodesicSpace.exists_isGeodesicSegment u v
  have h3 := dist_triangle_left (γ a) (η b) x
  rw [← h0, h1, h0, ← h0', h2] at h3
  have hp : √κ * (a + dist (γ a) (η b) + b) < 2 * π := by
    rcases hs.eq_or_lt with h' | h'
    · rw [← h', zero_mul]; positivity
    · have : a + dist (γ a) (η b) + b < 2 * r := by linarith
      linarith [mul_lt_mul_of_pos_left this h']
  refine hav_le_of_compAngle_le ?_ ha hb (upperAngle_le_pi _ _)
    (hB.compAngle_le_upperAngle ha hb hγ hη (h0.trans h0'.symm) (fun t ht => ?_)
      (fun t ht => ?_) hp)
  · have := isModelTriangle_dist (κ := κ) (x := γ 0) (y := γ a) (z := η b)
      (by rwa [h1, dist_comm (η b), h0, ← h0', h2])
    rw [h1, dist_comm (η b) (γ 0), h0, ← h0', h2, dist_comm (η b)] at this
    exact this.swap
  · rw [mem_ball', ← h0, hγ.dist_zero ht]; linarith [ht.2]
  · rw [mem_ball', ← h0', hη.dist_zero ht]; linarith [ht.2]

/-- Two shortest paths from a point near which the quadruple condition holds have an angle. -/
theorem exists_hasAngle_of_quadrupleOn [IsGeodesicSpace X] {U : Set X} (hU : U ∈ 𝓝 x)
    (h : QuadrupleOn κ U) {γ η : ℝ → X} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ : IsShortestOn γ (Icc 0 a)) (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = x) (h0' : η 0 = x) :
    ∃ θ, HasAngle γ η θ := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  have hB : IsCBBOn κ (ball x (r / 2)) := QuadrupleOn.isCBBOn_ball
    (h.mono ((ball_subset_ball (by linarith)).trans hrU)) fun u _ v _ =>
      IsGeodesicSpace.exists_isGeodesicSegment u v
  have hc : 0 < min (min a b) (min (r / 4) (π / (2 * (√κ + 1)))) := by positivity
  set c := min (min a b) (min (r / 4) (π / (2 * (√κ + 1))))
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have hcr : c ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hck : c ≤ π / (2 * (√κ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := hγ.dist_zero ⟨hc.le, hca⟩
  have h2 := hη.dist_zero ⟨hc.le, hcb⟩
  have h3 := dist_triangle_left (γ c) (η c) x
  rw [← h0, h1, h0, ← h0', h2] at h3
  obtain ⟨θ, hθ, -⟩ := hB.exists_hasAngle hc hc (hγ.mono (Icc_subset_Icc_right hca))
    (hη.mono (Icc_subset_Icc_right hcb)) (h0.trans h0'.symm)
    (fun t ht => by
      rw [mem_ball', ← h0, hγ.dist_zero ⟨ht.1, ht.2.trans hca⟩]; linarith [ht.2])
    (fun t ht => by
      rw [mem_ball', ← h0', hη.dist_zero ⟨ht.1, ht.2.trans hcb⟩]; linarith [ht.2])
    (by
      rw [le_div_iff₀ (by positivity)] at hck
      nlinarith [sqrt_nonneg κ, pi_pos])
  exact ⟨θ, hθ⟩

/-- The quadruple condition near `x` implies that adjacent angles at `x` have sum at most `π`. -/
theorem adjacentAt_of_quadrupleOn [IsGeodesicSpace X] {U : Set X} (hU : U ∈ 𝓝 x)
    (h : QuadrupleOn κ U) : AdjacentAt x := by
  intro σ ζ a b c ha hb hc hσ hζ h0 h0'
  have s1 : IsShortestOn σ (Icc 0 b) := hσ.mono (Icc_subset_Icc_left (by linarith))
  have s2 : IsShortestOn (fun t => σ (-t)) (Icc 0 a) := fun u hu v hv => by
    rw [hσ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  obtain ⟨θ, H1⟩ := exists_hasAngle_of_quadrupleOn hU h hb hc s1 hζ h0 h0'
  obtain ⟨θ', H2⟩ := exists_hasAngle_of_quadrupleOn hU h hc ha hζ s2 h0' (by simpa using h0)
  have := add_add_le_two_pi_of_hasAngle (by rwa [h0]) h hb hc ha s1 hζ s2 (h0.trans h0'.symm)
    (by simp) H1 H2 (hasAngle_pi_of_isShortestOn ha hb hσ).symm
  rw [H1.upperAngle_eq, H2.upperAngle_eq]
  linarith

/-! ### From hinges to triangles -/

/-- The third side of a model hinge as a function of the length of one side. -/
private theorem two_mul_hingeHav (κ d u θ : ℝ) : 2 * hingeHav κ d u θ =
    2 * hav κ d + 2 * hav κ u * (1 - 2 * κ * hav κ d) -
      curvatureSine κ d * curvatureSine κ u * cos θ := by
  have h1 := hav_add_add_hav_sub κ d u
  have h2 := hav_add_sub_hav_sub κ d u
  rw [hingeHav]
  linear_combination h1 - h2

/-- **The differential inequality from hinges.** Let `σ` be a shortest path near the parameter `t`,
and suppose that at `σ t` adjacent angles have sum at most `π` and the hinge comparison holds for
hinges with one side `[σ t, z]` and a short second side. Then `f s = 2 * hav κ (d(z, σ s))`
satisfies `f'' + κ f ≤ 1` at `t` in the barrier sense. -/
theorem barrierLE_of_hingeAt [IsGeodesicSpace X] {σ : ℝ → X} {s : Set ℝ} {t : ℝ}
    (hσ : IsShortestOn σ s) (hs : s ∈ 𝓝 t) (H : HingeAt κ ℓ (σ t)) (hA : AdjacentAt (σ t))
    (hz : dist z (σ t) < ℓ) (hℓ : √κ * ℓ ≤ π) :
    BarrierLE (fun u => 2 * hav κ (dist z (σ u))) t (1 - κ * (2 * hav κ (dist z (σ t)))) := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hs
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment (σ t) z
  obtain ⟨ζ, z1, z0, zz, -⟩ := exists_isShortestOn hg
  rw [dist_comm] at hz
  set d := dist (σ t) z
  have hd : 0 ≤ d := dist_nonneg
  set δ := min (ε / 2) ((ℓ - d) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by linarith)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδℓ : δ ≤ (ℓ - d) / 2 := min_le_right _ _
  have hsσ : IsShortestOn (fun u => σ (t + u)) (Icc (-δ) δ) := fun u hu v hv => by
    rw [hσ _ (hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩) _
      (hsub ⟨by linarith [hv.1], by linarith [hv.2]⟩)]
    congr 1; ring
  have hsσ' : IsShortestOn (fun u => σ (t + -u)) (Icc 0 δ) := fun u hu v hv => by
    have := hsσ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (-v)
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [this, ← abs_neg]
    congr 1; ring
  have hsd : 0 ≤ curvatureSine κ d :=
    sn_nonneg hd ((mul_le_mul_of_nonneg_left hz.le (sqrt_nonneg κ)).trans hℓ)
  set θ := upperAngle (fun u => σ (t + u)) ζ
  have hcos : 0 < d → -cos θ ≤ cos (upperAngle ζ fun u => σ (t + -u)) := fun hd' => by
    have h3 := hA hδ hδ hd' hsσ z1 (by simp) z0
    rw [← cos_pi_sub]
    exact cos_le_cos_of_nonneg_of_le_pi (upperAngle_nonneg _ _)
      (sub_le_self π (upperAngle_nonneg _ _)) (le_sub_iff_add_le'.2 h3)
  set G : ℝ → ℝ := fun v => 2 * hav κ d + 2 * hav κ (v - t) * (1 - 2 * κ * hav κ d) -
    curvatureSine κ d * curvatureSine κ (v - t) * cos θ
  have hG' (v : ℝ) : HasDerivAt G (curvatureSine κ (v - t) * (1 - 2 * κ * hav κ d) -
      curvatureSine κ d * curvatureCosine κ (v - t) * cos θ) v := by
    have e1 := ((hasDerivAt_hav κ (v - t)).comp_sub_const v t).const_mul 2
    have e2 := (hasDerivAt_curvatureSine κ (v - t)).comp_sub_const v t
    convert (((e1.mul_const (1 - 2 * κ * hav κ d)).const_add (2 * hav κ d)).sub
      ((e2.const_mul (curvatureSine κ d)).mul_const (cos θ))) using 1
    ring
  have hG'' : HasDerivAt (fun v => curvatureSine κ (v - t) * (1 - 2 * κ * hav κ d) -
      curvatureSine κ d * curvatureCosine κ (v - t) * cos θ) (1 - 2 * κ * hav κ d) t := by
    have e1 := (hasDerivAt_curvatureSine κ (t - t)).comp_sub_const t t
    have e2 := (hasDerivAt_curvatureCosine κ (t - t)).comp_sub_const t t
    convert (e1.mul_const (1 - 2 * κ * hav κ d)).sub
      ((e2.const_mul (curvatureSine κ d)).mul_const (cos θ)) using 1
    simp
  refine BarrierLE.of_hasDerivAt (g := G) ?_ (by simp [G, d, dist_comm]) (.of_forall hG') hG''
    (by rw [dist_comm z]; exact le_of_eq (by ring))
  filter_upwards [Ioo_mem_nhds (show t - δ < t by linarith) (show t < t + δ by linarith)] with v hv
  rcases le_total t v with htv | htv
  · have h4 := H hd (sub_nonneg.2 htv) (by linarith [hv.2]) z1
      (hsσ.mono (Icc_subset_Icc (by linarith) (by linarith [hv.2]))) z0 (by simp)
    rw [zz, add_sub_cancel, upperAngle_comm] at h4
    refine (mul_le_mul_of_nonneg_left h4 zero_le_two).trans (le_of_eq ?_)
    rw [two_mul_hingeHav]
  · have h4 := H hd (sub_nonneg.2 htv) (by linarith [hv.1]) z1
      (hsσ'.mono (Icc_subset_Icc_right (by linarith [hv.1]))) z0 (by simp)
    rw [zz, neg_sub, add_sub_cancel] at h4
    refine (mul_le_mul_of_nonneg_left h4 zero_le_two).trans ?_
    rw [two_mul_hingeHav, show hav κ (t - v) = hav κ (v - t) from hav_sub_comm κ t v]
    simp only [G]
    rw [show curvatureSine κ (v - t) = -curvatureSine κ (t - v) by
      rw [← curvatureSine_neg, neg_sub]]
    rcases hd.eq_or_lt with h' | h'
    · rw [← h']; simp
    have h5 : 0 ≤ curvatureSine κ (t - v) := sn_nonneg (by linarith)
      ((mul_le_mul_of_nonneg_left (by linarith [hv.1]) (sqrt_nonneg κ)).trans hℓ)
    nlinarith [mul_le_mul_of_nonneg_left (hcos h') (mul_nonneg hsd h5)]

/-- **Triangles from hinges.** Let the triangle `x y z` have perimeter less than `2π / √κ` if
`κ > 0`. If at every point `m` of a side `[x, y]` adjacent angles have sum at most `π` and the hinge
comparison holds for sides of total length less than some `ℓ` with `d(z, m) < ℓ ≤ π / √κ`, then the
points between `x` and `y` are at least as far from `z` as the corresponding points in the plane of
curvature `κ`. -/
theorem cevianDist_le_dist_of_hingeAt [IsGeodesicSpace X] {m : X}
    (hm : dist x m + dist m y = dist x y)
    (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π)
    (H : ∀ m, dist x m + dist m y = dist x y →
      AdjacentAt m ∧ ∃ ℓ, dist z m < ℓ ∧ √κ * ℓ ≤ π ∧ HingeAt κ ℓ m) :
    cevianDist κ (dist z x) (dist z y) (dist x m) (dist m y) ≤ dist z m := by
  obtain ⟨g₁, hg₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment x m
  obtain ⟨g₂, hg₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m y
  obtain ⟨σ, s1, s0, sx, sy⟩ := exists_isShortestOn_through hg₁ hg₂ hm
  have h0 : (0 : ℝ) ∈ Icc (-dist x m) (dist m y) := ⟨by linarith [dist_nonneg (x := x) (y := m)],
    dist_nonneg⟩
  have := cevianDist_le_dist_of_barrierLE (κ := κ) (z := z) s1 (by rwa [sx, sy]) (fun t ht => ?_) h0
  · rwa [sx, sy, s0, zero_sub, neg_neg, sub_zero] at this
  · have h1 : dist x (σ t) = t + dist x m := by
      rw [← sx, s1 _ ⟨le_rfl, h0.1.trans h0.2⟩ _ (Ioo_subset_Icc_self ht), sx, abs_sub_comm,
        abs_of_nonneg (by linarith [ht.1])]
      ring
    have h2 : dist (σ t) y = dist m y - t := by
      conv_lhs => rw [← sy]
      rw [s1 _ (Ioo_subset_Icc_self ht) _ ⟨h0.1.trans h0.2, le_rfl⟩, abs_sub_comm,
        abs_of_nonneg (by linarith [ht.2])]
    obtain ⟨hA, ℓ, hz, hℓ, hH⟩ := H (σ t) (by rw [h1, h2]; linarith)
    exact barrierLE_of_hingeAt s1 (Icc_mem_nhds ht.1 ht.2) hH hA hz hℓ

/-! ### From hinges to four points -/

/-- The comparison angle at a point where the hinge comparison holds is at most the angle. -/
theorem compAngle_le_upperAngle_of_hingeAt (H : HingeAt κ ℓ x) (hℓ : √κ * ℓ ≤ π) {γ η : ℝ → X}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < ℓ) (hγ : IsShortestOn γ (Icc 0 a))
    (hη : IsShortestOn η (Icc 0 b)) (h0 : γ 0 = x) (h0' : η 0 = x) :
    compAngle κ a b (dist (γ a) (η b)) ≤ upperAngle γ η := by
  have hs := sqrt_nonneg κ
  exact compAngle_le_of_hav_le
    (sn_nonneg ha ((mul_le_mul_of_nonneg_left (by linarith) hs).trans hℓ))
    (sn_nonneg hb ((mul_le_mul_of_nonneg_left (by linarith) hs).trans hℓ))
    ⟨upperAngle_nonneg _ _, upperAngle_le_pi _ _⟩ (H ha hb hab hγ hη h0 h0')

/-- The quadruple condition at a point `m` between `p` and `a`. -/
private theorem quadruple_between [IsGeodesicSpace X] {p a b c m : X} (hℓ : √κ * ℓ ≤ π)
    (H : HingeAt κ ℓ m) (hA : AdjacentAt m) (h : dist p m + dist m a = dist p a)
    (hpm : 0 < dist p m) (hma : 0 < dist m a) (hmb : 0 < dist m b) (hmc : 0 < dist m c)
    (hab : dist m a + dist m b < ℓ) (hbc : dist m b + dist m c < ℓ)
    (hca : dist m c + dist m a < ℓ) :
    compAngle κ (dist m a) (dist m b) (dist a b) + compAngle κ (dist m b) (dist m c) (dist b c) +
      compAngle κ (dist m c) (dist m a) (dist c a) ≤ 2 * π := by
  obtain ⟨γ₁, h₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment p m
  obtain ⟨γ₂, h₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment m a
  obtain ⟨γ₃, h₃⟩ := IsGeodesicSpace.exists_isGeodesicSegment m b
  obtain ⟨γ₄, h₄⟩ := IsGeodesicSpace.exists_isGeodesicSegment m c
  obtain ⟨σ, s1, s0, -, sa⟩ := exists_isShortestOn_through h₁ h₂ h
  obtain ⟨β, hβ, β0, βb, -⟩ := exists_isShortestOn h₃
  obtain ⟨δ, hδ, δ0, δc, -⟩ := exists_isShortestOn h₄
  have s2 : IsShortestOn σ (Icc 0 (dist m a)) := s1.mono (Icc_subset_Icc_left (by linarith))
  have s3 : IsShortestOn (fun t => σ (-t)) (Icc 0 (dist p m)) := fun u hu v hv => by
    rw [s1 _ ⟨by linarith [hu.2], by linarith [hu.1]⟩ _ ⟨by linarith [hv.2], by linarith [hv.1]⟩,
      ← abs_neg]
    congr 1; ring
  have k1 := compAngle_le_upperAngle_of_hingeAt H hℓ hma.le hmb.le hab s2 hβ s0 β0
  have k2 := compAngle_le_upperAngle_of_hingeAt H hℓ hmb.le hmc.le hbc hβ hδ β0 δ0
  have k3 := compAngle_le_upperAngle_of_hingeAt H hℓ hmc.le hma.le hca hδ s2 δ0 s0
  rw [sa, βb] at k1
  rw [βb, δc] at k2
  rw [δc, sa, upperAngle_comm] at k3
  have m1 := hA hpm hma hmb s1 hβ s0 β0
  have m2 := hA hpm hma hmc s1 hδ s0 δ0
  have m3 := upperAngle_le_add hmb hpm hmc hβ s3 hδ (by simp only [neg_zero, s0, β0])
    (by simp only [neg_zero, s0, δ0])
  rw [upperAngle_comm δ] at m2
  linarith

/-- **From hinges to four points.** If the hinge comparison for sides of total length less than `6r`
holds at the points of the ball of radius `2r` about `x`, where adjacent angles have sum at most
`π`, then the quadruple condition holds in the ball of radius `r`. For `κ > 0` it is assumed that
`6r ≤ π / √κ`. -/
theorem quadrupleOn_ball_of_hingeAt [IsGeodesicSpace X] (hr : √κ * (6 * r) ≤ π)
    (H : ∀ m ∈ ball x (2 * r), HingeAt κ (6 * r) m ∧ AdjacentAt m) :
    QuadrupleOn κ (ball x r) := by
  intro p hp a ha b hb c hc hpa hpb hpc hab hbc hca
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment p a
  obtain ⟨α, hα, α0, αa, -⟩ := exists_isShortestOn hg
  have hr0 := pos_of_mem_ball hp
  have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (dist p a) := Ioo_mem_nhdsGT hpa
  have hlim : Tendsto α (𝓝[>] 0) (𝓝 p) := by
    have h1 := hα.isLocalGeodesicOn.continuousOn 0 ⟨le_rfl, hpa.le⟩
    rw [ContinuousWithinAt, α0] at h1
    refine h1.mono_left ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT hpa]
    exact nhdsWithin_mono _ Ioo_subset_Icc_self
  have hd (y : X) : Tendsto (fun s => dist (α s) y) (𝓝[>] 0) (𝓝 (dist p y)) :=
    hlim.dist tendsto_const_nhds
  have pa := (sn_pos hpa (isModelTriangle_dist hab).lt₂).ne'
  have pb := (sn_pos hpb (isModelTriangle_dist hbc).lt₂).ne'
  have pc := (sn_pos hpc (isModelTriangle_dist hca).lt₂).ne'
  refine le_of_tendsto (((tendsto_compAngle (hd a) (hd b) tendsto_const_nhds pa pb).add
    (tendsto_compAngle (hd b) (hd c) tendsto_const_nhds pb pc)).add
    (tendsto_compAngle (hd c) (hd a) tendsto_const_nhds pc pa)) ?_
  filter_upwards [hmem, (tendsto_order.1 (hd b)).1 0 hpb, (tendsto_order.1 (hd c)).1 0 hpc]
    with s hs hsb hsc
  have h1 := hα.dist_add_dist_zero (Ioo_subset_Icc_self hs) ⟨hpa.le, le_rfl⟩ hs.2.le
  have h2 := hα.dist_zero (Ioo_subset_Icc_self hs)
  rw [α0, αa] at h1
  rw [α0] at h2
  have hm := mem_ball_of_between hp ha h1
  obtain ⟨H1, H2⟩ := H _ hm
  have hb' {u : X} (hu : u ∈ ball x r) : dist (α s) u < 3 * r := by
    rw [mem_ball] at hm hu
    linarith [dist_triangle_right (α s) u x]
  have := hb' ha
  have := hb' hb
  have := hb' hc
  exact quadruple_between hr H1 H2 h1 (by rw [h2]; exact hs.1) (by linarith [hs.2]) hsb hsc
    (by linarith) (by linarith) (by linarith)

end TopComb.Globalization
