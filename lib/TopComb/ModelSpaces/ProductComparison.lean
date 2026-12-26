module

public import TopComb.CurvatureComparison.TriangleInequality
public import TopComb.NormalBalls.ModelPlanes
public import TopComb.LengthSpaces.Products
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Comparison in the product of two model planes

Let `M` be a model space of curvature `κ`. The Euclidean product `M × M` has curvature at most `κ`
if `κ ≥ 0`, and at least `κ` if `κ ≤ 0`. This file proves the inequality for one triangle, in a form
without spaces: let two triangles in the plane of curvature `κ` have the sides `aᵢ`, `bᵢ`, `pᵢ +
qᵢ`, `i = 1, 2`, and divide the third sides in the same ratio. Then the triangle with the sides
`√(a₁² + a₂²)`, `√(b₁² + b₂²)`, `√(p₁² + p₂²) + √(q₁² + q₂²)` satisfies

`√(c₁² + c₂²) ≤ c` for `κ ≥ 0`, and `c ≤ √(c₁² + c₂²)` for `κ ≤ 0`,

where `cᵢ` and `c` are the distances from the vertices to the points of division
(`sqrt_sq_add_sq_le_cevianDist`, `cevianDist_le_sqrt_sq_add_sq`).

## Proof

Along a shortest path the distance `c` to a point in a model space satisfies
`c'' = (1 - c'²) cs c / sn c`. For `D = √(c₁² + c₂²)` the function `g(r) = r cs r / sn r` gives

`D D'' + D'² = Σ (gᵢ (vᵢ² - cᵢ'²) + cᵢ'²)`,

where `v₁² + v₂² = 1` are the squares of the speeds. For `κ ≥ 0` the function `g` decreases and is
at most `1`, so the right side is at least `g(D) (1 - D'²) + D'²`. This is the differential
inequality that characterizes curvature at most `κ`. For `κ ≤ 0` all inequalities are reversed. To
avoid the zeros of `cᵢ` the triangles are first replaced by triangles that are not degenerate.
-/

public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.CurvatureComparison TopComb.NormalBalls
  TopComb.SplittingTheorem
open scoped Topology

namespace TopComb.ModelSpaces

variable {κ s : ℝ}

/-! ### The function `r cs r / sn r` -/

/-- `sn r ≤ r` for `κ ≥ 0`, and `r ≤ sn r` for `κ ≤ 0`. The number `s` is a sign with `0 ≤ s κ`. -/
private theorem sign_mul_sub_sn (hs : 0 ≤ s * κ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ s * (r - curvatureSine κ r) := by
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have h1 := sqrt_pos.2 (neg_pos.2 h)
    have h2 : r ≤ curvatureSine κ r := by
      rw [curvatureSine_of_neg h, le_div_iff₀ h1, mul_comm]
      exact self_le_sinh_iff.2 (by positivity)
    nlinarith [nonpos_of_mul_nonneg_left hs h]
  · simp
  · have h1 := sqrt_pos.2 h
    have h2 : curvatureSine κ r ≤ r := by
      rw [curvatureSine_of_pos h, div_le_iff₀ h1, mul_comm r]
      exact sin_le (by positivity)
    exact mul_nonneg (nonneg_of_mul_nonneg_left hs h) (sub_nonneg.2 h2)

private theorem cs_mul_sn (κ r : ℝ) :
    curvatureCosine κ r * curvatureSine κ r = curvatureSine κ (2 * r) / 2 := by
  rw [two_mul, sn_add]; ring

/-- `r cs r ≤ sn r` for `κ ≥ 0`, and the reverse inequality for `κ ≤ 0`. -/
private theorem sign_mul_sn_sub (hs : 0 ≤ s * κ) {r : ℝ} (hr : 0 ≤ r) (h : √κ * r < π) :
    0 ≤ s * (curvatureSine κ r - r * curvatureCosine κ r) := by
  let f (t : ℝ) : ℝ := s * (curvatureSine κ t - t * curvatureCosine κ t)
  have hf (t : ℝ) : HasDerivAt f (s * κ * (t * curvatureSine κ t)) t := by
    refine HasDerivAt.congr_deriv (((hasDerivAt_curvatureSine κ t).sub
      ((hasDerivAt_id t).mul (hasDerivAt_curvatureCosine κ t))).const_mul s) ?_
    simp only [id]
    ring
  have hm : MonotoneOn f (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hf t).deriv]
    exact mul_nonneg hs (mul_nonneg ht.1.le (sn_nonneg ht.1.le
      ((mul_le_mul_of_nonneg_left ht.2.le (sqrt_nonneg κ)).trans h.le)))
  have := hm (left_mem_Icc.2 hr) (right_mem_Icc.2 hr) hr
  simpa [f] using this

/-- The function `r cs r / sn r` decreases for `κ ≥ 0` and increases for `κ ≤ 0`. -/
private theorem sign_mul_ratio (hs : 0 ≤ s * κ) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t)
    (h : √κ * t < π) :
    s * (t * curvatureCosine κ t / curvatureSine κ t) ≤
      s * (r * curvatureCosine κ r / curvatureSine κ r) := by
  let f (u : ℝ) : ℝ := s * (u * curvatureCosine κ u / curvatureSine κ u)
  have hpos {u : ℝ} (hu : u ∈ Icc r t) : 0 < curvatureSine κ u :=
    sn_pos (hr.trans_le hu.1) ((mul_le_mul_of_nonneg_left hu.2 (sqrt_nonneg κ)).trans_lt h)
  have hf {u : ℝ} (hu : u ∈ Icc r t) : HasDerivAt f
      (-(s * (2 * u - curvatureSine κ (2 * u)) / (2 * curvatureSine κ u ^ 2))) u := by
    have h0 := (hpos hu).ne'
    refine HasDerivAt.congr_deriv ((((hasDerivAt_id u).mul (hasDerivAt_curvatureCosine κ u)).div
      (hasDerivAt_curvatureSine κ u) h0).const_mul s) ?_
    have h1 := cs_mul_sn κ u
    have h2 := curvatureCosine_sq_add_mul_curvatureSine_sq κ u
    have h3 : curvatureSine κ (2 * u) = 2 * (curvatureCosine κ u * curvatureSine κ u) := by
      linarith
    simp only [id, one_mul, Pi.mul_apply]
    rw [h3]
    field_simp
    linear_combination (-s * u) * h2
  have hm : AntitoneOn f (Icc r t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc r t)
      (fun u hu => (hf hu).continuousAt.continuousWithinAt)
      (fun u hu => (hf (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu => ?_
    rw [(hf (interior_subset hu)).deriv]
    have hu' := interior_subset hu
    exact neg_nonpos.2 (div_nonneg (sign_mul_sub_sn hs (by linarith [hu'.1])) (by positivity))
  exact hm (left_mem_Icc.2 hrt) (right_mem_Icc.2 hrt) hrt

/-! ### Distance functions in a model space -/

section Model

variable {M : Type*} [MetricSpace M] [IsCATSpace κ M] [IsCBBSpace κ M]

/-- In a model space `2 hav` of the distance to a point is an explicit function along a shortest
path. -/
private theorem two_mul_hav_dist_eq {σ : ℝ → M} {l : ℝ} (hl : 0 < l) (hσ : IsShortestOn σ (Icc 0 l))
    {z : M} (hp : √κ * (dist (σ 0) (σ l) + dist (σ l) z + dist z (σ 0)) < 2 * π) :
    ∃ A m : ℝ, ∀ t ∈ Icc 0 l, 2 * hav κ (dist z (σ t)) =
      A * curvatureCosine κ t + m * curvatureSine κ t + 2 * hav κ t := by
  have h0 : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl.le
  have h1 : l ∈ Icc 0 l := right_mem_Icc.2 hl.le
  have hT := isModelTriangle_dist hp
  have hd : dist (σ 0) (σ l) = l := by rw [hσ 0 h0 l h1, zero_sub, abs_neg, abs_of_pos hl]
  rw [hd] at hT
  have hsn := sn_pos hl hT.lt₂
  refine ⟨2 * hav κ (dist z (σ 0)), (2 * hav κ (dist z (σ l)) -
    2 * hav κ (dist z (σ 0)) * curvatureCosine κ l - 2 * hav κ l) / curvatureSine κ l,
    fun t ht => ?_⟩
  have d1 : dist (σ 0) (σ t) = t := by rw [hσ 0 h0 t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have d2 : dist (σ t) (σ l) = l - t := by
    rw [hσ t ht l h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  have hm : dist (σ 0) (σ t) + dist (σ t) (σ l) = dist (σ 0) (σ l) := by rw [d1, d2, hd]; ring
  have hle := (IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ _) (mem_univ _) (mem_univ z)
    hm hp
  have hge := (IsCBBSpace.isCBBOn (κ := κ) univ).le_dist (mem_univ _) (mem_univ _) (mem_univ z)
    hm hp
  have hr' : √κ * dist z (σ t) ≤ π :=
    (mul_le_mul_of_nonneg_left hle (sqrt_nonneg κ)).trans (sqrt_mul_cevianDist_le _ _ _ _ _)
  rw [d1, d2] at hle hge
  have hT' : IsModelTriangle κ (dist z (σ 0)) (l - 0) (dist z (σ l)) := by rwa [sub_zero]
  have e1 := (le_cevianDist_iff_threePoint hT' ht.1 ht.2 hl dist_nonneg hr').1
    (by rwa [sub_zero])
  have e2 := (cevianDist_le_iff_threePoint hT' ht.1 ht.2 hl dist_nonneg hr').1
    (by rwa [sub_zero])
  have e := le_antisymm e1 e2
  rw [sub_zero] at e
  refine mul_left_cancel₀ hsn.ne' (e.trans ?_)
  simp only [threePoint, sub_zero, sn_sub]
  have a1 := sn_add κ (t / 2) (t / 2)
  have a2 := sn_add κ (l / 2) (l / 2)
  rw [add_halves] at a1 a2
  have a3 := sn_sub κ (l / 2) (t / 2)
  rw [← sub_div] at a3
  rw [a3]
  simp only [hav]
  field_simp
  rw [a1, a2]
  ring

/-- The distance from a point `z` to a shortest path that does not contain `z`, in a model space:
its first and second derivative. The path has the speed `v`. -/
private theorem exists_hasDerivAt_dist {σ : ℝ → M} {L v : ℝ} (hL : 0 < L) (hv : 0 ≤ v)
    (hσ : IsShortestOn σ (Icc 0 (v * L))) {z : M}
    (hp : √κ * (dist (σ 0) (σ (v * L)) + dist (σ (v * L)) z + dist z (σ 0)) < 2 * π)
    (hz : ∀ t ∈ Icc 0 L, 0 < dist z (σ (v * t))) :
    ∃ w : ℝ → ℝ, ∀ t ∈ Ioo 0 L, HasDerivAt (fun u => dist z (σ (v * u))) (w t) t ∧ |w t| ≤ v ∧
      HasDerivAt w ((v ^ 2 - w t ^ 2) * curvatureCosine κ (dist z (σ (v * t))) /
        curvatureSine κ (dist z (σ (v * t)))) t := by
  rcases hv.eq_or_lt with rfl | hv
  · refine ⟨fun _ => 0, fun t _ => ⟨?_, by simp, ?_⟩⟩
    · simpa using hasDerivAt_const t (dist z (σ 0))
    · simpa using hasDerivAt_const t (0 : ℝ)
  have hl : 0 < v * L := mul_pos hv hL
  obtain ⟨A, m, hQ⟩ := two_mul_hav_dist_eq hl hσ hp
  have hmem {t : ℝ} (ht : t ∈ Ioo 0 L) : v * t ∈ Ioo 0 (v * L) :=
    ⟨mul_pos hv ht.1, mul_lt_mul_of_pos_left ht.2 hv⟩
  have hlip {t u : ℝ} (ht : t ∈ Ioo 0 L) (hu : u ∈ Ioo 0 L) :
      |dist z (σ (v * u)) - dist z (σ (v * t))| ≤ v * |u - t| := by
    rw [dist_comm z, dist_comm z]
    refine (abs_dist_sub_le _ _ _).trans ?_
    rw [hσ _ (Ioo_subset_Icc_self (hmem hu)) _ (Ioo_subset_Icc_self (hmem ht)), ← mul_sub, abs_mul,
      abs_of_pos hv]
  have hlt {t : ℝ} (ht : t ∈ Ioo 0 L) : √κ * dist z (σ (v * t)) < π := by
    refine sqrt_mul_dist_lt_of_perimeter hσ (Ioo_subset_Icc_self (hmem ht)) hp
  have hsn {t : ℝ} (ht : t ∈ Ioo 0 L) : 0 < curvatureSine κ (dist z (σ (v * t))) :=
    sn_pos (hz t (Ioo_subset_Icc_self ht)) (hlt ht)
  let q (t : ℝ) : ℝ := v * (-κ * A * curvatureSine κ (v * t) + m * curvatureCosine κ (v * t) +
    curvatureSine κ (v * t))
  -- The derivative of `2 hav` of the distance.
  have hvt (t : ℝ) : HasDerivAt (fun u : ℝ => v * u) v t := by
    simpa only [mul_one, id] using (hasDerivAt_id t).const_mul v
  have hQ' (t : ℝ) : HasDerivAt (fun u => (A * curvatureCosine κ (v * u) +
      m * curvatureSine κ (v * u) + 2 * hav κ (v * u)) / 2) (q t / 2) t := by
    have h1 := (hasDerivAt_curvatureCosine κ (v * t)).comp t (hvt t)
    have h2 := (hasDerivAt_curvatureSine κ (v * t)).comp t (hvt t)
    have h3 := (CurvatureComparison.hasDerivAt_hav κ (v * t)).comp t (hvt t)
    refine HasDerivAt.congr_deriv
      ((((h1.const_mul A).add (h2.const_mul m)).add (h3.const_mul 2)).div_const 2) ?_
    simp only [q]
    ring
  have hq' (t : ℝ) : HasDerivAt q (v ^ 2 * (1 - κ * (A * curvatureCosine κ (v * t) +
      m * curvatureSine κ (v * t) + 2 * hav κ (v * t)))) t := by
    have h1 := (hasDerivAt_curvatureCosine κ (v * t)).comp t (hvt t)
    have h2 := (hasDerivAt_curvatureSine κ (v * t)).comp t (hvt t)
    refine HasDerivAt.congr_deriv
      ((((h2.const_mul (-κ * A)).add (h1.const_mul m)).add h2).const_mul v) ?_
    linear_combination (2 * v ^ 2) * mul_hav κ (v * t)
  -- The derivative of the distance.
  have hc {t : ℝ} (ht : t ∈ Ioo 0 L) : HasDerivAt (fun u => dist z (σ (v * u)))
      (q t / curvatureSine κ (dist z (σ (v * t)))) t := by
    have hstrict : HasStrictDerivAt (hav κ) (curvatureSine κ (dist z (σ (v * t))) / 2)
        (dist z (σ (v * t))) := by
      refine hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (.of_forall fun u => CurvatureComparison.hasDerivAt_hav κ u) ?_
      exact ((contDiff_curvatureSine κ).continuous.div_const 2).continuousAt
    have h0 : curvatureSine κ (dist z (σ (v * t))) / 2 ≠ 0 := by
      have := hsn ht; positivity
    have hcont : Tendsto (fun u => dist z (σ (v * u))) (𝓝 t) (𝓝 (dist z (σ (v * t)))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun u => v * |u - t|) (𝓝 t) (𝓝 0) := by
        have : Continuous fun u : ℝ => v * |u - t| := by fun_prop
        simpa using this.tendsto t
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h1
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      exact hlip ht hu
    have h2 := hstrict.eventually_left_inverse h0
    have hQt : (A * curvatureCosine κ (v * t) + m * curvatureSine κ (v * t) +
        2 * hav κ (v * t)) / 2 = hav κ (dist z (σ (v * t))) := by
      rw [← hQ _ (Ioo_subset_Icc_self (hmem ht))]; ring
    have h3 := (hstrict.to_localInverse h0).hasDerivAt
    rw [← hQt] at h3
    have h4 := h3.comp t (hQ' t)
    convert h4.congr_of_eventuallyEq ?_ using 1
    · have := (hsn ht).ne'
      field_simp
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2, hcont.eventually h2] with u hu hu2
      rw [Function.comp_apply, ← hQ _ (Ioo_subset_Icc_self (hmem hu))]
      rw [show 2 * hav κ (dist z (σ (v * u))) / 2 = hav κ (dist z (σ (v * u))) by ring]
      exact hu2.symm
  refine ⟨fun t => q t / curvatureSine κ (dist z (σ (v * t))), fun t ht => ⟨hc ht, ?_, ?_⟩⟩
  · refine (hc ht).le_of_lip' hv.le ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hlip ht hu
  · have h0 := (hsn ht).ne'
    have h1 := (hasDerivAt_curvatureSine κ (dist z (σ (v * t)))).comp t (hc ht)
    refine HasDerivAt.congr_deriv ((hq' t).div h1 h0) ?_
    rw [← hQ _ (Ioo_subset_Icc_self (hmem ht)), show κ * (2 * hav κ (dist z (σ (v * t)))) =
      2 * (κ * hav κ (dist z (σ (v * t)))) by ring, mul_hav]
    field_simp
    ring

end Model

/-! ### The differential inequality in the product -/

/-- The algebraic part of the differential inequality. -/
private theorem sign_algebra (hs : 0 ≤ s * κ) {r₁ r₂ w₁ w₂ v₁ v₂ D : ℝ} (h1 : 0 < r₁) (h2 : 0 < r₂)
    (hw1 : |w₁| ≤ v₁) (hw2 : |w₂| ≤ v₂) (hv : v₁ ^ 2 + v₂ ^ 2 = 1) (hD : 0 < D)
    (hD2 : D ^ 2 = r₁ ^ 2 + r₂ ^ 2) (hlt : √κ * D < π) :
    0 ≤ s * (curvatureCosine κ D * ((r₁ * w₁ + r₂ * w₂) / D) * ((r₁ * w₁ + r₂ * w₂) / D) +
      curvatureSine κ D * (((w₁ * w₁ + r₁ * ((v₁ ^ 2 - w₁ ^ 2) * curvatureCosine κ r₁ /
        curvatureSine κ r₁) + (w₂ * w₂ + r₂ * ((v₂ ^ 2 - w₂ ^ 2) * curvatureCosine κ r₂ /
        curvatureSine κ r₂))) * D - (r₁ * w₁ + r₂ * w₂) * ((r₁ * w₁ + r₂ * w₂) / D)) / D ^ 2) -
      curvatureCosine κ D) := by
  have hr1 : r₁ ≤ D := by nlinarith
  have hr2 : r₂ ≤ D := by nlinarith
  have hsn : 0 < curvatureSine κ D := sn_pos hD hlt
  have g1 := sign_mul_ratio hs h1 hr1 hlt
  have g2 := sign_mul_ratio hs h2 hr2 hlt
  have g3 : 0 ≤ s * (1 - D * curvatureCosine κ D / curvatureSine κ D) := by
    have := div_nonneg (sign_mul_sn_sub hs hD.le hlt) hsn.le
    convert this using 1
    field_simp
  have k1 : 0 ≤ v₁ ^ 2 - w₁ ^ 2 := sub_nonneg.2 (sq_le_sq' (by linarith [neg_abs_le w₁])
    ((le_abs_self _).trans hw1))
  have k2 : 0 ≤ v₂ ^ 2 - w₂ ^ 2 := sub_nonneg.2 (sq_le_sq' (by linarith [neg_abs_le w₂])
    ((le_abs_self _).trans hw2))
  have k3 : 0 ≤ w₁ ^ 2 + w₂ ^ 2 - ((r₁ * w₁ + r₂ * w₂) / D) ^ 2 := by
    rw [div_pow, sub_nonneg, div_le_iff₀ (by positivity), hD2]
    nlinarith [sq_nonneg (r₁ * w₂ - r₂ * w₁)]
  have hcs : curvatureCosine κ D =
      curvatureSine κ D / D * (D * curvatureCosine κ D / curvatureSine κ D) := by
    field_simp
  generalize hG : D * curvatureCosine κ D / curvatureSine κ D = G at *
  have e1 : r₁ * ((v₁ ^ 2 - w₁ ^ 2) * curvatureCosine κ r₁ / curvatureSine κ r₁) =
      (v₁ ^ 2 - w₁ ^ 2) * (r₁ * curvatureCosine κ r₁ / curvatureSine κ r₁) := by ring
  have e2 : r₂ * ((v₂ ^ 2 - w₂ ^ 2) * curvatureCosine κ r₂ / curvatureSine κ r₂) =
      (v₂ ^ 2 - w₂ ^ 2) * (r₂ * curvatureCosine κ r₂ / curvatureSine κ r₂) := by ring
  rw [e1, e2]
  generalize r₁ * curvatureCosine κ r₁ / curvatureSine κ r₁ = G₁ at *
  generalize r₂ * curvatureCosine κ r₂ / curvatureSine κ r₂ = G₂ at *
  generalize hW : (r₁ * w₁ + r₂ * w₂) / D = W at *
  have hW' : r₁ * w₁ + r₂ * w₂ = W * D := by rw [← hW]; field_simp
  have key : 0 ≤ curvatureSine κ D / D * ((v₁ ^ 2 - w₁ ^ 2) * (s * G₁ - s * G) +
      (v₂ ^ 2 - w₂ ^ 2) * (s * G₂ - s * G) + (w₁ ^ 2 + w₂ ^ 2 - W ^ 2) * (s * (1 - G))) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (mul_nonneg k1 (sub_nonneg.2 g1))
      (mul_nonneg k2 (sub_nonneg.2 g2))) (mul_nonneg k3 g3))
  convert key using 1
  rw [hW', hcs]
  field_simp
  linear_combination (s * G) * hv

/-- The function `2 hav` of `√(c₁² + c₂²)` satisfies the differential inequality of the product. -/
private theorem exists_hasDerivAt_product (hs : 0 ≤ s * κ) {c₁ c₂ w₁ w₂ : ℝ → ℝ} {v₁ v₂ L t : ℝ}
    (hv : v₁ ^ 2 + v₂ ^ 2 = 1) (ht : t ∈ Ioo 0 L)
    (h₁ : ∀ u ∈ Ioo 0 L, HasDerivAt c₁ (w₁ u) u ∧ |w₁ u| ≤ v₁ ∧
      HasDerivAt w₁ ((v₁ ^ 2 - w₁ u ^ 2) * curvatureCosine κ (c₁ u) / curvatureSine κ (c₁ u)) u)
    (h₂ : ∀ u ∈ Ioo 0 L, HasDerivAt c₂ (w₂ u) u ∧ |w₂ u| ≤ v₂ ∧
      HasDerivAt w₂ ((v₂ ^ 2 - w₂ u ^ 2) * curvatureCosine κ (c₂ u) / curvatureSine κ (c₂ u)) u)
    (hc₁ : ∀ u ∈ Ioo 0 L, 0 < c₁ u) (hc₂ : ∀ u ∈ Ioo 0 L, 0 < c₂ u)
    (hlt : √κ * √(c₁ t ^ 2 + c₂ t ^ 2) < π) :
    ∃ (f' : ℝ → ℝ) (d : ℝ),
      (∀ᶠ u in 𝓝 t, HasDerivAt (fun u => 2 * hav κ √(c₁ u ^ 2 + c₂ u ^ 2)) (f' u) u) ∧
      HasDerivAt f' d t ∧ 0 ≤ s * (d - (1 - κ * (2 * hav κ √(c₁ t ^ 2 + c₂ t ^ 2)))) := by
  let D (u : ℝ) : ℝ := √(c₁ u ^ 2 + c₂ u ^ 2)
  have hpos {u : ℝ} (hu : u ∈ Ioo 0 L) : 0 < c₁ u ^ 2 + c₂ u ^ 2 := by
    have := hc₁ u hu; have := hc₂ u hu; positivity
  have hD0 {u : ℝ} (hu : u ∈ Ioo 0 L) : 0 < D u := sqrt_pos.2 (hpos hu)
  have hD {u : ℝ} (hu : u ∈ Ioo 0 L) : HasDerivAt D ((c₁ u * w₁ u + c₂ u * w₂ u) / D u) u := by
    refine HasDerivAt.congr_deriv
      ((((h₁ u hu).1.pow 2).add ((h₂ u hu).1.pow 2)).sqrt (hpos hu).ne') ?_
    change _ / (2 * D u) = _
    have := (hD0 hu).ne'
    field_simp
    norm_num
    ring
  have h3 := ((hasDerivAt_curvatureSine κ (D t)).comp t (hD ht)).mul
    ((((h₁ t ht).1.mul (h₁ t ht).2.2).add ((h₂ t ht).1.mul (h₂ t ht).2.2)).div (hD ht)
      (hD0 ht).ne')
  refine ⟨fun u => curvatureSine κ (D u) * ((c₁ u * w₁ u + c₂ u * w₂ u) / D u), _, ?_, h3, ?_⟩
  rotate_left
  · have h4 := sign_algebra hs (hc₁ t ht) (hc₂ t ht) (h₁ t ht).2.1 (h₂ t ht).2.1 hv (hD0 ht)
      (sq_sqrt (hpos ht).le) hlt
    have h5 : 1 - κ * (2 * hav κ √(c₁ t ^ 2 + c₂ t ^ 2)) = curvatureCosine κ (D t) := by
      have := mul_hav κ (D t)
      change 1 - κ * (2 * hav κ (D t)) = _
      linarith
    rw [h5]
    exact h4
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    refine HasDerivAt.congr_deriv
      (((CurvatureComparison.hasDerivAt_hav κ (D u)).comp u (hD hu)).const_mul 2) ?_
    ring

/-! ### Triangles that are not degenerate -/

/-- A triangle in a model space with a parametrized side. -/
private theorem exists_side {M : Type*} [MetricSpace M] [IsCATSpace κ M] [IsCBBSpace κ M]
    (hM : HasModelTriangles κ M) {a b l : ℝ} (h : IsModelTriangle κ a l b) (hl : l < a + b) :
    ∃ (σ : ℝ → M) (z : M), IsShortestOn σ (Icc 0 l) ∧ dist z (σ 0) = a ∧ dist z (σ l) = b ∧
      ∀ t ∈ Icc 0 l, dist z (σ t) = cevianDist κ a b t (l - t) ∧ 0 < dist z (σ t) := by
  obtain ⟨x, z, y, hxz, hxy, hzy⟩ := hM a l b h
  obtain ⟨τ, hτ⟩ := (IsCATSpace.isCATOn (κ := κ) univ).exists_isGeodesicSegment (mem_univ x)
    (mem_univ y) (by rw [hxy]; exact h.lt₂)
  have hσ := hτ.isShortestOn
  rw [hxy] at hσ
  have e0 : τ (0 / l) = x := by rw [zero_div, hτ.source]
  have e1 : τ (l / l) = y := by
    rcases h.nonneg₂.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, hτ.source]
      exact dist_eq_zero.1 (by rw [hxy, ← h0])
    · rw [div_self h0.ne', hτ.target]
  obtain ⟨σ, hσe⟩ : ∃ σ : ℝ → M, σ = fun t => τ (t / l) := ⟨_, rfl⟩
  rw [← hσe] at hσ
  replace e0 : σ 0 = x := by rw [hσe]; exact e0
  replace e1 : σ l = y := by rw [hσe]; exact e1
  have h0 : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 h.nonneg₂
  have h1 : l ∈ Icc 0 l := right_mem_Icc.2 h.nonneg₂
  refine ⟨σ, z, hσ, by rw [e0, dist_comm, hxz], by rw [e1, hzy], fun t ht => ?_⟩
  have d1 := hσ 0 h0 t ht
  have d2 := hσ t ht l h1
  rw [e0, zero_sub, abs_neg, abs_of_nonneg ht.1] at d1
  rw [e1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at d2
  have hm : dist x (σ t) + dist (σ t) y = dist x y := by rw [d1, d2, hxy]; ring
  have hp : √κ * (dist x y + dist y z + dist z x) < 2 * π := by
    rw [hxy, dist_comm y, hzy, dist_comm z, hxz]
    convert h.perimeter_lt using 2
    ring
  have hle := (IsCATSpace.isCATOn (κ := κ) univ).dist_le (mem_univ _) (mem_univ _) (mem_univ z)
    hm hp
  have hge := (IsCBBSpace.isCBBOn (κ := κ) univ).le_dist (mem_univ _) (mem_univ _) (mem_univ z)
    hm hp
  rw [d1, d2, hzy, dist_comm z x, hxz] at hle hge
  refine ⟨le_antisymm hle hge, dist_pos.2 fun h2 => ?_⟩
  rw [← h2, hxz] at d1
  rw [← h2, hzy] at d2
  linarith

private theorem sq_div_add_sq_div {l₁ l₂ : ℝ} (hL : 0 < √(l₁ ^ 2 + l₂ ^ 2)) :
    (l₁ / √(l₁ ^ 2 + l₂ ^ 2)) ^ 2 + (l₂ / √(l₁ ^ 2 + l₂ ^ 2)) ^ 2 = 1 := by
  rw [div_pow, div_pow, ← add_div, sq_sqrt (by positivity), div_self (sqrt_pos.1 hL).ne']

/-- The comparison in the product for triangles that are not degenerate. -/
private theorem comparison_of_lt (hs' : s = 1 ∨ s = -1) (hs : 0 ≤ s * κ)
    {a₁ b₁ l₁ a₂ b₂ l₂ c : ℝ} (h₁ : IsModelTriangle κ a₁ l₁ b₁) (h₂ : IsModelTriangle κ a₂ l₂ b₂)
    (n₁ : l₁ < a₁ + b₁) (n₂ : l₂ < a₂ + b₂) (hL : 0 < √(l₁ ^ 2 + l₂ ^ 2))
    (hp : √κ * (√(a₁ ^ 2 + a₂ ^ 2) + √(l₁ ^ 2 + l₂ ^ 2) + √(b₁ ^ 2 + b₂ ^ 2)) < 2 * π)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * (cevianDist κ √(a₁ ^ 2 + a₂ ^ 2) √(b₁ ^ 2 + b₂ ^ 2) (c * √(l₁ ^ 2 + l₂ ^ 2))
        ((1 - c) * √(l₁ ^ 2 + l₂ ^ 2)) -
      √(cevianDist κ a₁ b₁ (c * l₁) ((1 - c) * l₁) ^ 2 +
        cevianDist κ a₂ b₂ (c * l₂) ((1 - c) * l₂) ^ 2)) := by
  obtain ⟨M, _, _, _, hM⟩ := exists_modelPlane κ
  obtain ⟨σ₁, z₁, hσ₁, ha₁, hb₁, hc₁⟩ := exists_side hM h₁ n₁
  obtain ⟨σ₂, z₂, hσ₂, ha₂, hb₂, hc₂⟩ := exists_side hM h₂ n₂
  have hv := sq_div_add_sq_div hL
  generalize hL' : √(l₁ ^ 2 + l₂ ^ 2) = L at *
  have hv₁ : l₁ / L * L = l₁ := div_mul_cancel₀ _ hL.ne'
  have hv₂ : l₂ / L * L = l₂ := div_mul_cancel₀ _ hL.ne'
  have hv₁0 : 0 ≤ l₁ / L := div_nonneg h₁.nonneg₂ hL.le
  have hv₂0 : 0 ≤ l₂ / L := div_nonneg h₂.nonneg₂ hL.le
  generalize l₁ / L = v₁ at *
  generalize l₂ / L = v₂ at *
  subst hv₁ hv₂
  have m₁ {t : ℝ} (ht : t ∈ Icc 0 L) : v₁ * t ∈ Icc 0 (v₁ * L) :=
    ⟨mul_nonneg hv₁0 ht.1, mul_le_mul_of_nonneg_left ht.2 hv₁0⟩
  have m₂ {t : ℝ} (ht : t ∈ Icc 0 L) : v₂ * t ∈ Icc 0 (v₂ * L) :=
    ⟨mul_nonneg hv₂0 ht.1, mul_le_mul_of_nonneg_left ht.2 hv₂0⟩
  let γ (t : ℝ) : WithLp 2 (M × M) := WithLp.toLp 2 (σ₁ (v₁ * t), σ₂ (v₂ * t))
  let Z : WithLp 2 (M × M) := WithLp.toLp 2 (z₁, z₂)
  have hdist (x y : WithLp 2 (M × M)) :
      dist x y = √(dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    rw [← prod_dist_sq, sqrt_sq dist_nonneg]
  have hZ (t : ℝ) : dist Z (γ t) = √(dist z₁ (σ₁ (v₁ * t)) ^ 2 + dist z₂ (σ₂ (v₂ * t)) ^ 2) :=
    hdist _ _
  have hγ : IsShortestOn γ (Icc 0 L) := by
    intro t ht u hu
    rw [hdist]
    change √(dist (σ₁ (v₁ * t)) (σ₁ (v₁ * u)) ^ 2 + dist (σ₂ (v₂ * t)) (σ₂ (v₂ * u)) ^ 2) = _
    rw [hσ₁ _ (m₁ ht) _ (m₁ hu), hσ₂ _ (m₂ ht) _ (m₂ hu), sq_abs, sq_abs, ← sqrt_sq_eq_abs]
    congr 1
    linear_combination (t - u) ^ 2 * hv
  have h0 : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL.le
  have h1 : L ∈ Icc 0 L := right_mem_Icc.2 hL.le
  have hA : dist Z (γ 0) = √(a₁ ^ 2 + a₂ ^ 2) := by rw [hZ, mul_zero, mul_zero, ha₁, ha₂]
  have hB : dist Z (γ L) = √(b₁ ^ 2 + b₂ ^ 2) := by rw [hZ, hb₁, hb₂]
  have hAB : dist (γ 0) (γ L) = L := by rw [hγ 0 h0 L h1, zero_sub, abs_neg, abs_of_pos hL]
  have hper : √κ * (dist (γ 0) (γ L) + dist (γ L) Z + dist Z (γ 0)) < 2 * π := by
    rw [dist_comm (γ L), hA, hB, hAB]
    convert hp using 2
    ring
  have hper₁ : √κ * (dist (σ₁ 0) (σ₁ (v₁ * L)) + dist (σ₁ (v₁ * L)) z₁ + dist z₁ (σ₁ 0)) <
      2 * π := by
    have := m₁ h0
    rw [mul_zero] at this
    rw [dist_comm _ z₁, ha₁, hb₁, hσ₁ 0 this _ (m₁ h1), zero_sub, abs_neg, abs_of_nonneg h₁.nonneg₂]
    convert h₁.perimeter_lt using 2
    ring
  have hper₂ : √κ * (dist (σ₂ 0) (σ₂ (v₂ * L)) + dist (σ₂ (v₂ * L)) z₂ + dist z₂ (σ₂ 0)) <
      2 * π := by
    have := m₂ h0
    rw [mul_zero] at this
    rw [dist_comm _ z₂, ha₂, hb₂, hσ₂ 0 this _ (m₂ h1), zero_sub, abs_neg, abs_of_nonneg h₂.nonneg₂]
    convert h₂.perimeter_lt using 2
    ring
  obtain ⟨w₁, hw₁⟩ := exists_hasDerivAt_dist hL hv₁0 hσ₁ hper₁ fun t ht => (hc₁ _ (m₁ ht)).2
  obtain ⟨w₂, hw₂⟩ := exists_hasDerivAt_dist hL hv₂0 hσ₂ hper₂ fun t ht => (hc₂ _ (m₂ ht)).2
  have hmain (t : ℝ) (ht : t ∈ Ioo 0 L) : ∃ (f' : ℝ → ℝ) (d : ℝ),
      (∀ᶠ u in 𝓝 t, HasDerivAt (fun u => 2 * hav κ (dist Z (γ u))) (f' u) u) ∧
      HasDerivAt f' d t ∧ 0 ≤ s * (d - (1 - κ * (2 * hav κ (dist Z (γ t))))) := by
    have hlt := sqrt_mul_dist_lt_of_perimeter hγ (Ioo_subset_Icc_self ht) hper
    simp only [hZ] at hlt ⊢
    exact exists_hasDerivAt_product hs hv ht hw₁ hw₂
      (fun u hu => (hc₁ _ (m₁ (Ioo_subset_Icc_self hu))).2)
      (fun u hu => (hc₂ _ (m₂ (Ioo_subset_Icc_self hu))).2) hlt
  have hcL : c * L ∈ Icc 0 L := ⟨mul_nonneg hc.1 hL.le, mul_le_of_le_one_left hL.le hc.2⟩
  have hD : √(cevianDist κ a₁ b₁ (c * (v₁ * L)) ((1 - c) * (v₁ * L)) ^ 2 +
      cevianDist κ a₂ b₂ (c * (v₂ * L)) ((1 - c) * (v₂ * L)) ^ 2) = dist Z (γ (c * L)) := by
    rw [hZ, (hc₁ _ (m₁ hcL)).1, (hc₂ _ (m₂ hcL)).1]
    congr 4 <;> ring
  rw [hD, ← hA, ← hB]
  have e1 : c * L = c * L - 0 := (sub_zero _).symm
  have e2 : (1 - c) * L = L - c * L := by ring
  rw [e2]
  nth_rw 1 [e1]
  rcases hs' with rfl | rfl
  · rw [one_mul, sub_nonneg]
    refine dist_le_cevianDist_of_barrierGE hγ hper (fun t ht => ?_) hcL
    obtain ⟨f', d, hf, hf', hd⟩ := hmain t ht
    exact barrierGE_of_hasDerivAt hf hf' (by linarith)
  · rw [neg_one_mul, neg_sub, sub_nonneg]
    refine cevianDist_le_dist_of_barrierLE hγ hper (fun t ht => ?_) hcL
    obtain ⟨f', d, hf, hf', hd⟩ := hmain t ht
    exact barrierLE_of_hasDerivAt hf hf' (by linarith)

/-! ### The comparison for all triangles -/

private theorem continuous_havInv (κ : ℝ) : Continuous (havInv κ) := by
  by_cases h1 : 0 < κ
  · rw [show havInv κ = fun u => 2 * (arcsin (√κ * √u) / √κ) from
      funext fun u => by rw [havInv, ite_eq_left h1]]
    fun_prop
  by_cases h2 : κ = 0
  · rw [show havInv κ = fun u => 2 * √u from
      funext fun u => by rw [havInv, ite_eq_right h1, ite_eq_left h2]]
    fun_prop
  · rw [show havInv κ = fun u => 2 * (arsinh (√(-κ) * √u) / √(-κ)) from
      funext fun u => by rw [havInv, ite_eq_right h1, ite_eq_right h2]]
    exact ((continuous_const.mul continuous_sqrt).arsinh.div_const _).const_mul 2

private theorem cevianDist_eq_havInv {a b p q : ℝ} (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : 0 < p + q) : cevianDist κ a b p q =
      havInv κ ((curvatureSine κ q * hav κ a + curvatureSine κ p * hav κ b -
        2 * (curvatureSine κ ((p + q) / 2) * curvatureSine κ (p / 2) *
        curvatureSine κ (q / 2))) / curvatureSine κ (p + q)) := by
  rw [← h.stewart hp hq, mul_div_cancel_left₀ _ (sn_pos hpq h.lt₂).ne',
    havInv_hav (cevianDist_nonneg _ _ _ _ _) (sqrt_mul_cevianDist_le _ _ _ _ _)]

/-- `cevianDist` is a continuous function of the sides. -/
theorem tendsto_cevianDist {ι : Type*} {F : Filter ι} {a b p q : ℝ} {f g : ι → ℝ}
    (h : IsModelTriangle κ a (p + q) b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : Tendsto f F (𝓝 a))
    (hg : Tendsto g F (𝓝 b)) (hfg : ∀ᶠ i in F, IsModelTriangle κ (f i) (p + q) (g i)) :
    Tendsto (fun i => cevianDist κ (f i) (g i) p q) F (𝓝 (cevianDist κ a b p q)) := by
  rcases (add_nonneg hp hq).eq_or_lt with h0 | h0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0 hq0
    simp only [cevianDist, curvatureSine_zero_right, mul_zero, zero_mul, add_zero, sub_zero]
    exact ((continuous_havInv κ).comp (continuous_hav κ)).continuousAt.tendsto.comp hf
  · rw [cevianDist_eq_havInv h hp hq h0]
    refine Tendsto.congr' (hfg.mono fun i hi => (cevianDist_eq_havInv hi hp hq h0).symm) ?_
    refine (continuous_havInv κ).continuousAt.tendsto.comp ((Tendsto.sub_const (Tendsto.add
      (Tendsto.const_mul _ ?_) (Tendsto.const_mul _ ?_)) _).div_const _)
    · exact (continuous_hav κ).continuousAt.tendsto.comp hf
    · exact (continuous_hav κ).continuousAt.tendsto.comp hg

private theorem minkowski {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h₁ : a₁ ≤ b₁ + c₁)
    (h₂ : a₂ ≤ b₂ + c₂) : √(a₁ ^ 2 + a₂ ^ 2) ≤ √(b₁ ^ 2 + b₂ ^ 2) + √(c₁ ^ 2 + c₂ ^ 2) := by
  have hB := sq_sqrt (show 0 ≤ b₁ ^ 2 + b₂ ^ 2 by positivity)
  have hC := sq_sqrt (show 0 ≤ c₁ ^ 2 + c₂ ^ 2 by positivity)
  have h3 : b₁ * c₁ + b₂ * c₂ ≤ √(b₁ ^ 2 + b₂ ^ 2) * √(c₁ ^ 2 + c₂ ^ 2) := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, hB, hC]
    nlinarith [sq_nonneg (b₁ * c₂ - b₂ * c₁)]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [pow_le_pow_left₀ ha₁ h₁ 2, pow_le_pow_left₀ ha₂ h₂ 2]

/-- The product of two triangles of the plane of curvature `κ`: the numbers `√(a₁² + a₂²)`,
`√(l₁² + l₂²)`, `√(b₁² + b₂²)` are the sides of a triangle, if the perimeter is small. -/
theorem IsModelTriangle.sqrt_add_sq {a₁ b₁ l₁ a₂ b₂ l₂ : ℝ} (h₁ : IsModelTriangle κ a₁ l₁ b₁)
    (h₂ : IsModelTriangle κ a₂ l₂ b₂)
    (hp : √κ * (√(a₁ ^ 2 + a₂ ^ 2) + √(l₁ ^ 2 + l₂ ^ 2) + √(b₁ ^ 2 + b₂ ^ 2)) < 2 * π) :
    IsModelTriangle κ √(a₁ ^ 2 + a₂ ^ 2) √(l₁ ^ 2 + l₂ ^ 2) √(b₁ ^ 2 + b₂ ^ 2) :=
  ⟨minkowski h₁.nonneg₁ h₂.nonneg₁ h₁.le₁ h₂.le₁, minkowski h₁.nonneg₂ h₂.nonneg₂ h₁.le₂ h₂.le₂,
    minkowski h₁.nonneg₃ h₂.nonneg₃ h₁.le₃ h₂.le₃, hp⟩

private theorem comparison (hs' : s = 1 ∨ s = -1) (hs : 0 ≤ s * κ)
    {a₁ b₁ l₁ a₂ b₂ l₂ c : ℝ} (h₁ : IsModelTriangle κ a₁ l₁ b₁) (h₂ : IsModelTriangle κ a₂ l₂ b₂)
    (hp : √κ * (√(a₁ ^ 2 + a₂ ^ 2) + √(l₁ ^ 2 + l₂ ^ 2) + √(b₁ ^ 2 + b₂ ^ 2)) < 2 * π)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * (cevianDist κ √(a₁ ^ 2 + a₂ ^ 2) √(b₁ ^ 2 + b₂ ^ 2) (c * √(l₁ ^ 2 + l₂ ^ 2))
        ((1 - c) * √(l₁ ^ 2 + l₂ ^ 2)) -
      √(cevianDist κ a₁ b₁ (c * l₁) ((1 - c) * l₁) ^ 2 +
        cevianDist κ a₂ b₂ (c * l₂) ((1 - c) * l₂) ^ 2)) := by
  have hc1 := sub_nonneg.2 hc.2
  have h := IsModelTriangle.sqrt_add_sq h₁ h₂ hp
  rcases (sqrt_nonneg (l₁ ^ 2 + l₂ ^ 2)).eq_or_lt with hL | hL
  · have h0 := (sqrt_eq_zero (by positivity)).1 hL.symm
    have hl₁ : l₁ = 0 := by nlinarith [sq_nonneg l₂]
    have hl₂ : l₂ = 0 := by nlinarith [sq_nonneg l₁]
    have hz {a b : ℝ} (ha : 0 ≤ a) (ha' : √κ * a ≤ π) : cevianDist κ a b 0 0 = a := by
      simp only [cevianDist, curvatureSine_zero_right, mul_zero, zero_mul, add_zero, sub_zero]
      exact havInv_hav ha ha'
    rw [← hL, hl₁, hl₂, mul_zero, mul_zero, hz h.nonneg₁ h.lt₁.le, hz h₁.nonneg₁ h₁.lt₁.le,
      hz h₂.nonneg₁ h₂.lt₁.le, sub_self, mul_zero]
  have hadd (r : ℝ) : Tendsto (fun ε => r + ε) (𝓝[>] 0) (𝓝 r) := by
    have : Tendsto (fun ε => r + ε) (𝓝 0) (𝓝 (r + 0)) := (continuous_const_add r).tendsto 0
    rw [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsq (r t : ℝ) : Tendsto (fun ε => √((r + ε) ^ 2 + (t + ε) ^ 2)) (𝓝[>] 0)
      (𝓝 √(r ^ 2 + t ^ 2)) := (((hadd r).pow 2).add ((hadd t).pow 2)).sqrt
  have hT {a l b : ℝ} (hT : IsModelTriangle κ a l b) :
      ∀ᶠ ε in 𝓝[>] 0, IsModelTriangle κ (a + ε) l (b + ε) := by
    have h3 := (((hadd a).add_const l).add (hadd b)).const_mul √κ
    filter_upwards [h3.eventually_lt_const hT.perimeter_lt, self_mem_nhdsWithin] with ε h4 h5
    have h5' : 0 < ε := h5
    exact ⟨by linarith [hT.le₁], by linarith [hT.le₂], by linarith [hT.le₃], h4⟩
  have hper := ((((hsq a₁ a₂).add_const √(l₁ ^ 2 + l₂ ^ 2)).add (hsq b₁ b₂)).const_mul
    √κ).eventually_lt_const hp
  have e (l : ℝ) : c * l + (1 - c) * l = l := by ring
  have t₁ := tendsto_cevianDist (p := c * l₁) (q := (1 - c) * l₁) (by rwa [e])
    (mul_nonneg hc.1 h₁.nonneg₂) (mul_nonneg hc1 h₁.nonneg₂) (hadd a₁) (hadd b₁)
    (by simpa only [e] using hT h₁)
  have t₂ := tendsto_cevianDist (p := c * l₂) (q := (1 - c) * l₂) (by rwa [e])
    (mul_nonneg hc.1 h₂.nonneg₂) (mul_nonneg hc1 h₂.nonneg₂) (hadd a₂) (hadd b₂)
    (by simpa only [e] using hT h₂)
  have t₃ := tendsto_cevianDist (p := c * √(l₁ ^ 2 + l₂ ^ 2)) (q := (1 - c) * √(l₁ ^ 2 + l₂ ^ 2))
    (by rwa [e]) (mul_nonneg hc.1 hL.le) (mul_nonneg hc1 hL.le) (hsq a₁ a₂) (hsq b₁ b₂) (by
      filter_upwards [hT h₁, hT h₂, hper] with ε i₁ i₂ i₃
      rw [e]
      exact IsModelTriangle.sqrt_add_sq i₁ i₂ i₃)
  refine ge_of_tendsto ((t₃.sub ((t₁.pow 2).add (t₂.pow 2)).sqrt).const_mul s) ?_
  filter_upwards [hT h₁, hT h₂, hper, self_mem_nhdsWithin] with ε i₁ i₂ i₃ hε
  have hε' : 0 < ε := hε
  exact comparison_of_lt hs' hs i₁ i₂ (by linarith [h₁.le₂]) (by linarith [h₂.le₂]) hL i₃ hc

variable {a₁ b₁ l₁ a₂ b₂ l₂ c : ℝ}

/-- **Comparison in the product of two planes of curvature `κ ≥ 0`.** Two triangles in the plane of
curvature `κ` have the sides `aᵢ`, `lᵢ`, `bᵢ`, and the sides `lᵢ` are divided in the ratio
`c : 1 - c`. The triangle with the sides `√(a₁² + a₂²)`, `√(l₁² + l₂²)`, `√(b₁² + b₂²)` in the
product is not thicker than the triangle with these sides in the plane of curvature `κ`. -/
theorem sqrt_sq_add_sq_le_cevianDist (hκ : 0 ≤ κ) (h₁ : IsModelTriangle κ a₁ l₁ b₁)
    (h₂ : IsModelTriangle κ a₂ l₂ b₂)
    (hp : √κ * (√(a₁ ^ 2 + a₂ ^ 2) + √(l₁ ^ 2 + l₂ ^ 2) + √(b₁ ^ 2 + b₂ ^ 2)) < 2 * π)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    √(cevianDist κ a₁ b₁ (c * l₁) ((1 - c) * l₁) ^ 2 +
        cevianDist κ a₂ b₂ (c * l₂) ((1 - c) * l₂) ^ 2) ≤
      cevianDist κ √(a₁ ^ 2 + a₂ ^ 2) √(b₁ ^ 2 + b₂ ^ 2) (c * √(l₁ ^ 2 + l₂ ^ 2))
        ((1 - c) * √(l₁ ^ 2 + l₂ ^ 2)) := by
  have := comparison (Or.inl rfl) (by rwa [one_mul]) h₁ h₂ hp hc
  linarith

/-- **Comparison in the product of two planes of curvature `κ ≤ 0`.** Two triangles in the plane of
curvature `κ` have the sides `aᵢ`, `lᵢ`, `bᵢ`, and the sides `lᵢ` are divided in the ratio
`c : 1 - c`. The triangle with the sides `√(a₁² + a₂²)`, `√(l₁² + l₂²)`, `√(b₁² + b₂²)` in the
product is not thinner than the triangle with these sides in the plane of curvature `κ`. -/
theorem cevianDist_le_sqrt_sq_add_sq (hκ : κ ≤ 0) (h₁ : IsModelTriangle κ a₁ l₁ b₁)
    (h₂ : IsModelTriangle κ a₂ l₂ b₂) (hc : c ∈ Icc (0 : ℝ) 1) :
    cevianDist κ √(a₁ ^ 2 + a₂ ^ 2) √(b₁ ^ 2 + b₂ ^ 2) (c * √(l₁ ^ 2 + l₂ ^ 2))
        ((1 - c) * √(l₁ ^ 2 + l₂ ^ 2)) ≤
      √(cevianDist κ a₁ b₁ (c * l₁) ((1 - c) * l₁) ^ 2 +
        cevianDist κ a₂ b₂ (c * l₂) ((1 - c) * l₂) ^ 2) := by
  have := comparison (Or.inr rfl) (by linarith) h₁ h₂
    (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity) hc
  linarith

end TopComb.ModelSpaces
