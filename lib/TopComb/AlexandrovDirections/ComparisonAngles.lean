module

public import TopComb.AlexandrovDirections.Compactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparison angles near a point, curvature bounded below

Let `p` be a point of a finite-dimensional Alexandrov space. **Near `p` the comparison angle at `p`
of two points is nearly the angle of all shortest paths from `p` to these points**, uniformly in the
points and the paths (`IsAlexandrov.exists_abs_compAngle_sub_upperAngle_lt`). The points can have
very different distances from `p`. The comparison angle can be taken in the plane of any curvature.

The comparison angle is not larger than the angle. For the other estimate the shorter path is
replaced by one of finitely many long paths with nearly the same direction. By monotonicity the
comparison angle does not become smaller, if the point on this path is moved away from `p` until the
distances of the two points from `p` are equal. For points at equal distances the uniform estimate
of distances gives the claim.

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Remark 10.9.4.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.MetricCones TopComb.MetricAngles
open TopComb.MetricCones.KCone TopComb.TangentCones TopComb.AlexandrovSpaces
open scoped Topology

namespace TopComb.AlexandrovDirections

/-! ### Elementary estimates -/

/-- The cosine determines angles in `[0, π]` uniformly. -/
theorem sq_sub_le_mul_abs_cos_sub_cos {u v : ℝ} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π) :
    (u - v) ^ 2 ≤ 8 * |cos u - cos v| := by
  wlog h : v ≤ u generalizing u v
  · have := this hv hu (le_of_not_ge h)
    rwa [abs_sub_comm, ← neg_sub, neg_sq] at this
  have hs : 0 ≤ (u - v) / 2 := by linarith
  have h1 : sin ((u - v) / 2) ≤ sin ((u + v) / 2) := by
    have h2 : 0 ≤ sin ((u + v) / 2) - sin ((u - v) / 2) := by
      rw [sin_sub_sin]
      have e1 : ((u + v) / 2 - (u - v) / 2) / 2 = v / 2 := by ring
      have e2 : ((u + v) / 2 + (u - v) / 2) / 2 = u / 2 := by ring
      rw [e1, e2]
      have h3 := sin_nonneg_of_nonneg_of_le_pi (x := v / 2) (by linarith [hv.1])
        (by linarith [hv.2, pi_pos])
      have h4 := cos_nonneg_of_mem_Icc (x := u / 2) ⟨by linarith [hu.1, pi_pos], by linarith [hu.2]⟩
      positivity
    linarith
  have h2 : 0 ≤ sin ((u - v) / 2) :=
    sin_nonneg_of_nonneg_of_le_pi hs (by linarith [hu.2, hv.1, pi_pos])
  have h3 : cos v - cos u = 2 * sin ((u + v) / 2) * sin ((u - v) / 2) := by
    rw [cos_sub_cos, show (v - u) / 2 = -((u - v) / 2) by ring, sin_neg, add_comm v u]
    ring
  have h4 : 1 - cos (u - v) = 2 * sin ((u - v) / 2) ^ 2 := by
    rw [sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]; ring
  have h5 := cos_le_one_sub_mul_cos_sq (x := u - v)
    (by rw [abs_of_nonneg (by linarith)]; linarith [hu.2, hv.1])
  have h6 : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_pos, pi_le_four]
  have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (u - v))
  have h8 := le_abs_self (cos v - cos u)
  rw [abs_sub_comm (cos v)] at h8
  nlinarith

/-- For small triangles the comparison angles in the planes of curvature `κ` and `0` are close to
each other, uniformly in the lengths of the sides. -/
theorem exists_abs_compAngle_sub_compAngle_zero_lt (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ a ∈ Ioc 0 ρ, ∀ b ∈ Ioc 0 ρ, ∀ c, a ≤ b + c → b ≤ a + c → c ≤ a + b →
      |compAngle κ a b c - compAngle 0 a b c| < ε := by
  let T : Set (ℝ × ℝ × ℝ) := {t | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 ≤ t.2.1 + t.2.2 ∧
    t.2.1 ≤ t.1 + t.2.2 ∧ t.2.2 ≤ t.1 + t.2.1}
  have h1 : Tendsto (fun t : ℝ × ℝ × ℝ => t.1) (𝓝[T] 0) (𝓝 0) :=
    (continuous_fst.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ × ℝ × ℝ => t.2.1) (𝓝[T] 0) (𝓝 0) :=
    ((continuous_fst.comp continuous_snd).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have h3 := tendsto_compAngle_sub_compAngle_zero κ (c := fun t : ℝ × ℝ × ℝ => t.2.2) h1 h2
    self_mem_nhdsWithin
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 h3 ε hε)
  refine ⟨δ / 3, by positivity, fun a ha b hb c e1 e2 e3 => ?_⟩
  have h5 := @h4 (a, b, c) ⟨?_, ha.1, hb.1, e1, e2, e3⟩
  · simpa [Real.dist_eq] using h5
  · have hc : 0 ≤ c := by linarith
    have ha' := ha.2
    have hb' := hb.2
    rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha.1, abs_of_pos hb.1, abs_of_nonneg hc]
    exact max_lt (by linarith) (max_lt (by linarith) (by linarith))

/-! ### The estimate -/

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {p : X} {κ ε R : ℝ}

/-- Euclidean comparison angles depend uniformly on the third side, if it changes at most by a
multiple of the shorter side. -/
private theorem sq_compAngle_sub_le {a b c c' δ : ℝ} (hb : 0 < b) (hba : b ≤ a) (hδ : 0 ≤ δ)
    (hT : IsModelTriangle 0 a b c) (hT' : IsModelTriangle 0 a b c') (h : |c - c'| ≤ 2 * (b * δ)) :
    (compAngle 0 a b c - compAngle 0 a b c') ^ 2 ≤ 32 * δ := by
  have ha : 0 < a := hb.trans_le hba
  refine (sq_sub_le_mul_abs_cos_sub_cos ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩).trans ?_
  rw [hT.cos_compAngle_zero ha hb, hT'.cos_compAngle_zero ha hb]
  have h1 : (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) - (a ^ 2 + b ^ 2 - c' ^ 2) / (2 * a * b) =
      (c' - c) * (c + c') / (2 * a * b) := by
    field_simp
    ring
  have h2 : 0 ≤ c + c' := by linarith [hT.le₁, hT.le₂, hT'.le₁, hT'.le₂]
  rw [h1, abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos (by positivity : 0 < 2 * a * b),
    abs_sub_comm c' c]
  have h3 : |c - c'| * (c + c') ≤ 2 * (b * δ) * (4 * a) :=
    mul_le_mul h (by linarith [hT.le₃, hT'.le₃]) h2 (by positivity)
  have h4 : |c - c'| * (c + c') / (2 * a * b) ≤ 4 * δ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

private theorem isModelTriangle_dist (x y : X) :
    IsModelTriangle 0 (dist p x) (dist p y) (dist x y) :=
  .of_nonpos le_rfl (by linarith [dist_triangle_right p x y]) (by linarith [dist_triangle p x y])
    (by linarith [dist_triangle_left x y p])

section Uniform

variable (h : IsCBBOn κ (closedBall p R)) (hκ : κ ≤ 0) (hR : 0 < R)
  (hT : TotallyBounded (univ : Set (ShortestFrom p)))
include h hκ hR hT

/-- The lower estimate of the comparison angle, if the second path is not longer than the first. -/
private theorem exists_dist_direction_sub_le (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ a ∈ Ioc 0 ρ, ∀ b ∈ Ioc 0 a, ∀ γ η : ShortestFrom p,
      IsShortestOn γ.toFun (Icc 0 a) → IsShortestOn η.toFun (Icc 0 b) →
      dist (direction γ) (direction η) - ε ≤ compAngle 0 a b (dist (γ.toFun a) (η.toFun b)) := by
  -- a small number
  obtain ⟨δ, hδ, hδε, hδε'⟩ : ∃ δ > 0, 32 * δ ≤ (ε / 5) ^ 2 ∧ δ ≤ ε / 5 :=
    ⟨min ((ε / 5) ^ 2 / 32) (ε / 5), lt_min (by positivity) (by positivity),
      by linarith [min_le_left ((ε / 5) ^ 2 / 32) (ε / 5)], min_le_right _ _⟩
  -- finitely many long paths
  obtain ⟨F, hF, hF'⟩ := totallyBounded_iff.1 hT δ hδ
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ η ∈ F, IsShortestOn η.toFun (Icc 0 ρ) :=
    (eventually_all_finite hF).2 fun η _ => eventually_isShortestOn η
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_abs_dist_sub_dist_mk_le h hκ hR hT hδ
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_abs_compAngle_sub_compAngle_zero_lt κ (ε := ε / 5) (by positivity)
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo 0 (min ρ₁ ρ₂) := Ioo_mem_nhdsGT (lt_min hρ₁.1 hρ₂)
  obtain ⟨ρ, h1, h2, h3⟩ :=
    (h1.and (((tendsto_sn_div κ).eventually_lt_const one_lt_two).and h3)).exists
  have h4 := h3.2.trans_le (min_le_right _ _)
  replace h3 : 0 < ρ ∧ ρ < ρ₁ := ⟨h3.1, h3.2.trans_le (min_le_left _ _)⟩
  have hρR := h3.2.le.trans hρ₁.2
  refine ⟨ρ, ⟨h3.1, hρR⟩, fun a ha b hb γ η hγ hη => ?_⟩
  have hC := h.mono (closedBall_subset_closedBall hρR)
  have hbρ : b ≤ ρ := hb.2.trans ha.2
  obtain ⟨τ, hτ, hd⟩ := mem_iUnion₂.1 (hF' (mem_univ η))
  replace hd : dist (direction η) (direction τ) < δ := by rwa [dist_direction]
  have hτa := (h1 τ hτ).mono (Icc_subset_Icc_right ha.2)
  have hτb := (h1 τ hτ).mono (Icc_subset_Icc_right hbρ)
  -- the four points
  set x := γ.toFun a
  set y := η.toFun b
  set z := τ.toFun b
  set w := τ.toFun a
  have ex : dist p x = a := dist_source hγ ha.1.le
  have ey : dist p y = b := dist_source hη hb.1.le
  have ez : dist p z = b := dist_source hτb hb.1.le
  have ew : dist p w = a := dist_source hτa ha.1.le
  have ezw : dist z w = a - b := by
    rw [hτa b ⟨hb.1.le, hb.2⟩ a ⟨ha.1.le, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith [hb.2])]
  have t1 := isModelTriangle_dist (p := p) x y
  have t2 := isModelTriangle_dist (p := p) x z
  have t3 := isModelTriangle_dist (p := p) x w
  rw [ex, ey] at t1
  rw [ex, ez] at t2
  rw [ex, ew] at t3
  -- the first path is replaced
  have e1 : dist y z ≤ 2 * (b * δ) := by
    refine (hC.dist_le_mul_dist_mk_direction hκ h3.1 ⟨hb.1.le, hbρ⟩ ⟨hb.1.le, hbρ⟩ hη hτb).trans ?_
    exact mul_le_mul h2.le ((dist_mk_mk_le_mul hb.1.le _ _).trans
      (mul_le_mul_of_nonneg_left hd.le hb.1.le)) dist_nonneg zero_le_two
  have e2 : |compAngle 0 a b (dist x y) - compAngle 0 a b (dist x z)| ≤ ε / 5 := by
    refine abs_le_of_sq_le_sq ((sq_compAngle_sub_le hb.1 hb.2 hδ.le t1 t2 ?_).trans hδε)
      (by positivity)
    refine le_trans ?_ e1
    rw [dist_comm x y, dist_comm x z]
    exact abs_dist_sub_le y z x
  -- monotonicity
  have hx : x ∈ closedBall p R := by rw [mem_closedBall', ex]; exact ha.2.trans hρR
  have e3 : compAngle κ a a (dist x w) ≤ compAngle κ a b (dist x z) := by
    have := h.compAngle_le_compAngle (p := p) (a := x) (a' := x) (b := w) (b' := z)
      (mem_closedBall_self hR.le) hx (by rw [mem_closedBall', ew]; exact ha.2.trans hρR) hx
      (by rw [dist_self, add_zero]) (by rw [ez, ezw, ew]; ring)
      (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity) (by rw [ex]; exact ha.1)
      (by rw [ez]; exact hb.1)
    rwa [ex, ez, ew] at this
  have ha2 : a ∈ Ioc 0 ρ₂ := ⟨ha.1, ha.2.trans h4.le⟩
  have hb2 : b ∈ Ioc 0 ρ₂ := ⟨hb.1, hbρ.trans h4.le⟩
  have e4 := abs_lt.1 (H₂ a ha2 b hb2 _ t2.le₁ t2.le₂ t2.le₃)
  have e5 := abs_lt.1 (H₂ a ha2 a ha2 _ t3.le₁ t3.le₂ t3.le₃)
  -- equal distances
  have ha1 : a ∈ Icc 0 ρ₁ := ⟨ha.1.le, ha.2.trans h3.2.le⟩
  have hθ := dist_spaceOfDirections_le (direction γ) (direction τ)
  have h0 (t : ℝ) := sqrt_zero_mul_le t
  have e6 : (compAngle 0 a a (dist x w) - dist (direction γ) (direction τ)) ^ 2 ≤ (ε / 5) ^ 2 := by
    have e7 := H₁ a ha1 a ha1 γ τ hγ hτa
    have e8 := dist_mk_mk_sq ha.1.le ha.1.le (direction γ) (direction τ)
    rw [angDist_eq_dist hθ] at e8
    have hD : 0 ≤ dist (mk 0 a (direction γ) : TangentCone p) (mk 0 a (direction τ)) := dist_nonneg
    generalize dist (mk 0 a (direction γ) : TangentCone p) (mk 0 a (direction τ)) = D at e7 e8 hD
    generalize hd' : dist x w = d at t3 e7 ⊢
    have hd0 : 0 ≤ d := hd' ▸ dist_nonneg
    have ha0 := ha.1
    refine (sq_sub_le_mul_abs_cos_sub_cos ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
      ⟨dist_nonneg, hθ⟩).trans ?_
    have hD2 : D ≤ 2 * a := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [neg_one_le_cos (dist (direction γ) (direction τ)), mul_pos ha0 ha0]
    have e9 : cos (dist (direction γ) (direction τ)) = (a ^ 2 + a ^ 2 - D ^ 2) / (2 * a * a) := by
      rw [e8]
      field_simp
      ring
    have e10 : (a ^ 2 + a ^ 2 - d ^ 2) / (2 * a * a) - (a ^ 2 + a ^ 2 - D ^ 2) / (2 * a * a) =
        (D - d) * (D + d) / (2 * a * a) := by
      field_simp
      ring
    rw [t3.cos_compAngle_zero ha0 ha0, e9, e10, abs_div, abs_mul,
      abs_of_nonneg (add_nonneg hD hd0), abs_of_pos (by positivity : 0 < 2 * a * a), abs_sub_comm]
    have e11 : |d - D| * (D + d) ≤ δ * (a + a) * (4 * a) :=
      mul_le_mul e7 (by linarith [t3.le₃]) (by positivity) (by positivity)
    have e12 : |d - D| * (D + d) / (2 * a * a) ≤ 4 * δ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have e8 := abs_le.1 (abs_le_of_sq_le_sq e6 (by positivity))
  have e9 := dist_triangle_right (direction γ) (direction η) (direction τ)
  have e2 := abs_le.1 e2
  linarith [e2.1, e4.1, e5.2, e8.1]

/-- **Comparison angles near `p`, for shortest paths.** Let the curvature of a ball about `p` be
bounded below, and let the space of directions be totally bounded. For `ε > 0` there is `ρ > 0` such
that for any two shortest paths from `p` of lengths `a, b ≤ ρ` the comparison angle at `p` differs
from the angle by less than `ε`. The comparison angle is taken in the plane of any curvature
`κ'`. -/
theorem exists_abs_compAngle_sub_dist_direction_lt (κ' : ℝ) (hε : 0 < ε) :
    ∃ ρ ∈ Ioc 0 R, ∀ a ∈ Ioc 0 ρ, ∀ b ∈ Ioc 0 ρ, ∀ γ η : ShortestFrom p,
      IsShortestOn γ.toFun (Icc 0 a) → IsShortestOn η.toFun (Icc 0 b) →
      |compAngle κ' a b (dist (γ.toFun a) (η.toFun b)) -
        dist (direction γ) (direction η)| < ε := by
  obtain ⟨ρ₁, hρ₁, H₁⟩ := exists_dist_direction_sub_le h hκ hR hT (ε := ε / 4) (by positivity)
  obtain ⟨ρ₂, hρ₂, H₂⟩ := exists_abs_compAngle_sub_compAngle_zero_lt κ (ε := ε / 4) (by positivity)
  obtain ⟨ρ₃, hρ₃, H₃⟩ := exists_abs_compAngle_sub_compAngle_zero_lt κ' (ε := ε / 4) (by positivity)
  refine ⟨min ρ₁ (min ρ₂ ρ₃), ⟨lt_min hρ₁.1 (lt_min hρ₂ hρ₃), (min_le_left _ _).trans hρ₁.2⟩,
    fun a ha b hb γ η hγ hη => ?_⟩
  simp only [mem_Ioc, le_min_iff] at ha hb
  obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
  obtain ⟨hb0, hb1, hb2, hb3⟩ := hb
  have t := isModelTriangle_dist (p := p) (γ.toFun a) (η.toFun b)
  rw [dist_source hγ ha0.le, dist_source hη hb0.le] at t
  have e2 := abs_lt.1 (H₂ a ⟨ha0, ha2⟩ b ⟨hb0, hb2⟩ _ t.le₁ t.le₂ t.le₃)
  have e3 := abs_lt.1 (H₃ a ⟨ha0, ha3⟩ b ⟨hb0, hb3⟩ _ t.le₁ t.le₂ t.le₃)
  have e4 : compAngle κ a b (dist (γ.toFun a) (η.toFun b)) ≤ dist (direction γ) (direction η) := by
    rw [dist_direction]
    exact h.compAngle_le_upperAngle ha0 hb0 hγ hη (γ.source.trans η.source.symm)
      (mapsTo_closedBall hγ (ha1.trans hρ₁.2)) (mapsTo_closedBall hη (hb1.trans hρ₁.2))
      (by rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; positivity)
  have e5 : dist (direction γ) (direction η) - ε / 4 ≤
      compAngle 0 a b (dist (γ.toFun a) (η.toFun b)) := by
    rcases le_total b a with hba | hab
    · exact H₁ a ⟨ha0, ha1⟩ b ⟨hb0, hba⟩ γ η hγ hη
    · have := H₁ b ⟨hb0, hb1⟩ a ⟨ha0, hab⟩ η γ hη hγ
      rwa [dist_comm (direction γ), compAngle_comm, dist_comm (γ.toFun a)]
  rw [abs_lt]
  constructor <;> linarith [e2.1, e2.2, e3.1, e3.2]

end Uniform

end Pseudo

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ ε : ℝ}

variable (κ) in
/-- **Comparison angles near a point** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 10.9.4): let `p` be a point of an Alexandrov space of finite dimension. For
`ε > 0` there is `ρ > 0` such that for all points `x ≠ p` and `y ≠ p` at distances at most `ρ` from
`p` the comparison angle at `p` differs by less than `ε` from the angle of any two shortest paths
from `p` to `x` and `y`. The comparison angle can be taken in the plane of any curvature `κ'`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_abs_compAngle_sub_upperAngle_lt
    [H : IsAlexandrov κ X] (hX : dimH (univ : Set X) ≠ ⊤) (p : X) (κ' : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x ∈ closedBall p ρ, ∀ y ∈ closedBall p ρ, x ≠ p → y ≠ p → ∀ γ η : ShortestFrom p,
      IsShortestTo γ x → IsShortestTo η y →
      |compAngle κ' (dist p x) (dist p y) (dist x y) - upperAngle γ.toFun η.toFun| < ε := by
  have hC : IsCBBOn (min κ 0) (closedBall p 1) :=
    (H.anti_curvature (min_le_left κ 0)).isCBBOn_univ.mono (subset_univ _)
  have := H.compactSpace_spaceOfDirections κ hX p
  obtain ⟨ρ, hρ, h⟩ := exists_abs_compAngle_sub_dist_direction_lt hC (min_le_right _ _) one_pos
    (totallyBounded_shortestFrom_iff.2 this) κ' hε
  refine ⟨ρ, hρ.1, fun x hx y hy hxp hyp γ η hγ hη => ?_⟩
  have := h _ ⟨dist_pos.2 hxp.symm, mem_closedBall'.1 hx⟩ _ ⟨dist_pos.2 hyp.symm,
    mem_closedBall'.1 hy⟩ γ η hγ.isShortestOn hη.isShortestOn
  rwa [hγ.target, hη.target, dist_direction] at this

end Alexandrov

end TopComb.AlexandrovDirections
