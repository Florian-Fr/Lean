module

public import TopComb.Discontinuity.AngularSphere
public import TopComb.LengthStructures.InducedLength
public import TopComb.NormalBalls.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TopComb.MetricGluing.PointwiseLipschitz

/-!
# The complement of a ball in Euclidean space

Let `E` be a Euclidean space of dimension at least three and let `r > 0`. The complement of the open
ball `B` with the center `c` and the radius `r`, with its length metric, is not a space of curvature
at most `0`: at every point of the boundary sphere the triangle comparison fails for arbitrarily
small triangles.

* `ofReal_mul_angle_le_intrinsicEDist`: the length metric of the complement is at least `r` times
  the angle at `c`, because the central projection to the unit sphere multiplies the length of a
  curve at most by `1 / r`.
* `intrinsicEDist_sphere`: for points of the boundary sphere equality holds.
* `exists_metricSpace_ballComplement`: the length metric is a finite metric in dimension at least
  two.
* `not_isCATOn_of_ballComplement`, `not_curvatureLE_ballComplement`: the failure of the comparison.

The source is D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Example 9.1.7.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.LengthStructures
open scoped Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace TopComb.NormalBalls

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : E} {r : ℝ}

/-! ### The central projection -/

/-- The distance from `u` to the line spanned by `v` is at most the distance of `u` and `v`. -/
theorem sin_angle_mul_norm_le (u v : E) :
    sin (InnerProductGeometry.angle u v) * ‖u‖ ≤ ‖u - v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h1 := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
  have h2 := sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
  have h3 := norm_sub_sq_real u v
  rw [h3, ← h1]
  nlinarith [sq_nonneg (‖v‖ - ‖u‖ * cos (InnerProductGeometry.angle u v))]

private theorem le_mul_sin {ε θ : ℝ} (hε : ε ≤ 1) (h0 : 0 ≤ θ) (hθ : θ ≤ ε) :
    θ ≤ (1 + ε) * sin θ := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  have h1 := sin_gt_sub_cube h0
  have h2 : θ ≤ (1 + ε) * (θ - θ ^ 3 / 6) := by
    have : 0 ≤ θ * (ε - (1 + ε) * θ ^ 2 / 6) := by
      refine mul_nonneg h0.le ?_
      nlinarith [mul_le_mul hθ hθ h0.le (h0.le.trans hθ)]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1.le (by linarith))

/-- Near `u` the angle with `u` is at most `(1 + ε) / r` times the distance, if `r ≤ ‖u‖`. -/
private theorem eventually_angle_le (hr : 0 < r) {u : E} (hu : r ≤ ‖u‖) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∀ᶠ v in 𝓝 u, InnerProductGeometry.angle u v ≤ (1 + ε) / r * dist u v := by
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hr.trans_le hu)
  have hc : ContinuousAt (fun v => InnerProductGeometry.angle u v) u :=
    (InnerProductGeometry.continuousAt_angle (x := (u, u)) hu0 hu0).comp
      (f := fun v : E => (u, v)) (by fun_prop)
  have h0 : InnerProductGeometry.angle u u < ε := by
    rwa [InnerProductGeometry.angle_self hu0]
  filter_upwards [hc.eventually_lt_const h0] with v hv
  have h1 := le_mul_sin hε1 (InnerProductGeometry.angle_nonneg u v) hv.le
  have h2 := sin_angle_mul_norm_le u v
  have h3 := InnerProductGeometry.sin_angle_nonneg u v
  have h4 : sin (InnerProductGeometry.angle u v) ≤ dist u v / r := by
    rw [le_div_iff₀ hr, dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left hu h3).trans h2
  calc _ ≤ _ := h1
    _ ≤ (1 + ε) * (dist u v / r) := mul_le_mul_of_nonneg_left h4 (by linarith)
    _ = _ := by ring

omit [InnerProductSpace ℝ E] in
theorem le_norm_sub_of_mem_compl (x : ((ball c r)ᶜ : Set E)) : r ≤ ‖(x : E) - c‖ := by
  have := x.2
  rwa [mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at this

/-- **The length metric of the complement of a ball is at least `r` times the angle at the center.**
-/
theorem ofReal_mul_angle_le_intrinsicEDist (hr : 0 < r) (x y : ((ball c r)ᶜ : Set E)) :
    ENNReal.ofReal (r * InnerProductGeometry.angle ((x : E) - c) (y - c)) ≤ intrinsicEDist x y := by
  have hne (z : ((ball c r)ᶜ : Set E)) : (z : E) - c ≠ 0 :=
    norm_pos_iff.1 (hr.trans_le (le_norm_sub_of_mem_compl z))
  let f : ((ball c r)ᶜ : Set E) → Discontinuity.AngSphere E := fun z =>
    Discontinuity.AngSphere.normalize ((z : E) - c) (hne z)
  have hf (z w : ((ball c r)ᶜ : Set E)) :
      dist (f z) (f w) = InnerProductGeometry.angle ((z : E) - c) (w - c) := by
    have hz := inv_pos.2 (norm_pos_iff.2 (hne z))
    have hw := inv_pos.2 (norm_pos_iff.2 (hne w))
    rw [Discontinuity.AngSphere.dist_eq_angle]
    exact (InnerProductGeometry.angle_smul_left_of_pos _ _ hz).trans
      (InnerProductGeometry.angle_smul_right_of_pos _ _ hw)
  rw [le_intrinsicEDist_iff]
  intro γ
  by_cases htop : eVariationOn γ univ = ∞
  · rw [htop]; exact le_top
  set L := (eVariationOn γ univ).toReal
  have key (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
      r * InnerProductGeometry.angle ((x : E) - c) (y - c) ≤ (1 + ε) * L := by
    have hK : 0 < (1 + ε) / r := by positivity
    have h1 := MetricGluing.edist_le_mul_eVariationOn_of_eventually (f := f)
      (C := ((1 + ε) / r).toNNReal) (γ := γ.extend) (a := 0) (b := 1)
      (Real.toNNReal_pos.2 hK).ne' zero_le_one γ.continuous_extend.continuousOn fun t _ => by
        have h2 := (continuous_subtype_val.sub continuous_const).continuousAt
          (x := γ.extend t) (f := fun z : ((ball c r)ᶜ : Set E) => (z : E) - c)
        have h3 := h2.eventually (eventually_angle_le hr
          (le_norm_sub_of_mem_compl (γ.extend t)) hε hε1)
        filter_upwards [h3] with z hz
        rw [edist_dist, edist_dist, hf]
        change _ ≤ ENNReal.ofReal ((1 + ε) / r) * _
        rw [← ENNReal.ofReal_mul hK.le]
        refine ENNReal.ofReal_le_ofReal (hz.trans_eq ?_)
        rw [dist_sub_right]; rfl
    rw [γ.extend_zero, γ.extend_one, γ.eVariationOn_extend, edist_dist, hf,
      ← ENNReal.ofReal_toReal htop] at h1
    change _ ≤ ENNReal.ofReal ((1 + ε) / r) * _ at h1
    rw [← ENNReal.ofReal_mul hK.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    calc _ ≤ r * ((1 + ε) / r * L) := mul_le_mul_of_nonneg_left h1 hr.le
      _ = _ := by field_simp
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlim : Tendsto (fun ε : ℝ => (1 + ε) * L) (𝓝[>] 0) (𝓝 ((1 + 0) * L)) :=
    ((tendsto_const_nhds.add tendsto_id).mul_const L).mono_left nhdsWithin_le_nhds
  rw [add_zero, one_mul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using key ε hε.1 hε.2

/-! ### Great circles -/

omit [InnerProductSpace ℝ E] in
/-- A curve in a set `A` that is Lipschitz with the constant `K` on `[0, l]` bounds the length
metric of `A`. -/
private theorem intrinsicEDist_le_of_lipschitz {A : Set E} {g : ℝ → E} {l K : ℝ} (hl : 0 ≤ l)
    (hK : 0 ≤ K) (hg : ∀ s t, dist (g s) (g t) ≤ K * |s - t|) (hA : ∀ t ∈ Icc 0 l, g t ∈ A)
    {x y : A} (hx : g 0 = x) (hy : g l = y) : intrinsicEDist x y ≤ ENNReal.ofReal (K * l) := by
  have hm (t : ℝ) : g (projIcc 0 l hl t) ∈ A := hA _ (projIcc 0 l hl t).2
  let γ : ℝ → A := fun t => ⟨g (projIcc 0 l hl t), hm t⟩
  have hLip : LipschitzWith K.toNNReal γ := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.coe_toNNReal _ hK]
    refine (hg _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
    simpa [Real.dist_eq, Subtype.dist_eq] using (LipschitzWith.projIcc hl).dist_le_mul s t
  have h1 := intrinsicEDist_le_eVariationOn_Icc hl hLip.continuous.continuousOn
  have h2 := (hLip.lipschitzOnWith (s := Icc 0 l)).comp_eVariationOn_le (g := id)
    (s := Icc 0 l) fun _ ht => ht
  rw [eVariationOn_id_Icc, sub_zero] at h2
  have e0 : γ 0 = x := Subtype.ext (by simp only [γ, projIcc_left]; exact hx)
  have e1 : γ l = y := Subtype.ext (by simp only [γ, projIcc_right]; exact hy)
  rw [e0, e1] at h1
  refine h1.trans (h2.trans_eq ?_)
  rw [ENNReal.ofReal_mul hK]; rfl

/-- The points of the circle through `u` and `w`. -/
private theorem norm_circle {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ⟪u, w⟫ = 0) (a b : ℝ) :
    ‖a • u + b • w‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, hw, real_inner_smul_left, real_inner_smul_right,
    h, mul_one, mul_one, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
  ring

/-- **Great circles of a sphere of radius `R ≥ r` bound the length metric of the complement.** -/
theorem intrinsicEDist_le_mul_angle {R : ℝ} (hr : 0 < r) (hR : r ≤ R) {u v : E} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (hπ : InnerProductGeometry.angle u v ≠ π) {x y : ((ball c r)ᶜ : Set E)}
    (hx : (x : E) = c + R • u) (hy : (y : E) = c + R • v) :
    intrinsicEDist x y ≤ ENNReal.ofReal (R * InnerProductGeometry.angle u v) := by
  have hR0 : 0 < R := hr.trans_le hR
  have hu0 : u ≠ 0 := norm_pos_iff.1 (by rw [hu]; exact one_pos)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (by rw [hv]; exact one_pos)
  set θ := InnerProductGeometry.angle u v with hθ
  have hin : ⟪u, v⟫ = cos θ := by
    have := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
    rwa [hu, hv, mul_one, mul_one, eq_comm] at this
  rcases (InnerProductGeometry.angle_nonneg u v).eq_or_lt with h0 | h0
  · have huv : u = v := by
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hin, hu, hv, hθ, ← h0]
      simp; norm_num
    have : x = y := Subtype.ext (by rw [hx, hy, huv])
    rw [this, intrinsicEDist_self]; exact bot_le
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0
    ((InnerProductGeometry.angle_le_pi u v).lt_of_ne hπ)
  set w := (sin θ)⁻¹ • (v - cos θ • u) with hw
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have huw : ⟪u, w⟫ = 0 := by
    rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hin, huu]; ring
  have hww : ‖w‖ = 1 := by
    have h1 : ‖v - cos θ • u‖ ^ 2 = sin θ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, hin, hu, hv, mul_one,
        norm_eq_abs, sq_abs]
      linear_combination -sin_sq_add_cos_sq θ
    have h2 : ‖v - cos θ • u‖ = sin θ := (sq_eq_sq₀ (norm_nonneg _) hs.le).1 h1
    rw [hw, norm_smul, h2, norm_inv, norm_of_nonneg hs.le, inv_mul_cancel₀ hs.ne']
  refine intrinsicEDist_le_of_lipschitz (g := fun t => c + R • (cos t • u + sin t • w)) h0.le hR0.le
    (fun s t => ?_) (fun t _ => ?_) ?_ ?_
  · rw [dist_add_left, dist_smul₀, norm_of_nonneg hR0.le]
    refine mul_le_mul_of_nonneg_left ?_ hR0.le
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [dist_eq_norm, show cos s • u + sin s • w - (cos t • u + sin t • w) =
      (cos s - cos t) • u + (sin s - sin t) • w by module, norm_circle hu hww huw, sq_abs]
    have h1 := one_sub_sq_div_two_le_cos (x := s - t)
    rw [cos_sub] at h1
    nlinarith [sin_sq_add_cos_sq s, sin_sq_add_cos_sq t]
  · rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_of_nonneg hR0.le]
    have h1 : ‖cos t • u + sin t • w‖ = 1 := by
      have := norm_circle hu hww huw (cos t) (sin t)
      rw [cos_sq_add_sin_sq] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    rw [h1, mul_one]; exact hR
  · simp [hx]
  · change c + R • (cos θ • u + sin θ • w) = y
    rw [hy, hw, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]

/-- **The length metric of the complement on the boundary sphere** is `r` times the angle at the
center, for points that are not antipodal. -/
theorem intrinsicEDist_sphere (hr : 0 < r) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hπ : InnerProductGeometry.angle u v ≠ π) {x y : ((ball c r)ᶜ : Set E)}
    (hx : (x : E) = c + r • u) (hy : (y : E) = c + r • v) :
    intrinsicEDist x y = ENNReal.ofReal (r * InnerProductGeometry.angle u v) := by
  refine le_antisymm (intrinsicEDist_le_mul_angle hr le_rfl hu hv hπ hx hy) ?_
  have := ofReal_mul_angle_le_intrinsicEDist hr x y
  rwa [hx, hy, add_sub_cancel_left, add_sub_cancel_left,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr] at this

/-! ### The length metric is finite -/

/-- Every unit vector of a Euclidean space of dimension `n` is the first vector of an orthonormal
basis. -/
private theorem exists_basis {n : ℕ} [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n + 1)
    {u : E} (hu : ‖u‖ = 1) : ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ E, b 0 = u := by
  have h : Orthonormal ℝ (({0} : Set (Fin (n + 1))).domRestrict fun _ => u) :=
    ⟨fun _ => hu, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp [hE])
  exact ⟨b, hb 0 rfl⟩

/-- **The length metric of the complement of a ball is finite** in dimension at least two. -/
theorem intrinsicEDist_ballComplement_ne_top [FiniteDimensional ℝ E]
    (hE : 2 ≤ Module.finrank ℝ E) (hr : 0 < r) (x y : ((ball c r)ᶜ : Set E)) :
    intrinsicEDist x y ≠ ∞ := by
  have hx := le_norm_sub_of_mem_compl x
  have hy := le_norm_sub_of_mem_compl y
  set R := max ‖(x : E) - c‖ ‖(y : E) - c‖ with hR
  have hR0 : 0 < R := hr.trans_le (hx.trans (le_max_left _ _))
  have hrR : r ≤ R := hx.trans (le_max_left _ _)
  have mem {u : E} (hu : ‖u‖ = 1) : c + R • u ∈ (ball c r)ᶜ := by
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      norm_of_nonneg hR0.le]
    exact hrR
  -- from a point to the sphere of radius `R`
  have radial (z : ((ball c r)ᶜ : Set E)) (hz : ‖(z : E) - c‖ ≤ R) :
      ∃ (u : E) (hu : ‖u‖ = 1), intrinsicEDist z ⟨c + R • u, mem hu⟩ ≠ ∞ := by
    have hz0 : 0 < ‖(z : E) - c‖ := hr.trans_le (le_norm_sub_of_mem_compl z)
    set ρ := ‖(z : E) - c‖ with hρ
    have hu : ‖ρ⁻¹ • ((z : E) - c)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_of_nonneg hz0.le, ← hρ, inv_mul_cancel₀ hz0.ne']
    set u := ρ⁻¹ • ((z : E) - c) with hudef
    have hzu : (z : E) = c + ρ • u := by
      rw [hudef, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul, add_sub_cancel]
    refine ⟨u, hu, ((intrinsicEDist_le_of_lipschitz (g := fun t => c + (ρ + t) • u) (K := 1)
      (sub_nonneg.2 hz) zero_le_one (fun s t => ?_) (fun t ht => ?_) ?_ ?_).trans_lt
      ENNReal.ofReal_lt_top).ne⟩
    · rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hu, add_sub_add_left_eq_sub, mul_one,
        one_mul, norm_eq_abs]
    · rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, hu,
        mul_one, norm_of_nonneg (by linarith [ht.1])]
      linarith [ht.1, le_norm_sub_of_mem_compl z]
    · simp only [add_zero]; exact hzu.symm
    · simp only [add_sub_cancel]
  -- on the sphere of radius `R`
  have circ {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : InnerProductGeometry.angle u v ≠ π) :
      intrinsicEDist (X := ((ball c r)ᶜ : Set E)) ⟨c + R • u, mem hu⟩ ⟨c + R • v, mem hv⟩ ≠ ∞ :=
    ((intrinsicEDist_le_mul_angle hr hrR hu hv h rfl rfl).trans_lt ENNReal.ofReal_lt_top).ne
  have trans {a b d : ((ball c r)ᶜ : Set E)} (h1 : intrinsicEDist a b ≠ ∞)
      (h2 : intrinsicEDist b d ≠ ∞) : intrinsicEDist a d ≠ ∞ :=
    ((intrinsicEDist_triangle a b d).trans_lt (ENNReal.add_lt_top.2 ⟨h1.lt_top, h2.lt_top⟩)).ne
  obtain ⟨u, hu, h1⟩ := radial x (le_max_left _ _)
  obtain ⟨v, hv, h2⟩ := radial y (le_max_right _ _)
  rw [intrinsicEDist_comm] at h2
  refine trans h1 (trans ?_ h2)
  by_cases hπ : InnerProductGeometry.angle u v = π
  · obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 + 1 :=
      ⟨Module.finrank ℝ E - 2, by omega⟩
    obtain ⟨b, hb⟩ := exists_basis hn hu
    have hv' : v = -u := by
      have h3 := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
      rw [hπ, cos_pi, hu, hv] at h3
      rw [← add_eq_zero_iff_eq_neg, ← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real,
        real_inner_comm, ← h3, hu, hv]
      norm_num
    have hw : ⟪u, b 1⟫ = 0 := by
      rw [← hb]; exact b.orthonormal.2 (by simp)
    have hw1 : ‖b 1‖ = 1 := b.orthonormal.1 1
    have e1 : InnerProductGeometry.angle u (b 1) = π / 2 :=
      InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 hw
    have e2 : InnerProductGeometry.angle (b 1) v = π / 2 := by
      refine InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 ?_
      rw [hv', inner_neg_right, real_inner_comm, hw, neg_zero]
    exact trans (circ hu hw1 (by rw [e1]; linarith [pi_pos]))
      (circ hw1 hv (by rw [e2]; linarith [pi_pos]))
  · exact circ hu hv hπ

/-- **The length metric of the complement of an open ball** in a Euclidean space of dimension at
least two is a metric. -/
theorem exists_metricSpace_ballComplement {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 2 ≤ Module.finrank ℝ E) (c : E) {r : ℝ}
    (hr : 0 < r) : ∃ (Y : Type u) (_ : MetricSpace Y) (e : Y ≃ ((ball c r)ᶜ : Set E)),
      ∀ y y', edist y y' = intrinsicEDist (e y) (e y') :=
  ⟨((ball c r)ᶜ : Set E), @EMetricSpace.toMetricSpace _ intrinsicEMetricSpace fun x y => by
    rw [intrinsicEMetricSpace_edist]; exact intrinsicEDist_ballComplement_ne_top hE hr x y,
    Equiv.refl _, fun x y => intrinsicEMetricSpace_edist x y⟩

/-! ### The comparison fails at the boundary -/

/-- The hypotenuse of an isosceles right-angled spherical triangle is shorter than in the plane. -/
theorem arccos_cos_sq_lt {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    arccos (cos s ^ 2) ^ 2 < 2 * s ^ 2 := by
  have hq : 0 < √2 := sqrt_pos.2 two_pos
  have hq2 : √2 ^ 2 = 2 := sq_sqrt two_pos.le
  have hq1 : 1 < √2 := by nlinarith
  -- `sin s < √2 sin (s / √2)`
  have h3 : sin s < √2 * sin (s / √2) := by
    have hlt : s / √2 < s := div_lt_self h0 hq1
    have hconc := strictConcaveOn_sin_Icc.2
    have h4 := @hconc 0 (left_mem_Icc.2 pi_pos.le) s ⟨h0.le, by linarith [pi_gt_three]⟩ h0.ne
      (1 - (√2)⁻¹) (√2)⁻¹ (sub_pos.2 (inv_lt_one_of_one_lt₀ hq1)) (inv_pos.2 hq) (by ring)
    simp only [smul_eq_mul, sin_zero, mul_zero, zero_add] at h4
    rw [show s / √2 = (√2)⁻¹ * s by ring]
    calc sin s = √2 * ((√2)⁻¹ * sin s) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left h4 hq
  have h5 : 0 < sin s := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_gt_three])
  have h6 : cos (√2 * s) < cos s ^ 2 := by
    have h7 : cos (√2 * s) = 1 - 2 * sin (s / √2) ^ 2 := by
      rw [show √2 * s = 2 * (s / √2) by field_simp; rw [hq2], cos_two_mul]
      linear_combination 2 * sin_sq_add_cos_sq (s / √2)
    rw [h7]
    have h8 : sin s ^ 2 < (√2 * sin (s / √2)) ^ 2 := pow_lt_pow_left₀ h3 h5.le two_ne_zero
    rw [mul_pow, hq2] at h8
    linarith [sin_sq_add_cos_sq s]
  have h9 : √2 * s ≤ π := by nlinarith [pi_gt_three]
  have h10 : arccos (cos s ^ 2) < √2 * s := by
    rw [← arccos_cos (by positivity) h9]
    exact arccos_lt_arccos (neg_one_le_cos _) h6 (cos_sq_le_one s)
  calc arccos (cos s ^ 2) ^ 2 < (√2 * s) ^ 2 :=
        pow_lt_pow_left₀ h10 (arccos_nonneg _) two_ne_zero
    _ = 2 * s ^ 2 := by rw [mul_pow, hq2]

/-- **The comparison fails at every boundary point of the complement of a ball** in a Euclidean
space of dimension at least three, with its length metric. -/
theorem not_isCATOn_of_ballComplement [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    (hr : 0 < r) {Y : Type*} [MetricSpace Y] (e : Y ≃ ((ball c r)ᶜ : Set E))
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) {y₀ : Y} (hy₀ : dist (e y₀ : E) c = r)
    {U : Set Y} (hU : U ∈ 𝓝 y₀) : ¬IsCATOn 0 U := by
  intro hC
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  -- an orthonormal basis that contains the direction of `y₀`
  have hp1 : ‖r⁻¹ • ((e y₀ : E) - c)‖ = 1 := by
    rw [norm_smul, ← dist_eq_norm, hy₀, norm_inv, norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 + 1 + 1 :=
    ⟨Module.finrank ℝ E - 3, by omega⟩
  obtain ⟨b, hb⟩ := exists_basis hn hp1
  let j : Fin (n + 1 + 1 + 1) := ⟨2, by omega⟩
  have b01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by simp)
  have b02 : ⟪b 0, b j⟫ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff, j])
  have b12 : ⟪b 1, b j⟫ = 0 := b.orthonormal.2 (by simp [Fin.ext_iff, j])
  have nb (i) : ⟪b i, b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
  -- small circles through `y₀`
  obtain ⟨s, hs0, hs1, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ r * s < δ :=
    ⟨min 1 (δ / (2 * r)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc r * min 1 (δ / (2 * r)) ≤ r * (δ / (2 * r)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ⟩
  have mem {u : E} (hu : ⟪u, u⟫ = 1) : c + r • u ∈ (ball c r)ᶜ := by
    have : ‖u‖ = 1 := by rw [real_inner_self_eq_norm_sq] at hu; nlinarith [norm_nonneg u]
    rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, this,
      mul_one, norm_of_nonneg hr.le]
  let P : {u : E // ⟪u, u⟫ = 1} → Y := fun u => e.symm ⟨c + r • (u : E), mem u.2⟩
  have hP (u v : {u : E // ⟪u, u⟫ = 1}) (h : -1 < ⟪(u : E), v⟫) :
      dist (P u) (P v) = r * arccos ⟪(u : E), v⟫ := by
    have hu : ‖(u : E)‖ = 1 := by
      have := u.2; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg (u : E)]
    have hv : ‖(v : E)‖ = 1 := by
      have := v.2; rw [real_inner_self_eq_norm_sq] at this; nlinarith [norm_nonneg (v : E)]
    have ha : InnerProductGeometry.angle (u : E) v = arccos ⟪(u : E), v⟫ := by
      rw [InnerProductGeometry.angle, hu, hv, mul_one, div_one]
    have h1 : InnerProductGeometry.angle (u : E) v ≠ π := fun h2 => by
      rw [ha, arccos_eq_pi] at h2; exact absurd h2 (not_le.2 h)
    rw [dist_edist, he, e.apply_symm_apply, e.apply_symm_apply,
      intrinsicEDist_sphere hr hu hv h1 rfl rfl, ENNReal.toReal_ofReal
        (mul_nonneg hr.le (InnerProductGeometry.angle_nonneg _ _)), ha]
  -- inner products of the points of these circles
  have hin (w w' : E) (h : ⟪b 0, w⟫ = 0) (h' : ⟪b 0, w'⟫ = 0) :
      ⟪cos s • b 0 + sin s • w, cos s • b 0 + sin s • w'⟫ = cos s ^ 2 + sin s ^ 2 * ⟪w, w'⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [nb, h', real_inner_comm, h]
    ring
  have hin0 (w : E) (h : ⟪b 0, w⟫ = 0) : ⟪b 0, cos s • b 0 + sin s • w⟫ = cos s := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, nb, h]; ring
  have circ (w : E) (hw : ⟪w, w⟫ = 1) (h : ⟪b 0, w⟫ = 0) :
      ⟪cos s • b 0 + sin s • w, cos s • b 0 + sin s • w⟫ = 1 := by
    rw [hin w w h h, hw]
    linear_combination sin_sq_add_cos_sq s
  let o : {u : E // ⟪u, u⟫ = 1} := ⟨b 0, nb 0⟩
  let q₁ : {u : E // ⟪u, u⟫ = 1} := ⟨_, circ (b 1) (nb 1) b01⟩
  let q₂ : {u : E // ⟪u, u⟫ = 1} := ⟨_, circ (-b 1) (by rw [inner_neg_neg, nb])
    (by rw [inner_neg_right, b01, neg_zero])⟩
  let q₃ : {u : E // ⟪u, u⟫ = 1} := ⟨_, circ (b j) (nb j) b02⟩
  have hPo : P o = y₀ := by
    refine (Equiv.symm_apply_eq _).2 (Subtype.ext ?_)
    change c + r • b 0 = e y₀
    rw [hb, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have b01' : ⟪b 0, -b 1⟫ = 0 := by rw [inner_neg_right, b01, neg_zero]
  have b21 : ⟪b j, b 1⟫ = 0 := by rw [real_inner_comm, b12]
  have hsπ : s ≤ π := by linarith [pi_gt_three]
  have hcs : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
  have i1 : ⟪(q₁ : E), o⟫ = cos s := (real_inner_comm _ _).trans (hin0 _ b01)
  have i2 : ⟪(o : E), q₂⟫ = cos s := hin0 _ b01'
  have i3 : ⟪(q₃ : E), o⟫ = cos s := (real_inner_comm _ _).trans (hin0 _ b02)
  have i4 : ⟪(q₁ : E), q₂⟫ = cos (2 * s) := by
    refine (hin _ _ b01 b01').trans ?_
    rw [inner_neg_right, nb, cos_two_mul]
    linear_combination -sin_sq_add_cos_sq s
  have i5 : ⟪(q₃ : E), q₁⟫ = cos s ^ 2 := by
    refine (hin _ _ b02 b01).trans ?_
    rw [b21, mul_zero, add_zero]
  have i6 : ⟪(q₃ : E), q₂⟫ = cos s ^ 2 := by
    refine (hin _ _ b02 b01').trans ?_
    rw [inner_neg_right, b21, neg_zero, mul_zero, add_zero]
  have c2 : -1 < cos (2 * s) := by
    rw [cos_two_mul]; nlinarith
  have d1 : dist (P q₁) y₀ = r * s := by
    rw [← hPo, hP _ _ (by rw [i1]; linarith), i1, arccos_cos hs0.le hsπ]
  have d2 : dist y₀ (P q₂) = r * s := by
    rw [← hPo, hP _ _ (by rw [i2]; linarith), i2, arccos_cos hs0.le hsπ]
  have d3 : dist (P q₃) y₀ = r * s := by
    rw [← hPo, hP _ _ (by rw [i3]; linarith), i3, arccos_cos hs0.le hsπ]
  have d4 : dist (P q₁) (P q₂) = r * (2 * s) := by
    rw [hP _ _ (by rwa [i4]), i4, arccos_cos (by linarith) (by linarith [pi_gt_three])]
  have d5 : dist (P q₃) (P q₁) = r * arccos (cos s ^ 2) := by
    rw [hP _ _ (by rw [i5]; nlinarith), i5]
  have d6 : dist (P q₃) (P q₂) = r * arccos (cos s ^ 2) := by
    rw [hP _ _ (by rw [i6]; nlinarith), i6]
  have hrs : 0 < r * s := mul_pos hr hs0
  -- the comparison for the point `y₀` between `P q₁` and `P q₂`
  have hmem {z : Y} (hz : dist z y₀ = r * s) : z ∈ U := hδU (by rw [mem_ball, hz]; exact hsδ)
  have h1 := hC.dist_le (hmem d1) (hmem (by rw [dist_comm, d2])) (hmem d3)
    (show dist (P q₁) y₀ + dist y₀ (P q₂) = _ by rw [d1, d2, d4]; ring)
    (by rw [sqrt_zero, zero_mul]; positivity)
  have h2 := cevianDist_zero_left_sq (a := dist (P q₃) (P q₁)) (b := dist (P q₃) (P q₂))
    (d := dist (P q₁) (P q₂)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    (by rw [add_comm, dist_comm (P q₁)]; exact dist_triangle _ _ _) (dist_triangle_left _ _ _)
    (dist_triangle _ _ _)
  rw [show (1 / 2 : ℝ) * dist (P q₁) (P q₂) = r * s by rw [d4]; ring,
    show (1 - 1 / 2 : ℝ) * dist (P q₁) (P q₂) = r * s by rw [d4]; ring] at h2
  rw [d1, d2, d3] at h1
  have h3 := pow_le_pow_left₀ hrs.le h1 2
  rw [h2, d4, d5, d6] at h3
  have h4 := arccos_cos_sq_lt hs0 hs1
  nlinarith [mul_lt_mul_of_pos_left h4 (pow_pos hr 2)]

/-- **The complement of an open ball is not a space of curvature at most `0`** (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Example 9.1.7): here `E` is a Euclidean
space of dimension at least three, `Y` is the complement of the open ball with the center `c` and
the radius `r > 0`, and the metric of `Y` is the length metric. The plane is different: there the
complement of a disc is nonpositively curved. -/
theorem not_curvatureLE_ballComplement [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E)
    (hr : 0 < r) {Y : Type*} [MetricSpace Y] (e : Y ≃ ((ball c r)ᶜ : Set E))
    (he : ∀ y y', edist y y' = intrinsicEDist (e y) (e y')) : ¬CurvatureLE 0 Y := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have b := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
  have hb : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hd : dist (c + r • b 0) c = r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hb, mul_one, norm_of_nonneg hr.le]
  have hm : c + r • b 0 ∈ (ball c r)ᶜ := by rw [mem_compl_iff, mem_ball, hd]; exact lt_irrefl r
  obtain ⟨U, hU, hC⟩ := h.exists_isCATOn (e.symm ⟨_, hm⟩)
  exact not_isCATOn_of_ballComplement hE hr e he (by rw [e.apply_symm_apply]; exact hd) hU hC

end TopComb.NormalBalls
