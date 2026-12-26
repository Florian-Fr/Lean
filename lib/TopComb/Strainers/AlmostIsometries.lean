module

public import TopComb.Strainers.Dimension

/-!
# Distance coordinates of good strainers are almost isometries

Let `(a, b)` be a strainer of `m` pairs for a point `p` of an Alexandrov space, with constant `ε`.
Near `p` the distance coordinates `x ↦ (dist x (a i))` do not increase distances, up to the factor
`1 + 100 (m + 1) ^ 3 ε` (`IsStrainer.eventually_dist_distCoord_le`), and every vector near the image
of `x` is the image of a point `z` with `dist x z` at most `1 + 100 (m + 1) ^ 3 ε` times the
distance of the images (`IsStrainer.eventually_exists_distCoord_eq`). If there are no
`(m + 1)`-strained points near `p`, then the distance coordinates are a homeomorphism from a ball
about `p` onto an open subset of `ℝ^m` which is bi-Lipschitz with constants close to `1`
(`IsStrainer.eventually_chart_near_one`). In particular every `(n, ε)`-strained point of an
`n`-dimensional Alexandrov space has a neighbourhood that is almost isometric to an open subset of
`ℝ^n` (`IsAlexandrov.exists_chart_near_one`), and such points form an open dense set. This is Remark
10.8.19 in D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001.

The proof changes the coordinates one after the other. By the law of cosines, the square of the
distance from a fixed point `x` changes in the `i`-th step by about `t ^ 2 + 2 t u`, where `t` is
the change of the `i`-th coordinate and `u` its difference from the coordinate of `x`.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces
open scoped Topology NNReal ENNReal

namespace TopComb.Strainers

/-! ### The law of cosines for small triangles -/

/-- **The law of cosines for small triangles** in the plane of curvature `κ`: the Euclidean formula
holds up to `η (s ^ 2 + d ^ 2)`. -/
theorem eventually_abs_sq_sub_le (κ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s d e : ℝ, 0 < s → s < r → 0 < d → d < r → |s - d| ≤ e → e ≤ s + d →
      |e ^ 2 - (s ^ 2 + d ^ 2 - 2 * s * d * cos (compAngle κ s d e))| ≤ η * (s ^ 2 + d ^ 2) := by
  obtain ⟨δ, hδ0, hδ1, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 18 * δ ≤ η :=
    ⟨min 1 (η / 18), by positivity, min_le_left _ _, by linarith [min_le_right 1 (η / 18)]⟩
  have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), |curvatureSine κ u - u| ≤ δ * |u| := by
    have h3 : HasDerivAt (curvatureSine κ) 1 0 := by simpa using hasDerivAt_curvatureSine κ 0
    filter_upwards [(hasDerivAt_iff_isLittleO.1 h3).def (c := δ) hδ0] with s hs
    simpa using hs
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), √κ * (4 * r) < 2 * π := by
    have hc : Continuous fun r : ℝ => √κ * (4 * r) := by fun_prop
    exact (hc.tendsto 0).eventually_lt_const (by simp [pi_pos])
  obtain ⟨ρ, hρ, H1⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Ioo_mem_nhdsGT hρ, h2.filter_mono nhdsWithin_le_nhds] with r hr hr2
  intro s d e hs hsr hd hdr he he'
  have hT : IsModelTriangle κ s d e := by
    refine ⟨by linarith [(abs_le.1 he).2], by linarith [(abs_le.1 he).1], he', hr2.trans_le' ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg κ)
  have k4 := compHav_mul (c := e) (hT.sn_pos₁ hs).ne' (hT.sn_pos₂ hd).ne'
  have k5 := hT.compHav_nonneg
  have k6 := hT.compHav_le_one
  rw [hT.cos_compAngle]
  set c := compHav κ s d e
  -- the functions `sn` and `hav` near `0`
  have hsn {u : ℝ} (hu : |u| < r) : |curvatureSine κ u - u| ≤ δ * |u| :=
    H1 (by rw [Real.dist_eq, sub_zero]; exact hu.trans hr.2)
  have hhav {u : ℝ} (hu : |u| < 2 * r) : |hav κ u - u ^ 2 / 4| ≤ δ * u ^ 2 := by
    have h3 := hsn (u := u / 2) (by rw [abs_div, abs_two]; linarith)
    have h4 : |curvatureSine κ (u / 2) + u / 2| ≤ 3 * |u / 2| := by
      calc |curvatureSine κ (u / 2) + u / 2|
          = |(curvatureSine κ (u / 2) - u / 2) + 2 * (u / 2)| := by congr 1; ring
        _ ≤ δ * |u / 2| + 2 * |u / 2| := by
            refine (abs_add_le _ _).trans (add_le_add h3 ?_)
            rw [abs_mul, abs_two]
        _ ≤ 3 * |u / 2| := by nlinarith [abs_nonneg (u / 2)]
    rw [hav, show curvatureSine κ (u / 2) ^ 2 - u ^ 2 / 4 =
      (curvatureSine κ (u / 2) - u / 2) * (curvatureSine κ (u / 2) + u / 2) by ring, abs_mul]
    refine (mul_le_mul h3 h4 (abs_nonneg _) (by positivity)).trans ?_
    have h5 := sq_abs (u / 2)
    nlinarith [sq_nonneg u]
  have j1 := abs_le.1 (hhav (u := e) (by rw [abs_of_nonneg hT.nonneg₃]; linarith))
  have j2 := abs_le.1 (hhav (u := s - d) (by rw [abs_lt]; constructor <;> linarith))
  have j3 : |curvatureSine κ s * curvatureSine κ d - s * d| ≤ 3 * δ * (s * d) := by
    have g1 := hsn (u := s) (by rwa [abs_of_pos hs])
    have g2 := hsn (u := d) (by rwa [abs_of_pos hd])
    rw [abs_of_pos hs] at g1
    rw [abs_of_pos hd] at g2
    calc |curvatureSine κ s * curvatureSine κ d - s * d|
        = |(curvatureSine κ s - s) * (curvatureSine κ d - d) + (curvatureSine κ s - s) * d +
            s * (curvatureSine κ d - d)| := by congr 1; ring
      _ ≤ δ * s * (δ * d) + δ * s * d + s * (δ * d) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul]; gcongr
          · rw [abs_mul, abs_of_pos hd]; gcongr
          · rw [abs_mul, abs_of_pos hs]; gcongr
      _ ≤ 3 * δ * (s * d) := by
          have := mul_pos (mul_pos hδ0 hs) hd
          nlinarith
  have j4 : |c * (curvatureSine κ s * curvatureSine κ d - s * d)| ≤ 3 * δ * (s * d) := by
    rw [abs_mul, abs_of_nonneg k5]
    exact (mul_le_of_le_one_left (abs_nonneg _) k6).trans j3
  have j5 := abs_le.1 j4
  have he2 : e ^ 2 ≤ (s + d) ^ 2 := pow_le_pow_left₀ hT.nonneg₃ he' 2
  have g3 := mul_le_mul_of_nonneg_left he2 hδ0.le
  have g4 := mul_nonneg hδ0.le (sq_nonneg (s - d))
  have g5 := mul_le_mul_of_nonneg_right hδη (by positivity : 0 ≤ s ^ 2 + d ^ 2)
  rw [abs_le]
  constructor <;> nlinarith

/-- If `α ≤ β + δ` for angles in `[0, π]`, then `cos α ≥ cos β - δ`. -/
theorem cos_sub_le_cos {α β δ : ℝ} (hα : α ∈ Icc 0 π) (hβ : β ∈ Icc 0 π) (hδ : 0 ≤ δ)
    (h : α ≤ β + δ) : cos β - δ ≤ cos α := by
  rcases le_total α β with hle | hle
  · linarith [cos_le_cos_of_nonneg_of_le_pi hα.1 hβ.2 hle]
  · have h1 := (abs_le.1 (abs_cos_sub_cos_le α β)).1
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1
    linarith

/-! ### Steps and the distance from a fixed point -/

theorem tendsto_const_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun r : ℝ => c * r := by fun_prop
    exact (this.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact mul_pos hc hr

section Alexandrov

variable {X ι : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X] {p : X} {a b : ι → X}

/-- **One step and the distance from a fixed point.** The point `z'` of
`IsStrainer.eventually_exists_step`, starting at `z`, satisfies the Euclidean formula for the
distance from a given point `x` as an inequality, up to an error `4 ε (t ^ 2 + dist x z ^ 2)`. -/
theorem IsStrainer.eventually_exists_step_sq_le [Finite ι] [DecidableEq ι]
    (h : IsStrainer κ ε p a b) (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ z ∈ Metric.ball p r, ∀ (i : ι) (t : ℝ),
      |t| < r → ∃ z', dist z z' = |t| ∧
        (∀ j, |dist z' (a j) - dist z (a j) - if j = i then t else 0| ≤ 12 * ε * |t|) ∧
        dist x z' ^ 2 ≤ dist x z ^ 2 + t ^ 2 + 2 * t * (dist z (a i) - dist x (a i)) +
          4 * ε * (t ^ 2 + dist x z ^ 2) := by
  have hπ := two_le_pi
  have hp := h.pos_and_lt (by linarith)
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 h.eventually_nhds
  have h1 := eventually_all.2 fun i =>
    eventually_abs_dist_sub_le (hp i).1.1 (hp i).1.2 hε0
  have h2 := eventually_all.2 fun i =>
    eventually_abs_pointAngle_add_sub_pi_lt_of_lt (by linarith) (h.1 i)
  filter_upwards [h.eventually_exists_step hε0 hε, h1, h2, Ioo_mem_nhdsGT hρ,
    tendsto_two_mul_nhdsGT_zero.eventually (eventually_abs_sq_sub_le κ hε0)] with r H0 H1 H2 hr H3
  intro x hx z hz i t ht
  obtain ⟨z', k1, k2, k3⟩ := H0 z hz i t ht
  refine ⟨z', k1, k3, ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [abs_zero, dist_eq_zero] at k1
    subst k1
    have := mul_nonneg hε0.le (sq_nonneg (dist x z))
    linarith
  rcases eq_or_ne x z with rfl | hxz
  · rw [k1, sq_abs, dist_self]
    have := mul_nonneg hε0.le (sq_nonneg t)
    linarith
  have hS := (hρ' ((Metric.mem_ball.1 hz).trans hr.2))
  have hpi := hS.pos_and_lt (by linarith) i
  have ht0' := abs_pos.2 ht0
  have hne : z' ≠ z := (dist_pos.1 (by rw [k1]; exact ht0')).symm
  have hd := dist_pos.2 hxz.symm
  have hdr : dist z x < 2 * r := by
    linarith [dist_triangle_right z x p, Metric.mem_ball.1 hx, Metric.mem_ball.1 hz]
  have mem (u v w : X) : pointAngle κ u v w ∈ Icc 0 π :=
    ⟨compAngle_nonneg _ _ _ _, compAngle_le_pi _ _ _ _⟩
  have m1 := abs_le.1 (H1 i z hz x hx hxz.symm)
  have m2 := abs_lt.1 (H2 i z hz x hx hxz.symm)
  have m3 := H3 (dist z z') (dist z x) (dist z' x) (by rwa [k1]) (by rw [k1]; linarith [hr.1]) hd
    hdr (by rw [dist_comm z z', dist_comm z x]; exact abs_dist_sub_le _ _ _)
    (dist_triangle_left z' x z)
  have m4 := (abs_le.1 m3).2
  change _ - (_ + _ - _ * _ * cos (pointAngle κ z z' x)) ≤ _ at m4
  have q := pointAngle_add_add_le (κ := κ) z z' x
  -- the comparison angle at `z` for `z'` and `x`
  have m5 : t * (dist z (a i) - dist x (a i)) + |t| * dist z x * (3 * ε) ≥
      -(|t| * dist z x * cos (pointAngle κ z z' x)) := by
    rcases k2 with ⟨ht', hb⟩ | ⟨ht', hb⟩
    · have g1 : π - ε < pointAngle κ z z' (b i) := (hS.1 i).trans_le
        (pointAngle_le_of_between hb (by simp) hne (dist_pos.1 hpi.2.1).symm)
      have g2 := q (b i)
      have g3 := cos_sub_le_cos (mem z z' x) (mem z x (a i)) (δ := 2 * ε) (by linarith) (by
        rw [pointAngle_comm κ z x (a i)]
        rw [pointAngle_comm κ z x (b i)] at g2
        linarith)
      rw [abs_of_nonpos ht']
      have g4 := mul_le_mul_of_nonneg_left g3 (mul_nonneg (neg_nonneg.2 ht') hd.le)
      have g5 := mul_le_mul_of_nonneg_left m1.2 (neg_nonneg.2 ht')
      have g6 := mul_le_mul_of_nonneg_left m1.1 (neg_nonneg.2 ht')
      linarith
    · have g1 : π - ε < pointAngle κ z z' (a i) := by
        rw [pointAngle_comm]
        exact (hS.1 i).trans_le (pointAngle_le_of_between (by simp) hb
          (dist_pos.1 hpi.1.1).symm hne)
      have g2 := q (a i)
      have g3 := cos_sub_le_cos (mem z z' x) (β := π - pointAngle κ z x (a i))
        ⟨by linarith [(mem z x (a i)).2], by linarith [(mem z x (a i)).1]⟩ (δ := ε) hε0.le
        (by linarith)
      rw [cos_pi_sub] at g3
      rw [abs_of_nonneg ht']
      have g4 := mul_le_mul_of_nonneg_left g3 (mul_nonneg ht' hd.le)
      have g5 := mul_le_mul_of_nonneg_left m1.2 ht'
      have g6 := mul_le_mul_of_nonneg_left m1.1 ht'
      have g7 := mul_nonneg (mul_nonneg ht' hd.le) hε0.le
      linarith
  rw [k1, sq_abs] at m4
  rw [dist_comm x z', dist_comm x z]
  have m6 := mul_nonneg hε0.le (sq_nonneg (|t| - dist z x))
  have m7 := sq_abs t
  nlinarith

/-- **Changing all coordinates.** Let `(a, b)` be a strainer of `m` pairs for `p`. For points `x`,
`z` near `p` and small numbers `w i` there is a point `z'` whose distance coordinates are those of
`z` plus `w i`, up to `12 ε L`, and whose distance from `x` satisfies the Euclidean formula as an
inequality, up to `44 m ε L ^ 2`; here `L` is a bound for `dist x z` and for `∑ |w i|`. -/
theorem IsStrainer.eventually_exists_sq_le [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 20) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ z ∈ Metric.ball p r, ∀ (w : ι → ℝ) (L : ℝ),
      L < r → dist x z ≤ L → ∑ i, |w i| ≤ L → ∃ z',
        (∀ j, |dist z' (a j) - dist z (a j) - w j| ≤ 12 * ε * L) ∧
        dist x z' ^ 2 ≤ dist x z ^ 2 + ∑ i, (w i ^ 2 + 2 * w i * (dist z (a i) - dist x (a i))) +
          44 * Fintype.card ι * ε * L ^ 2 := by
  classical
  filter_upwards [tendsto_two_mul_nhdsGT_zero.eventually (h.eventually_exists_step_sq_le hε0 hε)]
    with r H1 x hx z hz w L hLr hxz hw
  have hL : 0 ≤ L := dist_nonneg.trans hxz
  have hr : 0 < r := Metric.pos_of_mem_ball hx
  rw [Metric.mem_ball] at hx hz
  have key (s : Finset ι) : ∃ z', dist z z' ≤ ∑ i ∈ s, |w i| ∧
      (∀ j, |dist z' (a j) - dist z (a j) - if j ∈ s then w j else 0| ≤
        12 * ε * ∑ i ∈ s, |w i|) ∧
      dist x z' ^ 2 ≤ dist x z ^ 2 +
        ∑ i ∈ s, (w i ^ 2 + 2 * w i * (dist z (a i) - dist x (a i))) +
          44 * s.card * ε * L ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨z, by simp, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨z₁, k1, k2, k3⟩ := ih
      have hs : |w i| + ∑ j ∈ s, |w j| ≤ L := by
        rw [← Finset.sum_insert (f := fun i => |w i|) hi]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hw
      have hs0 : 0 ≤ ∑ j ∈ s, |w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hi0 := abs_nonneg (w i)
      obtain ⟨z₂, j1, j2, j3⟩ := H1 x (by rw [Metric.mem_ball]; linarith) z₁ (by
        rw [Metric.mem_ball]; linarith [dist_triangle_left z₁ p z]) i (w i) (by linarith)
      refine ⟨z₂, ?_, fun j => ?_, ?_⟩
      · rw [Finset.sum_insert hi]; linarith [dist_triangle z z₁ z₂]
      · rw [Finset.sum_insert hi, mul_add]
        have e : dist z₂ (a j) - dist z (a j) - (if j ∈ insert i s then w j else 0) =
            (dist z₂ (a j) - dist z₁ (a j) - if j = i then w i else 0) +
              (dist z₁ (a j) - dist z (a j) - if j ∈ s then w j else 0) := by
          by_cases hj : j = i
          · subst hj; simp [hi]; ring
          · simp [hj]; ring
        rw [e]
        exact (abs_add_le _ _).trans (add_le_add (j2 j) (k2 j))
      · rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        have g1 := k2 i
        simp only [hi, ite_false, sub_zero] at g1
        have g2 : 2 * w i * (dist z₁ (a i) - dist z (a i)) ≤ 24 * ε * L ^ 2 := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
          have : |w i| * |dist z₁ (a i) - dist z (a i)| ≤ L * (12 * ε * L) :=
            mul_le_mul (by linarith) (g1.trans (by gcongr; linarith)) (abs_nonneg _) hL
          linarith
        have g3 : dist x z₁ ^ 2 ≤ (2 * L) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (by linarith [dist_triangle x z z₁]) 2
        have g4 : w i ^ 2 ≤ L ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ hi0 (by linarith) 2
        have g5 := mul_le_mul_of_nonneg_left (add_le_add g4 g3) hε0.le
        push_cast
        linarith
  obtain ⟨z', -, k2, k3⟩ := key Finset.univ
  refine ⟨z', fun j => ?_, k3⟩
  have := k2 j
  simp only [Finset.mem_univ, ite_true] at this
  exact this.trans (by gcongr)

/-! ### Almost isometries -/

private theorem le_of_sq_le_one_add {s t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c)
    (h : s ^ 2 ≤ (1 + 2 * c) * t ^ 2) : s ≤ (1 + c) * t := by
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  have := mul_nonneg (sq_nonneg c) (sq_nonneg t)
  nlinarith

private theorem sum_abs_le [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ∑ i, |v i| ≤ Fintype.card ι * ‖v‖ := by
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ => abs_apply_le_norm v i

/-- **The distance coordinates of a good strainer almost do not increase distances**: near `p` they
are Lipschitz with a constant close to `1`. -/
theorem IsStrainer.eventually_dist_distCoord_le [Fintype ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 20) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ y ∈ Metric.ball p r,
      dist (distCoord a x) (distCoord a y) ≤
        (1 + 100 * (Fintype.card ι + 1) ^ 3 * ε) * dist x y := by
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hc : (0 : ℝ) < 2 * (Fintype.card ι + 1) := by positivity
  filter_upwards [(tendsto_const_mul_nhdsGT_zero hc).eventually (h.eventually_exists_sq_le hε0 hε),
    self_mem_nhdsWithin] with r H1 (hr : 0 < r) x hx y hy
  have hsub : Metric.ball p r ⊆ Metric.ball p (2 * (Fintype.card ι + 1) * r) :=
    Metric.ball_subset_ball (by nlinarith)
  have hd : dist x y < 2 * r := by
    linarith [dist_triangle_right x y p, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
  have hd0 := dist_nonneg (x := x) (y := y)
  obtain ⟨z, -, k⟩ := H1 x (hsub hx) y (hsub hy) (fun i => dist x (a i) - dist y (a i))
    ((Fintype.card ι + 1) * dist x y) (by nlinarith) (by nlinarith) (by
      have : ∑ i, |dist x (a i) - dist y (a i)| ≤ Fintype.card ι * dist x y := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun i _ => abs_dist_sub_le x y (a i)
      linarith)
  have k1 : ∑ i, ((dist x (a i) - dist y (a i)) ^ 2 +
      2 * (dist x (a i) - dist y (a i)) * (dist y (a i) - dist x (a i))) =
      -dist (distCoord a x) (distCoord a y) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [distCoord_apply, distCoord_apply, Real.dist_eq, sq_abs]
    ring
  rw [k1] at k
  refine le_of_sq_le_one_add hd0 (by positivity) ?_
  have k2 := sq_nonneg (dist x z)
  have k3 : 44 * Fintype.card ι * ε * ((Fintype.card ι + 1) * dist x y) ^ 2 ≤
      2 * (100 * (Fintype.card ι + 1) ^ 3 * ε) * dist x y ^ 2 := by
    have : 44 * (Fintype.card ι : ℝ) * ε ≤ 200 * (Fintype.card ι + 1) * ε := by gcongr <;> linarith
    calc _ ≤ 200 * (Fintype.card ι + 1) * ε * ((Fintype.card ι + 1) * dist x y) ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- **Points with prescribed distance coordinates, with a constant close to `1`**: near `p` every
vector `v` near `distCoord a x` is of the form `distCoord a z` with `dist x z ≤ (1 + 100 (m + 1) ^ 3
ε) * dist (distCoord a x) v`. -/
theorem IsStrainer.eventually_exists_distCoord_eq [Fintype ι] (h : IsStrainer κ ε p a b)
    (hε0 : 0 < ε) (hε : 24 * (Fintype.card ι + 1) * ε ≤ 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball p r, ∀ v : EuclideanSpace ℝ ι,
      dist (distCoord a x) v < r → ∃ z, distCoord a z = v ∧
        dist x z ≤ (1 + 100 * (Fintype.card ι + 1) ^ 3 * ε) * dist (distCoord a x) v := by
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  set m : ℝ := (Fintype.card ι : ℝ) with hmdef
  have hε2 : ε ≤ 1 / 24 := by nlinarith
  have hc : 0 < 100 * (m + 1) ^ 3 := by positivity
  filter_upwards [(tendsto_const_mul_nhdsGT_zero hc).eventually
    ((h.eventually_exists_sq_le hε0 (by linarith)).and
      (h.eventually_exists_dist_eq hε0 (by linarith))),
    self_mem_nhdsWithin] with r ⟨H1, H2⟩ (hr : 0 < r) x hx v hv
  have hm3 : (m + 1) ≤ (m + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hm2 : m * m ≤ (m + 1) ^ 3 := by
    nlinarith [mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm]
  have hm4 : m * m * m ≤ (m + 1) ^ 3 := by nlinarith [mul_nonneg hm hm]
  set D := dist (distCoord a x) v with hD
  have hD0 : 0 ≤ D := dist_nonneg
  rw [Metric.mem_ball] at hx
  have hxb : x ∈ Metric.ball p (100 * (m + 1) ^ 3 * r) := by
    rw [Metric.mem_ball]; nlinarith
  have hmD : m * D ≤ (m + 1) ^ 3 * r :=
    mul_le_mul (by linarith) hv.le hD0 (by positivity)
  obtain ⟨z, k1, k2⟩ := H1 x hxb x hxb (fun i => (v - distCoord a x) i) (m * D)
    (by nlinarith [mul_pos (pow_pos (by linarith : (0 : ℝ) < m + 1) 3) hr])
    (by rw [dist_self]; positivity)
    ((sum_abs_le _).trans_eq (by rw [hD, dist_comm, dist_eq_norm]))
  -- the point `z` is almost the right one
  have k3 : dist x z ≤ (1 + 22 * (m + 1) ^ 3 * ε) * D := by
    refine le_of_sq_le_one_add hD0 (by positivity) ?_
    have e : ∑ i, ((v - distCoord a x) i ^ 2 +
        2 * (v - distCoord a x) i * (dist x (a i) - dist x (a i))) = D ^ 2 := by
      rw [hD, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs]; ring
    rw [e, dist_self] at k2
    have : m * m * m * (44 * ε * D ^ 2) ≤ (m + 1) ^ 3 * (44 * ε * D ^ 2) := by gcongr
    linarith
  have k4 (i : ι) : |dist z (a i) - v i| ≤ 12 * ε * (m * D) := by
    have := k1 i
    rw [PiLp.sub_apply, distCoord_apply] at this
    convert this using 2; ring
  have k5 : 2 * m * ∑ i, |dist z (a i) - v i| ≤ 24 * (m + 1) ^ 3 * ε * D := by
    have g1 : ∑ i, |dist z (a i) - v i| ≤ m * (12 * ε * (m * D)) := by
      rw [hmdef, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i _ => k4 i
    have g2 : m * m * m * (24 * ε * D) ≤ (m + 1) ^ 3 * (24 * ε * D) := by gcongr
    have g3 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 2 * m)
    linarith
  have k6 : (m + 1) ^ 3 * ε * D ≤ (m + 1) ^ 3 * r := by
    rw [mul_assoc]
    gcongr
    nlinarith
  have k7 : r ≤ (m + 1) ^ 3 * r := le_mul_of_one_le_left hr.le (by linarith)
  obtain ⟨z', j1, j2⟩ := H2 z (by
    rw [Metric.mem_ball]
    have := dist_triangle_left z p x
    linarith) (fun i => v i) (by
      refine k5.trans_lt ?_
      have := mul_pos (pow_pos (by linarith : (0 : ℝ) < m + 1) 3) hr
      linarith)
  refine ⟨z', by ext i; exact j1 i, ?_⟩
  have j3 := j2.trans k5
  have j4 : 0 ≤ (m + 1) ^ 3 * ε * D := by positivity
  linarith [dist_triangle x z z']

/-- **Charts of good strainers are almost isometries** (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Remark 10.8.19): for a strainer of `m` pairs for `p` with constant `ε ≤ 1
/ (24 (m + 1))` such that there are no `(m + 1)`-strained points near `p`, the distance coordinates
are a homeomorphism from every small ball about `p` onto an open subset of `ℝ^m`, and this map and
its inverse are Lipschitz with the constant `1 + 100 (m + 1) ^ 3 ε`. -/
theorem IsStrainer.eventually_chart_near_one [Fintype ι] (h : IsStrainer κ ε p a b) (hε0 : 0 < ε)
    (hε : 24 * (Fintype.card ι + 1) * ε ≤ 1)
    (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (Fintype.card ι + 1) q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ ι),
      φ.source = Metric.ball p r ∧ ⇑φ = distCoord a ∧
        BiLipschitzOnWith (1 + 100 * (Fintype.card ι + 1) ^ 3 * ε).toNNReal
          (1 + 100 * (Fintype.card ι + 1) ^ 3 * ε).toNNReal φ φ.source := by
  have hm : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hε2 : ε ≤ 1 / 24 := by nlinarith
  set K : ℝ := 1 + 100 * (Fintype.card ι + 1) ^ 3 * ε with hK
  have hK0 : 0 < K := by positivity
  have hc : 0 < 1 + 2 * (K + 1) * K := by positivity
  filter_upwards [h.eventually_chart hε0 hε hmax, h.eventually_dist_distCoord_le hε0 (by linarith),
    (tendsto_const_mul_nhdsGT_zero hc).eventually ((h.eventually_chart hε0 hε hmax).and
      (h.eventually_exists_distCoord_eq hε0 hε)), self_mem_nhdsWithin]
    with r ⟨φ, h1, h2, _⟩ h3 ⟨⟨ψ, h4, h5, h6⟩, h7⟩ (hr : 0 < r)
  refine ⟨φ, h1, h2, ?_⟩
  rw [h1, h2]
  refine biLipschitzOnWith_iff_dist.2 fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ hK0.le]
  refine ⟨?_, h3 x hx y hy⟩
  have hxy : dist (distCoord a x) (distCoord a y) < K * (2 * r) :=
    (h3 x hx y hy).trans_lt (by
      gcongr
      linarith [dist_triangle_right x y p, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy])
  have hKr := mul_pos hK0 hr
  have hKr2 := mul_pos hK0 hKr
  have hsub : Metric.ball p r ⊆ Metric.ball p ((1 + 2 * (K + 1) * K) * r) :=
    Metric.ball_subset_ball (by nlinarith)
  obtain ⟨z, hz, hxz⟩ := h7 x (hsub hx) (distCoord a y) (by nlinarith)
  have hzy : z = y := by
    rw [h5, h4] at h6
    refine h6.injOn ?_ (hsub hy) hz
    rw [Metric.mem_ball] at hx ⊢
    have := mul_lt_mul_of_pos_left hxy hK0
    nlinarith [dist_triangle_left z p x]
  rwa [hzy] at hxz

/-- **Almost isometric charts** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Remark 10.8.19): in an `n`-dimensional Alexandrov space every `(n, ε)`-strained point with `ε
≤ 1 / (24 (n + 1))` has, in every neighbourhood, a chart with values in `ℝ^n` which is bi-Lipschitz
with the constants `1 + 100 (n + 1) ^ 3 ε`. The set of these points is open and dense
(`IsAlexandrov.isOpen_and_dense_isStrained`). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_chart_near_one {n : ℕ}
    (hn : dimH (univ : Set X) = n) (hε0 : 0 < ε) (hε : 24 * (n + 1) * ε ≤ 1)
    (hp : IsStrained κ n ε p) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), p ∈ φ.source ∧ φ.source ⊆ U ∧
      BiLipschitzOnWith (1 + 100 * (n + 1) ^ 3 * ε).toNNReal
        (1 + 100 * (n + 1) ^ 3 * ε).toNNReal φ φ.source := by
  obtain ⟨a, b, h⟩ := hp
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, ⟨φ, h1, -, h2⟩, hr⟩ := ((h.eventually_chart_near_one hε0
    (by rwa [Fintype.card_fin]) (.of_forall (H.not_isStrainedPoint hn (by simp)))).and
      (Ioo_mem_nhdsGT hρ)).exists
  rw [Fintype.card_fin] at h2
  exact ⟨φ, by rw [h1]; exact Metric.mem_ball_self hr.1,
    by rw [h1]; exact (Metric.ball_subset_ball hr.2.le).trans hρU, h2⟩

end Alexandrov

end TopComb.Strainers
