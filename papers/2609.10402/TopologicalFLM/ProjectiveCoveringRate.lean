module

public import TopComb.SphericalCodes.HittingSample
public import TopComb.Rips.CoverIndex
public import TopComb.SphericalCodes.Caps
public import TopologicalFLM.RipsExponential

@[expose] public section
noncomputable section

namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open Examples MeasureTheory Metric Set Real Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Normalize a point sampled in the unit ball, with an arbitrary direction at the origin. -/
private def direction (v : E d) : S d :=
  if hv : v = 0 then Classical.choice (sphere_nonempty d)
  else ⟨NormedSpace.normalize v, by simpa using NormedSpace.norm_normalize hv⟩

private theorem near_direction (x : S d) {v : E d} {h s : ℝ}
    (hv : v ∈ solidCap x h) (hh : 0 < h) (hs : 0 ≤ s) (hcos : cos s < h) :
    θ x (direction v) < s := by
  obtain ⟨hball, hinner⟩ := hv
  change h ≤ ⟪x.val, v⟫ at hinner
  have hn : v ≠ 0 := by rintro rfl; simp at hinner; linarith
  have hnorm := norm_pos_iff.mpr hn
  have hheight : h ≤ ⟪x.val, (direction v).val⟫ := by
    rw [direction, dite_eq_right hn]
    change h ≤ ⟪x.val, ‖v‖⁻¹ • v⟫
    rw [real_inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hnorm]
    exact (mul_le_of_le_one_right hh.le (mem_closedBall_zero_iff.mp hball)).trans hinner
  by_contra! hangle
  have hc := cos_le_cos_of_nonneg_of_le_pi hs
    (InnerProductGeometry.angle_le_pi x.val (direction v).val) hangle
  change cos (θ x (direction v)) ≤ cos s at hc
  rw [cosθ] at hc
  linarith

/-- A finite net of mesh `ε` can be covered by sampling directions. The
inscribed cylinder controls the probability of hitting each point of the net. -/
theorem covering_cylinder_bound (d : ℕ) {ε s h k a : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hcos : cos s < h) (hh : 0 < h)
    (hhk : h < k) (ha : 0 < a) (hgeom : a ^ 2 + k ^ 2 ≤ 1) :
    (covering d (ε + s) : ℝ) ≤
      (2 / (k - h)) * (a⁻¹) ^ d * log (2 * (covering d ε : ℝ)) + 1 := by
  classical
  let B := closedBall (0 : E d) 1
  let p := (k - h) * a ^ d / 2
  have hB : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hBpos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' hB
  have hp : 0 < p := by dsimp [p]; positivity
  have mass (x : S d) : p * volume.real B ≤ volume.real (solidCap x h) := by
    have hc := cylinder_ratio x ha hh hhk hgeom
    dsimp [p, B]
    linarith
  have hp₁ : p ≤ 1 := by
    obtain ⟨x⟩ := sphere_nonempty d
    apply (mul_le_mul_iff_left₀ hBpos).mp
    rw [one_mul]
    exact (mass x).trans (measureReal_mono inter_subset_left hB)
  obtain ⟨T, hT, hcard⟩ := covering_attained d hε
  let N := covering d ε
  have hN : 0 < N := covering_pos hε
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  let n := ⌈log (2 * N) / p⌉₊
  have hn : log (2 * N) ≤ p * n := by
    rw [mul_comm p]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have miss := Covering.missing_bound hN hp₁ hn
  rw [show N = Fintype.card ↥T by simp [N, hcard]] at miss
  obtain ⟨f, _, hit⟩ := Covering.exists_hitting_sample volume hB hBpos
    (fun j : ↥T => solidCap (rep j.val) h) (fun _ => inter_subset_left)
    (fun _ => measurable_solidCap _ _) (fun j => mass (rep j.val)) n miss
  let C := Finset.univ.image fun i => projection d (direction (f i))
  have covers : Covers (ε + s) C := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hT x
    obtain ⟨i, hi⟩ := hit ⟨y, hy⟩
    let z := direction (f i)
    have hyz : θ (rep y) z < s := near_direction _ hi hh hs.le hcos
    refine ⟨projection d z, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    rw [← rep_proj x, pdist_proj]
    rcases min_lt_iff.mp hxy with near | near
    · exact (min_le_left _ _).trans_lt
        ((triangle (rep x) (rep y) z).trans_lt (add_lt_add near hyz))
    · have hyz' : θ (-(rep y)) (-z) < s := by simpa only [neg_both] using hyz
      exact (min_le_right _ _).trans_lt
        ((triangle (rep x) (-(rep y)) (-z)).trans_lt (add_lt_add near hyz'))
  have hcount : covering d (ε + s) ≤ C.card := Nat.sInf_le ⟨C, covers, rfl⟩
  have hbudget : C.card ≤ n := Finset.card_image_le.trans (by simp)
  have hlog : 0 ≤ log (2 * N) := log_nonneg (by linarith)
  calc
    _ ≤ (n : ℝ) := by exact_mod_cast hcount.trans hbudget
    _ ≤ log (2 * N) / p + 1 := (Nat.ceil_lt_add_one (div_nonneg hlog hp.le)).le
    _ = _ := by
      dsimp [p, N]
      rw [inv_pow]
      field_simp [ha.ne', (sub_pos.mpr hhk).ne']

/-- At a fixed open radius, every exponent above the reciprocal-sine rate
is eventually an upper bound for the projective covering number. -/
theorem covering_eventually_le_exp {t b : ℝ} (ht : 0 < t) (htπ : t ≤ π / 2)
    (hb : -log (sin t) < b) :
    ∀ᶠ d : ℕ in atTop, (covering d t : ℝ) ≤ exp (b * d) := by
  obtain ⟨c, hrate, hcb⟩ := exists_between hb
  have hsin := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hc : 0 < c := by linarith [log_nonpos hsin.le (sin_le_one t)]
  let a := exp (-c)
  have ha : 0 < a := exp_pos _
  have hat : a < sin t := (lt_log_iff_exp_lt hsin).mp (by linarith)
  have hnear : ∀ᶠ s in 𝓝 t, a < sin s := continuousAt_const.eventually_lt continuous_sin.continuousAt hat
  obtain ⟨s, hst, hs, has⟩ := ((show ∀ᶠ s in 𝓝[<] t, s < t from self_mem_nhdsWithin).and
    (((lt_mem_nhds ht).and hnear).filter_mono nhdsWithin_le_nhds)).exists
  have hcos : 0 ≤ cos s := cos_nonneg_of_mem_Icc ⟨by linarith, hst.le.trans htπ⟩
  have hsq : (cos s) ^ 2 < 1 - a ^ 2 := by
    linarith [sin_sq_add_cos_sq s, (sq_lt_sq₀ ha.le (ha.le.trans has.le)).mpr has]
  let k := √(1 - a ^ 2)
  have hroot : cos s < k := (lt_sqrt hcos).mpr hsq
  obtain ⟨h, hch, hhk⟩ := exists_between hroot
  have hgeom : a ^ 2 + k ^ 2 ≤ 1 := by
    dsimp [k]
    rw [sq_sqrt ((sq_nonneg _).trans hsq.le)]
    linarith
  let ε := t - s
  have hε : 0 < ε := sub_pos.mpr hst
  let A := 2 / (k - h)
  let L := log 2 + 2 * log (1 + 8 / ε)
  have hA : 0 ≤ A := div_nonneg (by norm_num) (sub_nonneg.mpr hhk.le)
  have absorb := ((isLittleO_pow_exp_pos_mul_atTop 1 (sub_pos.mpr hcb)).const_mul_left
    (A * L + 1)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually absorb, eventually_ge_atTop 1] with d hd hd₁
  have hdim : 1 ≤ (d : ℝ) := by exact_mod_cast hd₁
  have hfactor : (A * L + 1) * d ≤ exp ((b - c) * d) := (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using hd)
  have hbudget := covering_cylinder_bound d hε hs hch (hcos.trans_lt hch) hhk ha hgeom
  have haexp : (a⁻¹) ^ d = exp (c * d) := by
    dsimp [a]
    rw [exp_neg, inv_inv, mul_comm, exp_nat_mul]
  rw [show ε + s = t by dsimp [ε]; ring, haexp] at hbudget
  have hlog : log (2 * (covering d ε : ℝ)) ≤ L * d := (log_cover hε d hd₁).2
  have hone : 1 ≤ exp (c * d) := one_le_exp (by positivity)
  calc
    _ ≤ A * exp (c * d) * log (2 * (covering d ε : ℝ)) + 1 := hbudget
    _ ≤ A * exp (c * d) * (L * d) + exp (c * d) := by gcongr
    _ = (A * L * d + 1) * exp (c * d) := by ring
    _ ≤ ((A * L + 1) * d) * exp (c * d) := by gcongr; linarith
    _ ≤ exp ((b - c) * d) * exp (c * d) := by gcongr
    _ = _ := by rw [← exp_add]; congr 1; ring

/-- Exact exponential growth of the number of open angular balls of fixed radius
needed to cover real projective space, including radius `π/2`. -/
theorem covering_log_rate {t : ℝ} (ht : 0 < t) (htπ : t ≤ π / 2) :
    Tendsto (fun d : ℕ => log (covering d t : ℝ) / d) atTop (𝓝 (-log (sin t))) := by
  have hsin := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    have h := log_le_log (pow_pos (inv_pos.mpr hsin) d) (covering_sine d ht htπ)
    rw [log_pow, log_inv] at h
    exact (lt_div_iff₀ hd').mpr ((mul_lt_mul_of_pos_right hb hd').trans_le (by linarith))
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    filter_upwards [covering_eventually_le_exp ht htπ hc, eventually_ge_atTop 1] with d h hd
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
    have hpos : 0 < (covering d t : ℝ) := by exact_mod_cast (covering_pos (d := d) ht)
    have hlog := log_le_log hpos h
    rw [log_exp] at hlog
    exact (div_lt_iff₀ hd').mpr (hlog.trans_lt (mul_lt_mul_of_pos_right hcb hd'))

/-- At Rips scale `2π/3` the direct covering number has exponential base two. -/
theorem covering_log_rate_pi_six :
    Tendsto (fun d : ℕ => log (covering d (π / 6) : ℝ) / d) atTop (𝓝 (log 2)) := by
  simpa [sin_pi_div_six, log_div] using
    (covering_log_rate (t := π / 6) (by linarith [pi_pos]) (by linarith [pi_pos]))

/-- Equation (50) obtained from the direct covering argument. -/
theorem fixed_angle_covering {r : ℝ} (hr₀ : 0 < r) (hr : r < π) :
    Rate r hr hr₀.le (-log (sin ((π - r) / 2))) := by
  intro b hb
  filter_upwards [covering_eventually_le_exp (half_pos (sub_pos.mpr hr))
    (by linarith : (π - r) / 2 ≤ π / 2) hb] with d hcover
  exact (index_le_covering d hr₀ hr).trans (WithTop.coe_le_coe.mpr (by linarith))

end TopologicalFLM.Rips
