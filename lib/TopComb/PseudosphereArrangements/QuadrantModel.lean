module

public import TopComb.PseudosphereArrangements.AngleLift
public import TopComb.PseudosphereArrangements.RadialCoordinates
public import TopComb.PseudosphereArrangements.Compactification
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The quadrant between two hyperspheres, in coordinates

Let `Q` be a normed space of finite dimension `k`. The set `joinSphere Q` of the points `(p, w)` of
`Q × ℂ` with `‖p‖ + ‖w‖ = 1` is a sphere of dimension `k + 1`. The points with `w = 0` form a sphere
of dimension `k - 1`, and the angle of `w` is defined outside of this sphere.

Let `H` be a homeomorphism of `joinSphere Q` that is the identity for `w = 0`, such that the images
of the half-disks of the angles `0` and `π` lie in `im w > 0` and in `im w < 0`. Then the
intersection of the image of the half-sphere `im w ≤ 0` with the half-sphere `im w ≥ 0` is a ball
(`nonempty_homeomorph_quadrant`).

For the proof let `V = Q × ℝ` be the universal covering of the complement of the sphere `w = 0`, by
the radial coordinates and the angle. The homeomorphism `H` lifts to a homeomorphism `F` of `V`. For
suitable radial coordinates, which are adapted to `H`, the distance of `v` and `F v` is small
compared with `v`, and `nonempty_homeomorph_closedBall_region` applies.
-/

@[expose] public section

open Set Metric Filter Topology

namespace TopComb.PseudosphereArrangements

variable {Q : Type*} [NormedAddCommGroup Q]

/-- The unit sphere of `Q × ℂ` for the sum of the norms. -/
def joinSphere (Q : Type*) [NormedAddCommGroup Q] : Set (Q × ℂ) := {z | ‖z.1‖ + ‖z.2‖ = 1}

theorem mem_joinSphere {z : Q × ℂ} : z ∈ joinSphere Q ↔ ‖z.1‖ + ‖z.2‖ = 1 := Iff.rfl

theorem isClosed_joinSphere : IsClosed (joinSphere Q) :=
  isClosed_eq (by fun_prop) continuous_const

theorem norm_fst_lt_one {z : Q × ℂ} (hz : z ∈ joinSphere Q) (h : z.2 ≠ 0) : ‖z.1‖ < 1 := by
  have := norm_pos_iff.2 h
  rw [mem_joinSphere] at hz
  linarith

private theorem exists_bound_lt {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {u : X → ℝ} (hu : ContinuousOn u K) (h : ∀ x ∈ K, u x < 1) : ∃ r < 1, ∀ x ∈ K, u x ≤ r := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, zero_lt_one, by simp⟩
  · obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hu
    exact ⟨u x, h x hx, fun y hy => hmax hy⟩

variable [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

theorem isCompact_joinSphere : IsCompact (joinSphere Q) := by
  have : ProperSpace (Q × ℂ) := FiniteDimensional.proper ℝ _
  refine isCompact_of_isClosed_isBounded isClosed_joinSphere
    (isBounded_iff_forall_norm_le.2 ⟨1, fun z hz => ?_⟩)
  rw [mem_joinSphere] at hz
  exact max_le (by linarith [norm_nonneg z.2]) (by linarith [norm_nonneg z.1])

/-- Radii that are adapted to a homeomorphism `H`. -/
private theorem exists_radii {H : Q × ℂ → Q × ℂ} (hH : ContinuousOn H (joinSphere Q))
    (hm : MapsTo H (joinSphere Q) (joinSphere Q))
    (hne : ∀ z ∈ joinSphere Q, z.2 = 0 ↔ (H z).2 = 0) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ R 0 = 0 ∧ Tendsto R atTop (𝓝 1) ∧ ∀ z ∈ joinSphere Q, ∀ j,
      (‖z.1‖ ≤ R j → ‖(H z).1‖ ≤ R (j + 1)) ∧ (‖(H z).1‖ ≤ R j → ‖z.1‖ ≤ R (j + 1)) := by
  have hzero : ∀ z ∈ joinSphere Q, z.2 = 0 ↔ ‖z.1‖ = 1 := fun z hz => by
    rw [mem_joinSphere] at hz
    rw [← norm_eq_zero]
    constructor <;> intro h <;> linarith
  have hle : ∀ z ∈ joinSphere Q, ‖z.1‖ ≤ 1 := fun z hz => by
    rw [mem_joinSphere] at hz
    linarith [norm_nonneg z.2]
  have hc : ContinuousOn (fun z => ‖(H z).1‖) (joinSphere Q) :=
    (continuous_fst.comp_continuousOn hH).norm
  have hc' : ContinuousOn (fun z : Q × ℂ => ‖z.1‖) (joinSphere Q) := by fun_prop
  -- one step
  have hstep : ∀ r : ℝ, ∃ r' : ℝ, r < 1 → r < r' ∧ r' < 1 ∧ 1 - r' ≤ (1 - r) / 2 ∧
      ∀ z ∈ joinSphere Q, (‖z.1‖ ≤ r → ‖(H z).1‖ ≤ r') ∧ (‖(H z).1‖ ≤ r → ‖z.1‖ ≤ r') := by
    intro r
    by_cases hr : r < 1
    · have h1 : IsCompact (joinSphere Q ∩ (fun z : Q × ℂ => ‖z.1‖) ⁻¹' Iic r) :=
        isCompact_joinSphere.of_isClosed_subset
          (hc'.preimage_isClosed_of_isClosed isClosed_joinSphere isClosed_Iic) inter_subset_left
      have h2 : IsCompact (joinSphere Q ∩ (fun z : Q × ℂ => ‖(H z).1‖) ⁻¹' Iic r) :=
        isCompact_joinSphere.of_isClosed_subset
          (hc.preimage_isClosed_of_isClosed isClosed_joinSphere isClosed_Iic) inter_subset_left
      obtain ⟨r₁, hr₁, h3⟩ := exists_bound_lt h1 (hc.mono inter_subset_left) fun z hz =>
        (hle _ (hm hz.1)).lt_of_ne fun h => by
          have h4 := (hzero _ hz.1).1 ((hne z hz.1).2 ((hzero _ (hm hz.1)).2 h))
          exact (hr.trans_eq h4.symm).not_ge hz.2
      obtain ⟨r₂, hr₂, h4⟩ := exists_bound_lt h2 (hc'.mono inter_subset_left) fun z hz =>
        (hle _ hz.1).lt_of_ne fun h => by
          have h4 := (hzero _ (hm hz.1)).1 ((hne z hz.1).1 ((hzero _ hz.1).2 h))
          exact (hr.trans_eq h4.symm).not_ge hz.2
      refine ⟨max (max r₁ r₂) ((r + 1) / 2), fun _ => ⟨?_, ?_, ?_, fun z hz => ⟨fun h => ?_,
        fun h => ?_⟩⟩⟩
      · exact lt_max_of_lt_right (by linarith)
      · exact max_lt (max_lt hr₁ hr₂) (by linarith)
      · linarith [le_max_right (max r₁ r₂) ((r + 1) / 2)]
      · exact (h3 z ⟨hz, h⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (h4 z ⟨hz, h⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact ⟨0, fun h => absurd h hr⟩
  choose g hg using hstep
  let R : ℕ → ℝ := fun j => g^[j] 0
  have hR : ∀ j, R (j + 1) = g (R j) := fun j => Function.iterate_succ_apply' g j 0
  have hR1 : ∀ j, R j < 1 := by
    intro j
    induction j with
    | zero => exact zero_lt_one
    | succ j ih => rw [hR]; exact (hg _ ih).2.1
  have hRb : ∀ j, 1 - R j ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp [R]
    | succ j ih =>
      rw [hR, pow_succ]
      linarith [(hg _ (hR1 j)).2.2.1]
  refine ⟨R, strictMono_nat_of_lt_succ fun j => ?_, rfl, ?_, fun z hz j => ?_⟩
  · rw [hR]
    exact (hg _ (hR1 j)).1
  · have h1 : Tendsto (fun j : ℕ => 1 - (1 / 2 : ℝ) ^ j) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun j => by linarith [hRb j]) fun j => (hR1 j).le
  · rw [hR]
    exact (hg _ (hR1 j)).2.2.2 z hz

omit [FiniteDimensional ℝ Q] in
/-- The estimate for the radial coordinates. -/
private theorem norm_sub_le_of_radial {a b x y : Q} {ε : ℝ} (hx : ‖a‖ • x = ‖x‖ • a)
    (hy : ‖b‖ • y = ‖y‖ • b) (ha : 1 / 2 ≤ ‖a‖) (hb : ‖b‖ ≤ 1) (hab : ‖b - a‖ ≤ ε)
    (hxy : |‖y‖ - ‖x‖| ≤ 2) : ‖y - x‖ ≤ 4 * ε * ‖x‖ + (4 * ε + 4) := by
  have h1 : ‖a‖ • (y - x) = (‖a‖ - ‖b‖) • y + (‖y‖ - ‖x‖) • b + ‖x‖ • (b - a) := by
    rw [smul_sub, hx, sub_smul, hy]
    module
  have h2 : ‖a‖ * ‖y - x‖ ≤ ε * (‖x‖ + 2) + 2 * 1 + ‖x‖ * ε := by
    calc ‖a‖ * ‖y - x‖ = ‖‖a‖ • (y - x)‖ := by rw [norm_smul, norm_norm]
      _ ≤ |‖a‖ - ‖b‖| * ‖y‖ + |‖y‖ - ‖x‖| * ‖b‖ + ‖x‖ * ‖b - a‖ := by
        rw [h1]
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
        · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        · rw [norm_smul, norm_norm]
      _ ≤ _ := by
        have h3 : |‖a‖ - ‖b‖| ≤ ε := by
          rw [abs_sub_comm]; exact (abs_norm_sub_norm_le b a).trans hab
        have h4 : ‖y‖ ≤ ‖x‖ + 2 := by linarith [(abs_le.1 hxy).2]
        have h5 : 0 ≤ ε := (norm_nonneg _).trans hab
        gcongr
  nlinarith [norm_nonneg (y - x)]

open Real in
/-- **The quadrant theorem in coordinates.** -/
theorem nonempty_homeomorph_quadrant {H : Q × ℂ → Q × ℂ} (hH : ContinuousOn H (joinSphere Q))
    (hb : BijOn H (joinSphere Q) (joinSphere Q)) (hid : ∀ z ∈ joinSphere Q, z.2 = 0 → H z = z)
    (h0 : ∀ z ∈ joinSphere Q, z.2.im = 0 → 0 < z.2.re → 0 < (H z).2.im)
    (hpi : ∀ z ∈ joinSphere Q, z.2.im = 0 → z.2.re < 0 → (H z).2.im < 0)
    (hup : ∀ z ∈ joinSphere Q, 0 < z.2.im → (H z).2.im = 0 → (H z).2.re < 0)
    (hlo : ∀ z ∈ joinSphere Q, z.2.im < 0 → (H z).2.im = 0 → 0 < (H z).2.re) {n : ℕ}
    (hn : Module.finrank ℝ Q + 1 = n) :
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
      {z ∈ joinSphere Q | 0 ≤ z.2.im ∧ ∃ y ∈ joinSphere Q, y.2.im ≤ 0 ∧ H y = z}) := by
  have hπ := pi_pos
  have hne : ∀ z ∈ joinSphere Q, z.2 = 0 ↔ (H z).2 = 0 := fun z hz =>
    ⟨fun h => by rwa [hid z hz h], fun h => by
      rwa [hb.injOn (hb.mapsTo hz) hz (hid _ (hb.mapsTo hz) h)] at h⟩
  obtain ⟨R, hR, hR0, hR1, hRH⟩ := exists_radii hH hb.mapsTo hne
  obtain ⟨ψ, φ, hψ, hφ, hψ1, hφψ, hψφ, hray, hφj, hφj'⟩ :=
    exists_radial_coordinates (Q := Q) hR hR0 hR1
  -- the covering map
  let τ : Q × ℝ → Q × ℂ := fun v => (ψ v.1, ((1 - ‖ψ v.1‖ : ℝ) : ℂ) * Complex.exp (v.2 * Complex.I))
  have hτc : Continuous τ := by
    refine (hψ.comp continuous_fst).prodMk (Continuous.mul ?_ (by fun_prop))
    exact Complex.continuous_ofReal.comp
      (continuous_const.sub (hψ.comp continuous_fst).norm)
  have hpos : ∀ x, 0 < 1 - ‖ψ x‖ := fun x => by linarith [hψ1 x]
  have hτn : ∀ v, ‖(τ v).2‖ = 1 - ‖ψ v.1‖ := fun v => by
    change ‖((1 - ‖ψ v.1‖ : ℝ) : ℂ) * Complex.exp (v.2 * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hpos _).le]
  have hτM : ∀ v, τ v ∈ joinSphere Q := fun v => by
    rw [mem_joinSphere, hτn]
    exact add_sub_cancel _ _
  have hτ0 : ∀ v, (τ v).2 ≠ 0 := fun v => norm_pos_iff.1 (by rw [hτn]; exact hpos _)
  have him : ∀ v, (τ v).2.im = (1 - ‖ψ v.1‖) * sin v.2 := fun v => by
    change (((1 - ‖ψ v.1‖ : ℝ) : ℂ) * Complex.exp (v.2 * Complex.I)).im = _
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hre : ∀ v, (τ v).2.re = (1 - ‖ψ v.1‖) * cos v.2 := fun v => by
    change (((1 - ‖ψ v.1‖ : ℝ) : ℂ) * Complex.exp (v.2 * Complex.I)).re = _
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hτinj : ∀ v w, τ v = τ w → v.1 = w.1 ∧ ∃ m : ℤ, v.2 = w.2 + m * (2 * π) := by
    intro v w h
    have h1 : v.1 = w.1 := by rw [← hφψ v.1, ← hφψ w.1]; exact congrArg φ (congrArg Prod.fst h)
    have h2 : ((1 - ‖ψ v.1‖ : ℝ) : ℂ) * Complex.exp (v.2 * Complex.I) =
      ((1 - ‖ψ w.1‖ : ℝ) : ℂ) * Complex.exp (w.2 * Complex.I) := congrArg Prod.snd h
    rw [← h1] at h2
    have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hpos v.1).ne') h2
    exact ⟨h1, Circle.exp_eq_exp.1 (Subtype.ext h3)⟩
  have hτper : ∀ x θ (j : ℤ), τ (x, θ + j * (2 * π)) = τ (x, θ) := by
    intro x θ j
    have h1 : Circle.exp (θ + j * (2 * π)) = Circle.exp θ := Circle.exp_eq_exp.2 ⟨j, rfl⟩
    exact Prod.ext rfl (congrArg (((1 - ‖ψ x‖ : ℝ) : ℂ) * ·) (congrArg Subtype.val h1))
  have hτsurj : ∀ z ∈ joinSphere Q, z.2 ≠ 0 → τ (φ z.1, Complex.arg z.2) = z := by
    intro z hz hz0
    have h1 := hψφ z.1 (norm_fst_lt_one hz hz0)
    refine Prod.ext h1 ?_
    change ((1 - ‖ψ (φ z.1)‖ : ℝ) : ℂ) * _ = _
    rw [h1, show 1 - ‖z.1‖ = ‖z.2‖ by rw [mem_joinSphere] at hz; linarith]
    exact Complex.norm_mul_exp_arg_mul_I z.2
  -- the lift of the angle
  let W : Q × ℝ → ℂ := fun v => (H (τ v)).2
  have hW : Continuous W :=
    continuous_snd.comp (hH.comp_continuous hτc hτM)
  have hW0 : ∀ v, W v ≠ 0 := fun v h => hτ0 v ((hne _ (hτM v)).2 h)
  have hWper : ∀ x θ, W (x, θ + 2 * π) = W (x, θ) := fun x θ => by
    have := hτper x θ 1
    rw [Int.cast_one, one_mul] at this
    exact congrArg (fun z => (H z).2) this
  have hWz : ∀ x, 0 < (W (x, 0)).im := fun x => h0 _ (hτM _) (by simp [him]) (by
    rw [hre, cos_zero, mul_one]; exact hpos x)
  have hWp : ∀ x, (W (x, π)).im < 0 := fun x => hpi _ (hτM _) (by simp [him]) (by
    rw [hre, cos_pi]; linarith [hpos x])
  obtain ⟨Θ, hΘc, hΘ, hΘper, hΘb, hΘ1, hΘ2, hΘ3, hΘ4⟩ := exists_angle_lift hW hW0 hWper hWz hWp
    (fun x θ h1 h2 h3 => by
      rcases h1.eq_or_lt with rfl | h1
      · exact absurd h3 (hWz x).ne'
      rcases h2.eq_or_lt with rfl | h2
      · exact absurd h3 (hWp x).ne
      exact hup _ (hτM _) (by rw [him]; exact mul_pos (hpos _) (sin_pos_of_pos_of_lt_pi h1 h2)) h3)
    (fun x θ h1 h2 h3 => by
      rcases h1.eq_or_lt with rfl | h1
      · exact absurd h3 (hWp x).ne
      rcases h2.eq_or_lt with rfl | h2
      · have h4 := hWper x 0
        rw [zero_add] at h4
        rw [h4] at h3
        exact absurd h3 (hWz x).ne'
      refine hlo _ (hτM _) ?_ h3
      rw [him, ← sin_sub_two_pi]
      exact mul_neg_of_pos_of_neg (hpos _)
        (sin_neg_of_neg_of_neg_pi_lt (by dsimp only; linarith) (by dsimp only; linarith)))
  -- the lift of `H`
  let F : Q × ℝ → Q × ℝ := fun v => (φ (H (τ v)).1, Θ v)
  have hp1 : ∀ v, ‖(H (τ v)).1‖ < 1 := fun v => norm_fst_lt_one (hb.mapsTo (hτM v)) (hW0 v)
  have hFc : Continuous F := by
    refine Continuous.prodMk ?_ hΘc
    exact hφ.comp_continuous (continuous_fst.comp (hH.comp_continuous hτc hτM)) fun v =>
      mem_ball_zero_iff.2 (hp1 v)
  have hτF : ∀ v, τ (F v) = H (τ v) := by
    intro v
    have h1 : ψ (φ (H (τ v)).1) = (H (τ v)).1 := hψφ _ (hp1 v)
    refine Prod.ext h1 ?_
    change ((1 - ‖ψ (φ (H (τ v)).1)‖ : ℝ) : ℂ) * Complex.exp (Θ v * Complex.I) = W v
    have h2 : ‖(H (τ v)).1‖ + ‖W v‖ = 1 := hb.mapsTo (hτM v)
    rw [h1, show 1 - ‖(H (τ v)).1‖ = ‖W v‖ by linarith]
    exact (hΘ v).symm
  have hFper : ∀ x θ (j : ℤ), F (x, θ + j * (2 * π)) = ((F (x, θ)).1, (F (x, θ)).2 + j * (2 * π)) :=
    fun x θ j => Prod.ext (by simp only [F, hτper]) (hΘper x θ j)
  have hFb : Function.Bijective F := by
    constructor
    · intro v w h
      have h1 : τ v = τ w := hb.injOn (hτM v) (hτM w) (by rw [← hτF, ← hτF, h])
      obtain ⟨h2, m, h3⟩ := hτinj v w h1
      obtain ⟨x, θ⟩ := v
      obtain ⟨y, θ'⟩ := w
      dsimp only at h2 h3
      subst h2 h3
      have h4 := congrArg Prod.snd ((hFper x θ' m).symm.trans h)
      dsimp only at h4
      have h5 : (m : ℝ) * (2 * π) = 0 := by linarith
      rw [h5, add_zero]
    · intro w
      obtain ⟨z, hz, hzw⟩ := hb.surjOn (hτM w)
      have hz0 : z.2 ≠ 0 := fun h => hτ0 w (by rw [← hzw]; exact (hne z hz).1 h)
      have h1 : τ (F (φ z.1, Complex.arg z.2)) = τ w := by rw [hτF, hτsurj z hz hz0, hzw]
      obtain ⟨h2, m, h3⟩ := hτinj _ _ h1
      refine ⟨(φ z.1, Complex.arg z.2 + (-m : ℤ) * (2 * π)), ?_⟩
      rw [hFper]
      refine Prod.ext h2 ?_
      dsimp only
      rw [h3]
      push_cast
      ring
  -- control at infinity
  have hslow : ∀ v, |‖(F v).1‖ - ‖v.1‖| ≤ 2 := by
    intro v
    have h1 := abs_norm_sub_norm_le_two hR0 hR1 hφj hφj' (hψ1 v.1) (hp1 v)
      (fun j => (hRH _ (hτM v) j).1) (fun j => (hRH _ (hτM v) j).2)
    rwa [hφψ] at h1
  have hctrl : ∀ ε > 0, ∃ C, ∀ v, ‖F v - v‖ ≤ ε * ‖v‖ + C := by
    intro ε hε
    have hd : ContinuousOn (fun z : Q × ℂ => ‖(H z).1 - z.1‖) (joinSphere Q) :=
      ((continuous_fst.comp_continuousOn hH).sub continuousOn_fst).norm
    have hK : IsCompact (joinSphere Q ∩ (fun z : Q × ℂ => ‖(H z).1 - z.1‖) ⁻¹' Ici (ε / 4)) :=
      isCompact_joinSphere.of_isClosed_subset
        (hd.preimage_isClosed_of_isClosed isClosed_joinSphere isClosed_Ici) inter_subset_left
    obtain ⟨r, hr, hrK⟩ := exists_bound_lt hK (u := fun z => ‖z.1‖) (by fun_prop) fun z hz =>
      norm_fst_lt_one hz.1 fun h => by
        have h1 : ε / 4 ≤ ‖(H z).1 - z.1‖ := hz.2
        rw [hid z hz.1 h, sub_self, norm_zero] at h1
        linarith
    obtain ⟨j, hj⟩ : ∃ j, max r (1 / 2) < R j :=
      (hR1.eventually (lt_mem_nhds (max_lt hr (by norm_num)))).exists
    refine ⟨(ε + 4) + (2 * j + 2) + 3 * π, fun v => ?_⟩
    have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : 0 ≤ ε * ‖v‖ := by positivity
    have h3 : ‖(F v).1 - v.1‖ ≤ ε * ‖v‖ + ((ε + 4) + (2 * j + 2)) := by
      rcases le_or_gt ‖ψ v.1‖ (R j) with h4 | h4
      · have h5 := hφj _ j (hψ1 v.1) h4
        rw [hφψ] at h5
        have h6 := (abs_le.1 (hslow v)).2
        linarith [norm_sub_le (F v).1 v.1]
      · have h5 : ‖(H (τ v)).1 - ψ v.1‖ ≤ ε / 4 := by
          by_contra! h6
          have h7 := hrK (τ v) ⟨hτM v, h6.le⟩
          have h8 : ‖ψ v.1‖ ≤ r := h7
          linarith [le_max_left r (1 / 2)]
        have h6 := norm_sub_le_of_radial (a := ψ v.1) (b := (H (τ v)).1) (x := v.1) (y := (F v).1)
          (by have := hray (ψ v.1); rwa [hφψ] at this) (hray _)
          (by linarith [le_max_right r (1 / 2)]) (hp1 v).le h5 (hslow v)
        have h7 : 4 * (ε / 4) * ‖v.1‖ ≤ ε * ‖v‖ := by
          rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
          gcongr
        linarith
    refine max_le (h3.trans (by linarith)) ?_
    have h4 : ‖(F v - v).2‖ ≤ 3 * π := hΘb v
    linarith
  obtain ⟨e⟩ := nonempty_homeomorph_closedBall_region hFc hFb hctrl hΘ1 hn
  -- the map to the sphere
  classical
  set T : Set (Q × ℂ) := {z ∈ joinSphere Q | 0 ≤ z.2.im ∧ ∃ y ∈ joinSphere Q, y.2.im ≤ 0 ∧ H y = z}
  let Ψ : Q × ℝ → Q × ℂ := fun y => if ‖y‖ < 1 then τ (expand y) else (y.1, 0)
  have hΨ1 : ∀ v, Ψ (compress v) = τ v := fun v => by
    simp only [Ψ, norm_compress_lt, ite_true, expand_compress]
  have hΨ2 : ∀ y : Q × ℝ, ‖y‖ = 1 → Ψ y = (y.1, 0) := fun y hy => by simp [Ψ, hy]
  have hbd : ∀ y : Q × ℝ, ‖y.1‖ = 1 → y.2 = 0 → ‖y‖ = 1 := fun y h1 h2 => by
    rw [Prod.norm_def, h1, h2, norm_zero]
    exact max_eq_left zero_le_one
  have hM0 : ∀ a : Q, ‖a‖ = 1 → ((a, 0) : Q × ℂ) ∈ joinSphere Q := fun a ha => by
    rw [mem_joinSphere, ha, norm_zero, add_zero]
  have hreg : IsCompact (region F) := isCompact_iff_compactSpace.2 e.compactSpace
  have hΨM : ∀ y ∈ region F, Ψ y ∈ joinSphere Q := by
    rintro y (⟨v, h1, h2, rfl⟩ | ⟨h1, h2⟩)
    · rw [hΨ1]
      exact hτM _
    · rw [hΨ2 y (hbd y h1 h2)]
      exact hM0 _ h1
  have hbij : BijOn Ψ (region F) T := by
    refine ⟨?_, ?_, ?_⟩
    · rintro y hy
      refine ⟨hΨM y hy, ?_⟩
      rcases hy with ⟨v, h1, h2, rfl⟩ | ⟨h1, h2⟩
      · rw [hΨ1]
        refine ⟨?_, τ v, hτM v, ?_, (hτF v).symm⟩
        · rw [him]
          exact mul_nonneg (hpos _).le (sin_nonneg_of_nonneg_of_le_pi h2 (hΘ2 v h1).le)
        · rw [him]
          have h3 : -π < v.2 := by
            by_contra! h3
            exact (hΘ3 v h3).not_ge h2
          exact mul_nonpos_of_nonneg_of_nonpos (hpos _).le
            (sin_nonpos_of_nonpos_of_neg_pi_le h1 h3.le)
      · rw [hΨ2 y (hbd y h1 h2)]
        exact ⟨le_rfl, _, hM0 _ h1, le_rfl, hid _ (hM0 _ h1) rfl⟩
    · rintro y (⟨v, h1, h2, rfl⟩ | ⟨h1, h2⟩) z (⟨w, k1, k2, rfl⟩ | ⟨k1, k2⟩) hyz
      · rw [hΨ1, hΨ1] at hyz
        obtain ⟨h3, m, h4⟩ := hτinj _ _ hyz
        have h5 := hΘ2 v h1
        have h6 := hΘ2 w k1
        have h7 : (F v).2 = Θ v := rfl
        have h8 : (F w).2 = Θ w := rfl
        have h9 : (m : ℝ) < 1 := by
          by_contra! h
          nlinarith
        have h10 : (-1 : ℝ) < m := by
          by_contra! h
          nlinarith
        have h11 : m = 0 := by
          have k3 : m < 1 := by exact_mod_cast h9
          have k4 : -1 < m := by exact_mod_cast h10
          omega
        rw [h11, Int.cast_zero, zero_mul, add_zero] at h4
        rw [Prod.ext h3 h4]
      · rw [hΨ1, hΨ2 z (hbd z k1 k2)] at hyz
        exact absurd (congrArg Prod.snd hyz) (hτ0 _)
      · rw [hΨ1, hΨ2 y (hbd y h1 h2)] at hyz
        exact absurd (congrArg Prod.snd hyz).symm (hτ0 _)
      · rw [hΨ2 y (hbd y h1 h2), hΨ2 z (hbd z k1 k2)] at hyz
        exact Prod.ext (congrArg Prod.fst hyz :) (h2.trans k2.symm)
    · rintro z ⟨hz, hz1, y, hy, hy1, rfl⟩
      by_cases h1 : y.2 = 0
      · have h2 : ‖y.1‖ = 1 := by
          rw [mem_joinSphere, h1, norm_zero, add_zero] at hy
          exact hy
        refine ⟨(y.1, 0), Or.inr ⟨h2, rfl⟩, ?_⟩
        rw [hΨ2 _ (hbd _ h2 rfl), hid y hy h1]
        exact Prod.ext rfl h1.symm
      · -- an angle between `-π` and `0`
        obtain ⟨θ, h2, h3, h4⟩ : ∃ θ : ℝ, -π ≤ θ ∧ θ ≤ 0 ∧ τ (φ y.1, θ) = y := by
          rcases le_or_gt (Complex.arg y.2) 0 with h | h
          · exact ⟨_, (Complex.neg_pi_lt_arg _).le, h, hτsurj y hy h1⟩
          · have h5 : Complex.arg y.2 = π := by
              by_contra h6
              have h7 := sin_pos_of_pos_of_lt_pi h ((Complex.arg_le_pi _).lt_of_ne h6)
              have h8 := congrArg (fun z : Q × ℂ => z.2.im) (hτsurj y hy h1)
              rw [him] at h8
              exact hy1.not_gt (h8 ▸ mul_pos (hpos _) h7)
            refine ⟨-π, le_rfl, by linarith, ?_⟩
            have h6 := hτper (φ y.1) (-π) 1
            rw [← h6, Int.cast_one, one_mul, show -π + 2 * π = π by ring, ← h5]
            exact hτsurj y hy h1
        refine ⟨compress (F (φ y.1, θ)), Or.inl ⟨_, h3, ?_, rfl⟩, ?_⟩
        · change 0 ≤ Θ (φ y.1, θ)
          by_contra! h5
          have h6 := hΘ4 (φ y.1, θ) h2
          have h7 := sin_neg_of_neg_of_neg_pi_lt h5 h6
          rw [← h4, ← hτF, him] at hz1
          exact hz1.not_gt (mul_neg_of_pos_of_neg (hpos _) h7)
        · rw [hΨ1, hτF, h4]
  have hcont : ContinuousOn Ψ (region F) := by
    intro y hy
    have hy1 : ‖y‖ ≤ 1 := by
      rcases hy with ⟨v, -, -, rfl⟩ | ⟨h1, h2⟩
      · exact (norm_compress_lt _).le
      · exact (hbd y h1 h2).le
    rcases hy1.lt_or_eq with h1 | h1
    · have h2 : ball (0 : Q × ℝ) 1 ∈ 𝓝 y := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)
      have h3 : ContinuousAt (fun y => τ (expand y)) y :=
        hτc.continuousAt.comp (continuousOn_expand.continuousAt h2)
      refine (h3.congr ?_).continuousWithinAt
      filter_upwards [h2] with z hz
      exact (ite_eq_left (mem_ball_zero_iff.1 hz)).symm
    · obtain ⟨h2, h3⟩ : ‖y.1‖ = 1 ∧ y.2 = 0 := hy.resolve_left fun ⟨v, _, _, h⟩ =>
        (h ▸ norm_compress_lt (F v)).ne h1
      -- the first coordinate has the direction of `y.1`
      have h4 : ∀ z ∈ region F, z.1 ≠ 0 → (Ψ z).1 = ‖(Ψ z).1‖ • (‖z.1‖⁻¹ • z.1) := by
        rintro z (⟨v, -, -, rfl⟩ | ⟨k1, k2⟩) hz0
        · rw [hΨ1]
          set w := F v
          have k3 : (compress w).1 = (1 + ‖w‖)⁻¹ • w.1 := rfl
          have k4 : (0 : ℝ) < (1 + ‖w‖)⁻¹ := by positivity
          have k5 : w.1 ≠ 0 := fun h => hz0 (by rw [k3, h, smul_zero])
          have k6 : ‖w.1‖ • ψ w.1 = ‖ψ w.1‖ • w.1 := by
            have := hray (ψ w.1)
            rw [hφψ] at this
            exact this.symm
          have k7 : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 k5
          have k8 : ‖(compress w).1‖⁻¹ • (compress w).1 = ‖w.1‖⁻¹ • w.1 := by
            rw [k3, norm_smul, Real.norm_of_nonneg k4.le, smul_smul]
            congr 1
            field_simp
          rw [k8, smul_comm]
          change ψ w.1 = ‖w.1‖⁻¹ • ‖ψ w.1‖ • w.1
          rw [← k6, smul_smul, inv_mul_cancel₀ k7, one_smul]
        · rw [hΨ2 z (hbd z k1 k2)]
          simp [k1]
      -- its norm converges to `1`
      have h5 : Tendsto (fun z => ‖(Ψ z).1‖) (𝓝[region F] y) (𝓝 1) := by
        rw [tendsto_order]
        constructor
        · intro r hr
          obtain ⟨j, hj⟩ : ∃ j, r < R j := (hR1.eventually (lt_mem_nhds hr)).exists
          have hN : (0 : ℝ) < 1 + max (j : ℝ) 4 := by
            linarith [le_max_right (j : ℝ) 4]
          have h6 : max (j : ℝ) 4 / (1 + max (j : ℝ) 4) < ‖y‖ := by
            rw [h1, div_lt_one hN]
            linarith
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (lt_mem_nhds h6))]
            with z hz hz6
          rcases hz with ⟨v, k1, k2, rfl⟩ | ⟨k1, k2⟩
          · rw [hΨ1]
            rw [norm_compress, div_lt_div_iff₀ hN (by positivity)] at hz6
            have k3 : max (j : ℝ) 4 < ‖F v‖ := by linarith
            have k4 : ‖(F v).2‖ < 4 := by
              rw [Real.norm_of_nonneg k2]
              exact (hΘ2 v k1).trans (pi_lt_d2.trans (by norm_num))
            have k5 : (j : ℝ) < ‖(F v).1‖ := by
              rw [Prod.norm_def] at k3
              rcases lt_max_iff.1 k3 with k6 | k6
              · exact (le_max_left _ _).trans_lt k6
              · linarith [le_max_right (j : ℝ) 4]
            refine hj.trans ?_
            change R j < ‖ψ (F v).1‖
            by_contra! k6
            have k7 := hφj _ j (hψ1 _) k6
            rw [hφψ] at k7
            exact k7.not_gt k5
          · rw [hΨ2 z (hbd z k1 k2), k1]
            exact hr
        · intro r hr
          filter_upwards [self_mem_nhdsWithin] with z hz
          have := mem_joinSphere.1 (hΨM z hz)
          linarith [norm_nonneg (Ψ z).2]
      have h6 : Tendsto (fun z => (Ψ z).1) (𝓝[region F] y) (𝓝 y.1) := by
        have h7 : Tendsto (fun z : Q × ℝ => ‖z.1‖⁻¹ • z.1) (𝓝[region F] y) (𝓝 (‖y.1‖⁻¹ • y.1)) := by
          have h8 : ContinuousAt (fun z : Q × ℝ => ‖z.1‖⁻¹ • z.1) y :=
            (continuous_fst.norm.continuousAt.inv₀ (by rw [h2]; exact one_ne_zero)).smul
              continuousAt_fst
          exact h8.mono_left nhdsWithin_le_nhds
        have h9 := h5.smul h7
        rw [h2, inv_one, one_smul, one_smul] at h9
        refine h9.congr' ?_
        have h10 : ∀ᶠ z : Q × ℝ in 𝓝 y, z.1 ≠ 0 :=
          continuousAt_fst.eventually_ne fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h10] with z hz hz0
        exact (h4 z hz hz0).symm
      have h7 : Tendsto (fun z => (Ψ z).2) (𝓝[region F] y) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h8 := (tendsto_const_nhds (x := (1 : ℝ))).sub h5
        rw [sub_self] at h8
        refine h8.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        have := mem_joinSphere.1 (hΨM z hz)
        linarith
      rw [ContinuousWithinAt, hΨ2 y h1]
      exact h6.prodMk_nhds h7
  exact ⟨e.trans (exists_homeomorph_of_bijOn hreg hcont hbij).choose⟩

end TopComb.PseudosphereArrangements
