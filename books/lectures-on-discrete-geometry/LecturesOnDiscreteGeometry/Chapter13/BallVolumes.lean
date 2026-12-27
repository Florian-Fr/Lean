module

public import TopComb.ConvexVolume.BallAsymptotics
public import TopComb.ConvexVolume.LargeInradius
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Zorn

/-!
# Chapter 13: The volume of the ball, the cube, and dense sets

J. Matoušek, *Lectures on Discrete Geometry*, Section 13.1, pp. 311–314.

`FinslerVolume.euclideanBallVolume n` is the volume of the unit ball of `ℝ^n`, and
`unitVolumeRadius n` is the radius of the ball of volume one in `ℝ^n`.
-/

public section

open MeasureTheory Metric Module Set Filter Topology Real TopComb TopComb.FinslerVolume

namespace LecturesOnDiscreteGeometry

variable {n : ℕ}

/-! ### Volumes -/

/-- **The volume of the unit ball** (pp. 311–312). It is equal to `π^(n/2) / Γ(n/2 + 1)`, and also
to `π^⌊n/2⌋` divided by the product of the numbers `n/2 - i` with `0 ≤ i < ⌈n/2⌉`. -/
theorem page_312_ball_volume (n : ℕ) :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
        π ^ ((n : ℝ) / 2) / Gamma (n / 2 + 1) ∧
      volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =
        π ^ (n / 2) / ∏ i ∈ Finset.range ((n + 1) / 2), ((n : ℝ) / 2 - i) := by
  refine ⟨?_, euclideanBallVolume_eq_prod n⟩
  have h := euclideanBallVolume_eq n
  rwa [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul pi_pos.le,
    show 1 / 2 * (n : ℝ) = n / 2 by ring] at h

private theorem abs_coord_le (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

private theorem half_dist {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx : x ∈ closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2) r) (i : Fin n) : |x i - 1 / 2| ≤ r := by
  rw [mem_closedBall_iff_norm] at hx
  simpa using (abs_coord_le _ i).trans hx

private theorem ball_subset_cube_iff (hn : 1 ≤ n) (r : ℝ) :
    closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2) r ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ↔ r ≤ 1 / 2 := by
  constructor
  · intro h
    rcases le_or_gt r 0 with hr | hr
    · linarith
    have h1 := h (a := WithLp.toLp 2 (fun _ ↦ 1 / 2) + EuclideanSpace.single ⟨0, hn⟩ r) (by
      simp [abs_of_pos hr]) ⟨0, hn⟩
    have h2 := h1.2
    simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at h2
    linarith
  · intro hr x hx i
    have h := abs_le.1 ((half_dist hx i).trans hr)
    constructor <;> linarith [h.1, h.2]

/-- **The ball in the unit cube** (p. 312). The ball of radius `1/2` around the centre of the unit
cube `[0, 1]^n` is contained in the cube, the volume of the cube is `1`, and that of the ball is
`α / 2^n`, where `α` is the volume of the unit ball. -/
theorem page_312_ball_in_cube (n : ℕ) :
    closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2) (1 / 2) ⊆
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ∧
      volume.real {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 1 ∧
      volume.real (closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2 : EuclideanSpace ℝ (Fin n)) (1 / 2)) =
        euclideanBallVolume n / 2 ^ n := by
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun _ _ i ↦ i.elim0
    · exact (ball_subset_cube_iff hn _).2 le_rfl
  · have h : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
        (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹' univ.pi fun _ ↦ Icc 0 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rw [h, measureReal_def, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp
  · rw [Measure.addHaar_real_closedBall' volume _ (by norm_num), euclideanBallVolume,
      finrank_euclideanSpace_fin]
    rw [one_div, inv_pow]
    ring

private theorem volume_eleven : euclideanBallVolume 11 = 64 * π ^ 5 / 10395 := by
  rw [show 11 = 1 + 2 + 2 + 2 + 2 + 2 by norm_num]
  simp only [euclideanBallVolume_add_two, euclideanBallVolume_one]
  push_cast
  ring

private theorem volume_twenty : euclideanBallVolume 20 = π ^ 10 / 3628800 := by
  rw [show 20 = 0 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 by norm_num]
  simp only [euclideanBallVolume_add_two, euclideanBallVolume_zero]
  push_cast
  ring

/-- **Numerical values** (p. 312). The ball inscribed in the unit cube has volume about `0.52` for
`n = 3` and less than `10⁻³` for `n = 11`. For `n = 20` the ratio of the volumes of the cube `[-1,
1]^n` and of the unit ball, which is the expected number of random points of the cube until one of
them lies in the ball, is about `40` million. -/
theorem page_312_values :
    euclideanBallVolume 3 / 2 ^ 3 ∈ Ioo (0.52 : ℝ) 0.53 ∧
      euclideanBallVolume 11 / 2 ^ 11 < 1 / 1000 ∧
      2 ^ 20 / euclideanBallVolume 20 ∈ Ioo (40000000 : ℝ) 41000000 := by
  have h1 := pi_gt_d4
  have h2 := pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · rw [euclideanBallVolume_three]
    constructor <;> linarith
  · rw [volume_eleven]
    have h3 : π ^ 5 < 3.1416 ^ 5 := pow_lt_pow_left₀ h2 pi_pos.le (by norm_num)
    norm_num at h3 ⊢
    linarith
  · have h3 : π ^ 10 < 3.1416 ^ 10 := pow_lt_pow_left₀ h2 pi_pos.le (by norm_num)
    have h4 : 3.1415 ^ 10 < π ^ 10 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have h5 : 0 < π ^ 10 := by positivity
    rw [volume_twenty, div_div_eq_mul_div]
    norm_num at h3 h4 ⊢
    rw [lt_div_iff₀ h5, div_lt_iff₀ h5]
    constructor <;> linarith

/-- **The order of the volume** (p. 312). The volume of the ball inscribed in the unit cube is at
most `(π e / (2 n))^(n/2)` for all `n`, and it is asymptotically equal to this number divided by
`√(π n)`. -/
theorem page_312_asymptotics :
    (∀ n : ℕ, euclideanBallVolume n / 2 ^ n ≤ (π * exp 1 / (2 * n)) ^ ((n : ℝ) / 2)) ∧
      Tendsto (fun n : ℕ ↦ euclideanBallVolume n / 2 ^ n /
        ((π * exp 1 / (2 * n)) ^ ((n : ℝ) / 2) / √(π * n))) atTop (𝓝 1) := by
  have h (n : ℕ) : (2 * π * exp 1 / n) ^ ((n : ℝ) / 2) =
      2 ^ n * (π * exp 1 / (2 * n)) ^ ((n : ℝ) / 2) := by
    have h1 : ((4 : ℝ)) ^ ((n : ℝ) / 2) = 2 ^ n := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul two_pos.le,
        show 2 * ((n : ℝ) / 2) = n by ring, rpow_natCast]
    rw [← h1, ← mul_rpow (by norm_num) (by positivity)]
    congr 1
    field_simp
    norm_num
  constructor
  · intro n
    rw [div_le_iff₀ (by positivity), mul_comm, ← h]
    exact euclideanBallVolume_le_rpow n
  · refine tendsto_euclideanBallVolume_mul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← inv_div (2 * π * exp 1), inv_rpow (by positivity), h]
    field_simp

/-- **The ball of volume one** (p. 312). A ball in `ℝ^n`, `n ≥ 1`, of radius `r ≥ 0` has the volume
of the unit cube if and only if `r = unitVolumeRadius n`. For large `n` this radius is about `√(n /
(2 π e))`, that is `0.24 √n`. -/
theorem page_312_unit_volume_ball :
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, 0 ≤ r →
      (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) = 1 ↔ r = unitVolumeRadius n)) ∧
      Tendsto (fun n : ℕ ↦ unitVolumeRadius n / √n) atTop (𝓝 (1 / √(2 * π * exp 1))) ∧
      1 / √(2 * π * exp 1) ∈ Ioo (0.241 : ℝ) 0.242 := by
  refine ⟨fun n hn r hr ↦ ?_, tendsto_unitVolumeRadius_div_sqrt, ?_⟩
  · have h := volume_real_closedBall_eq_one_iff (V := EuclideanSpace ℝ (Fin n)) (by simpa) 0 hr
    rwa [finrank_euclideanSpace_fin] at h
  · have h1 := pi_gt_d4
    have h2 := pi_lt_d4
    have h3 := exp_one_gt_d9
    have h4 := exp_one_lt_d9
    have h5 : (17.078 : ℝ) < 2 * π * exp 1 := by nlinarith
    have h6 : 2 * π * exp 1 < 17.081 := by nlinarith
    have h7 : 0 < √(2 * π * exp 1) := by positivity
    constructor
    · rw [lt_div_iff₀ h7, ← lt_div_iff₀' (by norm_num), sqrt_lt' (by norm_num)]
      norm_num at h6 ⊢
      linarith
    · rw [div_lt_iff₀ h7, ← div_lt_iff₀' (by norm_num)]
      refine lt_sqrt_of_sq_lt ?_
      norm_num at h5 ⊢
      linarith

/-- **Balls that enclose a ball** (p. 313). Let `n ≥ 1`, and let balls of radius `1/2` be placed
around the vertices of the unit cube. The ball around the centre of the cube with the radius `(√n -
1) / 2` touches all of them: the closed balls meet, and the open balls do not. It is contained in
the cube if and only if `n ≤ 4`. -/
theorem page_313_enclosed_ball (hn : 1 ≤ n) :
    (∀ v : EuclideanSpace ℝ (Fin n), (∀ i, v i = 0 ∨ v i = 1) →
      ¬ Disjoint (closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2) ((√n - 1) / 2)) (closedBall v (1 / 2)) ∧
      Disjoint (ball (WithLp.toLp 2 fun _ ↦ 1 / 2) ((√n - 1) / 2)) (ball v (1 / 2))) ∧
    (closedBall (WithLp.toLp 2 fun _ ↦ 1 / 2) ((√n - 1) / 2) ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Icc (0 : ℝ) 1} ↔ n ≤ 4) := by
  have h1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 (by exact_mod_cast hn)
  constructor
  · intro v hv
    have hd : dist (WithLp.toLp 2 fun _ ↦ 1 / 2 : EuclideanSpace ℝ (Fin n)) v = √n / 2 := by
      rw [EuclideanSpace.dist_eq, show √(n : ℝ) / 2 = √(n / 4) by
        rw [sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]]
      congr 1
      have h2 (i : Fin n) : dist (1 / 2 : ℝ) (v i) ^ 2 = 1 / 4 := by
        rw [dist_eq, sq_abs]
        rcases hv i with h | h <;> rw [h] <;> norm_num
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    constructor
    · rw [disjoint_closedBall_closedBall_iff (by linarith) (by norm_num), hd]
      linarith
    · refine ball_disjoint_ball ?_
      rw [hd]
      linarith
  · rw [ball_subset_cube_iff hn, show (√(n : ℝ) - 1) / 2 ≤ 1 / 2 ↔ √(n : ℝ) ≤ 2 by
      constructor <;> intro h <;> linarith, sqrt_le_left two_pos.le]
    norm_num

/-- **Central sections of the ball of volume one** (p. 313). All sections of the ball of volume one
in `ℝ^(n+1)` by hyperplanes through its centre have the same `n`-dimensional volume `s n`, and `s n`
tends to `√e`. -/
theorem page_313_ball_sections :
    ∃ s : ℕ → ℝ, (∀ n, ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))), finrank ℝ L = n →
      ∀ r : ℝ, 0 ≤ r → volume.real (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) r) = 1 →
        volume.real {x : L | (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall 0 r} = s n) ∧
      Tendsto s atTop (𝓝 √(exp 1)) := by
  refine ⟨_, fun n L hL r hr h ↦ ?_, tendsto_volume_section_unitVolumeBall⟩
  rw [volume_real_section_closedBall L hr, hL,
    (page_312_unit_volume_ball.1 (n + 1) (by omega) r hr).1 h]

/-! ### Dense and separated sets -/

/-- **Nets in a metric space** (pp. 313–314). A set `N` is `η`-separated if any two of its points
have distance greater than `η`, and an `η`-net is a set that is maximal by inclusion with this
property. Every `η`-net, `η ≥ 0`, is `η`-dense: every point of the space is at distance at most `η`
from some point of the net. Every `η`-separated set is contained in an `η`-net. -/
theorem page_314_nets {X : Type*} [MetricSpace X] {η : ℝ} (hη : 0 ≤ η) :
    (∀ N : Set X, Maximal (fun N : Set X ↦ N.Pairwise (η < dist · ·)) N →
      ∀ x, ∃ y ∈ N, dist x y ≤ η) ∧
    ∀ M : Set X, M.Pairwise (η < dist · ·) →
      ∃ N, M ⊆ N ∧ Maximal (fun N : Set X ↦ N.Pairwise (η < dist · ·)) N := by
  constructor
  · intro N hN x
    by_contra! h
    have h2 : x ∈ N := by
      refine hN.2 (y := insert x N) ?_ (subset_insert _ _) (mem_insert _ _)
      exact hN.1.insert fun y hy _ ↦ ⟨h y hy, by rw [dist_comm]; exact h y hy⟩
    exact absurd (h x h2) (by simpa using hη)
  · intro M hM
    exact zorn_subset_nonempty {N : Set X | N.Pairwise (η < dist · ·)}
      (fun c hc hchain _ ↦ ⟨⋃₀ c, (pairwise_sUnion hchain.directedOn).2 fun N hN ↦ hc hN,
        fun N ↦ subset_sUnion_of_mem⟩) M hM

/-- **The vectors of the standard basis** (p. 313). The set of the `2 n` vectors `e_i` and `-e_i` is
`√2`-dense in the unit sphere of `ℝ^n`: every point of the sphere is at distance at most
`√(2 - 2 / √n)` from one of them. -/
theorem page_313_basis_dense {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere 0 1) :
    ∃ v : EuclideanSpace ℝ (Fin n), (∃ i, v = EuclideanSpace.single i 1 ∨
      v = -EuclideanSpace.single i 1) ∧ dist x v ≤ √(2 - 2 / √n) ∧ dist x v ≤ √2 := by
  obtain ⟨v, hv, h⟩ := exists_orthonormalBasis_dist_le (EuclideanSpace.basisFun (Fin n) ℝ)
    (mem_sphere_zero_iff_norm.1 hx)
  rw [Fintype.card_fin] at h
  refine ⟨v, ?_, h, h.trans (sqrt_le_sqrt (sub_le_self _ (by positivity)))⟩
  rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨i, Or.inl (by simp)⟩
  · exact ⟨i, Or.inr (by simp)⟩

end LecturesOnDiscreteGeometry
