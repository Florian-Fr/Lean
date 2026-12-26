module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.LengthSpaces.Midpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A criterion for CAT(0) spaces by a dense set

A complete metric space is CAT(0) if any two points `a`, `c` of a dense subset have approximate
midpoints that satisfy the inequality of Bruhat and Tits approximately, for each point of the
subset. The approximate midpoints depend on a parameter `t → 0`; how fast the inequality becomes
exact may depend on the third point.

* `medianBound a c b`: the median from `b` in the Euclidean triangle with the sides of `a`, `b`,
  `c`.
* `isCATZeroSpace_of_forall_exists`: one midpoint with the inequality for each pair of points.
* `isCATZeroSpace_of_dense`: the criterion.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces
open scoped Topology

namespace TopComb.TangentCones

variable {K : Type*} [MetricSpace K] {a b c m : K}

/-- The median from `b` in the Euclidean triangle that has the side lengths of `a`, `b`, `c`. -/
noncomputable def medianBound (a c b : K) : ℝ :=
  √((dist b a ^ 2 + dist b c ^ 2) / 2 - dist a c ^ 2 / 4)

theorem continuous_medianBound (a c : K) : Continuous (medianBound a c) := by
  unfold medianBound
  fun_prop

theorem medianBound_left (a c : K) : medianBound a c a = dist a c / 2 := by
  rw [medianBound, dist_self, ← sqrt_sq (by positivity : 0 ≤ dist a c / 2)]
  congr 1
  ring

theorem medianBound_right (a c : K) : medianBound a c c = dist a c / 2 := by
  rw [medianBound, dist_self, dist_comm c a, ← sqrt_sq (by positivity : 0 ≤ dist a c / 2)]
  congr 1
  ring

theorem medianBound_le {ε : ℝ} (h1 : dist b a ≤ dist a c / 2 + ε)
    (h2 : dist b c ≤ dist a c / 2 + ε) : medianBound a c b ≤ √(dist a c * ε + ε ^ 2) := by
  refine sqrt_le_sqrt ?_
  have h3 := pow_le_pow_left₀ dist_nonneg h1 2
  have h4 := pow_le_pow_left₀ dist_nonneg h2 2
  nlinarith

private theorem radicand_nonneg (a c b : K) :
    0 ≤ (dist b a ^ 2 + dist b c ^ 2) / 2 - dist a c ^ 2 / 4 := by
  have h1 := pow_le_pow_left₀ dist_nonneg (dist_triangle_left a c b) 2
  nlinarith [sq_nonneg (dist b a - dist b c)]

/-- A complete metric space is CAT(0) if any two points `a` and `c` have a midpoint `m` such that
the distance from `m` to every point `b` is at most the Euclidean median. -/
theorem isCATZeroSpace_of_forall_exists [CompleteSpace K]
    (h : ∀ a c : K, ∃ m, ∀ b, dist b m ≤ medianBound a c b) : IsCATZeroSpace K := by
  have hg : IsGeodesicSpace K := isGeodesicSpace_of_exists_midpoint fun a c => by
    obtain ⟨m, hm⟩ := h a c
    refine ⟨m, ?_, ?_⟩
    · simpa [medianBound_left] using hm a
    · simpa [medianBound_right, dist_comm] using hm c
  refine { hg with dist_sq_le_of_dist_eq_half := fun {x y m} hx hy z => ?_ }
  obtain ⟨m', hm'⟩ := h x y
  have h1 : medianBound x y m ≤ 0 := by
    have := medianBound_le (a := x) (c := y) (b := m) (ε := 0) (by rw [dist_comm, hx, add_zero])
      (by rw [hy, add_zero])
    simpa using this
  have h2 : m = m' := dist_le_zero.1 ((hm' m).trans h1)
  have h3 := pow_le_pow_left₀ dist_nonneg (hm' z) 2
  rw [medianBound, sq_sqrt (radicand_nonneg _ _ _), ← h2] at h3
  exact h3

variable {D : Set K}

private theorem exists_midpoint_of_approx [CompleteSpace K] (hD : Dense D) (ha : a ∈ D) (hc : c ∈ D)
    {m : ℝ → K} (hm : ∀ b ∈ D, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist b (m t) ≤ medianBound a c b + ε) :
    ∃ m, ∀ b, dist b m ≤ medianBound a c b := by
  have hm' : ∀ b, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), dist b (m t) ≤ medianBound a c b + ε := by
    intro b ε hε
    have h1 : ∀ᶠ b' in 𝓝 b, dist b b' < ε / 3 ∧ medianBound a c b' < medianBound a c b + ε / 3 :=
      ((continuous_const.dist continuous_id).tendsto b |>.eventually_lt_const
        (by simpa using by positivity)).and
        ((continuous_medianBound a c).tendsto b |>.eventually_lt_const (by linarith))
    obtain ⟨b', hb', hb1, hb2⟩ := hD.inter_nhds_nonempty h1
    filter_upwards [hm b' hb' (ε / 3) (by positivity)] with t ht
    linarith [dist_triangle b b' (m t)]
  have hc : Cauchy (map m (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), √(dist a c * δ + δ ^ 2) < ε / 4 := by
      have : Tendsto (fun δ : ℝ => √(dist a c * δ + δ ^ 2)) (𝓝 0) (𝓝 (√(dist a c * 0 + 0 ^ 2))) :=
        Continuous.tendsto (by fun_prop) 0
      exact (this.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using by positivity)
    obtain ⟨δ, h2, hδ⟩ := (h1.and self_mem_nhdsWithin).exists
    obtain ⟨s, h3, h4⟩ := ((hm a ha δ hδ).and (hm c hc δ hδ)).exists
    rw [medianBound_left] at h3
    rw [medianBound_right] at h4
    have h5 : medianBound a c (m s) < ε / 4 :=
      (medianBound_le (by rwa [dist_comm]) (by rwa [dist_comm])).trans_lt h2
    refine ⟨ball (m s) (ε / 2), ?_, fun x hx y hy => ?_⟩
    · refine mem_map.2 ?_
      filter_upwards [hm' (m s) (ε / 4) (by positivity)] with t ht
      rw [mem_preimage, mem_ball']
      linarith
    · linarith [dist_triangle_right x y (m s), mem_ball.1 hx, mem_ball.1 hy]
  obtain ⟨m₀, hm₀⟩ := CompleteSpace.complete hc
  refine ⟨m₀, fun b => le_of_forall_pos_le_add fun ε hε => ?_⟩
  exact le_of_tendsto ((continuous_const.dist continuous_id).tendsto m₀ |>.comp hm₀) (hm' b ε hε)

/-- **A criterion for CAT(0) by a dense set.** Let `D` be a dense subset of a complete metric space.
If for any two points `a` and `c` of `D` there are points `m t` such that for each `b` in `D` the
distance from `b` to `m t` is in the limit `t → 0` at most the Euclidean median, then the space is
CAT(0). -/
theorem isCATZeroSpace_of_dense [CompleteSpace K] (hD : Dense D)
    (h : ∀ a ∈ D, ∀ c ∈ D, ∃ m : ℝ → K, ∀ b ∈ D, ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      dist b (m t) ≤ medianBound a c b + ε) : IsCATZeroSpace K := by
  have h' : ∀ a ∈ D, ∀ c ∈ D, ∃ m, ∀ b, dist b m ≤ medianBound a c b := fun a ha c hc =>
    let ⟨_, hm⟩ := h a ha c hc
    exists_midpoint_of_approx hD ha hc hm
  refine isCATZeroSpace_of_forall_exists fun a c => ?_
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.1 (hD a)
  obtain ⟨v, hv, hvc⟩ := mem_closure_iff_seq_limit.1 (hD c)
  choose m hm using fun n => h' (u n) (hu n) (v n) (hv n)
  have huv : Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 (dist a c)) := hua.dist hvc
  have hle (n k : ℕ) : dist (m k) (m n) ≤ √(((dist (u k) (v k) / 2 + dist (u k) (u n)) ^ 2 +
      (dist (u k) (v k) / 2 + dist (v k) (v n)) ^ 2) / 2 - dist (u n) (v n) ^ 2 / 4) := by
    refine (hm n (m k)).trans (sqrt_le_sqrt ?_)
    have h1 := hm k (u k)
    have h2 := hm k (v k)
    rw [medianBound_left] at h1
    rw [medianBound_right] at h2
    have h3 : dist (m k) (u n) ≤ dist (u k) (v k) / 2 + dist (u k) (u n) := by
      linarith [dist_triangle_left (m k) (u n) (u k)]
    have h4 : dist (m k) (v n) ≤ dist (u k) (v k) / 2 + dist (v k) (v n) := by
      linarith [dist_triangle_left (m k) (v n) (v k)]
    gcongr
  have hmc : CauchySeq m := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 ?_
    have t1 : Tendsto (fun q : ℕ × ℕ => q.1) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have t2 : Tendsto (fun q : ℕ × ℕ => q.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have h1 : Tendsto (fun q : ℕ × ℕ => dist (u q.1) (u q.2)) atTop (𝓝 0) := by
      simpa using (hua.comp t1).dist (hua.comp t2)
    have h2 : Tendsto (fun q : ℕ × ℕ => dist (v q.1) (v q.2)) atTop (𝓝 0) := by
      simpa using (hvc.comp t1).dist (hvc.comp t2)
    have h3 := ((((((huv.comp t1).div_const 2).add h1).pow 2).add
      ((((huv.comp t1).div_const 2).add h2).pow 2)).div_const 2).sub
      (((huv.comp t2).pow 2).div_const 4) |>.sqrt
    refine squeeze_zero (fun _ => dist_nonneg) (fun q => hle q.2 q.1) (h3.trans_eq ?_)
    congr 1
    rw [sqrt_eq_zero']
    nlinarith
  obtain ⟨m₀, hm₀⟩ := cauchySeq_tendsto_of_complete hmc
  refine ⟨m₀, fun b => le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hm₀) ?_
    (Eventually.of_forall fun n => hm n b)⟩
  exact ((((tendsto_const_nhds.dist hua).pow 2).add ((tendsto_const_nhds.dist hvc).pow 2)).div_const
    2).sub ((huv.pow 2).div_const 4) |>.sqrt

end TopComb.TangentCones
