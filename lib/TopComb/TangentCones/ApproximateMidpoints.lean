module

public import TopComb.TangentCones.MidpointComparison
public import TopComb.LengthSpaces.Midpoints
public import TopComb.LengthSpaces.UpperBounds
public import TopComb.NormalBalls.Geodesics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature bounds in terms of approximate midpoints

A length space need not contain shortest paths, but any two points of it have approximate midpoints.
The condition `IsCATOnApprox κ U` compares the distances of approximate midpoints from a third point
with the median of the comparison triangle.

* `IsApproxMidpoint ε a c d`: the point `d` is an `ε`-midpoint of `a` and `c`.
* `IsCATOnApprox κ U`: for `a`, `b`, `c` in `U` the `ε`-midpoints `d` of `a` and `c` satisfy
  `dist b d ≤ m + o(1)` as `ε → 0`, where `m` is the median of the comparison triangle.
  `isCATOnApprox_iff_exists_tendsto` states this with a function `f` of `ε` that tends to `0`.
* `CurvatureLE.exists_isCATOnApprox`: a space of curvature at most `κ` is covered by open sets with
  this property.
* `curvatureLE_iff_exists_isCATOnApprox`: **in a locally complete length space the converse is
  true.**

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Definition 9.1.2 and
Proposition 9.1.3.
-/

@[expose] public section

open Real Set Filter Metric TauCeti TopComb.LengthSpaces TopComb.NormalBalls
open scoped Topology

namespace TopComb.TangentCones

/-! ### Definitions -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] {κ ε δ : ℝ} {U V : Set X} {a b c d : X}

/-- The point `d` is an **`ε`-midpoint** of `a` and `c` (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Lemma 2.4.10). -/
structure IsApproxMidpoint (ε : ℝ) (a c d : X) : Prop where
  left : |2 * dist a d - dist a c| ≤ ε
  right : |2 * dist d c - dist a c| ≤ ε

theorem IsApproxMidpoint.mono (h : IsApproxMidpoint ε a c d) (hδ : ε ≤ δ) :
    IsApproxMidpoint δ a c d := ⟨h.left.trans hδ, h.right.trans hδ⟩

theorem IsApproxMidpoint.of_le (h1 : dist a d ≤ dist a c / 2 + ε / 2)
    (h2 : dist d c ≤ dist a c / 2 + ε / 2) : IsApproxMidpoint ε a c d := by
  have := dist_triangle a d c
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem isApproxMidpoint_zero_iff :
    IsApproxMidpoint 0 a c d ↔ dist a d = dist a c / 2 ∧ dist d c = dist a c / 2 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1 := abs_nonpos_iff.1 h1
    have h2 := abs_nonpos_iff.1 h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact .of_le (by linarith) (by linarith)

/-- **Curvature at most `κ` on `U` in terms of approximate midpoints** (D. Burago, Y. Burago, S.
Ivanov, *A Course in Metric Geometry*, 2001, Definition 9.1.2): for `a`, `b`, `c` in `U` such that
the triangle has perimeter less than `2π / √κ`, and for `η > 0`, all `ε`-midpoints `d` of `a` and
`c` with small `ε` are at most by `η` farther from `b` than the midpoint in the triangle with the
same sides in the plane of curvature `κ`. -/
def IsCATOnApprox (κ : ℝ) (U : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, √κ * (dist a c + dist c b + dist b a) < 2 * π → ∀ η > 0, ∃ ε > 0,
    ∀ d, IsApproxMidpoint ε a c d →
      dist b d ≤ cevianDist κ (dist b a) (dist b c) (dist a c / 2) (dist a c / 2) + η

theorem IsCATOnApprox.mono (h : IsCATOnApprox κ U) (hV : V ⊆ U) : IsCATOnApprox κ V :=
  fun a ha b hb c hc => h a (hV ha) b (hV hb) c (hV hc)

/-- **The condition with an error term `f ε`**, where `f` depends on the three points and tends to
`0` as `ε → 0`. -/
theorem isCATOnApprox_iff_exists_tendsto : IsCATOnApprox κ U ↔ ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
    √κ * (dist a c + dist c b + dist b a) < 2 * π → ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε > 0, ∀ d, IsApproxMidpoint ε a c d →
        dist b d ≤ cevianDist κ (dist b a) (dist b c) (dist a c / 2) (dist a c / 2) + f ε := by
  constructor
  · intro h a ha b hb c hc hp
    set m := cevianDist κ (dist b a) (dist b c) (dist a c / 2) (dist a c / 2)
    let S (ε : ℝ) : Set ℝ := insert 0 ((fun d => dist b d - m) '' {d | IsApproxMidpoint ε a c d})
    have hS (ε : ℝ) : BddAbove (S ε) := by
      refine ⟨max 0 (dist b a + (dist a c + ε) / 2), ?_⟩
      rintro _ (rfl | ⟨d, hd, rfl⟩)
      · exact le_max_left _ _
      · refine le_trans ?_ (le_max_right _ _)
        have h1 := (abs_le.1 hd.left).2
        have h2 : 0 ≤ m := cevianDist_nonneg _ _ _ _ _
        change dist b d - m ≤ _
        linarith [dist_triangle b a d]
    refine ⟨fun ε => sSup (S ε), ?_, fun ε _ d hd => ?_⟩
    · refine tendsto_order.2 ⟨fun u hu => .of_forall fun ε =>
        hu.trans_le (le_csSup (hS ε) (mem_insert _ _)), fun u hu => ?_⟩
      obtain ⟨ε₀, h0, h1⟩ := h a ha b hb c hc hp (u / 2) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT h0] with ε hε
      refine lt_of_le_of_lt (csSup_le ⟨0, mem_insert _ _⟩ ?_) (half_lt_self hu)
      rintro _ (rfl | ⟨d, hd, rfl⟩)
      · positivity
      · have := h1 d (hd.mono hε.2.le)
        change dist b d - m ≤ _
        linarith
    · have := le_csSup (hS ε) (mem_insert_of_mem 0 (mem_image_of_mem (fun d => dist b d - m) hd))
      change dist b d - m ≤ _ at this
      linarith
  · intro h a ha b hb c hc hp η hη
    obtain ⟨f, h1, h2⟩ := h a ha b hb c hc hp
    obtain ⟨ε, h3, h4⟩ := ((h1.eventually_lt_const hη).and self_mem_nhdsWithin).exists
    exact ⟨ε, h4, fun d hd => (h2 ε h4 d hd).trans (by linarith)⟩

end Definitions

/-! ### Spaces of curvature at most `κ` -/

section Metric

variable {X : Type*} [MetricSpace X] {κ : ℝ} {U V : Set X} {p : X}

/-- The comparison for shortest paths implies the comparison for approximate midpoints, on a smaller
set. -/
theorem _root_.TopComb.LengthSpaces.IsCATOn.isCATOnApprox {r : ℝ} (hr : 0 < r)
    (h : IsCATOn κ (ball p (3 * r))) : IsCATOnApprox κ (ball p r) := by
  intro a ha b hb c hc hp η hη
  have hsub : ball p r ⊆ ball p (3 * r) := ball_subset_ball (by linarith)
  have hd : √κ * dist a c < π := (isModelTriangle_dist hp).lt₂
  obtain ⟨γ, hγ⟩ := h.exists_isGeodesicSegment (hsub ha) (hsub hc) hd
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_isShortestOn hγ
  have h0 : 0 ≤ dist a c := dist_nonneg
  have hI : dist a c / 2 ∈ Icc 0 (dist a c) := ⟨by linarith, by linarith⟩
  have m1 : dist a (σ (dist a c / 2)) = dist a c / 2 := by
    have := h1 0 ⟨le_rfl, h0⟩ _ hI
    rwa [h2, zero_sub, abs_neg, abs_of_nonneg hI.1] at this
  have m2 : dist (σ (dist a c / 2)) c = dist a c / 2 := by
    have := h1 _ hI _ ⟨h0, le_rfl⟩
    rwa [h3, abs_sub_comm, abs_of_nonneg (by linarith), sub_half] at this
  set m := σ (dist a c / 2)
  have hm : dist a m + dist m c = dist a c := by rw [m1, m2]; ring
  have key := h.dist_le (hsub ha) (hsub hc) (hsub hb) hm hp
  rw [m1, m2] at key
  suffices H : ∃ ε > 0, ∀ d, IsApproxMidpoint ε a c d → dist d m < η by
    obtain ⟨ε, hε, h4⟩ := H
    exact ⟨ε, hε, fun d hd => by linarith [h4 d hd, dist_triangle_right b d m]⟩
  by_contra! H
  have : Nonempty X := ⟨p⟩
  choose! d hdε hd' using H
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu0 (n : ℕ) : 0 < u n := by positivity
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h5 (n : ℕ) := hdε (u n) (hu0 n)
  have key2 {f : ℕ → ℝ} (hf : ∀ n, |2 * f n - dist a c| ≤ u n) :
      Tendsto f atTop (𝓝 (dist a c / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hu
    have := hf n
    rw [Real.dist_eq]
    rw [abs_le] at this ⊢
    constructor <;> linarith [hu0 n]
  have t1 := key2 fun n => (h5 n).left
  have t2 := key2 fun n => (h5 n).right
  have hac : dist a c < 2 * r := by
    linarith [dist_triangle_right a c p, mem_ball.1 ha, mem_ball.1 hc]
  have hU : ∀ᶠ n in atTop, d (u n) ∈ ball p (3 * r) := by
    filter_upwards [t1.eventually_lt_const (by linarith : dist a c / 2 < r)] with n hn
    rw [mem_ball]
    have h6 := dist_triangle_left (d (u n)) p a
    linarith [mem_ball.1 ha]
  have h7 := h.tendsto_of_tendsto_dist (hsub ha) (hsub hc) hd hm hU
    (by simpa only [m1, dist_comm] using t1) (by rw [m2]; exact t2)
  obtain ⟨n, hn⟩ := ((tendsto_iff_dist_tendsto_zero.1 h7).eventually_lt_const hη).exists
  exact (hd' (u n) (hu0 n)).not_gt hn

/-- **A space of curvature at most `κ` is covered by open sets with the comparison for approximate
midpoints.** -/
theorem _root_.TopComb.LengthSpaces.CurvatureLE.exists_isCATOnApprox [CurvatureLE κ X] (p : X) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ IsCATOnApprox κ U := by
  obtain ⟨U, hU, h⟩ := CurvatureLE.exists_isCATOn (κ := κ) p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  exact ⟨ball p (r / 3), isOpen_ball, mem_ball_self (by positivity),
    IsCATOn.isCATOnApprox (by positivity) (h.mono (by rwa [mul_div_cancel₀ _ three_ne_zero]))⟩

/-! ### The converse -/

private theorem median_tendsto {h : ℝ} {f g : ℕ → ℝ} (hπ : √κ * h < π / 2) (h0 : 0 ≤ h)
    (hT : ∀ n, IsModelTriangle κ (f n) (h + h) (g n)) (hf : Tendsto f atTop (𝓝 h))
    (hg : Tendsto g atTop (𝓝 h)) :
    Tendsto (fun n => cevianDist κ (f n) (g n) h h) atTop (𝓝 0) := by
  refine tendsto_zero_of_tendsto_hav (fun _ => cevianDist_nonneg _ _ _ _ _)
    (.of_forall fun _ => sqrt_mul_cevianDist_le _ _ _ _ _) ?_
  have hcs := cs_pos h0 hπ
  have h1 : Tendsto (fun n => ((hav κ (f n) + hav κ (g n)) / 2 - hav κ h) / curvatureCosine κ h)
      atTop (𝓝 (((hav κ h + hav κ h) / 2 - hav κ h) / curvatureCosine κ h)) :=
    (((((continuous_hav κ).tendsto h).comp hf).add
      (((continuous_hav κ).tendsto h).comp hg)).div_const 2 |>.sub_const _).div_const _
  rw [add_self_div_two, sub_self, zero_div] at h1
  refine h1.congr fun n => ?_
  rw [← cs_mul_hav_cevianDist (hT n) h0, mul_div_cancel_left₀ _ hcs.ne']

/-- Two points near `p` have a midpoint, if the comparison for approximate midpoints holds on a
complete ball about `p`. -/
private theorem exists_midpoint_of_isCATOnApprox [IsLengthSpace X] {R : ℝ} (hR : 0 < R)
    (hRκ : √κ * R < π / 4) (hc : IsComplete (closedBall p (3 * R)))
    (h : IsCATOnApprox κ (closedBall p (3 * R))) {x y : X} (hx : x ∈ closedBall p R)
    (hy : y ∈ closedBall p R) : ∃ m, dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 := by
  have hsub : closedBall p R ⊆ closedBall p (3 * R) := closedBall_subset_closedBall (by linarith)
  have hd : dist x y ≤ 2 * R := by
    linarith [dist_triangle_right x y p, mem_closedBall.1 hx, mem_closedBall.1 hy]
  let u : ℕ → ℝ := fun n => R * (1 / ((n : ℝ) + 1))
  have hu0 (n : ℕ) : 0 < u n := by positivity
  have huR (n : ℕ) : u n ≤ R := mul_le_of_le_one_right hR.le
    (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity))
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  choose m hm1 hm2 using fun n => exists_approx_midpoint x y (half_pos (hu0 n))
  have hm (n : ℕ) : IsApproxMidpoint (u n) x y (m n) := .of_le (hm1 n).le (hm2 n).le
  have hmem (n : ℕ) : m n ∈ closedBall p (3 * R) := by
    rw [mem_closedBall]
    linarith [dist_triangle_left (m n) p x, mem_closedBall.1 hx, hm1 n, huR n]
  have hper (n : ℕ) : √κ * (dist x y + dist y (m n) + dist (m n) x) < 2 * π := by
    have h1 : dist x y + dist y (m n) + dist (m n) x ≤ 5 * R := by
      rw [dist_comm y, dist_comm _ x]
      linarith [hm1 n, hm2 n, huR n]
    have := mul_le_mul_of_nonneg_left h1 (sqrt_nonneg κ)
    linarith [pi_pos]
  have hsq {f : ℕ → ℝ} (hf : ∀ n, |2 * f n - dist x y| ≤ u n) :
      Tendsto f atTop (𝓝 (dist x y / 2)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hu
    have := hf n
    rw [Real.dist_eq]
    rw [abs_le] at this ⊢
    constructor <;> linarith [hu0 n]
  have t1 := hsq fun n => (hm n).left
  have t2 := hsq fun n => (hm n).right
  have hmed : Tendsto (fun n => cevianDist κ (dist (m n) x) (dist (m n) y) (dist x y / 2)
      (dist x y / 2)) atTop (𝓝 0) := by
    refine median_tendsto ?_ (by positivity) (fun n => ?_) (by simpa only [dist_comm] using t1) t2
    · have := mul_le_mul_of_nonneg_left (by linarith : dist x y / 2 ≤ R) (sqrt_nonneg κ)
      linarith [pi_pos]
    · rw [add_halves]; exact isModelTriangle_dist (hper n)
  have hC : CauchySeq m := by
    refine Metric.cauchySeq_iff'.2 fun η hη => ?_
    obtain ⟨k, hk⟩ := (hmed.eventually_lt_const (by positivity : 0 < η / 4)).exists
    obtain ⟨ε, hε, h1⟩ := h x (hsub hx) (m k) (hmem k) y (hsub hy) (hper k) (η / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually_lt_const hε)
    have h2 {n : ℕ} (hn : N ≤ n) : dist (m k) (m n) < η / 2 := by
      linarith [h1 _ ((hm n).mono (hN n hn).le)]
    exact ⟨N, fun n hn => by
      linarith [dist_triangle_left (m n) (m N) (m k), h2 hn, h2 (le_refl N)]⟩
  obtain ⟨m₀, -, hm₀⟩ := cauchySeq_tendsto_of_isComplete hc hmem hC
  exact ⟨m₀, tendsto_nhds_unique (tendsto_const_nhds.dist hm₀) t1,
    tendsto_nhds_unique (hm₀.dist tendsto_const_nhds) t2⟩

/-- On a complete ball the comparison for approximate midpoints implies the comparison for shortest
paths, on a smaller ball. -/
theorem IsCATOnApprox.isCATOn [IsLengthSpace X] {R : ℝ} (hR : 0 < R) (hRκ : √κ * R < π / 4)
    (hc : IsComplete (closedBall p (3 * R))) (h : IsCATOnApprox κ (closedBall p (3 * R))) :
    IsCATOn κ (ball p (R / 2)) := by
  have hsub : closedBall p R ⊆ closedBall p (3 * R) := closedBall_subset_closedBall (by linarith)
  have hd {x y : X} (hx : x ∈ closedBall p R) (hy : y ∈ closedBall p R) : dist x y ≤ 2 * R := by
    linarith [dist_triangle_right x y p, mem_closedBall.1 hx, mem_closedBall.1 hy]
  -- the comparison for midpoints
  have hmid {x y z m : X} (hx : x ∈ closedBall p R) (hy : y ∈ closedBall p R)
      (hz : z ∈ closedBall p R) (h1 : dist x m = dist x y / 2) (h2 : dist m y = dist x y / 2)
      (hp : √κ * (dist x y + dist y z + dist z x) < 2 * π) :
      dist z m ≤ cevianDist κ (dist z x) (dist z y) (dist x y / 2) (dist x y / 2) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨ε, hε, h3⟩ := h x (hsub hx) z (hsub hz) y (hsub hy) hp η hη
    exact h3 m ((isApproxMidpoint_zero_iff.2 ⟨h1, h2⟩).mono hε.le)
  have hper {x y z : X} (hx : x ∈ closedBall p R) (hy : y ∈ closedBall p R)
      (hz : z ∈ closedBall p R) : √κ * (dist x y + dist y z + dist z x) < 2 * π := by
    have := mul_le_mul_of_nonneg_left (by linarith [hd hx hy, hd hy hz, hd hz hx] :
      dist x y + dist y z + dist z x ≤ 6 * R) (sqrt_nonneg κ)
    linarith [pi_pos]
  have hp0 : p ∈ closedBall p R := mem_closedBall_self hR.le
  -- the ball is a geodesic space
  have hcR : IsComplete (closedBall p R) := by
    refine isComplete_iff_ultrafilter'.2 fun l hl hs => ?_
    obtain ⟨x, -, hx⟩ := isComplete_iff_ultrafilter'.1 hc l hl (mem_of_superset hs hsub)
    exact ⟨x, isClosed_closedBall.mem_of_tendsto hx hs, hx⟩
  have : CompleteSpace (closedBall p R) := hcR.completeSpace_coe
  have hgeod : IsGeodesicSpace (closedBall p R) := by
    refine isGeodesicSpace_of_exists_midpoint fun x y => ?_
    obtain ⟨m, h1, h2⟩ := exists_midpoint_of_isCATOnApprox hR hRκ hc h x.2 y.2
    have h3 := hmid x.2 y.2 hp0 h1 h2 (hper x.2 y.2 hp0)
    have h4 : m ∈ closedBall p R := by
      rw [mem_closedBall']
      refine h3.trans (IsModelTriangle.cevianDist_le_of_le ?_ (by positivity) (by positivity)
        (mem_closedBall'.1 x.2) (mem_closedBall'.1 y.2) (by linarith [pi_pos]))
      rw [add_halves]
      exact isModelTriangle_dist (hper x.2 y.2 hp0)
    exact ⟨⟨m, h4⟩, h1.le, h2.le⟩
  refine isCATOn_of_midpoint (W := closedBall p R)
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
    (fun x hx y hy m hm => ?_) (fun x hx y hy _ => ?_)
    fun x hx y hy z hz m h1 h2 hp => hmid hx hy hz h1 h2 hp
  · rw [mem_closedBall]
    linarith [dist_triangle_left m p x, dist_triangle_right m p y, dist_comm p y,
      dist_triangle_right x y p, mem_ball.1 hx, mem_ball.1 hy]
  · obtain ⟨γ, hγ⟩ := hgeod.exists_isGeodesicSegment ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨_, hγ.comp_isometry isometry_subtype_coe⟩

/-- **Curvature at most `κ` in terms of approximate midpoints** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 9.1.3): a length space in which every point has a
complete neighbourhood has curvature at most `κ` if and only if it is covered by open sets with the
comparison for approximate midpoints. -/
theorem curvatureLE_iff_exists_isCATOnApprox [IsLengthSpace X]
    (hX : ∀ p : X, ∃ V ∈ 𝓝 p, IsComplete V) :
    CurvatureLE κ X ↔ ∀ p : X, ∃ U, IsOpen U ∧ p ∈ U ∧ IsCATOnApprox κ U := by
  refine ⟨fun _ p => CurvatureLE.exists_isCATOnApprox p, fun h => ⟨fun p => ?_⟩⟩
  obtain ⟨V, hV, hVc⟩ := hX p
  obtain ⟨U, hU, hpU, hC⟩ := h p
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hV (hU.mem_nhds hpU))
  have h1 : Tendsto (fun ρ => √κ * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul (√κ)).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨R, h2, h3⟩ := ((h1.eventually_lt_const (by positivity : 0 < π / 4)).and
    (Ioo_mem_nhdsGT (by positivity : 0 < r / 3))).exists
  have h4 : closedBall p (3 * R) ⊆ V ∩ U :=
    (closedBall_subset_closedBall (by linarith [h3.2])).trans hrV
  have hcR : IsComplete (closedBall p (3 * R)) := by
    refine isComplete_iff_ultrafilter'.2 fun l hl hs => ?_
    obtain ⟨x, -, hx⟩ := isComplete_iff_ultrafilter'.1 hVc l hl
      (mem_of_superset hs (h4.trans inter_subset_left))
    exact ⟨x, isClosed_closedBall.mem_of_tendsto hx hs, hx⟩
  exact ⟨_, ball_mem_nhds p (half_pos h3.1),
    (hC.mono (h4.trans inter_subset_right)).isCATOn h3.1 h2 hcR⟩

end Metric

end TopComb.TangentCones
