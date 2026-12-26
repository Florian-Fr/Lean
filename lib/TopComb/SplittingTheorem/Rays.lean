module

public import TauCeti.Topology.MetricSpace.CBBZero
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gradient lines of a function of slope one

Let `X` be a complete geodesic space of nonnegative curvature in the sense of Alexandrov, and let `f
: X → ℝ` be a function with `f x - f y ≤ d(x, y)` that grows from every point with slope one: for `p
∈ X`, `s ≥ 0` and `ε > 0` there is a point `x` with `d(p, x) ≤ s` and `f x ≥ f p + s - ε`. If `-f`
has the same property, then for a dense set of points `q` there is a line `l` with `l 0 = q` and `f
(l t) = f q + t` for all `t` (`dense_exists_line`).

The space need not be locally compact. The argument is as follows. Let `x` be a point with `f x ≥ f
p + s - ε` and `d(p, x) ≤ s`, where `ε` is small, and let `z` be a point near `p` on a shortest path
from `p` to `x`. Since shortest paths do not branch, points `w` with `f w ≥ f z + s' - ε` and `d(z,
w) ≤ s'` are near this shortest path (`exists_ball_dist_le`), also if `z` is replaced by a point
near `z`. By Baire's theorem there is a dense set of points for which such points converge as `ε →
0`; the limits form a ray.
-/

@[expose] public section

open Set TauCeti Metric Filter
open scoped Topology

namespace TopComb.SplittingTheorem

variable {X : Type*} [MetricSpace X] {f : X → ℝ}

/-- The points `w` with `d(q, w) ≤ s + ε` and `f w ≥ f q + s - ε`: almost the points at distance `s`
from `q` in the direction in which `f` grows with slope one. -/
def raySet (f : X → ℝ) (q : X) (s ε : ℝ) : Set X :=
  {w | dist q w ≤ s + ε ∧ f q + s - ε ≤ f w}

theorem raySet_mono (q : X) (s : ℝ) {ε ε' : ℝ} (h : ε ≤ ε') : raySet f q s ε ⊆ raySet f q s ε' :=
  fun _ hw => ⟨hw.1.trans (by linarith), le_trans (by linarith) hw.2⟩

/-- The function `f` has slope one: it does not increase distances, and it grows from every point
with slope one. -/
structure HasSlopeOne (f : X → ℝ) : Prop where
  /-- The function does not increase distances. -/
  sub_le (x y : X) : f x - f y ≤ dist x y
  /-- The function grows from every point with slope one. -/
  exists_growth (p : X) {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) :
    ∃ x, dist p x ≤ s ∧ f p + s - ε ≤ f x

/-- The estimate for points near a shortest path along which `f` grows with slope almost one. -/
private theorem dist_sq_le_of_mem [IsCBBZeroSpace X] (hf : HasSlopeOne f) {p x : X} {τ : ℝ → X}
    {L δ ρ s : ℝ}
    (hτ : IsGeodesicSegment τ p x) (hδ : 0 < δ) (hs : 0 ≤ s) (hsL : s + δ ≤ L) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hρδ : 3 * ρ ≤ δ) (hx : dist p x ≤ L) (hfx : f p + L - ρ ≤ f x) {q w : X}
    (hq : dist q (τ (δ / L)) ≤ ρ) (hw : w ∈ raySet f q s ρ) :
    δ * dist w (τ ((s + δ) / L)) ^ 2 ≤ ρ * ((s + δ) * (10 * s + 4)) := by
  have hL : 0 < L := by linarith
  have hsδ : 0 < s + δ := by linarith
  have hc : (s + δ) / L ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hL).2 hsL⟩
  have hd : δ / L ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hL).2 (by linarith)⟩
  have hr : δ / (s + δ) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hsδ).2 (by linarith)⟩
  set z := τ (δ / L)
  -- The comparison for `w` and the point `z` between `p` and `τ ((s + δ) / L)`.
  have h1 := (hτ.comp_lineMap ⟨le_rfl, zero_le_one⟩ hc).le_dist_sq w hr
  have e : AffineMap.lineMap (0 : ℝ) ((s + δ) / L) (δ / (s + δ)) = δ / L := by
    rw [AffineMap.lineMap_apply_ring']
    field_simp
    ring
  rw [e, hτ.source, hτ.dist_source_apply hc] at h1
  -- The values of `f`.
  have hz : f p + δ - ρ ≤ f z := by
    have h2 := hf.sub_le x z
    rw [dist_comm, hτ.dist_apply_target hd] at h2
    have h3 : (1 - δ / L) * dist p x ≤ (1 - δ / L) * L :=
      mul_le_mul_of_nonneg_left hx (by linarith [hd.2])
    rw [show (1 - δ / L) * L = L - δ by field_simp] at h3
    linarith
  have hq' := hf.sub_le z q
  rw [dist_comm] at hq'
  have hwp : s + δ - 3 * ρ ≤ dist w p := by linarith [hf.sub_le w p, hw.2]
  have hwz : dist w z ≤ s + 2 * ρ := by linarith [dist_triangle_left w z q, hw.1]
  have h4 := pow_le_pow_left₀ (by linarith) hwp 2
  have h5 := pow_le_pow_left₀ dist_nonneg hwz 2
  have h6 : ((s + δ) / L * dist p x) ^ 2 ≤ (s + δ) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left hx hsδ.le
  have h7 : s * dist w p ^ 2 + δ * dist w (τ ((s + δ) / L)) ^ 2 ≤
      (s + δ) * dist w z ^ 2 + δ * s / (s + δ) * ((s + δ) / L * dist p x) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hsδ.le
    have e2 : (s + δ) * ((1 - δ / (s + δ)) * dist w p ^ 2 +
        δ / (s + δ) * dist w (τ ((s + δ) / L)) ^ 2 -
        δ / (s + δ) * (1 - δ / (s + δ)) * ((s + δ) / L * dist p x) ^ 2) =
        s * dist w p ^ 2 + δ * dist w (τ ((s + δ) / L)) ^ 2 -
        δ * s / (s + δ) * ((s + δ) / L * dist p x) ^ 2 := by
      generalize (s + δ) / L * dist p x = A
      field_simp
      ring
    rw [e2] at this
    linarith
  have h8 : δ * s / (s + δ) * ((s + δ) / L * dist p x) ^ 2 ≤ δ * s * (s + δ) := by
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    field_simp
  have h9 := mul_le_mul_of_nonneg_left h4 hs
  have h10 := mul_le_mul_of_nonneg_left h5 hsδ.le
  have h11 : 0 ≤ ρ * (1 - ρ) * (s + δ) := by
    have : 0 ≤ 1 - ρ := by linarith
    positivity
  nlinarith [mul_nonneg hs (sq_nonneg ρ)]

/-- Near every point `p` there is a point `z` such that for all points `q` near `z` the points in
the direction of growth of `f` are determined up to a small error. -/
theorem exists_ball_dist_le [IsCBBZeroSpace X] (hf : HasSlopeOne f) (p : X) {δ N η : ℝ} (hδ : 0 < δ)
    (hN : 0 ≤ N) (hη : 0 < η) :
    ∃ z, dist p z ≤ δ ∧ ∃ ρ > 0, ∀ q, dist q z ≤ ρ → ∀ s ∈ Icc 0 N, ∀ w ∈ raySet f q s ρ,
      ∀ w' ∈ raySet f q s ρ, dist w w' ≤ η := by
  set C := (N + δ) * (10 * N + 4)
  have hC : 0 < C := by positivity
  set ρ := min (min 1 (δ / 3)) (δ * (η / 2) ^ 2 / C)
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : 3 * ρ ≤ δ := by
    have : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hρ3 : ρ * C ≤ δ * (η / 2) ^ 2 := (le_div_iff₀ hC).1 (min_le_right _ _)
  obtain ⟨x, hx, hfx⟩ := hf.exists_growth p (s := N + δ) (by positivity) hρ
  obtain ⟨τ, hτ⟩ := IsGeodesicSpace.exists_isGeodesicSegment p x
  have hL : 0 < N + δ := by positivity
  refine ⟨τ (δ / (N + δ)), ?_, ρ, hρ, fun q hq s hs => ?_⟩
  · rw [hτ.dist_source_apply ⟨by positivity, (div_le_one hL).2 (by linarith)⟩,
      div_mul_eq_mul_div, div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left hx hδ.le
  have key : ∀ w ∈ raySet f q s ρ, dist w (τ ((s + δ) / (N + δ))) ≤ η / 2 := fun w hw => by
    have h1 := dist_sq_le_of_mem hf hτ hδ hs.1 (by linarith [hs.2]) hρ.le hρ1 hρ2 hx hfx hq hw
    have h2 : (s + δ) * (10 * s + 4) ≤ C := by
      have := hs.1
      have := hs.2
      change _ ≤ (N + δ) * (10 * N + 4)
      gcongr
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      (le_of_mul_le_mul_left ((h1.trans (mul_le_mul_of_nonneg_left h2 hρ.le)).trans hρ3) hδ)
  intro w hw w' hw'
  linarith [dist_triangle_right w w' (τ ((s + δ) / (N + δ))), key w hw, key w' hw']

/-- The points `q` for which the points in the direction of growth of `f` are determined up to the
error `1 / (n + 1)`, for distances up to `n`. -/
private def goodSet (f : X → ℝ) (n : ℕ) : Set X :=
  {q | ∃ ρ > 0, ∀ s ∈ Icc (0 : ℝ) n, ∀ w ∈ raySet f q s ρ, ∀ w' ∈ raySet f q s ρ,
    dist w w' ≤ 1 / ((n : ℝ) + 1)}

private theorem dense_interior_goodSet [IsCBBZeroSpace X] (hf : HasSlopeOne f) (n : ℕ) :
    Dense (interior (goodSet f n)) := by
  refine Metric.dense_iff.2 fun p r hr => ?_
  obtain ⟨z, hz, ρ, hρ, h⟩ := exists_ball_dist_le hf p (δ := r / 2) (N := n)
    (η := 1 / ((n : ℝ) + 1)) (by positivity) n.cast_nonneg (by positivity)
  refine ⟨z, ?_, mem_interior.2 ⟨ball z ρ, fun q hq => ⟨ρ, hρ, h q (mem_ball.1 hq).le⟩, isOpen_ball,
    mem_ball_self hρ⟩⟩
  rw [mem_ball, dist_comm]
  linarith

/-- For the points in all sets `goodSet f n` there is a ray along which `f` grows with slope one. -/
private theorem exists_ray [CompleteSpace X] [IsGeodesicSpace X] (hf : HasSlopeOne f) {q : X}
    (hq : ∀ n, q ∈ goodSet f n) :
    ∃ r : ℝ → X, r 0 = q ∧ (∀ s, 0 ≤ s → f (r s) = f q + s) ∧
      ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → dist (r s) (r t) ≤ |s - t| := by
  have huniq {s : ℝ} (hs : 0 ≤ s) {w w' : X} (h1 : dist q w ≤ s) (h2 : f q + s ≤ f w)
      (h1' : dist q w' ≤ s) (h2' : f q + s ≤ f w') : w = w' := by
    refine dist_le_zero.1 (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge s
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨ρ, hρ, h⟩ := hq n
    exact h s ⟨hs, hN.trans (by exact_mod_cast hn)⟩ w ⟨by linarith, by linarith⟩ w'
      ⟨by linarith, by linarith⟩
  have hex (s : ℝ) : ∃ w, 0 ≤ s → dist q w ≤ s ∧ f q + s ≤ f w := by
    by_cases hs : 0 ≤ s
    swap
    · exact ⟨q, fun h => absurd h hs⟩
    choose u hu hu' using fun k : ℕ => hf.exists_growth q hs (ε := 1 / ((k : ℝ) + 1))
      (by positivity)
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hcau : CauchySeq u := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge s
      obtain ⟨n, hn, hNn⟩ := (((tendsto_order.1 hlim).2 ε hε).and (eventually_ge_atTop N)).exists
      obtain ⟨ρ, hρ, h⟩ := hq n
      obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 ρ hρ).exists
      have hmem (m : ℕ) (hm : k ≤ m) : u m ∈ raySet f q s ρ := by
        have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
        exact ⟨by linarith [hu m], by linarith [hu' m]⟩
      exact ⟨k, fun m hm => (h s ⟨hs, hN.trans (by exact_mod_cast hNn)⟩ _ (hmem m hm) _
        (hmem k le_rfl)).trans_lt hn⟩
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨w, fun _ => ⟨le_of_tendsto (tendsto_const_nhds.dist hw) (.of_forall hu), ?_⟩⟩
    have h1 : Tendsto (fun k : ℕ => f q + s - 1 / ((k : ℝ) + 1) - dist (u k) w) atTop
        (𝓝 (f q + s - 0 - 0)) :=
      (tendsto_const_nhds.sub hlim).sub (tendsto_iff_dist_tendsto_zero.1 hw)
    simp only [sub_zero] at h1
    exact le_of_tendsto h1 (.of_forall fun k => by linarith [hu' k, hf.sub_le (u k) w])
  choose r hr using hex
  have hval (s : ℝ) (hs : 0 ≤ s) : f (r s) = f q + s :=
    le_antisymm (by linarith [hf.sub_le (r s) q, dist_comm q (r s), (hr s hs).1]) (hr s hs).2
  refine ⟨r, (dist_le_zero.1 (hr 0 le_rfl).1).symm, hval, fun s hs t ht => ?_⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  rcases ht.eq_or_lt with rfl | ht'
  · obtain rfl := le_antisymm hst hs
    simp
  -- The point at distance `s` from `q` on a shortest path from `q` to `r t` is `r s`.
  obtain ⟨σ, hσ⟩ := IsGeodesicSpace.exists_isGeodesicSegment q (r t)
  have hu : s / t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ht').2 hst⟩
  have hD : dist q (r t) = t := le_antisymm (hr t ht).1 (by
    linarith [hf.sub_le (r t) q, dist_comm q (r t), (hr t ht).2])
  have h1 := hσ.dist_source_apply hu
  have h2 := hσ.dist_apply_target hu
  rw [hD, sub_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at h2
  rw [hD, div_mul_cancel₀ _ ht'.ne'] at h1
  have h3 := hf.sub_le (r t) (σ (s / t))
  rw [dist_comm] at h3
  rw [huniq hs (hr s hs).1 (hr s hs).2 h1.le (by linarith [hval t ht]), h2, abs_sub_comm,
    abs_of_nonneg (by linarith)]

/-- **Gradient lines of functions of slope one.** Let `X` be a complete geodesic space of
nonnegative curvature, and let `f` and `-f` have slope one. Then for a dense set of points `q` there
is a line `l` through `q` with `f (l t) = f q + t` for all `t`. -/
theorem dense_exists_line [CompleteSpace X] [IsCBBZeroSpace X] (hf : HasSlopeOne f)
    (hf' : HasSlopeOne fun x => -f x) :
    Dense {q | ∃ l : ℝ → X, Isometry l ∧ l 0 = q ∧ ∀ t, f (l t) = f q + t} := by
  have hd : Dense (⋂ n, interior (goodSet f n) ∩ interior (goodSet (fun x => -f x) n)) :=
    dense_iInter_of_isOpen (fun n => isOpen_interior.inter isOpen_interior) fun n =>
      (dense_interior_goodSet hf n).inter_of_isOpen_left (dense_interior_goodSet hf' n)
        isOpen_interior
  refine hd.mono fun q hq => ?_
  rw [mem_iInter] at hq
  obtain ⟨r, hr0, hr, hrd⟩ := exists_ray hf fun n => interior_subset (hq n).1
  obtain ⟨r', hr0', hr', hrd'⟩ := exists_ray hf' fun n => interior_subset (hq n).2
  set l : ℝ → X := fun t => if 0 ≤ t then r t else r' (-t) with hl
  have hpos {t : ℝ} (ht : 0 ≤ t) : l t = r t := by simp only [hl, ht, ite_true]
  have hneg {t : ℝ} (ht : t ≤ 0) : l t = r' (-t) := by
    rcases ht.eq_or_lt with rfl | ht
    · rw [hpos le_rfl, hr0, neg_zero, hr0']
    · simp only [hl, not_le.2 ht, ite_false]
  have hfl (t : ℝ) : f (l t) = f q + t := by
    rcases le_total 0 t with ht | ht
    · rw [hpos ht, hr t ht]
    · rw [hneg ht]
      linarith [hr' (-t) (by linarith)]
  have hle (s t : ℝ) (hst : s ≤ t) : dist (l s) (l t) ≤ t - s := by
    have hle0 (t : ℝ) : dist q (l t) ≤ |t| := by
      rcases le_total 0 t with ht | ht
      · rw [hpos ht]
        simpa [hr0] using hrd 0 le_rfl t ht
      · rw [hneg ht]
        simpa [hr0'] using hrd' 0 le_rfl (-t) (by linarith)
    rcases le_total 0 s with hs | hs
    · rw [hpos hs, hpos (hs.trans hst)]
      refine (hrd s hs t (hs.trans hst)).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases le_total 0 t with ht | ht
    · have h1 := hle0 s
      have h2 := hle0 t
      rw [abs_of_nonpos hs] at h1
      rw [abs_of_nonneg ht] at h2
      linarith [dist_triangle_left (l s) (l t) q]
    · rw [hneg hs, hneg ht]
      refine (hrd' (-s) (by linarith) (-t) (by linarith)).trans_eq ?_
      rw [neg_sub_neg, abs_of_nonneg (by linarith)]
  refine ⟨l, Isometry.of_dist_eq fun s t => ?_, by rw [hpos le_rfl, hr0], hfl⟩
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s]
    exact this t s (le_of_not_ge hst)
  rw [dist_comm s, Real.dist_eq, abs_of_nonneg (by linarith)]
  refine le_antisymm (hle s t hst) ?_
  have := hf.sub_le (l t) (l s)
  rw [hfl, hfl, dist_comm] at this
  linarith

end TopComb.SplittingTheorem
