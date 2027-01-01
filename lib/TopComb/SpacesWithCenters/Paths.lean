module

public import TopComb.SpacesWithCenters.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Path

/-!
# Hölder paths in spaces with centers

In a complete space with `λ`-centers below `D₀`, two points `x`, `y` at distance `D < D₀` are
joined by a path `γ : [0, 1] → X` with `d(γ(s), γ(t)) ≤ (1 + λ) D / (λ (1 - λ)) · |s - t| ^ θ`,
`θ = log (1/λ) / log 2`, and `d(γ(t), x) ≤ λ/(1 - λ) · D`; its image has diameter at most
`2λ/(1 - λ) · D` (`TopComb.SpacesWithCenters.HasCenters.exists_path`, Proposition 2.7 of
R. Komendarczyk, *Homotopy stability and Vietoris–Rips reconstruction for spaces with centers*,
arXiv:2612.46767).

As in Appendix A of arXiv:2612.46767, the values at the dyadic rationals are iterated centers of
pairs (`TopComb.SpacesWithCenters.CenterMap.dyadic`); the value at `t` is the limit of the values at
`⌊2ᵏ t⌋ / 2ᵏ`.
-/

@[expose] public section

noncomputable section

open Metric Filter Topology
open scoped unitInterval

namespace TopComb.SpacesWithCenters

universe u

attribute [local instance] Classical.decEq

variable {X : Type u} [MetricSpace X] {lam D₀ : ℝ}

namespace CenterMap

variable (c : CenterMap X lam D₀)

/-- The center of a pair of points. -/
def pair (x y : X) : X := c.center {x, y} (Finset.insert_nonempty x {y})

theorem dist_pair_left {x y : X} {d : ℝ} (hd : d < D₀) (h : dist x y ≤ d) :
    dist x (c.pair x y) ≤ lam * d := by
  rw [dist_comm]
  refine c.dist_center_le_of_forall _ hd ?_ (by simp)
  have h0 : 0 ≤ d := dist_nonneg.trans h
  simp [h, dist_comm y x, h0]

theorem dist_pair_right {x y : X} {d : ℝ} (hd : d < D₀) (h : dist x y ≤ d) :
    dist (c.pair x y) y ≤ lam * d := by
  refine c.dist_center_le_of_forall _ hd ?_ (by simp)
  have h0 : 0 ≤ d := dist_nonneg.trans h
  simp [h, dist_comm y x, h0]

/-- The value at `j / 2ᵏ`: at level `0` the points `x` and `y`, and at level `k + 1` the values of
level `k` and the centers of neighbouring ones. -/
def dyadic (x y : X) : ℕ → ℕ → X
  | 0, j => if j = 0 then x else y
  | k + 1, j => if j % 2 = 0 then dyadic x y k (j / 2)
      else c.pair (dyadic x y k (j / 2)) (dyadic x y k (j / 2 + 1))

theorem dyadic_two_mul (x y : X) (k j : ℕ) : c.dyadic x y (k + 1) (2 * j) = c.dyadic x y k j := by
  simp [dyadic]

theorem dyadic_two_mul_add_one (x y : X) (k j : ℕ) : c.dyadic x y (k + 1) (2 * j + 1) =
    c.pair (c.dyadic x y k j) (c.dyadic x y k (j + 1)) := by
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [dyadic, h1, h2]

include c in
theorem pow_mul_lt {d : ℝ} (hd0 : 0 ≤ d) (hd : d < D₀) (k : ℕ) : lam ^ k * d < D₀ :=
  (mul_le_of_le_one_left hd0 (pow_le_one₀ c.lam_nonneg c.lt_one.le)).trans_lt hd

/-- Values at neighbours of level `k` are at distance at most `λᵏ D`. -/
theorem dist_dyadic_succ_le {x y : X} (hD : dist x y < D₀) (k j : ℕ) :
    dist (c.dyadic x y k j) (c.dyadic x y k (j + 1)) ≤ lam ^ k * dist x y := by
  induction k generalizing j with
  | zero =>
    rcases j with _ | j <;> simp [dyadic]
  | succ k ih =>
    have hlt := c.pow_mul_lt dist_nonneg hD k
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
    · rw [dyadic_two_mul, dyadic_two_mul_add_one]
      exact (c.dist_pair_left hlt (ih i)).trans (le_of_eq (by ring))
    · rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, dyadic_two_mul, dyadic_two_mul_add_one]
      exact (c.dist_pair_right hlt (ih i)).trans (le_of_eq (by ring))

/-- The value at `⌊2ᵏ t⌋ / 2ᵏ`. -/
def dyadicApprox (x y : X) (k : ℕ) (t : ℝ) : X := c.dyadic x y k ⌊2 ^ k * t⌋₊

theorem dist_dyadicApprox_succ_le {x y : X} (hD : dist x y < D₀) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    dist (c.dyadicApprox x y k t) (c.dyadicApprox x y (k + 1) t) ≤ lam * dist x y * lam ^ k := by
  set j := ⌊2 ^ k * t⌋₊ with hj
  have h0 : 0 ≤ 2 ^ k * t := by positivity
  have h1 : (j : ℝ) ≤ 2 ^ k * t := Nat.floor_le h0
  have h2 : 2 ^ k * t < j + 1 := Nat.lt_floor_add_one _
  have h3 : (2 : ℝ) ^ (k + 1) * t = 2 * (2 ^ k * t) := by ring
  have h4 : ⌊(2 : ℝ) ^ (k + 1) * t⌋₊ = 2 * j ∨ ⌊(2 : ℝ) ^ (k + 1) * t⌋₊ = 2 * j + 1 := by
    have h5 : 2 * j ≤ ⌊(2 : ℝ) ^ (k + 1) * t⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    have h6 : ⌊(2 : ℝ) ^ (k + 1) * t⌋₊ < 2 * j + 2 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      linarith
    omega
  have hnn : 0 ≤ lam * dist x y * lam ^ k :=
    mul_nonneg (mul_nonneg c.lam_nonneg dist_nonneg) (pow_nonneg c.lam_nonneg k)
  unfold dyadicApprox
  rw [← hj]
  rcases h4 with h4 | h4 <;> rw [h4]
  · rw [dyadic_two_mul, dist_self]
    exact hnn
  · rw [dyadic_two_mul_add_one]
    exact (c.dist_pair_left (c.pow_mul_lt dist_nonneg hD k) (c.dist_dyadic_succ_le hD k j)).trans
      (le_of_eq (by ring))

variable [CompleteSpace X]

/-- The value of the path from `x` to `y` at `t`: the limit of the values at `⌊2ᵏ t⌋ / 2ᵏ`. -/
def pathValue (x y : X) (t : ℝ) : X :=
  haveI : Nonempty X := ⟨x⟩
  limUnder atTop fun k => c.dyadicApprox x y k t

theorem tendsto_dyadicApprox {x y : X} (hD : dist x y < D₀) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => c.dyadicApprox x y k t) atTop (𝓝 (c.pathValue x y t)) :=
  haveI : Nonempty X := ⟨x⟩
  (cauchySeq_of_le_geometric lam (lam * dist x y) c.lt_one
    fun k => c.dist_dyadicApprox_succ_le hD ht k).tendsto_limUnder

theorem dist_dyadicApprox_pathValue_le {x y : X} (hD : dist x y < D₀) {t : ℝ} (ht : 0 ≤ t)
    (k : ℕ) : dist (c.dyadicApprox x y k t) (c.pathValue x y t) ≤
      lam ^ (k + 1) / (1 - lam) * dist x y :=
  (dist_le_of_le_geometric_of_tendsto lam (lam * dist x y) c.lt_one
    (fun k => c.dist_dyadicApprox_succ_le hD ht k) (c.tendsto_dyadicApprox hD ht) k).trans
      (le_of_eq (by ring))

theorem pathValue_zero {x y : X} (hD : dist x y < D₀) : c.pathValue x y 0 = x := by
  have h : ∀ k, c.dyadicApprox x y k 0 = x := by
    intro k
    simp only [dyadicApprox, mul_zero, Nat.floor_zero]
    induction k with
    | zero => simp [dyadic]
    | succ k ih => simpa using (c.dyadic_two_mul x y k 0).trans ih
  exact tendsto_nhds_unique (c.tendsto_dyadicApprox hD le_rfl) (by simp [h])

theorem pathValue_one {x y : X} (hD : dist x y < D₀) : c.pathValue x y 1 = y := by
  have h : ∀ k, c.dyadicApprox x y k 1 = y := by
    intro k
    have hf : ⌊(2 : ℝ) ^ k * 1⌋₊ = 2 ^ k := by
      rw [mul_one]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ k)
    simp only [dyadicApprox, hf]
    clear hf
    induction k with
    | zero => simp [dyadic]
    | succ k ih => rw [pow_succ', dyadic_two_mul, ih]
  exact tendsto_nhds_unique (c.tendsto_dyadicApprox hD zero_le_one) (by simp [h])

/-- The distance to the first endpoint. -/
theorem dist_pathValue_left_le {x y : X} (hD : dist x y < D₀) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (c.pathValue x y t) x ≤ lam / (1 - lam) * dist x y := by
  have h1 := c.one_sub_pos
  rcases ht1.eq_or_lt with rfl | ht1
  · rw [c.pathValue_one hD, dist_comm]
    refine le_mul_of_one_le_left dist_nonneg ?_
    rw [le_div_iff₀ h1]
    linarith [c.half_le]
  · have h := c.dist_dyadicApprox_pathValue_le hD ht 0
    have hf : ⌊(2 : ℝ) ^ 0 * t⌋₊ = 0 := Nat.floor_eq_zero.2 (by simpa using ht1)
    rw [dyadicApprox, hf] at h
    simpa [dyadic, dist_comm] using h

/-- The distance between two values at parameters less than `2⁻ᵏ` apart. -/
theorem dist_pathValue_le_of_lt {x y : X} (hD : dist x y < D₀) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    {k : ℕ} (hk : 2 ^ k * (t - s) < 1) :
    dist (c.pathValue x y s) (c.pathValue x y t) ≤ (1 + lam) / (1 - lam) * lam ^ k * dist x y := by
  have hstep : dist (c.dyadicApprox x y k s) (c.dyadicApprox x y k t) ≤ lam ^ k * dist x y := by
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have h0 : (2 : ℝ) ^ k * s ≤ 2 ^ k * t := mul_le_mul_of_nonneg_left hst h2.le
    have h1 : ⌊(2 : ℝ) ^ k * s⌋₊ ≤ ⌊(2 : ℝ) ^ k * t⌋₊ := Nat.floor_le_floor h0
    have h3 : ⌊(2 : ℝ) ^ k * t⌋₊ < ⌊(2 : ℝ) ^ k * s⌋₊ + 2 := by
      rw [Nat.floor_lt (by nlinarith)]
      push_cast
      have := Nat.lt_floor_add_one ((2 : ℝ) ^ k * s)
      nlinarith
    have h4 : ⌊(2 : ℝ) ^ k * t⌋₊ = ⌊(2 : ℝ) ^ k * s⌋₊ ∨
        ⌊(2 : ℝ) ^ k * t⌋₊ = ⌊(2 : ℝ) ^ k * s⌋₊ + 1 := by omega
    unfold dyadicApprox
    rcases h4 with h4 | h4 <;> rw [h4]
    · rw [dist_self]
      exact mul_nonneg (pow_nonneg c.lam_nonneg k) dist_nonneg
    · exact c.dist_dyadic_succ_le hD k _
  have h1 := c.dist_dyadicApprox_pathValue_le hD hs k
  have h2 := c.dist_dyadicApprox_pathValue_le hD (hs.trans hst) k
  rw [dist_comm] at h1
  have h3 := dist_triangle4 (c.pathValue x y s) (c.dyadicApprox x y k s) (c.dyadicApprox x y k t)
    (c.pathValue x y t)
  refine (h3.trans (add_le_add (add_le_add h1 hstep) h2)).trans (le_of_eq ?_)
  have := c.one_sub_pos.ne'
  field_simp
  ring

/-- The Hölder bound for the path of iterated centers. -/
theorem dist_pathValue_le {x y : X} (hD : dist x y < D₀) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) : dist (c.pathValue x y s) (c.pathValue x y t) ≤
      (1 + lam) * dist x y / (lam * (1 - lam)) * (t - s) ^ (Real.log (1 / lam) / Real.log 2) := by
  have hl := c.lam_pos
  have h1 := c.one_sub_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hθ : 0 < Real.log (1 / lam) / Real.log 2 :=
    div_pos (Real.log_pos (by rw [lt_div_iff₀ hl]; linarith)) hlog2
  rcases hst.eq_or_lt with rfl | hst
  · rw [dist_self, sub_self, Real.zero_rpow hθ.ne', mul_zero]
  have hpow : ∀ k : ℕ, ((2 : ℝ) ^ k)⁻¹ ^ (Real.log (1 / lam) / Real.log 2) = lam ^ k := by
    intro k
    rw [Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow, one_div, Real.log_inv,
      show -(k * Real.log 2) * (-Real.log lam / Real.log 2) = k * Real.log lam by
        field_simp, mul_comm, Real.exp_mul, Real.exp_log hl, Real.rpow_natCast]
  have hts : 0 < t - s := sub_pos.2 hst
  have hnn := dist_nonneg (x := x) (y := y)
  rcases (show t - s ≤ 1 by linarith).eq_or_lt with h | h
  · obtain rfl : t = 1 := by linarith
    obtain rfl : s = 0 := by linarith
    rw [c.pathValue_zero hD, c.pathValue_one hD, sub_zero, Real.one_rpow, mul_one,
      le_div_iff₀ (mul_pos hl h1), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ t - s ∧ t - s < (1 / 2) ^ k := by
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hts h.le
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    rcases hn2.eq_or_lt with hn | hn
    · rcases n with _ | m
      · simp at hn
        linarith
      · refine ⟨m, hn.ge, hn.trans_lt ?_⟩
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self m)
    · exact ⟨n, hn1.le, hn⟩
  have hk : 2 ^ k * (t - s) < 1 := by
    calc (2 : ℝ) ^ k * (t - s) < 2 ^ k * (1 / 2) ^ k :=
          mul_lt_mul_of_pos_left hk2 (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  have h3 : lam ^ (k + 1) ≤ (t - s) ^ (Real.log (1 / lam) / Real.log 2) := by
    rw [← hpow (k + 1)]
    refine Real.rpow_le_rpow (by positivity) ?_ hθ.le
    rwa [← inv_pow, ← one_div]
  refine (c.dist_pathValue_le_of_lt hD hs hst.le hk).trans ?_
  calc _ = (1 + lam) * dist x y / (lam * (1 - lam)) * lam ^ (k + 1) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3
        (div_nonneg (mul_nonneg (by linarith) hnn) (mul_nonneg hl.le h1.le))

end CenterMap

/-- **Proposition 2.7 of arXiv:2612.46767 (paths).** Let `X` be complete with `λ`-centers below
`D₀`, and let `x`, `y` be points of `X` at distance `D < D₀`. There is a path `γ : [0, 1] → X`
from `x` to `y` with `d(γ(s), γ(t)) ≤ (1 + λ) D / (λ (1 - λ)) · |s - t| ^ θ` for
`θ = log (1/λ) / log 2` and `d(γ(t), x) ≤ λ/(1 - λ) · D`. In particular its image has diameter at
most `2λ/(1 - λ) · D`. -/
theorem HasCenters.exists_path [CompleteSpace X] (h : HasCenters X lam D₀) {x y : X}
    (hD : dist x y < D₀) : ∃ γ : Path x y,
      (∀ s t : I, dist (γ s) (γ t) ≤ (1 + lam) * dist x y / (lam * (1 - lam)) *
        |(s : ℝ) - t| ^ (Real.log (1 / lam) / Real.log 2)) ∧
      (∀ t : I, dist (γ t) x ≤ lam / (1 - lam) * dist x y) ∧
      diam (Set.range γ) ≤ 2 * lam / (1 - lam) * dist x y := by
  obtain ⟨c⟩ := h
  have hhol : ∀ s t : I, dist (c.pathValue x y s) (c.pathValue x y t) ≤
      (1 + lam) * dist x y / (lam * (1 - lam)) *
        |(s : ℝ) - t| ^ (Real.log (1 / lam) / Real.log 2) := by
    intro s t
    rcases le_total (s : ℝ) t with hst | hst
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact c.dist_pathValue_le hD s.2.1 hst t.2.2
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      exact c.dist_pathValue_le hD t.2.1 hst s.2.2
  have hθ : 0 < Real.log (1 / lam) / Real.log 2 :=
    div_pos (Real.log_pos (by rw [lt_div_iff₀ c.lam_pos]; linarith [c.lt_one]))
      (Real.log_pos one_lt_two)
  have hleft : ∀ t : I, dist (c.pathValue x y t) x ≤ lam / (1 - lam) * dist x y :=
    fun t => c.dist_pathValue_left_le hD t.2.1 t.2.2
  refine ⟨{
    toFun := fun t => c.pathValue x y t
    continuous_toFun := ?_
    source' := by simpa using c.pathValue_zero hD
    target' := by simpa using c.pathValue_one hD }, hhol, hleft, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun s => hhol s t) ?_
    have hc : Continuous fun s : I => (1 + lam) * dist x y / (lam * (1 - lam)) *
        |(s : ℝ) - t| ^ (Real.log (1 / lam) / Real.log 2) :=
      continuous_const.mul ((continuous_subtype_val.sub continuous_const).abs.rpow_const
        fun _ => Or.inr hθ.le)
    have h := hc.tendsto t
    rwa [sub_self, abs_zero, Real.zero_rpow hθ.ne', mul_zero] at h
  · have h0 : 0 ≤ lam / (1 - lam) * dist x y :=
      mul_nonneg (div_nonneg c.lam_nonneg c.one_sub_pos.le) dist_nonneg
    refine diam_le_of_forall_dist_le ?_ ?_
    · calc (0 : ℝ) ≤ 2 * (lam / (1 - lam) * dist x y) := by linarith
        _ = _ := by ring
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      calc _ ≤ lam / (1 - lam) * dist x y + lam / (1 - lam) * dist x y :=
            (dist_triangle_right _ _ x).trans (add_le_add (hleft s) (hleft t))
        _ = _ := by ring

end TopComb.SpacesWithCenters
