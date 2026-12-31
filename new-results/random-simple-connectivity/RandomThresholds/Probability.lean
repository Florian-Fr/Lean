import RandomThresholds.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# First-moment estimates for the critical density scales

The combinatorial estimates of the number of normalized lifted certificates are kept separate
from these finite and asymptotic probability calculations. In particular the exact growth
constants are *parameters of the arithmetic lemmas*, not axioms about surface enumeration.
-/

set_option autoImplicit false

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace RandomThresholds

/-- Ordinary rooted planar triangulation growth parameter appearing in the LM argument. -/
def ordinaryBase : ℝ := 256 / 27

/-- Irreducible rooted planar triangulation growth parameter appearing in the flag argument. -/
def irreducibleBase : ℝ := 27 / 4

/-- Luria–Peled constant. -/
def lmCritical : ℝ := Real.sqrt 27 / 16

/-- Flag critical constant. -/
def flagCritical : ℝ := (4 / 27 : ℝ) ^ (1 / 3 : ℝ)

theorem lmCritical_pos : 0 < lmCritical := by
  unfold lmCritical
  positivity

theorem lmCritical_sq : lmCritical ^ 2 = 27 / 256 := by
  unfold lmCritical
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 27)]
  norm_num

theorem flagCritical_pos : 0 < flagCritical := by
  unfold flagCritical
  positivity

theorem flagCritical_cube : flagCritical ^ 3 = 4 / 27 := by
  unfold flagCritical
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 27)]
  norm_num

theorem lm_subcritical_iff {c : ℝ} (hc : 0 ≤ c) :
    c < lmCritical ↔ ordinaryBase * c ^ 2 < 1 := by
  have ha : 0 < lmCritical := lmCritical_pos
  have hsq := lmCritical_sq
  unfold ordinaryBase
  constructor
  · intro h
    have h' : c ^ 2 < lmCritical ^ 2 := by
      exact pow_lt_pow_left₀ h hc (by norm_num)
    rw [hsq] at h'
    linarith
  · intro h
    by_contra! hge
    have h' : lmCritical ^ 2 ≤ c ^ 2 :=
      pow_le_pow_left₀ ha.le hge _
    rw [hsq] at h'
    linarith

theorem flag_subcritical_iff {c : ℝ} (hc : 0 ≤ c) :
    c < flagCritical ↔ irreducibleBase * c ^ 3 < 1 := by
  have ha : 0 < flagCritical := flagCritical_pos
  have hcube := flagCritical_cube
  unfold irreducibleBase
  constructor
  · intro h
    have h' : c ^ 3 < flagCritical ^ 3 := by
      exact pow_lt_pow_left₀ h hc (by norm_num)
    rw [hcube] at h'
    linarith
  · intro h
    by_contra! hge
    have h' : flagCritical ^ 3 ≤ c ^ 3 :=
      pow_le_pow_left₀ ha.le hge _
    rw [hcube] at h'
    linarith

/-- The scaled sampling parameter, projected to the unit interval (identity in the range
used in the threshold theorem). -/
def scaledParam (d : ℕ) (c : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (c * (n : ℝ) ^ (-(1 / (d : ℝ))))

theorem scaledParam_coe {d n : ℕ} {c : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (scaledParam d c n : ℝ) = c * (n : ℝ) ^ (-(1 / (d : ℝ))) := by
  unfold scaledParam
  rw [Set.projIcc_of_mem]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn' (neg_nonpos.mpr (by positivity))
  refine ⟨by positivity, ?_⟩
  calc c * (n : ℝ) ^ (-(1 / (d : ℝ))) ≤
        1 * (n : ℝ) ^ (-(1 / (d : ℝ))) := mul_le_mul_of_nonneg_right hc1 (by positivity)
    _ ≤ 1 := by simpa using hp

theorem scaledParam_pow {d n : ℕ} {c : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (scaledParam d c n : ℝ) ^ d = c ^ d / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [scaledParam_coe hn hc hc1, mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / (d : ℝ)))) d,
    ← Real.rpow_mul hn'.le]
  have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
  rw [hexp, Real.rpow_neg_one, div_eq_mul_inv]

/-- Universal density cancellation: a block of `d` independent tests cancels one
free vertex label at the scale `n^(-1/d)`. -/
theorem density_cancel {d n : ℕ} {c : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (a b : ℕ) :
    (n : ℝ) ^ a * (scaledParam d c n : ℝ) ^ (d * a + b) =
      (c ^ d) ^ a * (scaledParam d c n : ℝ) ^ b := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [pow_add, pow_mul, scaledParam_pow hd hn hc hc1, div_pow, ← mul_assoc]
  have h : (n : ℝ) ^ a * ((c ^ d) ^ a / (n : ℝ) ^ a) = (c ^ d) ^ a := by
    field_simp
  rw [h]

/-- The LM rooted triangular support exponent: one uncancelled test, plus surplus. -/
theorem lm_root_density {n : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (a H : ℕ) :
    (n : ℝ) ^ a * (scaledParam 2 c n : ℝ) ^ (2 * a + 1 + H) =
      (c ^ 2) ^ a * (scaledParam 2 c n : ℝ) ^ (1 + H) := by
  rw [Nat.add_assoc]
  exact density_cancel (by norm_num) hn hc hc1 _ _

/-- The flag rooted square exponent, after conditioning on its four present boundary
edges: one uncancelled test, plus surplus. -/
theorem flag_root_density {n : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (a H : ℕ) :
    (n : ℝ) ^ a * (scaledParam 3 c n : ℝ) ^ (3 * a + 1 + H) =
      (c ^ 3) ^ a * (scaledParam 3 c n : ℝ) ^ (1 + H) := by
  rw [Nat.add_assoc]
  exact density_cancel (by norm_num) hn hc hc1 _ _

/-- An unrooted merger budget with one extra original label. -/
theorem merger_density {d n : ℕ} {c : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (a H : ℕ) :
    (n : ℝ) ^ (a + 1) * (scaledParam d c n : ℝ) ^ (d * a + H) =
      (n : ℝ) * (c ^ d) ^ a * (scaledParam d c n : ℝ) ^ H := by
  rw [pow_succ, mul_comm ((n : ℝ) ^ a) (n : ℝ), mul_assoc,
    density_cancel hd hn hc hc1, ← mul_assoc]

/-- Finite geometric tail, uniform in the cutoff. -/
theorem geom_tail_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (N a : ℕ) :
    ∑ j ∈ range N, r ^ (a + j) ≤ r ^ a / (1 - r) := by
  have hgeom : (∑ j ∈ range N, r ^ j) ≤ 1 / (1 - r) := by
    have hne : r ≠ 1 := ne_of_lt hr1
    rw [geom_sum_eq hne]
    have hd : 0 < 1 - r := sub_pos.mpr hr1
    calc (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
          field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr N]) hd.le
  simp_rw [pow_add, ← Finset.mul_sum]
  rw [div_eq_mul_inv]
  have : 1 / (1 - r) = (1 - r)⁻¹ := one_div _
  rw [this] at hgeom
  exact mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr a)

/-- A surplus sum beginning at two is of quadratic order, uniformly in the cutoff. -/
theorem surplus_ge_two {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1/2) (N : ℕ) :
    ∑ H ∈ range N, t ^ (H + 2) ≤ 2 * t^2 := by
  have hh : t < 1 := by linarith
  have hsum : (∑ j ∈ range N, t ^ (j + 2)) ≤ t ^ 2 / (1 - t) := by
    simpa [Nat.add_comm] using geom_tail_bound ht hh N 2
  refine hsum.trans ?_
  have hd : 0 < 1 - t := by linarith
  apply (div_le_iff₀ hd).2
  nlinarith [sq_nonneg t, mul_nonneg (show 0 ≤ 1 - 2*t by linarith) (sq_nonneg t)]

/-- Uniform double geometric bound for the label-size and surplus summations. -/
theorem double_geom_bound {r t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (ht : 0 ≤ t) (ht1 : t < 1) (N K a b : ℕ) :
    (∑ q ∈ range N, ∑ H ∈ range K, r ^ (a+q) * t ^ (b+H)) ≤
      (r ^ a / (1-r)) * (t ^ b / (1-t)) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (geom_tail_bound hr hr1 N a) (geom_tail_bound ht ht1 K b)
    (by positivity) (by positivity)

/-- A fixed polynomial prefactor can be absorbed by choosing a larger geometric base. -/
theorem polynomial_geometric_summable {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ)^k * r^n) := by
  exact summable_pow_mul_geometric_of_norm_lt_one k (by simpa [Real.norm_eq_abs, abs_of_nonneg hr])

/-- Polylogarithmic positional factors are swallowed by a fixed inverse power of n. -/
theorem polylog_surplus_tends_zero (k : ℕ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ d) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hd).tendsto_div_nhds_zero
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_apply, Real.rpow_natCast, Function.comp_def] using h'

/-- The actual scaled Bernoulli probability tends to zero faster than any fixed
power of log(n). -/
theorem polylog_scaledParam_tends_zero {d : ℕ} {c : ℝ} (hd : 0 < d)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k * (scaledParam d c n : ℝ))
      atTop (𝓝 0) := by
  have hd' : 0 < (1 / (d : ℝ)) := by positivity
  have h := (polylog_surplus_tends_zero k hd').const_mul c
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [scaledParam_coe hn hc hc1, Real.rpow_neg (by positivity)]
  ring

/-- The exponential tail needed to exclude a first oversized merger.
The cutoff is an explicit multiple of natural log, and the prefactor is an arbitrary
fixed integer power of n. -/
theorem logarithmic_geometric_cutoff {r B : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (K : ℕ) (hB : (K : ℝ) + B * Real.log r < 0) :
    Tendsto (fun n : ℕ => (n : ℝ)^K * r ^ ⌈B * Real.log (n : ℝ)⌉₊) atTop (𝓝 0) := by
  have hh : 0 < -((K : ℝ) + B * Real.log r) := neg_pos.mpr hB
  have h := (tendsto_rpow_neg_atTop hh).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [neg_neg, Function.comp_def] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  calc
    (n : ℝ)^K * r ^ ⌈B * Real.log (n : ℝ)⌉₊ ≤
        (n : ℝ)^K * r ^ (B * Real.log (n : ℝ)) := by
      rw [← Real.rpow_natCast r]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1.le (Nat.le_ceil _)) (by positivity)
    _ = (n : ℝ) ^ ((K : ℝ) + B * Real.log r) := by
      rw [Real.rpow_add hn', Real.rpow_natCast]
      congr 1
      rw [Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hn']
      ring_nf

/-- Uniform finite weighted sums of candidate sizes. -/
theorem weighted_geometric_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, (∑ s ∈ range N, (s : ℝ)^k * r^s) ≤ C := by
  have hs := polynomial_geometric_summable hr hr1 k
  refine ⟨∑' s : ℕ, (s : ℝ)^k * r^s, ?_, ?_⟩
  · exact tsum_nonneg fun _ => by positivity
  · intro N
    exact hs.sum_le_tsum (range N) fun _ _ => by positivity

/-- Vanishing normalized candidate mass once the positive surplus multiplier goes to zero.
The arbitrary cutoffs can vary with n. -/
theorem candidate_mass_vanish {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (t : ℕ → ℝ) (ht0 : ∀ᶠ n in atTop, 0 ≤ t n)
    (ht : Tendsto t atTop (𝓝 0))
    (sizeCut excessCut : ℕ → ℕ) :
    Tendsto (fun n : ℕ =>
      (∑ s ∈ range (sizeCut n), (s : ℝ) * r^s) *
      (∑ H ∈ range (excessCut n), t n ^ (1+H))) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := weighted_geometric_bound hr hr1 1
  have ht1 : ∀ᶠ n in atTop, t n ≤ 1/2 :=
    ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))
  have hh : Tendsto (fun n : ℕ => C * (2 * t n)) atTop (𝓝 0) := by
    simpa using (ht.const_mul 2).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [ht0] with n hn
    positivity
  · filter_upwards [ht0, ht1] with n hn0 hn1
    have hs : (∑ s ∈ range (sizeCut n), (s : ℝ) * r^s) ≤ C := by
      simpa using hbound (sizeCut n)
    have hg : (∑ H ∈ range (excessCut n), t n ^ (1+H)) ≤ 2*t n := by
      have hgeom := geom_tail_bound hn0 (lt_of_le_of_lt hn1 (by norm_num))
        (excessCut n) 1
      refine hgeom.trans ?_
      simp only [pow_one]
      apply (div_le_iff₀ (by linarith : 0 < 1-t n)).2
      nlinarith [mul_nonneg hn0 (show 0 ≤ 1-2*t n by linarith)]
    exact mul_le_mul hs hg (by positivity) hC

/-- If all candidate counts for each size/excess bucket satisfy the stated quantitative
encoding estimate, the actual random-test union probability has its geometric upper bound.
The hypothesis is deliberately the finite combinatorial count, not an axiom of existence of
an encoding. -/
theorem certificate_grid_bound {ι κ : Type*} (u : Set ι)
    {d n : ℕ} {c ν R : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hν : 0 ≤ ν) (_hR : 0 ≤ R)
    (N K a b : ℕ) (F : ℕ → ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, (↑(T w) : Set ι) ⊆ u)
    (hcard : ∀ i < N, ∀ j < K, ∀ w ∈ F i j,
      (T w).card = d*(a+i)+(b+j))
    (hcount : ∀ i < N, ∀ j < K,
      ((F i j).card : ℝ) ≤ (n : ℝ)^(a+i+1) * ν^(a+i) * R^(b+j)) :
    (setBernoulli u (scaledParam d c n)).real
      (⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, testEvent (T w)) ≤
      (n : ℝ) * ∑ i ∈ range N, ∑ j ∈ range K,
        (ν*c^d)^(a+i) * (R*(scaledParam d c n : ℝ))^(b+j) := by
  have hpoint : ∀ i < N, ∀ j < K,
      (setBernoulli u (scaledParam d c n)).real (⋃ w ∈ F i j, testEvent (T w)) ≤
        (n : ℝ) * ((ν*c^d)^(a+i) * (R*(scaledParam d c n : ℝ))^(b+j)) := by
    intro i hi j hj
    refine (test_certificate_count_bound u (scaledParam d c n) (F i j) T
      (d*(a+i)+(b+j)) (hT i hi j hj) (fun w hw => (hcard i hi j hj w hw).ge)).trans ?_
    refine (mul_le_mul_of_nonneg_right (hcount i hi j hj) (pow_nonneg (scaledParam d c n).property.1 _)).trans_eq ?_
    calc
      _ = ((n : ℝ)^(a+i+1) * (scaledParam d c n : ℝ)^(d*(a+i)+(b+j))) *
          (ν^(a+i) * R^(b+j)) := by ring
      _ = (n : ℝ) * ((ν*c^d)^(a+i) * (R*(scaledParam d c n : ℝ))^(b+j)) := by
        rw [merger_density hd hn hc hc1]
        rw [mul_pow, mul_pow]
        ring
  calc
    _ ≤ (∑ i ∈ range N, (setBernoulli u (scaledParam d c n)).real
        (⋃ j ∈ range K, ⋃ w ∈ F i j, testEvent (T w))) := measureReal_biUnion_finset_le _ _
    _ ≤ (∑ i ∈ range N, ∑ j ∈ range K,
        (setBernoulli u (scaledParam d c n)).real (⋃ w ∈ F i j, testEvent (T w))) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ (∑ i ∈ range N, ∑ j ∈ range K,
        (n : ℝ) * ((ν*c^d)^(a+i) * (R*(scaledParam d c n : ℝ))^(b+j))) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        hpoint i (mem_range.mp hi) j (mem_range.mp hj)
    _ = _ := by simp only [Finset.mul_sum]


/-- A size cutoff above a constant times log(n) beats the ambient-label cost n,
uniformly in the surplus cutoff. -/
theorem oversize_grid_vanish {r B : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hB : 1 + B * Real.log r < 0) (t : ℕ → ℝ)
    (ht0 : ∀ᶠ n in atTop, 0 ≤ t n) (ht : Tendsto t atTop (𝓝 0))
    (N K : ℕ → ℕ) (b : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      ∑ i ∈ range (N n), ∑ j ∈ range (K n),
        r ^ (⌈B * Real.log (n : ℝ)⌉₊ + i) * t n ^ (b+j)) atTop (𝓝 0) := by
  have hcut := logarithmic_geometric_cutoff hr hr1 1 (by simpa using hB)
  have hcut' : Tendsto (fun n : ℕ =>
      (n : ℝ) * r ^ ⌈B * Real.log (n : ℝ)⌉₊ * (2 / (1-r))) atTop (𝓝 0) := by
    simpa using hcut.mul_const (2 / (1-r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcut' ?_ ?_
  · filter_upwards [ht0] with n hn
    positivity
  · filter_upwards [ht0, ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n h0 h1
    have hg := double_geom_bound hr.le hr1 h0 (show t n < 1 by linarith)
      (N n) (K n) ⌈B * Real.log (n : ℝ)⌉₊ b
    have htb : t n ^ b / (1 - t n) ≤ 2 := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - t n)).2
      calc
        t n ^ b ≤ 1 := pow_le_one₀ h0 (by linarith)
        _ ≤ 2 * (1 - t n) := by linarith
    calc
      _ ≤ (n : ℝ) * ((r ^ ⌈B * Real.log (n : ℝ)⌉₊ / (1-r)) *
        (t n ^ b / (1-t n))) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (n : ℝ) * ((r ^ ⌈B * Real.log (n : ℝ)⌉₊ / (1-r)) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htb (by positivity)) (by positivity)
      _ = _ := by ring

/-- Rooted witnesses with at least one extra test have vanishing total probability. -/
theorem rooted_grid_vanish {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (t : ℕ → ℝ) (ht0 : ∀ᶠ n in atTop, 0 ≤ t n) (ht : Tendsto t atTop (𝓝 0))
    (N K : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ∑ i ∈ range (N n), ∑ j ∈ range (K n),
        r ^ i * t n ^ (1+j)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (2 / (1-r)) * t n) atTop (𝓝 0) := by
    simpa using ht.const_mul (2 / (1-r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [ht0] with n hn
    positivity
  · filter_upwards [ht0, ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))] with n h0 h1
    have hg := double_geom_bound hr hr1 h0 (show t n < 1 by linarith)
      (N n) (K n) 0 1
    simp only [Nat.zero_add, pow_zero, pow_one] at hg
    have htb : t n / (1 - t n) ≤ 2 * t n := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - t n)).2
      nlinarith [mul_nonneg h0 (show 0 ≤ 1-2*t n by linarith)]
    calc
      _ ≤ 1 / (1-r) * (t n / (1-t n)) := hg
      _ ≤ 1 / (1-r) * (2 * t n) := mul_le_mul_of_nonneg_left htb (by positivity)
      _ = _ := by ring

/-- Finite rooted first moment with no extra ambient label. The positive excess is
one genuine new test after conditioning on the root boundary. -/
theorem rooted_certificate_grid_bound {ι κ : Type*} (u : Set ι)
    {d n : ℕ} {c ν R : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (N K : ℕ) (F : ℕ → ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ i < N, ∀ j < K, ∀ w ∈ F i j, (↑(T w) : Set ι) ⊆ u)
    (hcard : ∀ i < N, ∀ j < K, ∀ w ∈ F i j,
      d*i+1+j ≤ (T w).card)
    (hcount : ∀ i < N, ∀ j < K,
      ((F i j).card : ℝ) ≤ (n : ℝ)^i * ν^i * R^(1+j)) :
    (setBernoulli u (scaledParam d c n)).real
      (⋃ i ∈ range N, ⋃ j ∈ range K, ⋃ w ∈ F i j, testEvent (T w)) ≤
      ∑ i ∈ range N, ∑ j ∈ range K,
        (ν*c^d)^i * (R*(scaledParam d c n : ℝ))^(1+j) := by
  have hpoint : ∀ i < N, ∀ j < K,
      (setBernoulli u (scaledParam d c n)).real (⋃ w ∈ F i j, testEvent (T w)) ≤
        (ν*c^d)^i * (R*(scaledParam d c n : ℝ))^(1+j) := by
    intro i hi j hj
    refine (test_certificate_count_bound u (scaledParam d c n) (F i j) T
      (d*i+1+j) (hT i hi j hj) (hcard i hi j hj)).trans ?_
    refine (mul_le_mul_of_nonneg_right (hcount i hi j hj)
      (pow_nonneg (scaledParam d c n).property.1 _)).trans_eq ?_
    calc
      _ = ((n : ℝ)^i * (scaledParam d c n : ℝ)^(d*i+(1+j))) * (ν^i * R^(1+j)) := by
        rw [← Nat.add_assoc]; ring
      _ = _ := by
        rw [density_cancel hd hn hc hc1, mul_pow, mul_pow]
        ring
  calc
    _ ≤ (∑ i ∈ range N, (setBernoulli u (scaledParam d c n)).real
        (⋃ j ∈ range K, ⋃ w ∈ F i j, testEvent (T w))) := measureReal_biUnion_finset_le _ _
    _ ≤ (∑ i ∈ range N, ∑ j ∈ range K,
        (setBernoulli u (scaledParam d c n)).real (⋃ w ∈ F i j, testEvent (T w))) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      hpoint i (mem_range.mp hi) j (mem_range.mp hj)


/-- The positional factor in the entropy count can have any fixed polylogarithmic growth. -/
theorem polylog_test_factor_tendsto_zero {d : ℕ} {c : ℝ} (hd : 0 < d)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (C : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => C * (Real.log (n : ℝ))^k * (scaledParam d c n : ℝ))
      atTop (𝓝 0) := by
  have h := (polylog_scaledParam_tends_zero hd hc hc1 k).const_mul C
  simpa only [mul_zero, mul_assoc] using h

/-- Actual oversized-certificate failure probability, with a positive logarithmic cutoff,
at either critical-density scale. Only the combinatorial encoding cardinalities are input. -/
theorem oversized_certificates_vanish {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) {d : ℕ} {c ν B C : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hC : 0 ≤ C) (hr : 0 < ν*c^d) (hr1 : ν*c^d < 1)
    (hB : 1 + B * Real.log (ν*c^d) < 0)
    (k b : ℕ) (N K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(T n w) : Set (ι n)) ⊆ u n)
    (hcard : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (T n w).card = d*(⌈B * Real.log (n : ℝ)⌉₊+i)+(b+j))
    (hcount : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n,
      ((F n i j).card : ℝ) ≤
        (n : ℝ)^(⌈B * Real.log (n : ℝ)⌉₊+i+1) *
        ν^(⌈B * Real.log (n : ℝ)⌉₊+i) * (C*(Real.log (n : ℝ))^k)^(b+j)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam d c n)).real
      (⋃ i ∈ range (N n), ⋃ j ∈ range (K n), ⋃ w ∈ F n i j, testEvent (T n w))) atTop (𝓝 0) := by
  let t (n : ℕ) := C*(Real.log (n : ℝ))^k * (scaledParam d c n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := polylog_test_factor_tendsto_zero hd hc hc1 C k
  have h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ C*(Real.log (n : ℝ))^k := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg hC (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _)
  have ht0 : ∀ᶠ n in atTop, 0 ≤ t n := h0.mono fun n hn =>
    mul_nonneg hn (scaledParam d c n).property.1
  have hν : 0 ≤ ν := by
    by_contra! hν
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hν.le (pow_nonneg hc d))) hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (oversize_grid_vanish hr hr1 hB t ht0 ht N K b)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h0, hT, hcard, hcount, eventually_ge_atTop 1] with n h0n hTn hcardn hcountn hn
  exact certificate_grid_bound (u n) hd hn hc hc1 hν h0n (N n) (K n)
    ⌈B * Real.log (n : ℝ)⌉₊ b (F n) (T n) hTn hcardn hcountn

/-- Actual rooted-certificate probability tends to zero under the sharp geometric
count, with arbitrary polylogarithmic positions in positive-excess terms. -/
theorem rooted_certificates_vanish {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) {d : ℕ} {c ν C : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hC : 0 ≤ C) (hr : 0 ≤ ν*c^d) (hr1 : ν*c^d < 1)
    (k : ℕ) (N K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(T n w) : Set (ι n)) ⊆ u n)
    (hcard : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      d*i+1+j ≤ (T n w).card)
    (hcount : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n,
      ((F n i j).card : ℝ) ≤ (n : ℝ)^i * ν^i * (C*(Real.log (n : ℝ))^k)^(1+j)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam d c n)).real
      (⋃ i ∈ range (N n), ⋃ j ∈ range (K n), ⋃ w ∈ F n i j, testEvent (T n w))) atTop (𝓝 0) := by
  let t (n : ℕ) := C*(Real.log (n : ℝ))^k * (scaledParam d c n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := polylog_test_factor_tendsto_zero hd hc hc1 C k
  have ht0 : ∀ᶠ n in atTop, 0 ≤ t n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_nonneg (mul_nonneg hC (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn)) _))
      (scaledParam d c n).property.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rooted_grid_vanish hr hr1 t ht0 ht N K)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hT, hcard, hcount, eventually_ge_atTop 1] with n hTn hcardn hcountn hn
  exact rooted_certificate_grid_bound (u n) hd hn hc hc1 (N n) (K n)
    (F n) (T n) hTn hcardn hcountn

/-- Existence of a geometric slack below the critical LM/flag constants. -/
theorem exists_entropy_slack {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ r * Real.exp ε < 1 := by
  let ε := -(Real.log r) / 2
  have hl := Real.log_neg hr hr1
  refine ⟨ε, by dsimp [ε]; linarith, ?_⟩
  rw [← Real.exp_log hr, ← Real.exp_add, ← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  dsimp [ε]
  linarith


/-- Strict positive-surplus hierarchy first moment at size s. The entropy factor
s^k is charged only per excess test. At d=2 and minimum excess 2, the prefactor
n p² is constant; at d=3, divide by n to bound the exceptional label fraction. -/
theorem strict_merger_size_bound {d n : ℕ} {c ν C : ℝ} (hd : 0 < d)
    (hn : 1 ≤ n) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (s k b K : ℕ) (ht : C*(s : ℝ)^k*(scaledParam d c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, (n : ℝ)^(s+1) * ν^s *
      (C*(s : ℝ)^k)^(b+j) * (scaledParam d c n : ℝ)^(d*s+b+j)) ≤
      2*(n : ℝ)*(ν*c^d)^s * (C*(s : ℝ)^k*(scaledParam d c n : ℝ))^b := by
  let t := C*(s : ℝ)^k*(scaledParam d c n : ℝ)
  have ht0 : 0 ≤ t := mul_nonneg (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _))
    (scaledParam d c n).property.1
  have hgeom := geom_tail_bound ht0 (show t < 1 by dsimp [t]; linarith) K b
  have htb : t^b / (1-t) ≤ 2*t^b := by
    apply (div_le_iff₀ (by dsimp [t]; linarith : 0 < 1-t)).2
    have h1 : 0 ≤ 1-2*t := by dsimp [t]; linarith
    nlinarith [mul_nonneg (pow_nonneg ht0 b) h1]
  calc
    _ = (n : ℝ)*(ν*c^d)^s * ∑ j ∈ range K, t^(b+j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_assoc]
      calc
        _ = ((n : ℝ)^(s+1)*(scaledParam d c n : ℝ)^(d*s+(b+j))) *
            (ν^s*(C*(s : ℝ)^k)^(b+j)) := by ring
        _ = _ := by rw [merger_density hd hn hc hc1, mul_pow]; dsimp [t]; rw [mul_pow]; ring
    _ ≤ (n : ℝ)*(ν*c^d)^s * (2*t^b) :=
      mul_le_mul_of_nonneg_left (hgeom.trans htb)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hν (pow_nonneg hc d)) _))
    _ = _ := by ring

/-- Exact fixed-size expected candidate bound for the LM strict-merger budget. -/
theorem lm_strict_merger_size_bound {n : ℕ} {c ν C : ℝ}
    (hn : 1 ≤ n) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hν : 0 ≤ ν) (hC : 0 ≤ C)
    (s k K : ℕ) (ht : C*(s : ℝ)^k*(scaledParam 2 c n : ℝ) ≤ 1/2) :
    (∑ j ∈ range K, (n : ℝ)^(s+1)*ν^s*
      (C*(s : ℝ)^k)^(2+j)*(scaledParam 2 c n : ℝ)^(2*s+2+j)) ≤
      (2*C^2*c^2)*(s : ℝ)^(2*k)*(ν*c^2)^s := by
  refine (strict_merger_size_bound (by norm_num) hn hc hc1 hν hC s k 2 K ht).trans_eq ?_
  rw [mul_pow, mul_pow, scaledParam_pow (by norm_num) hn hc hc1, pow_mul]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- For large n, a near-density threshold of d - β/log n has a constant
geometric penalty exp(β/d + o(1)) per label. This is the exact terminal-margin
calculation, including the integer ceiling. -/
theorem near_density_ceiling_bound {d n : ℕ} {c β : ℝ} (hd : 0 < d) (hn : 1 < n)
    (hc : 0 < c) (hc1 : c ≤ 1) (q : ℕ) :
    (n : ℝ)^q * (scaledParam d c n : ℝ)^⌈((d : ℝ)-β/Real.log (n : ℝ))*(q : ℝ)⌉₊ ≤
      (c^d * Real.exp (β/(d : ℝ) - β*Real.log c/Real.log (n : ℝ)))^q := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn')
  have hdp : (d : ℝ) ≠ 0 := by positivity
  have hco := scaledParam_coe (by omega : 1 ≤ n) hc.le hc1 (d := d)
  have hp : 0 < (scaledParam d c n : ℝ) := by rw [hco]; positivity
  let x := ((d : ℝ)-β/Real.log (n : ℝ))*(q : ℝ)
  calc
    _ ≤ (n : ℝ)^q * (scaledParam d c n : ℝ)^x := by
      rw [← Real.rpow_natCast (scaledParam d c n : ℝ)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp
        (scaledParam d c n).property.2 (Nat.le_ceil x)) (by positivity)
    _ = _ := by
      rw [hco, ← Real.rpow_natCast (n : ℝ) q, Real.rpow_def_of_pos hnp,
        Real.rpow_def_of_pos (by positivity : 0 < c*(n : ℝ)^(-(1/(d : ℝ)))),
        Real.log_mul (ne_of_gt hc) (by positivity),
        Real.log_rpow hnp, ← Real.exp_add]
      rw [mul_pow, ← Real.rpow_natCast c d, Real.rpow_def_of_pos hc,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      dsimp [x]
      field_simp
      ring

end RandomThresholds
