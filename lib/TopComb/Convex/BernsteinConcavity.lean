module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first coefficients of a polynomial with concave n-th root

Let F have Bernstein coefficients p₀, …, pₙ. If the n-th root of F is concave
on the unit interval, then p₁² ≥ p₀ p₂. With t = u/(1+u), the function
(1+u) F(t)^(1/n) is concave on the positive ray. We compare its n-th power
with that of its tangent at zero.
-/

@[expose] public section
noncomputable section
open Finset Set Filter Topology

namespace TopComb.Bernstein

variable {n : ℕ} {p : ℕ → ℝ} {F : ℝ → ℝ}

/-- The polynomial in the variable u after homogenization. -/
def series (n : ℕ) (p : ℕ → ℝ) (u : ℝ) :=
  ∑ k ∈ Finset.range (n+1), p k * n.choose k * u^k

private theorem expansion (hn : 2 ≤ n) (p : ℕ → ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ u : ℝ, series n p u =
      p 0 + p 1 * n * u + p 2 * n.choose 2 * u^2 + u^3 * R u := by
  let f (k : ℕ) := p k * n.choose k
  refine ⟨fun u => ∑ i ∈ Finset.range (n-2), f (i+3)*u^i, by fun_prop, ?_⟩
  intro u
  change (∑ k ∈ Finset.range (n+1), f k * u^k) = _
  rw [show n+1 = (n-2)+1+1+1 by omega, sum_range_succ', sum_range_succ',
    sum_range_succ', mul_sum]
  have he (i : ℕ) : f (i+1+1+1)*u^(i+1+1+1) = u^3*(f (i+3)*u^i) := by
    rw [show i+1+1+1 = i+3 by omega, pow_add]
    ring
  simp_rw [he]
  simp only [f, Nat.zero_add,Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
  ring

private theorem series_change (hF : ∀ t ∈ Set.Icc (0:ℝ) 1, F t =
    ∑ k ∈ Finset.range (n+1), p k * n.choose k * t^k * (1-t)^(n-k))
    {u : ℝ} (hu : 0 ≤ u) :
    (1+u)^n * F (u/(1+u)) = series n p u := by
  have hu' : 0 < 1+u := by positivity
  have ht : u/(1+u) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hu').mpr (by linarith)⟩
  rw [hF _ ht, series, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show 1-u/(1+u) = 1/(1+u) by field_simp; ring, div_pow, div_pow,
    show (1+u)^n = (1+u)^k*(1+u)^(n-k) by rw [← pow_add,Nat.add_sub_of_le hkn]]
  field_simp
  simp

private def root (n : ℕ) (F : ℝ → ℝ) (u : ℝ) :=
  (1+u) * F (u/(1+u)) ^ (n:ℝ)⁻¹

private theorem secant (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) fun t => F t ^ (n:ℝ)⁻¹)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u * (root n F v - root n F 0) ≤ v * (root n F u - root n F 0) := by
  have hv := hu.trans huv
  have hv' : 0 < 1+v := by positivity
  let a := (v-u)/(v*(1+u))
  let b := u*(1+v)/(v*(1+u))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr huv.le) (by positivity)
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a+b=1 := by unfold a b; field_simp; ring
  have ht : v/(1+v) ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hv').mpr (by linarith)⟩
  have h := hc.2 (left_mem_Icc.mpr zero_le_one) ht ha hb hab
  simp only [smul_eq_mul, mul_zero,zero_add] at h
  rw [show b*(v/(1+v)) = u/(1+u) by unfold b; field_simp] at h
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ v*(1+u) by positivity)
  rw [mul_add, ← mul_assoc, show v*(1+u)*a = v-u by unfold a; field_simp,
    ← mul_assoc (v*(1+u)) b, show v*(1+u)*b = u*(1+v) by unfold b; field_simp] at h'
  simp only [root, add_zero, zero_div, one_mul]
  linarith

private theorem tangent (hn : 2 ≤ n) (hp : 0 < p 0)
    {Y : ℝ → ℝ} (hy : ∀ u, 0 ≤ u → 0 ≤ Y u)
    (he : ∀ u, 0 ≤ u → series n p u = p 0 * (Y u)^n)
    (hs : ∀ u v, 0 < u → u < v → u * (Y v-1) ≤ v * (Y u-1))
    {v : ℝ} (hv : 0 < v) : Y v ≤ 1 + (p 1 / p 0) * v := by
  obtain ⟨R,hR,h⟩ := expansion hn p
  let H (u : ℝ) := v * (p 1 * n + p 2 * n.choose 2 * u + u^2 * R u)
  have hl : Tendsto H (𝓝[>] 0) (𝓝 (v * (p 1 * n))) := by
    have hc : Continuous H := by unfold H; fun_prop
    simpa [H] using ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hbound : p 0 * n * (Y v-1) ≤ v * (p 1 * n) := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)] with u hu huv
    have hu' : 0 < u := hu
    have hpow := one_add_mul_le_pow (show -2 ≤ Y u-1 by linarith [hy u hu'.le]) n
    rw [add_sub_cancel] at hpow
    have hpu : p 0 * (1+n*(Y u-1)) ≤ series n p u :=
      (mul_le_mul_of_nonneg_left hpow hp.le).trans_eq (he u hu'.le).symm
    apply le_of_mul_le_mul_left _ hu'
    unfold H
    rw [h] at hpu
    linear_combination p 0 * n * hs u v hu' huv + v * hpu
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd : p 0 * (Y v - 1) ≤ p 1 * v := by
    apply le_of_mul_le_mul_left _ hn'
    linarith
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith

private theorem compare_series (hn : 2 ≤ n) (hp : 0 < p 0)
    {Y : ℝ → ℝ} (hy : ∀ u, 0 ≤ u → 0 ≤ Y u)
    (he : ∀ u, 0 ≤ u → series n p u = p 0 * (Y u)^n)
    (hs : ∀ u v, 0 < u → u < v → u * (Y v-1) ≤ v * (Y u-1)) :
    p 0 * p 2 ≤ (p 1)^2 := by
  let q (i : ℕ) := p 0 * (p 1 / p 0)^i
  have hq : ∀ u : ℝ, series n q u = p 0 * (1 + p 1 / p 0 * u)^n := by
    intro u
    rw [add_comm, add_pow, series, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_pow,one_pow]
    unfold q
    ring
  obtain ⟨R,hR,h⟩ := expansion hn p
  obtain ⟨S,hS,h'⟩ := expansion hn q
  have step (f : ℝ → ℝ) (hf : Continuous f) (a : ℝ) :
      Tendsto (fun u => a + u*f u) (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous (fun u => a + u*f u) := by fun_prop
    simpa using ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hle : p 2 * n.choose 2 ≤ q 2 * n.choose 2 := by
    refine le_of_tendsto_of_tendsto (step R hR _) (step S hS _) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0 < u := hu
    have hcomp : series n p u ≤ series n q u := by
      rw [he _ hu'.le,hq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy u hu'.le)
        (tangent hn hp hy he hs hu') n) hp.le
    rw [h,h',show q 0 = p 0 by simp [q],show q 1 = p 1 by simp [q, mul_div_cancel₀ _ hp.ne']] at hcomp
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu')
    linarith
  have hc : (0:ℝ) < n.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos hn)
  have hh := le_of_mul_le_mul_right hle hc
  unfold q at hh
  field_simp at hh
  linarith

/-- The first log-concavity inequality for Bernstein coefficients of a function
with concave n-th root. The degree is at least two. -/
theorem first_log_concave (hn : 2 ≤ n) (hp : 0 < p 0)
    (hnn : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ F t)
    (hc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) fun t => F t ^ (n:ℝ)⁻¹)
    (hF : ∀ t ∈ Set.Icc (0:ℝ) 1, F t =
      ∑ k ∈ Finset.range (n+1), p k * n.choose k * t^k * (1-t)^(n-k)) :
    p 0 * p 2 ≤ (p 1)^2 := by
  have hn' : n ≠ 0 := by omega
  have hrt (u : ℝ) (hu : 0 ≤ u) :
      0 ≤ root n F u ∧ (root n F u)^n = series n p u := by
    have ht : u/(1+u) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity : 0 < 1+u)).mpr (by linarith)⟩
    unfold root
    refine ⟨mul_nonneg (by positivity) (Real.rpow_nonneg (hnn _ ht) _),?_⟩
    rw [mul_pow,Real.rpow_inv_natCast_pow (hnn _ ht) hn',series_change hF hu]
  have hr0 : (root n F 0)^n = p 0 := by
    obtain ⟨R,_,h⟩ := expansion hn p
    rw [(hrt 0 le_rfl).2,h]
    ring
  have hpos : 0 < root n F 0 := (hrt 0 le_rfl).1.lt_of_ne fun e => by
    rw [← e,zero_pow hn'] at hr0
    exact hp.ne hr0
  refine compare_series hn hp (Y := fun u => root n F u / root n F 0)
    (fun u hu => div_nonneg (hrt u hu).1 hpos.le) ?_ ?_
  · intro u hu
    rw [div_pow,hr0,(hrt u hu).2,mul_div_cancel₀ _ hp.ne']
  · intro u v hu huv
    have h := secant hc hu huv
    field_simp
    linarith

end TopComb.Bernstein
