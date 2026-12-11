module

public import TopologicalFLM.NearOrthogonal
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import TopComb.SphericalCodes.Covering
public import TopologicalFLM.Rips

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips

open Examples Metric InnerProductGeometry
open scoped NNReal
variable {d : ℕ} {r : ℝ}

theorem enlarged_packing (hr : r < Real.pi) (hr' : Real.pi/2 ≤ r)
    (h : r ≤ Real.pi/2 + 5/(8*Real.sqrt ((d : ℝ)+1))) :
    (packing d (Real.pi-r) : ℝ) ≤ 64*((d : ℝ)+1)/39 := by
  let n := (d : ℝ)+1
  let a := -Real.cos r
  have hn : 0 < n := by unfold n; positivity
  have eq : a = Real.sin (r-Real.pi/2) := by simp [Real.sin_sub,a]
  have hpos : 0 ≤ a := by rw [eq]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have ha : a ≤ 5/(8*Real.sqrt n) := by rw [eq]; exact (Real.sin_le (by linarith)).trans (by linarith)
  have hs : n*a^2 ≤ 25/64 := by
    have hp := pow_le_pow_left₀ hpos ha 2
    rw [div_pow,mul_pow,Real.sq_sqrt hn.le,le_div_iff₀ (by positivity)] at hp
    linarith
  have hb : n*a^2 < 1 := by linarith
  apply (packing_welch hr hb).trans
  change n*(1-a^2)/(1-n*a^2) ≤ 64*n/39
  rw [div_le_iff₀ (sub_pos.mpr hb)]
  nlinarith [mul_le_mul_of_nonneg_left hs hn.le,mul_nonneg hn.le (sq_nonneg a)]

/-- Polynomial bound at the near-orthogonal scale (following (53)).
The log argument grows linearly with dimension. -/
theorem near_whole (d : ℕ) (hr : r < Real.pi) (h : Real.pi/2 ≤ r)
    (hb : r ≤ Real.pi/2 + 1/(2*Real.sqrt ((d : ℝ)+1))) :
    index (action (whole d) hr (by linarith [Real.pi_pos])) ≤
      ↑((256/39)*((d : ℝ)+1)^3*Real.log (258*((d : ℝ)+1))^2 : ℝ) := by
  let n := (d : ℝ)+1
  let s := Real.sqrt n
  have hn : 1 ≤ n := by unfold n; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr hn
  have hs' : s ≤ n := by nlinarith [Real.sq_sqrt (show 0 ≤ n by positivity)]
  let ε := 1/(16*s)
  have he : 0 < ε := by unfold ε; positivity
  have hsc : r + 2*ε ≤ Real.pi/2 + 5/(8*s) := by
    change r ≤ Real.pi/2 + 1/(2*s) at hb
    unfold ε; ring_nf at hb ⊢; linarith
  have hl : 5/(8*s) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht : r+2*ε < Real.pi := by linarith [Real.pi_gt_three]
  have hp := enlarged_packing (d := d) ht (by linarith) hsc
  rw [sub_add_eq_sub_sub] at hp
  have hc := covering_volumetric (d := d) he
  have pos : (1 : ℝ) ≤ covering d ε := Nat.one_le_cast.mpr (covering_pos he)
  have upper : 2*(covering d ε : ℝ) ≤ (258*n)^(d+1) := by
    calc
      _ ≤ 2^(d+1)*(1+8/ε)^(d+1) := by
        gcongr
        rw [pow_succ]; nlinarith [one_le_pow₀ (n := d) (show (1 : ℝ) ≤ 2 by norm_num)]
      _ ≤ _ := by
        rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
        unfold ε; rw [one_div,div_inv_eq_mul]; linarith
  have hh := Real.log_le_log (by positivity) upper
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  have hlog := Real.log_nonneg (show 1 ≤ 2*(covering d ε : ℝ) by linarith)
  apply (whole_sphere d hr _ he (by linarith)).trans
  rw [WithTop.coe_le_coe]
  calc
    _ ≤ 4*(64*n/39)*(n*Real.log (258*n))^2 := by gcongr
    _ = _ := by unfold n; ring
end TopologicalFLM.Rips
