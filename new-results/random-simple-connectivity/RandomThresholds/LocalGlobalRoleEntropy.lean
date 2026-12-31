import RandomThresholds.LocalGlobalMetricParameters
import Mathlib.Data.Nat.Sqrt

/-! The literal atlas overhead H+sqrt(Hq) times the logarithm of
the role range is paid by an arbitrarily small linear entropy cost
and a defect-dependent squared logarithm. -/
set_option autoImplicit false
namespace RandomThresholds
open Filter Topology
noncomputable section

theorem sqrt_role_entropy_absorb (q H : ℕ) {ε t : ℝ}
    (hε : 0<ε) (_ht : 0≤t) :
    ((H+Nat.sqrt (H*q):ℕ):ℝ)*t ≤
      ε*q+(H:ℝ)*(t+t^2/(4*ε)) := by
  by_cases hq : q=0
  · simp [hq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  let x : ℝ := q
  let y : ℝ := H
  let s : ℝ := Nat.sqrt (H*q)
  have hx : 0<x := by dsimp [x]; exact_mod_cast Nat.pos_of_ne_zero hq
  have hs : s^2≤y*x := by dsimp [s,y,x]; exact_mod_cast Nat.sqrt_le' (H*q)
  have hh : (s*t)*(4*ε*x) ≤ 4*ε^2*x^2+t^2*(y*x) := by
    nlinarith [sq_nonneg (2*ε*x-t*s),mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  have heq : (ε*x+y*t^2/(4*ε))*(4*ε*x)=4*ε^2*x^2+t^2*(y*x) := by
    field_simp
  have hst : s*t≤ε*x+y*t^2/(4*ε) :=
    le_of_mul_le_mul_right (hh.trans_eq heq.symm) (by positivity)
  push_cast
  change (y+s)*t≤ε*x+y*(t+t^2/(4*ε))
  calc
    _ = y*t+s*t := by ring
    _ ≤ y*t+(ε*x+y*t^2/(4*ε)) := add_le_add_right hst _
    _ = _ := by ring

/-- Uniform coefficient version used for the actual literal atlas
constants (no square-root loss in the exponential base). -/
theorem sqrt_role_entropy_absorb_scaled (q H : ℕ) {ε t C : ℝ}
    (hε : 0<ε) (ht : 1≤t) (hC : 0<C) :
    C*((H+Nat.sqrt (H*q):ℕ):ℝ)*t ≤
      ε*q+(C+C^2/(4*ε))*(H:ℝ)*t^2 := by
  have h := sqrt_role_entropy_absorb q H (div_pos hε hC) (show 0≤t by linarith)
  have h' := mul_le_mul_of_nonneg_left h hC.le
  have hqt : t≤t^2 := by nlinarith
  have hH : (0:ℝ)≤H := by positivity
  calc
    _ ≤ C*((ε/C)*q+(H:ℝ)*(t+t^2/(4*(ε/C)))) := by simpa only [mul_assoc] using h'
    _ = ε*q+C*(H:ℝ)*t+(C^2/(4*ε))*(H:ℝ)*t^2 := by
      field_simp
      ring
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_left hqt (mul_nonneg hC.le hH)
      nlinarith

/-- Free edges and other small-fraction role allowances cost no
fixed exponential loss. The exact positional penalty is sublogarithmic,
so a d≤Kq/log n contribution is absorbed into the arbitrary slack. -/
theorem eventually_role_entropy_small_fraction {C0 C ε κ K : ℝ}
    (hC0 : 0≤C0) (hC : 0<C) (hε : 0<ε) (hκ : 0<κ) (hK : 0<K) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ q H d : ℕ, ∀ t : ℝ,
      (d:ℝ)*Real.log (n:ℝ)≤K*q → 1≤t → t^2≤κ*smallBoundaryPenalty C0 n →
      C*((H+d+Nat.sqrt ((H+d)*q):ℕ):ℝ)*t≤
        ε*q+D*(H:ℝ)*smallBoundaryPenalty C0 n := by
  let D := (C+C^2/(4*(ε/2)))*κ
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  have hlim := smallBoundaryPenalty_over_log_tends_zero C0 hC0
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hδ : 0<ε/(2*D*K) := by positivity
  filter_upwards [hlim.eventually_le_const hδ,hlog.eventually_ge_atTop 1] with n hu hn
  intro q H d t hd ht hU
  have hL : 0<Real.log (n:ℝ) := by linarith
  have hbound := sqrt_role_entropy_absorb_scaled q (H+d) (show 0<ε/2 by positivity) ht hC
  have hδ' : smallBoundaryPenalty C0 n≤(ε/(2*D*K))*Real.log (n:ℝ) := (div_le_iff₀ hL).mp hu
  have hdU : D*(d:ℝ)*smallBoundaryPenalty C0 n≤(ε/2)*q := by
    calc
      _ ≤ D*(d:ℝ)*((ε/(2*D*K))*Real.log (n:ℝ)) :=
        mul_le_mul_of_nonneg_left hδ' (by positivity)
      _ = (ε/(2*K))*((d:ℝ)*Real.log (n:ℝ)) := by field_simp
      _ ≤ _ := by
        have hx := mul_le_mul_of_nonneg_left hd (show 0≤ε/(2*K) by positivity)
        exact hx.trans_eq (by field_simp)
  calc
    _ ≤ ε/2*q+(C+C^2/(4*(ε/2)))*((H+d:ℕ):ℝ)*t^2 := hbound
    _ ≤ ε/2*q+D*((H+d:ℕ):ℝ)*smallBoundaryPenalty C0 n := by
      have h1 := mul_le_mul_of_nonneg_left hU
        (show 0≤(C+C^2/(4*(ε/2)))*((H+d:ℕ):ℝ) by positivity)
      unfold D
      nlinarith
    _ ≤ _ := by push_cast; nlinarith

#print axioms eventually_role_entropy_small_fraction
#print axioms sqrt_role_entropy_absorb
#print axioms sqrt_role_entropy_absorb_scaled
end
end RandomThresholds
