import RandomThresholds.LocalGlobalMetricParameters
import RandomThresholds.LocalGlobalRoleEntropy

/-! Exact scalar parameters for the genuine marked flag component
margin, including the extra cut and marked-face overhead. -/
set_option autoImplicit false
namespace RandomThresholds.LocalGlobal
open Filter Topology
noncomputable section

theorem eventually_flag_margin {β B : ℝ} (hβ : 0<β) :
    ∃ A : ℕ, 1≤A ∧ ∀ᶠ n : ℕ in atTop,
      let q0 := A*logarithmicLength n
      0<q0 ∧ 8*q0≤metricMargin (8*A) n ∧ 32*q0≤metricFreeze (11*A) n ∧
      B*Real.log (n:ℝ)≤(q0:ℝ) ∧
      1/(metricMargin (8*A) n:ℝ)+3/(8*(q0:ℝ))≤β/Real.log (n:ℝ) ∧
      β/Real.log (n:ℝ)≤3 := by
  obtain ⟨A,hA,h⟩ := eventually_lm_margin (B:=B) hβ
  refine ⟨A,hA,?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,hlog.eventually_ge_atTop (β+1),eventually_logarithmicLength_pos] with n hn hln hl
  dsimp only at hn ⊢
  obtain ⟨hq,hR,hF,hB,hε⟩ := hn
  have h1 : 8*(A*logarithmicLength n)≤metricMargin (8*A) n := by
    simpa only [metricMargin,Nat.mul_assoc] using Nat.mul_le_mul_left 8 hR
  have h2 : 32*(A*logarithmicLength n)≤metricFreeze (11*A) n := by
    unfold metricFreeze
    calc
      _ = (32*A)*logarithmicLength n := by ring
      _ ≤ (33*A)*logarithmicLength n := by gcongr; norm_num
      _ = _ := by ring
  have hqR : (0:ℝ)<(A*logarithmicLength n:ℕ) := by exact_mod_cast hq
  have hRpos : (0:ℝ)<metricMargin A n := by exact_mod_cast hq.trans_le hR
  have hR8 : metricMargin A n≤metricMargin (8*A) n := by
    unfold metricMargin
    gcongr
    omega
  have hr1 : 1/(metricMargin (8*A) n:ℝ)≤1/(metricMargin A n:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hRpos (by exact_mod_cast hR8)
  have hr2 : 3/(8*((A*logarithmicLength n:ℕ):ℝ))≤3/((A*logarithmicLength n:ℕ):ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hqR (by linarith)
  refine ⟨hq,h1,h2,hB,(add_le_add hr1 hr2).trans hε,?_⟩
  apply (div_le_iff₀ (show 0<Real.log (n:ℝ) by linarith)).mpr
  linarith

/-- The exact marked cap budget's free-edge, erased-leaf and constant
overheads are a small fraction of the true support vertex count. -/
def flagSmallRoleAllowance (R L q f : ℕ) : ℕ := 3*(8*q/R)+9+f/(L+1)

theorem flag_smallRoleAllowance_mul_logLength {A D n q f : ℕ}
    (hA : 1≤A) (hD : 1≤D) (hl : 1≤logarithmicLength n)
    (hq : A*logarithmicLength n≤q) (hf : f≤4*q) :
    flagSmallRoleAllowance (metricMargin (8*A) n) (metricDisk D n) q f*
      logarithmicLength n≤16*q := by
  let l := logarithmicLength n
  let R := metricMargin (8*A) n
  let L := metricDisk D n
  have hql : l≤q := (by nlinarith : l≤A*l).trans hq
  have hRl : 8*l≤R := by
    dsimp [R,metricMargin]
    change 8*l≤8*A*l^2
    nlinarith [Nat.mul_le_mul_left l hA]
  have hR0 : 0<R := by omega
  have hRdiv : (8*q/R)*R≤8*q := Nat.div_mul_le_self _ _
  have hRd : (8*q/R)*l≤q := by
    have h := Nat.mul_le_mul_left (8*q/R) hRl
    nlinarith
  have hLl : l≤L+1 := by dsimp [L,metricDisk]; nlinarith
  have hLd : (f/(L+1))*l≤f :=
    (Nat.mul_le_mul_left _ hLl).trans (Nat.div_mul_le_self _ _)
  unfold flagSmallRoleAllowance
  change (3*(8*q/R)+9+f/(L+1))*l≤16*q
  nlinarith

theorem flag_smallRoleAllowance_mul_log {A D n q f : ℕ}
    (hA : 1≤A) (hD : 1≤D) (hl : 1≤logarithmicLength n)
    (hq : A*logarithmicLength n≤q) (hf : f≤4*q) :
    (flagSmallRoleAllowance (metricMargin (8*A) n) (metricDisk D n) q f:ℝ)*
      Real.log (n:ℝ)≤16*q := by
  have h := flag_smallRoleAllowance_mul_logLength hA hD hl hq hf
  have hc : (flagSmallRoleAllowance (metricMargin (8*A) n) (metricDisk D n) q f:ℝ)*
      logarithmicLength n≤16*q := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans hc

/-- Combine the actual sheet cut budget H with all additional marks
using one total small allowance d. -/
theorem marked_roleAllowance_bound (K q H h d : ℕ) (hH : H≤h+d) :
    K*(H+Nat.sqrt (H*q))+d≤(K+1)*(h+d+Nat.sqrt ((h+d)*q)) := by
  have hs := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right q hH)
  have h1 := Nat.mul_le_mul_left K (Nat.add_le_add hH hs)
  nlinarith

#print axioms eventually_flag_margin
#print axioms flag_smallRoleAllowance_mul_log
#print axioms marked_roleAllowance_bound
end
end RandomThresholds.LocalGlobal
