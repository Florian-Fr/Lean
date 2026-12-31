import RandomThresholds.TopologyFlagWeightedGrids
import RandomThresholds.LocalGlobalFlagMetricParameters

/-! Uniform polynomial role cutoffs for exact finite actual flag grids,
and the logarithmic free-role allowance of the near-surface margin. -/
namespace RandomThresholds
open Finset Filter Topology LocalGlobal
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def flagLocalGridQ (n : ℕ) : ℕ := localChartCutoff n+1
def flagLocalGridH (n : ℕ) : ℕ := 5*(localChartCutoff n+1)^3

theorem flag_local_grid_caps {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop, localChartCutoff n≤crudeRoleCap β n ∧
      strictClassCutoff β n≤crudeRoleCap β n+1 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop (max 1 (1/β))] with n hn
  have hl : 1≤Real.log (n:ℝ) := (le_max_left _ _).trans hn
  have hm : 1≤localChartCutoff n := by
    unfold localChartCutoff
    have h := Nat.le_ceil ((Real.log (n:ℝ))^30)
    exact_mod_cast (one_le_pow₀ hl).trans h
  have hbl : 1/β≤Real.log (n:ℝ) := (le_max_right _ _).trans hn
  have hbc : 1≤⌈β*Real.log (n:ℝ)⌉₊ := by
    have hh := (div_le_iff₀ hβ).mp hbl
    have H := Nat.le_ceil (β*Real.log (n:ℝ))
    have h : (1:ℝ)≤⌈β*Real.log (n:ℝ)⌉₊ := by linarith
    exact_mod_cast h
  unfold crudeRoleCap strictClassCutoff
  exact ⟨by nlinarith,by nlinarith⟩

theorem flag_local_role_scale {M cap L q h D : ℕ} (hM : M≤cap) (hL : L≤cap+1)
    (hq : q≤M) (hh : h≤50*(M+1)^3) (hD : D≤mergerRoleBudget 126002 q h) :
    ((max (q+D) L:ℕ):ℝ)≤13000000*((cap:ℝ)+2)^4 := by
  let a := cap+2
  have ha : 1≤a := by dsimp [a]; omega
  have ha3 : a≤a^3 := le_self_pow₀ ha (by decide)
  have ha4 : a^3≤a^4 := pow_le_pow_right₀ ha (by decide)
  have hH : h≤50*a^3 := hh.trans (by gcongr; dsimp [a];omega)
  have hQ : q≤a := by dsimp [a];omega
  have hhq : h*q≤50*a^4 := by
    have hh' := Nat.mul_le_mul hH hQ
    nlinarith
  have hS : Nat.sqrt (h*q)≤50*a^4 := (Nat.sqrt_le_self _).trans hhq
  have hD' : D≤126002*(h+Nat.sqrt (h*q)) := hD
  have hD'' : D≤12600200*a^4 := by
    have hh' := hH.trans (Nat.mul_le_mul_left 50 ha4)
    omega
  have hL' : L≤a := by dsimp [a];omega
  have hQa4 : q≤a^4 := hQ.trans (ha3.trans ha4)
  have hLa4 : L≤a^4 := hL'.trans (ha3.trans ha4)
  have hMax : max (q+D) L≤13000000*a^4 := max_le_iff.mpr ⟨by omega,by omega⟩
  exact_mod_cast hMax

theorem flagSmall_grid_role_scale {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ q<flagLocalGridQ n,∀ j<flagLocalGridQ n,∀ H<flagLocalGridH n,
      ((max (q+flagSmallCodeBudget q j H) (strictClassCutoff β n):ℕ):ℝ)≤
        13000000*((crudeRoleCap β n:ℝ)+2)^4 := by
  filter_upwards [flag_local_grid_caps hβ] with n hn
  intro q hq j hj H hH
  have hq' : q≤localChartCutoff n := by unfold flagLocalGridQ at hq;omega
  have hj' : j≤localChartCutoff n := by unfold flagLocalGridQ at hj;omega
  have hM : localChartCutoff n+1≤(localChartCutoff n+1)^3 :=
    le_self_pow₀ (by omega) (by decide)
  unfold flagLocalGridH at hH
  exact flag_local_role_scale hn.1 hn.2 hq' (by omega) (flagSmallCodeBudget_le q j H)

theorem flagNear_grid_role_scale {β ζ : ℝ} (hβ : 0<β) (hζ : 0≤ζ) (A D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q<flagLocalGridQ n,∀ H<flagLocalGridH n,
      ((max (q+flagNearCodeBudget q (flagNearGridR ζ n q H) (metricMargin (8*A) n) (metricDisk D n))
        (strictClassCutoff β n):ℕ):ℝ)≤13000000*((crudeRoleCap β n:ℝ)+2)^4 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [flag_local_grid_caps hβ,hlog.eventually_ge_atTop 1] with n hn hln
  change 1≤Real.log (n:ℝ) at hln
  intro q hq H hH
  have hq' : q≤localChartCutoff n := by unfold flagLocalGridQ at hq;omega
  have hM : localChartCutoff n+1≤(localChartCutoff n+1)^3 :=
    le_self_pow₀ (by omega) (by decide)
  let d := flagNearCodeFree q (metricMargin (8*A) n) (metricDisk D n)
  have hr : flagNearGridR ζ n q H≤3*q+H := by
    unfold flagNearGridR
    have h := nearSurfaceBudget_le_three q hζ (show 0<Real.log (n:ℝ) by linarith)
    omega
  have hd : d≤28*q+9 := by
    have h1 := Nat.div_le_self (8*q) (metricMargin (8*A) n)
    have h2 := Nat.div_le_self (4*q) (metricDisk D n+1)
    unfold d flagNearCodeFree
    omega
  have hD := flagNearCodeBudget_le (R:=metricMargin (8*A) n) (L0:=metricDisk D n) hr
  have hD' : flagNearCodeBudget q (flagNearGridR ζ n q H) (metricMargin (8*A) n) (metricDisk D n)≤
    mergerRoleBudget 126002 q (H+d) := by
    refine hD.trans ?_
    unfold mergerRoleBudget
    change 126001*(H+d+Nat.sqrt ((H+d)*q))≤_
    omega
  unfold flagLocalGridH at hH
  exact flag_local_role_scale hn.1 hn.2 hq' (by omega) hD'

theorem flagNear_grid_free_log {A D n q : ℕ} (hA : 1≤A) (hD : 1≤D)
    (hl : 1≤logarithmicLength n) (hq : A*logarithmicLength n≤q) :
    (flagNearCodeFree q (metricMargin (8*A) n) (metricDisk D n):ℝ)*Real.log (n:ℝ)≤16*q :=
  flag_smallRoleAllowance_mul_log hA hD hl hq (f:=4*q) le_rfl

end
end RandomThresholds
