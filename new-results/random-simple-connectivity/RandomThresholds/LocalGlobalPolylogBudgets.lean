import RandomThresholds.LocalGlobalSparseAssembly

/-! Exact polynomial budgets at the manuscript's M=ceil(log n)^30.
The sparse root-fill bound avoids cubing the support radius; even
the flag variant using a whole-word clean-leaf allowance stays far
below M. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
namespace RandomThresholds.LocalGlobal
open Filter Topology Pruning
noncomputable section

def logarithmicLength (n : ℕ) : ℕ := ⌈Real.log (n:ℝ)⌉₊
def localChartCutoff (n : ℕ) : ℕ := ⌈(Real.log (n:ℝ))^30⌉₊

theorem eventually_logarithmicLength_pos : ∀ᶠ n : ℕ in atTop, 1≤logarithmicLength n := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 1] with n hn
  have h : (1:ℝ)≤(logarithmicLength n:ℝ) := hn.trans (Nat.le_ceil _)
  exact_mod_cast h

theorem smallBoundaryCoefficient_le_logarithmicLength {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    ∃ B0 : ℕ, 1≤B0 ∧ ∀ᶠ n : ℕ in atTop,
      smallBoundaryCoefficient ρ (Real.log (n:ℝ)) ≤ B0*logarithmicLength n := by
  let t := 7/(-Real.log ρ)
  let B0 := ⌈t⌉₊+1
  refine ⟨B0,by dsimp [B0]; omega,?_⟩
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : 0≤t := div_nonneg (by norm_num) (neg_pos.mpr (Real.log_neg hρ hρ1)).le
  filter_upwards [hl.eventually_ge_atTop 1] with n hn
  have hL : (1:ℝ)≤(logarithmicLength n:ℝ) := hn.trans (Nat.le_ceil _)
  have hcoef : 7*Real.log (n:ℝ)/(-Real.log ρ) ≤
      (B0*logarithmicLength n:ℕ) := by
    push_cast
    calc
      _ = t*Real.log (n:ℝ) := by dsimp [t]; ring
      _ ≤ t*(logarithmicLength n:ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) ht
      _ ≤ (B0:ℝ)*(logarithmicLength n:ℝ) := mul_le_mul_of_nonneg_right
        ((Nat.le_ceil t).trans (by dsimp [B0]; push_cast; linarith)) (by positivity)
  exact Nat.ceil_le.mpr hcoef

theorem capRadius_cubic_budget (l F D T : ℕ) (hl : 1≤l)
    (freeze disk steps : ℕ) (hf : freeze≤F*l) (hd : disk≤D*l) (ht : steps≤T*l^2) :
    capRadius (2*max 2 (3*freeze)+disk*steps) ≤
      (48*(2*(2+3*F)+D*T)+12)*l^3 := by
  have hl3 : l≤l^3 := le_self_pow₀ hl (by decide)
  have h1 : max 2 (3*freeze) ≤ (2+3*F)*l^3 := by
    rw [max_le_iff]
    constructor
    · have h : 1≤l^3 := by nlinarith
      nlinarith
    · calc
        _ ≤ 3*(F*l) := Nat.mul_le_mul_left _ hf
        _ = (3*F)*l := by ring
        _ ≤ 3*F*l^3 := Nat.mul_le_mul_left _ hl3
        _ ≤ _ := by nlinarith
  have h2 : disk*steps ≤ (D*T)*l^3 :=
    (Nat.mul_le_mul hd ht).trans_eq (by ring)
  unfold capRadius
  nlinarith [Nat.mul_le_mul_left 2 h1]

theorem flag_compression_quartic_budget (l K B0 R r B : ℕ) (hl : 1≤l)
    (hr : r≤R*l^3) (hB : B≤B0*l) :
    2*(2*(K*(B*(r+2))))+1 ≤ (4*K*B0*(R+2)+1)*l^4 := by
  have h1 : 1≤l^3 := one_le_pow₀ hl
  have h2 : r+2 ≤ (R+2)*l^3 := by nlinarith
  have h3 : B*(r+2)≤(B0*(R+2))*l^4 :=
    (Nat.mul_le_mul hB h2).trans_eq (by ring)
  have h4 := Nat.mul_le_mul_left (4*K) h3
  nlinarith [show 1≤l^4 from one_le_pow₀ hl]

theorem lm_compression_quartic_budget (l K B0 B : ℕ) (hl : 1≤l)
    (hB : B≤B0*l) :
    2*(2*((3*K)*B))+1 ≤ (12*K*B0+1)*l^4 := by
  have h1 : l≤l^4 := le_self_pow₀ hl (by decide)
  have h2 := Nat.mul_le_mul_left (12*K) hB
  have h3 := Nat.mul_le_mul_left (12*K*B0) h1
  nlinarith

/-- All constants are tracked explicitly. The large local-to-global
radius grows like r⁵ C, not a cube of the final root budget. -/
theorem coarseRangeSupport_poly_bound (r C : ℕ) (hr : 1≤r) (hC : 1≤C) :
    coarseRangeSupport r C ≤ (3*448000000*202^2*8)*r^5*C := by
  have h1 : 200*r^2+2≤202*r^2 := by nlinarith
  have h2 : (200*r^2+2)^2≤(202*r^2)^2 := Nat.pow_le_pow_left h1 2
  have h3 : C*(r+1)+3*(r+1) ≤ (4*C)*(2*r) := by nlinarith
  unfold coarseRangeSupport coarseRange coarseConstant
  calc
    _ ≤ (3*(448000000*((202*r^2)^2)))*((4*C)*(2*r)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)) h3
    _ = _ := by ring

/-- The root is of fixed perimeter, so its support is only O(r³ C). -/
theorem rootSupportBound_poly_bound (r C m : ℕ) (hr : 1≤r) (hC : 1≤C) :
    rootSupportBound r C m ≤ 19392*m*r^3*C := by
  have h1 : 200*r^2+2≤202*r^2 := by nlinarith
  have h3 : C*(r+1)+3*(r+1) ≤ (4*C)*(2*r) := by nlinarith
  unfold rootSupportBound globalConstant coarseConstant
  calc
    _ ≤ (3*(2*(202*r^2)*(2*m)))*((4*C)*(2*r)) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1))) h3
    _ = _ := by ring

theorem local_budget_polylog_bound (l R C0 r C m K : ℕ)
    (hr0 : 1≤r) (hC0 : 1≤C)
    (hr : r≤R*l^3) (hC : C≤C0*l^4) :
    coarseRangeSupport r C≤((3*448000000*202^2*8)*R^5*C0)*l^19 ∧
      3*(K*rootSupportBound r C m)≤(3*K*19392*m*R^3*C0)*l^13 := by
  constructor
  · calc
      _ ≤ (3*448000000*202^2*8)*r^5*C := coarseRangeSupport_poly_bound r C hr0 hC0
      _ ≤ (3*448000000*202^2*8)*(R*l^3)^5*(C0*l^4) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 3*(K*(19392*m*r^3*C)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (rootSupportBound_poly_bound r C m hr0 hC0))
      _ ≤ 3*(K*(19392*m*(R*l^3)^3*(C0*l^4))) := by gcongr
      _ = _ := by ring

/-- Literal ceilings cause no difficulty: a fixed A*ceil(log n)^k
with k<30 is eventually at most ceil((log n)^30). -/
theorem eventually_pow_logarithmicLength_le_cutoff (A k : ℕ) (hk : k<30) :
    ∀ᶠ n : ℕ in atTop, A*(logarithmicLength n)^k≤localChartCutoff n := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop ((A:ℝ)*2^k+1)] with n hn
  let L := Real.log (n:ℝ)
  have hL : 1≤L := by
    have hnon : 0≤(A:ℝ)*2^k := by positivity
    dsimp [L]
    linarith
  have hl : (logarithmicLength n:ℝ)≤2*L :=
    (Nat.ceil_lt_add_one (by linarith : 0≤L)).le.trans (by linarith)
  have hAL : (A:ℝ)*2^k≤L := by dsimp [L]; linarith
  have hk' : 1≤30-k := by omega
  have hL' : L≤L^(30-k) := le_self_pow₀ hL (by omega)
  have hb : (A:ℝ)*2^k≤L^(30-k) := hAL.trans hL'
  have h : (A:ℝ)*(logarithmicLength n:ℝ)^k≤L^30 := by
    calc
      _ ≤ (A:ℝ)*(2*L)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
      _ = ((A:ℝ)*2^k)*L^k := by rw [mul_pow]; ring
      _ ≤ L^(30-k)*L^k := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = L^30 := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  have h' := h.trans (Nat.le_ceil (L^30))
  exact_mod_cast h'

theorem eventually_actual_root_and_chart_budget
    (r C : ℕ→ℕ) (R C0 K m : ℕ)
    (hr0 : ∀ᶠ n in atTop, 1≤r n) (hC0 : ∀ᶠ n in atTop, 1≤C n)
    (hr : ∀ᶠ n in atTop, r n≤R*(logarithmicLength n)^3)
    (hC : ∀ᶠ n in atTop, C n≤C0*(logarithmicLength n)^4) :
    ∀ᶠ n in atTop, coarseRangeSupport (r n) (C n)≤localChartCutoff n ∧
      3*(K*rootSupportBound (r n) (C n) m)≤localChartCutoff n := by
  have h1 := eventually_pow_logarithmicLength_le_cutoff ((3*448000000*202^2*8)*R^5*C0) 19 (by decide)
  have h2 := eventually_pow_logarithmicLength_le_cutoff (3*K*19392*m*R^3*C0) 13 (by decide)
  filter_upwards [hr0,hC0,hr,hC,h1,h2] with n hr0n hC0n hrn hCn h1n h2n
  obtain ⟨hb1,hb2⟩ := local_budget_polylog_bound _ R C0 _ _ m K hr0n hC0n hrn hCn
  exact ⟨hb1.trans h1n,hb2.trans h2n⟩

#print axioms capRadius_cubic_budget
#print axioms flag_compression_quartic_budget
#print axioms coarseRangeSupport_poly_bound
#print axioms eventually_actual_root_and_chart_budget
end
end RandomThresholds.LocalGlobal
