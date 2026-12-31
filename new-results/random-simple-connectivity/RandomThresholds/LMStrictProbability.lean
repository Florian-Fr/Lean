import RandomThresholds.LMStrictDecoder
import RandomThresholds.ActualCandidateTerminal
import RandomThresholds.LocalGlobalCandidateFactorDecay
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal

def strictClassCutoff (β : ℝ) (n : ℕ) : ℕ := ⌈β*Real.log (n:ℝ)⌉₊+1

def strictRoleCap (β : ℝ) (n : ℕ) : ℕ :=
  max 1 (localChartCutoff n)*strictClassCutoff β n

theorem strictRoleCap_bounds (β : ℝ) (n : ℕ) :
    strictClassCutoff β n ≤ strictRoleCap β n ∧
    localChartCutoff n*strictClassCutoff β n ≤ strictRoleCap β n := by
  unfold strictRoleCap
  constructor
  · exact le_mul_of_one_le_left (Nat.zero_le _) (le_max_left _ _)
  · exact Nat.mul_le_mul_right _ (le_max_right _ _)

theorem log_nat_eventually_ge_one : ∀ᶠ n : ℕ in atTop,1 ≤ Real.log (n:ℝ) :=
  (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1

theorem strictClassCutoff_eventually_gt_one {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop,1<strictClassCutoff β n := by
  filter_upwards [log_nat_eventually_ge_one] with n hn
  unfold strictClassCutoff
  have : 0<β*Real.log (n:ℝ) := mul_pos hβ (by linarith)
  have hh : 0<⌈β*Real.log (n:ℝ)⌉₊ := Nat.ceil_pos.mpr this
  omega

theorem strictRoleCap_eventually_le_crude {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop,strictRoleCap β n ≤ crudeRoleCap (β+1) n := by
  filter_upwards [log_nat_eventually_ge_one] with n hn
  have hM : 1 ≤ localChartCutoff n := by
    unfold localChartCutoff
    exact Nat.ceil_pos.mpr (by positivity)
  rw [strictRoleCap,max_eq_right hM,crudeRoleCap]
  apply Nat.mul_le_mul_left
  unfold strictClassCutoff
  rw [←Nat.ceil_add_natCast (by positivity : 0 ≤ β*Real.log (n:ℝ)) 1]
  apply Nat.ceil_mono
  push_cast
  linarith

theorem strictRoleCap_eventually_ge_two {β : ℝ} (hβ : 0<β) :
    ∀ᶠ n : ℕ in atTop,2 ≤ strictRoleCap β n :=
  (strictClassCutoff_eventually_gt_one hβ).mono fun n hn=> hn.trans_le (strictRoleCap_bounds β n).1

def lmStrictCodeSmall (β : ℝ) (n : ℕ) :
    Finset (ℕ×ℕ×TestedCandidate (Fin n) (LMTestCoord n)) :=
  letI (q W h : ℕ) : Fintype (BoundedOrdinaryMergerAtlas 2000000 (strictRoleCap β n) q W h) := Fintype.ofFinite _
  taggedCandidateFamily (strictClassCutoff β n-2) ((strictRoleCap β n)^3+1)
    (fun i j=>globalCandidateFamily (i+2) n (2+j) 2 2 Subtype.val (lmStrictDecode n (strictRoleCap β n)))

/-- Actual unconditional strict terminal partition and small-certificate mass
at each subcritical LM density. All local code availability and cardinality
hypotheses have now been discharged by true sphere atlas geometry. -/
theorem lm_strict_terminal_and_mass {c : ℝ} (hc : 0<c) (hcrit : c<lmCritical) :
    ∃ β : ℝ, 0<β ∧
      Tendsto (fun n : ℕ=> (lmLaw n (scaledParam 2 c n)).real
        {Y | ∃ P, LowerTerminal (lmMergerObstruction Y (localChartCutoff n) (fun _=>0))
          (strictClassCutoff β n) ((n:ℝ)/1000) P}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 2 c n)
        (lmStrictCodeSmall β n) (fun w=>lmDecodedCandidate w.2.2) v)/(n:ℝ)) atTop (𝓝 0) := by
  have hr := (lm_subcritical_iff hc.le).mp hcrit
  change (256/27:ℝ)*c^2<1 at hr
  have hc1 : c ≤ 1 := by
    by_contra! h; have hh : 1 ≤ c^2 := by nlinarith
    nlinarith
  let ρ := (256/27:ℝ)*c^2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ<1 := hr
  let ε := -(Real.log ρ)/2
  have hlog : Real.log ρ<0 := Real.log_neg hρ hρ1
  have hε : 0<ε := by dsimp [ε]; linarith
  let ν := (256/27:ℝ)*Real.exp ε
  have hν : 1 ≤ ν := by
    unfold ν
    have h := Real.one_le_exp_iff.mpr hε.le
    nlinarith
  have hr1 : ν*c^2<1 := by
    have he : ν*c^2=Real.exp (Real.log ρ/2) := by
      calc
        _=ρ*Real.exp ε := by dsimp [ν,ρ]; ring
        _=Real.exp (Real.log ρ)*Real.exp ε := by rw [Real.exp_log hρ]
        _=Real.exp (Real.log ρ+ε) := (Real.exp_add _ _).symm
        _=_ := by congr 1; dsimp [ε]; ring
    rw [he]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hrpos : 0<ν*c^2 := by positivity
  let β := 2/(-Real.log (ν*c^2))
  have hbden : 0< -Real.log (ν*c^2) := neg_pos.mpr (Real.log_neg hrpos hr1)
  have hβ : 0<β := div_pos (by norm_num) hbden
  have hβ' : 1+β*Real.log (ν*c^2)<0 := by
    dsimp [β]
    field_simp [ne_of_lt (Real.log_neg hrpos hr1)]
    norm_num
  let cap := strictRoleCap β
  let A := fun n=>mergerPositionalFactor (256/27) ε 2000000 (cap n)
  let B := fun n q W h=>BoundedOrdinaryMergerAtlas 2000000 (cap n) q W h
  letI (n q W h : ℕ) : Fintype (B n q W h) := Fintype.ofFinite _
  have hA : ∀ᶠ n : ℕ in atTop,1 ≤ A n := Eventually.of_forall fun _=>mergerPositionalFactor_ge_one
    (by norm_num) hε (by decide)
  have hB : ∀ᶠ n : ℕ in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*A n^h :=
    Eventually.of_forall fun n q W h=>by
      rw [←Nat.card_eq_fintype_card]
      exact boundedOrdinaryMergerAtlas_count hε _ _ _ _ _ (by decide)
  have hcap := strictRoleCap_eventually_le_crude hβ
  have hcap2 := strictRoleCap_eventually_ge_two hβ
  have hR1 : ∀ᶠ n : ℕ in atTop,⌈β*Real.log (n:ℝ)⌉₊+1-2+2 ≤ (crudeRoleCap (β+1) n)^1 := by
    filter_upwards [hcap,strictClassCutoff_eventually_gt_one hβ] with n hn hL
    rw [pow_one]
    have hh := (strictRoleCap_bounds β n).1
    change cap n ≤ crudeRoleCap (β+1) n at hn
    change 1<⌈β*Real.log (n:ℝ)⌉₊+1 at hL
    change ⌈β*Real.log (n:ℝ)⌉₊+1 ≤ cap n at hh
    omega
  have hR2 : ∀ᶠ n : ℕ in atTop,⌈β*Real.log (n:ℝ)⌉₊+(cap n+1)+1 ≤ (crudeRoleCap (β+1) n)^3 := by
    filter_upwards [hcap,hcap2] with n hn h2
    have hh := (strictRoleCap_bounds β n).1
    change ⌈β*Real.log (n:ℝ)⌉₊+1 ≤ cap n at hh
    change cap n ≤ crudeRoleCap (β+1) n at hn
    have hq : 2 ≤ crudeRoleCap (β+1) n := h2.trans hn
    let k := crudeRoleCap (β+1) n
    have h1 : 2*k ≤ k^2 := by rw [pow_two]; exact Nat.mul_le_mul_right k hq
    have h3 : 2*k^2 ≤ k^3 := by
      calc
        _=k^2*2 := by ring
        _ ≤ k^2*k := Nat.mul_le_mul_left _ hq
        _=_ := by ring
    change _ ≤ k^3
    omega
  have hJ : ∀ᶠ n : ℕ in atTop,(cap n)^3+3 ≤ (crudeRoleCap (β+1) n)^5 := by
    filter_upwards [hcap,hcap2] with n hn h2
    have hq : 2 ≤ crudeRoleCap (β+1) n := h2.trans hn
    change cap n ≤ crudeRoleCap (β+1) n at hn
    have hp := Nat.pow_le_pow_left hn 3
    let k := crudeRoleCap (β+1) n
    have hk2 : 4 ≤ k^2 := Nat.pow_le_pow_left hq 2
    have hk3 : 1 ≤ k^3 := Nat.pow_le_pow_left (by omega : 1 ≤ k) 3
    have h5 : 4*k^3 ≤ k^5 := by
      rw [show 5=2+3 by decide,pow_add]
      exact Nat.mul_le_mul_right (k^3) hk2
    change (cap n)^3 ≤ k^3 at hp
    change _ ≤ k^5
    omega
  have hsmall := mergerCandidateBinFactor_scaledParam_tends_zero (ν:=256/27) (ν':=ν)
    (ε:=ε) (C0:=β+1) (c:=c) (d:=2) (C:=2) (K:=2000000) (u:=1) (v:=5)
    (by norm_num) hν hε (by linarith) (by decide) (by decide) hc.le hc1 cap
    (fun n=>⌈β*Real.log (n:ℝ)⌉₊+1-2+2) (fun n=>(cap n)^3+3) hcap hR1 hJ
  have hlarge := mergerCandidateBinFactor_scaledParam_tends_zero (ν:=256/27) (ν':=ν)
    (ε:=ε) (C0:=β+1) (c:=c) (d:=2) (C:=2) (K:=2000000) (u:=3) (v:=5)
    (by norm_num) hν hε (by linarith) (by decide) (by decide) hc.le hc1 cap
    (fun n=>⌈β*Real.log (n:ℝ)⌉₊+(cap n+1)+1) (fun n=>(cap n)^3+3) hcap hR2 hJ
  refine ⟨β,hβ,?_,?_⟩
  · exact lm_terminal_of_bounded_atlases hc hc1 hν hr1 hβ' localChartCutoff cap (fun _ _=>0)
      (strictClassCutoff_eventually_gt_one hβ) (strictRoleCap_bounds β) A hA B hB
      (fun n=>lmStrictDecode n (cap n))
      (fun n Y F T h hq hH=>lm_strict_bounded_supplier Y h hq hH) hsmall hlarge
  · apply actual_candidate_bin_mass (d:=2) (b:=2) (C:=2) (by decide) (by decide)
      hc hc1 hν hr1 (fun n=>strictClassCutoff β n-2) (fun n=>(cap n)^3+1) A hA B hB
      (fun _=>Subtype.val) (fun n=>lmStrictDecode n (cap n))
      (fun n=>{t : Finset (Fin n) | t.card=3}) (fun _ t=>lmDecodedCandidate t)
      (fun _ t=>⟨rfl,lmDecodedCandidate_tests_card t,lmDecodedCandidate_tests_valid t⟩) hsmall

end RandomThresholds
