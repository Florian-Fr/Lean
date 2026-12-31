import RandomThresholds.LMStrictProbability
import RandomThresholds.LocalGlobalFlagClosedAtlas
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal Pruning TopComb.RandomGraph
def flagStrictDecode (n cap q W h : ℕ)
    (a : BoundedMarkedMergerAtlas flagMergerAtlasConstant cap q W h) (l : Fin W→Fin n) :
    Finset (Sym2 (Fin n)) := flagBoundedMergerTests a l
def flagStrictCodeSmall (β : ℝ) (n : ℕ) :
    Finset (ℕ×ℕ×TestedCandidate (Fin n) (Sym2 (Fin n))) :=
  letI (q W h : ℕ) : Fintype (BoundedMarkedMergerAtlas flagMergerAtlasConstant (strictRoleCap β n) q W h) := Fintype.ofFinite _
  taggedCandidateFamily (strictClassCutoff β n-2) ((strictRoleCap β n)^3+1)
    (fun i j=>globalCandidateFamily (i+2) n (1+j) 3 3 Sym2.toFinset (flagStrictDecode n (strictRoleCap β n)))

/-- Actual unconditional strict terminal partition and small-certificate mass
at each subcritical LM density. All local code availability and cardinality
hypotheses have now been discharged by true sphere atlas geometry. -/
theorem flag_strict_terminal_and_mass {c : ℝ} (hc : 0<c) (hcrit : c<flagCritical) :
    ∃ β : ℝ, 0<β ∧
      WHP (scaledParam 3 c) (fun n G => ∃ P,
        LowerTerminal (flagMergerObstruction G (localChartCutoff n))
          (strictClassCutoff β n) ((n:ℝ)/10000000) P) ∧
      Tendsto (fun n : ℕ=> (∑ v : Fin n,rootCandidateWeight (scaledParam 3 c n)
        (flagStrictCodeSmall β n) (fun w=>w.2.2) v)/(n:ℝ)) atTop (𝓝 0) := by
  have hr := (flag_subcritical_iff hc.le).mp hcrit
  change (27/4:ℝ)*c^3<1 at hr
  have hc1 : c ≤ 1 := by
    by_contra! h; have hh : 1 ≤ c^3 := by simpa using pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) h.le 3
    nlinarith
  have hx : c^3<4/27 := by linarith
  obtain ⟨t,ht,ht',hactivity,_⟩ := exists_subcritical_parameter hx
  let ν0 := (fuseZ t)⁻¹
  have hz : 0<fuseZ t := by unfold fuseZ; positivity
  have hz1 : fuseZ t<4/27 := ActualMarkedEntropy.fuseZ_lt_critical ht ht'
  have hν0 : 1 ≤ ν0 := by
    dsimp [ν0]
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hz).mpr (by linarith)
  let ρ := ν0*c^3
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ<1 := by
    dsimp [ρ,ν0]
    rw [inv_mul_eq_div]
    exact (div_lt_one hz).mpr hactivity
  let ε := -(Real.log ρ)/2
  have hlog : Real.log ρ<0 := Real.log_neg hρ hρ1
  have hε : 0<ε := by dsimp [ε]; linarith
  let ν := ν0*Real.exp ε
  have hν : 1 ≤ ν := by
    unfold ν
    have h := Real.one_le_exp_iff.mpr hε.le
    exact one_le_mul_of_one_le_of_one_le hν0 h
  have hr1 : ν*c^3<1 := by
    have he : ν*c^3=Real.exp (Real.log ρ/2) := by
      calc
        _=ρ*Real.exp ε := by dsimp [ν,ρ]; ring
        _=Real.exp (Real.log ρ)*Real.exp ε := by rw [Real.exp_log hρ]
        _=Real.exp (Real.log ρ+ε) := (Real.exp_add _ _).symm
        _=_ := by congr 1; dsimp [ε]; ring
    rw [he]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hrpos : 0<ν*c^3 := by positivity
  let β := 2/(-Real.log (ν*c^3))
  have hbden : 0< -Real.log (ν*c^3) := neg_pos.mpr (Real.log_neg hrpos hr1)
  have hβ : 0<β := div_pos (by norm_num) hbden
  have hβ' : 1+β*Real.log (ν*c^3)<0 := by
    dsimp [β]
    field_simp [ne_of_lt (Real.log_neg hrpos hr1)]
    norm_num
  let cap := strictRoleCap β
  let A := fun n=>mergerPositionalFactor ν0 ε flagMergerAtlasConstant (cap n)
  let B := fun n q W h=>BoundedMarkedMergerAtlas flagMergerAtlasConstant (cap n) q W h
  letI (n q W h : ℕ) : Fintype (B n q W h) := Fintype.ofFinite _
  have hA : ∀ᶠ n : ℕ in atTop,1 ≤ A n := Eventually.of_forall fun _=>mergerPositionalFactor_ge_one
    hν0 hε flagMergerAtlasConstant_pos
  have hB : ∀ᶠ n : ℕ in atTop,∀ q W h,(Fintype.card (B n q W h):ℝ) ≤ ν^q*A n^h :=
    Eventually.of_forall fun n q W h=>by
      rw [←Nat.card_eq_fintype_card]
      exact boundedMarkedMergerAtlas_count ht ht' rfl hν0 hε _ _ _ _ _ flagMergerAtlasConstant_pos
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
  have hJ : ∀ᶠ n : ℕ in atTop,(cap n)^3+2 ≤ (crudeRoleCap (β+1) n)^5 := by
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
  have hsmall := mergerCandidateBinFactor_scaledParam_tends_zero (ν:=ν0) (ν':=ν)
    (ε:=ε) (C0:=β+1) (c:=c) (d:=3) (C:=3) (K:=flagMergerAtlasConstant) (u:=1) (v:=5)
    hν0 hν hε (by linarith) flagMergerAtlasConstant_pos (by decide) hc.le hc1 cap
    (fun n=>⌈β*Real.log (n:ℝ)⌉₊+1-2+2) (fun n=>(cap n)^3+2) hcap hR1 hJ
  have hlarge := mergerCandidateBinFactor_scaledParam_tends_zero (ν:=ν0) (ν':=ν)
    (ε:=ε) (C0:=β+1) (c:=c) (d:=3) (C:=3) (K:=flagMergerAtlasConstant) (u:=3) (v:=5)
    hν0 hν hε (by linarith) flagMergerAtlasConstant_pos (by decide) hc.le hc1 cap
    (fun n=>⌈β*Real.log (n:ℝ)⌉₊+(cap n+1)+1) (fun n=>(cap n)^3+2) hcap hR2 hJ
  refine ⟨β,hβ,?_,?_⟩
  · exact flag_terminal_of_bounded_atlases hc hc1 hν hr1 hβ' localChartCutoff cap
      (strictClassCutoff_eventually_gt_one hβ) (strictRoleCap_bounds β) A hA B hB
      (fun n=>flagStrictDecode n (cap n))
      (fun n G F T h hq hH=>flag_top_eligible_bounded_atlas G F T h hq hH) hsmall hlarge
  · apply actual_candidate_bin_mass (d:=3) (b:=1) (C:=3) (by decide) (by decide)
      hc hc1 hν hr1 (fun n=>strictClassCutoff β n-2) (fun n=>(cap n)^3+1) A hA B hB
      (fun _=>Sym2.toFinset) (fun n=>flagStrictDecode n (cap n))
      (fun _=>Set.univ) (fun _ t=>t)
      (fun _ _=>⟨rfl,rfl,Set.subset_univ _⟩) hsmall

end RandomThresholds
