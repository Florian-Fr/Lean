module

public import TopologicalFLM.RipsRate
public import TopologicalFLM.RipsPolynomial
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace TopologicalFLM.Rips

open Filter Topology Real Finset
open scoped Classical
def Rate (r : ℝ) (hr : r < π) (h : 0 ≤ r) (c : ℝ) :=
  ∀ b > c,∀ᶠ d : ℕ in atTop,index (action (whole d) hr h) ≤ ↑(exp (b*d))
def Code (δ : ℝ) {d : ℕ} (T : Finset (S d)) := ∀ x ∈ T,∀ y ∈ T,x ≠ y → δ ≤ θ x y
/-- Kabatiansky–Levenshtein [44] at a fixed angle for spherical codes. -/
def CodeInput := ∀ δ : ℝ,0 < δ → δ < π/2 → ∀ b > klRate (sin δ),∀ᶠ d : ℕ in atTop,
  ∀ T : Finset (S d),Code δ T → (T.card:ℝ) ≤ exp (b*d)

theorem smaller {t b : ℝ} (ht : 0 < t) (ht' : t < π/2) (hb : klRate (sin t) < b) :
    ∃ s,0 < s ∧ s < t ∧ klRate (sin s) < b := by
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have h₁ : sin t < 1 := lt_of_lt_of_eq (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) le_rfl ht') sin_pi_div_two
  have hq : (1-sin t)/(1+sin t) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hf : ContinuousAt (fun x => klRate (sin x)) t := by
    unfold klRate binEntropy;fun_prop (disch := positivity)
  have he := hf.eventually_lt continuousAt_const hb
  obtain ⟨s,hs,hs',hs''⟩ := ((show ∀ᶠ x : ℝ in 𝓝[<] t,x < t from self_mem_nhdsWithin).and
    (((lt_mem_nhds ht).and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs',hs,hs''⟩

theorem code_transfer (kl : CodeInput) {s b : ℝ} (hs : 0 < s) (hs' : s < π/2) (hb : klRate (sin s) < b) :
    ∀ᶠ d : ℕ in atTop,∀ t ≥ s,(packing d t:ℝ) ≤ exp (b*d) := by
  filter_upwards [kl s hs hs' b hb] with d h t ht
  obtain ⟨C,hC,he⟩ := packing_attained d (hs.trans_le ht)
  have hc : Code s (C.image rep) := by
    rintro _ hx _ hy hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact ht.trans ((hC x hx' y hy' (ne_of_apply_ne _ hn)).trans (min_le_left _ _))
  have hinj : Function.Injective (@rep d) := Function.LeftInverse.injective (fun x => rep_proj x)
  simpa only [card_image_of_injective _ hinj,he] using h _ hc

theorem moving_code (kl : CodeInput) {t b : ℝ} (ht : 0 < t) (ht' : t < π/2) (hb : klRate (sin t) < b)
    (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 t)) : ∀ᶠ d : ℕ in atTop,(packing d (u d):ℝ) ≤ exp (b*d) := by
  obtain ⟨s,hs,hst,hb'⟩ := smaller ht ht' hb
  filter_upwards [code_transfer kl hs (hst.trans ht') hb',hu.eventually (lt_mem_nhds hst)] with d hd he
  exact hd _ he.le

theorem log_cover {ε : ℝ} (he : 0 < ε) (d : ℕ) (hd : 1 ≤ d) :
    0 ≤ log (2*(covering d ε:ℝ)) ∧ log (2*(covering d ε:ℝ)) ≤ (log 2 + 2*log (1+8/ε))*d := by
  have hp : (1:ℝ) ≤ covering d ε := Nat.one_le_cast.mpr (covering_pos he)
  have hB : 1 ≤ 1+8/ε := le_add_of_nonneg_right (by positivity)
  have hh := log_le_log (show (0:ℝ)<covering d ε by linarith) (covering_volumetric (d := d) he)
  have ht : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨log_nonneg (by linarith),?_⟩
  rw [log_pow] at hh
  rw [log_mul (by norm_num) (by positivity)]
  push_cast at hh
  nlinarith [log_nonneg hB,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem log_subexp {ε b : ℝ} (he : 0 < ε) (hb : 0 < b) :
    ∀ᶠ d : ℕ in atTop,4*log (2*(covering d ε:ℝ))^2 ≤ exp (b*d) := by
  let c := log 2 + 2*log (1+8/ε)
  have h := ((isLittleO_pow_exp_pos_mul_atTop 2 hb).const_mul_left (4*c^2)).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with d hs hd
  have hl := log_cover he d hd
  calc
    _ ≤ 4*(c*d)^2 := by gcongr; exacts [hl.1,hl.2]
    _ = ‖4*c^2*(d:ℝ)^2‖ := by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)];ring
    _ ≤ _ := by simpa using hs

/-- Equation (51), in the equivalent eventual upper rate formulation. We
fix a mesh for each slack in the rate before sending dimension to infinity. -/
theorem fixed_angle (kl : CodeInput) {r : ℝ} (h : π/2 < r) (hr : r < π) :
    Rate r hr (by linarith [pi_pos]) (klRate (sin (π-r))) := by
  intro b hb
  obtain ⟨c,hc,hc'⟩ := exists_between hb
  obtain ⟨s,hs,hst,ht⟩ := smaller (sub_pos.mpr hr) (by linarith) hc
  let ε := (π-r-s)/2
  have he : 0 < ε := by unfold ε;linarith
  have heq : π-r-2*ε=s := by unfold ε;ring
  filter_upwards [code_transfer kl hs (by linarith) ht,log_subexp he (sub_pos.mpr hc')] with d hd hl
  have hv := whole_sphere d hr (by linarith [pi_pos]) he (by linarith)
  rw [show packing d (π-r-2*ε)=packing d s from congrArg (packing d) heq] at hv
  refine hv.trans (WithTop.coe_le_coe.mpr ?_)
  calc
    _ = (packing d s:ℝ)*(4*log (2*(covering d ε:ℝ))^2) := by ring
    _ ≤ exp (c*d)*exp ((b-c)*d) := mul_le_mul (hd s le_rfl) hl (by positivity) (by positivity)
    _ = _ := by rw [←exp_add];congr 1;ring

/-- An exponential separation from the direct covering number itself. -/
theorem exponential_gap (kl : CodeInput) {r : ℝ} (h : π/2 < r) (hr : r < π) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᶠ d : ℕ in atTop,index (action (whole d) hr (by linarith [pi_pos])) ≤
      ↑(exp (-δ*d)*(covering d ((π-r)/2):ℝ)) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (rate_comparison h hr)
  let t := (π-r)/2
  have ht : 0 < t := by unfold t;linarith
  have ht' : t < π/2 := by unfold t;linarith [pi_pos]
  have hp := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  refine ⟨-log (sin t)-b,sub_pos.mpr hb',?_⟩
  filter_upwards [fixed_angle kl h hr b hb] with d hd
  refine hd.trans (WithTop.coe_le_coe.mpr ?_)
  have hc := covering_sine d ht ht'.le
  calc
    _ = exp (-(-log (sin t)-b)*d)*(sin t)⁻¹^d := by
      rw [show b*(d:ℝ) = -(-log (sin t)-b)*d+(d:ℝ)*(-log (sin t)) by ring,exp_add,exp_nat_mul,exp_neg,exp_log hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
end TopologicalFLM.Rips
