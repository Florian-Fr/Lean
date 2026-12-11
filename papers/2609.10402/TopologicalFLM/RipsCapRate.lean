module

public import TopComb.SphericalCodes.Caps
public import TopologicalFLM.Rips
public import TopologicalFLM.RipsExponential

@[expose] public section
noncomputable section
namespace TopologicalFLM.Rips
open TopComb TopComb.Rips
open Filter Topology Real Finset
open scoped RealInnerProductSpace Classical

/-- The elementary cap argument controls every spherical code by `C a⁻ᵈ` whenever
`a² < 1 - cos s`. The constant is independent of the dimension and the code. -/
theorem code_cap_uniform {s a : ℝ} (hs : 0 < s) (hs' : s < π/2) (ha : 0 < a)
    (hac : a^2 + cos s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ d (T : Finset (S d)), Code s T → (T.card : ℝ)*a^d ≤ C := by
  have hcos : 0 ≤ cos s := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hs'.le⟩
  have hcut : cos s < 1-a^2 := by linarith
  let k := √(1-a^2)
  have hroot : √(cos s) < k := sqrt_lt_sqrt hcos hcut
  obtain ⟨h,hh,hk⟩ := exists_between hroot
  have hpos := (sqrt_nonneg _).trans_lt hh
  have he : cos s < h^2 := (sq_sqrt hcos) ▸ (sq_lt_sq₀ (sqrt_nonneg _) hpos.le).mpr hh
  have hc : cos s < 1 := by linarith [sq_nonneg a]
  refine ⟨2*((1-cos s)/(h^2-cos s))/(k-h),div_pos (mul_pos two_pos (div_pos (sub_pos.mpr hc)
    (sub_pos.mpr he))) (sub_pos.mpr hk),fun d T hT => ?_⟩
  apply cap_code_bound T hc.le hpos he hk ha
  · dsimp [k]; rw [sq_sqrt (hcos.trans hcut.le)]; linarith
  · intro x hx y hy hn
    rw [← cosθ]
    exact cos_le_cos_of_nonneg_of_le_pi hs.le (InnerProductGeometry.angle_le_pi _ _) (hT x hx y hy hn)

/-- The elementary spherical code exponent (the spherical Elias bound). -/
theorem code_cap_rate {s b : ℝ} (hs : 0 < s) (hs' : s < π/2)
    (hb : -log (√(1-cos s)) < b) :
    ∀ᶠ d : ℕ in atTop, ∀ T : Finset (S d), Code s T → (T.card : ℝ) ≤ exp (b*d) := by
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hcos : cos s < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) hs
  let a := exp (-c)
  have ha : 0 < a := exp_pos _
  have hlt : a < √(1-cos s) := (lt_log_iff_exp_lt (sqrt_pos.mpr (sub_pos.mpr hcos))).mp (by linarith)
  have ha₂ := (sq_lt_sq₀ ha.le (sqrt_nonneg _)).mpr hlt
  rw [sq_sqrt (sub_nonneg.mpr hcos.le)] at ha₂
  obtain ⟨C,_,hC⟩ := code_cap_uniform hs hs' ha (by linarith)
  have ht : Tendsto (fun d : ℕ => exp ((b-c)*d)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hcb))
  filter_upwards [ht.eventually_ge_atTop C] with d hd
  intro T hT
  apply (mul_le_mul_iff_left₀ (pow_pos ha d)).mp
  calc
    _ ≤ C := hC d T hT
    _ ≤ exp ((b-c)*d) := hd
    _ = exp (b*d)*a^d := by rw [show a^d = exp (-c*d) by rw [mul_comm,exp_nat_mul],← exp_add];congr 1;ring

private theorem projective_code {s b : ℝ} (hs : 0 < s) (hs' : s < π/2)
    (hb : -log (√(1-cos s)) < b) :
    ∀ᶠ d : ℕ in atTop, (packing d s : ℝ) ≤ exp (b*d) := by
  filter_upwards [code_cap_rate hs hs' hb] with d hd
  obtain ⟨T,hT,he⟩ := packing_attained d hs
  have hsep : Code s (T.image rep) := by
    rintro _ hx _ hy hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    exact (hT x hx' y hy' (ne_of_apply_ne _ hn)).trans (min_le_left _ _)
  have hinj : Function.Injective (@rep d) := Function.LeftInverse.injective fun x => rep_proj x
  simpa only [card_image_of_injective _ hinj,he] using hd _ hsep

/-- Fixed-angle Rips index rate obtained from the elementary cap estimate. -/
theorem fixed_angle_cap {r : ℝ} (hr₀ : π/2 < r) (hr : r < π) :
    Rate r hr (by linarith [pi_pos]) (-log (√(1-cos (π-r)))) := by
  intro b hb
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  let t := π-r
  have ht : 0 < t := sub_pos.mpr hr
  have ht' : t < π/2 := by dsimp [t];linarith
  have hc1 : cos t < 1 := by
    rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) ht
  have hf : ContinuousAt (fun s : ℝ => -log (√(1-cos s))) t := by
    fun_prop (disch := exact (sqrt_pos.mpr (sub_pos.mpr hc1)).ne')
  have he := hf.eventually_lt continuousAt_const hc
  obtain ⟨s,hst,hs,hc'⟩ := ((show ∀ᶠ s in 𝓝[<] t, s<t from self_mem_nhdsWithin).and
    (((lt_mem_nhds ht).and he).filter_mono nhdsWithin_le_nhds)).exists
  let ε := (t-s)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hst)
  have hmesh : π-r-2*ε=s := by dsimp [ε,t];ring
  filter_upwards [projective_code hs (hst.trans ht') hc', log_subexp hε (sub_pos.mpr hcb)] with d hp hl
  have H := whole_sphere d hr (by linarith [pi_pos]) hε (by linarith [hmesh,hs])
  rw [congrArg (packing d) hmesh] at H
  apply H.trans
  apply WithTop.coe_le_coe.mpr
  calc
    _ = (packing d s : ℝ)*(4*log (2*(covering d ε : ℝ))^2) := by ring
    _ ≤ exp (c*d)*exp ((b-c)*d) := mul_le_mul hp hl (by positivity) (by positivity)
    _ = _ := by rw [←exp_add];congr 1;ring

/-- For each fixed Rips scale in `(π/2,π)`, the gain over the direct projective covering
number is exponential, with any exponent strictly below `log(√2)`. -/
theorem exponential_gap_cap {r δ : ℝ} (hr₀ : π/2 < r) (hr : r < π) (hδ : δ < log (√2)) :
    ∀ᶠ d : ℕ in atTop, index (action (whole d) hr (by linarith [pi_pos])) ≤
      ↑(exp (-δ*d)*(covering d ((π-r)/2) : ℝ)) := by
  let t := (π-r)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hr)
  have ht' : t < π/2 := by dsimp [t];linarith [pi_pos]
  have hs := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have he : √(1-cos (π-r)) = √2 * sin t := by
    have h2 : π-r = 2*t := by dsimp [t];ring
    rw [h2,cos_two_mul]
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) hs.le)).mp
    rw [sq_sqrt (by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (sin t)]),mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [sin_sq_add_cos_sq t]
  have H := fixed_angle_cap hr₀ hr (-log (sin t)-δ) (by
    rw [he,log_mul (by positivity) hs.ne'];linarith)
  filter_upwards [H] with d hd
  refine hd.trans (WithTop.coe_le_coe.mpr ?_)
  calc
    _ = exp (-δ*d)*(sin t)⁻¹^d := by
      rw [show (-log (sin t)-δ)*(d:ℝ) = -δ*d + (d:ℝ)*(-log (sin t)) by ring,
        exp_add,exp_nat_mul,exp_neg,exp_log hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left (covering_sine d ht ht'.le) (by positivity)

/-- At scale `2π/3`, every exponential base strictly larger than `√2` works. -/
theorem two_thirds_cap {a : ℝ} (ha : √2 < a) :
    ∀ᶠ d : ℕ in atTop, index (action (whole d) (r := 2*π/3) (by linarith [pi_pos]) (by linarith [pi_pos])) ≤
      ↑(a^d) := by
  have hs : 0 < (√2 : ℝ) := by positivity
  have he : √(1-(1/2 : ℝ)) = (√2)⁻¹ := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (inv_nonneg.mpr hs.le)).mp
    rw [sq_sqrt (by norm_num), inv_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h := fixed_angle_cap (r := 2*π/3) (by linarith [pi_pos]) (by linarith [pi_pos]) (log a) (by
    rw [show π-2*π/3 = π/3 by ring, cos_pi_div_three, he, log_inv, neg_neg]
    exact log_lt_log hs ha)
  filter_upwards [h] with d hd
  rwa [mul_comm (log a), exp_nat_mul, exp_log (hs.trans ha)] at hd

end TopologicalFLM.Rips
