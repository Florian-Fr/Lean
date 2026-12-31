import RandomThresholds.IncidenceEntropy

/-!
# Subpolynomial positional penalties at the sharp scales

The flag marked-map bound costs exp(O((log log n)^2)) per excess test. This is
subpolynomial in n but is not, in general, a fixed power of log n. The following
lemmas establish exactly the decay needed for the positive-excess sum at either
Bernoulli scale. The finite probability wrappers below allow any positional factor
whose product with the actual sampling probability tends to zero.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

/-- Real-power positional growth n^γ is harmless if γ<1/d. -/
theorem real_power_scaledParam_tends_zero {d : ℕ} {c γ : ℝ} (_hd : 0 < d)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hγ : γ < 1/(d : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ)^γ*(scaledParam d c n : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.const_mul c
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0 : ℝ) < n := by positivity
  change c*(n : ℝ)^(-(1/(d : ℝ)-γ)) = _
  rw [scaledParam_coe hn hc hc1]
  calc
    _ = c*((n : ℝ)^γ*(n : ℝ)^(-(1/(d : ℝ)))) := by
      rw [← Real.rpow_add hp]
      congr 2
      ring
    _ = _ := by ring

/-- log²(log n) / log n → 0 along the actual natural label counts. -/
theorem loglog_sq_over_log_tends_zero :
    Tendsto (fun n : ℕ => (Real.log (Real.log (n : ℝ)))^2 / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => (Real.log x)^2/x) atTop (𝓝 0) := by
    refine h.congr ?_
    intro x
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
  exact h'.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- The sharp flag proof's actual quasi-polylogarithmic positional factor
exp(C(log log n)^2) is swallowed by p=c n^(-1/d). -/
theorem quasipolylog_scaledParam_tends_zero {d : ℕ} {c C : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => Real.exp (C*(Real.log (Real.log (n : ℝ)))^2) *
      (scaledParam d c n : ℝ)) atTop (𝓝 0) := by
  have hδ : 0 < (1/(2*(d : ℝ))) := by positivity
  have hδ' : 1/(2*(d : ℝ)) < 1/(d : ℝ) := by
    have hd' : (0:ℝ) < d := by positivity
    exact div_lt_div_of_pos_left zero_lt_one hd' (by linarith)
  have hcut : Tendsto (fun n : ℕ => C*((Real.log (Real.log (n : ℝ)))^2/Real.log (n : ℝ)))
      atTop (𝓝 0) := by simpa using loglog_sq_over_log_tends_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (real_power_scaledParam_tends_zero hd hc hc1 hδ')
    (Eventually.of_forall fun n => mul_nonneg (Real.exp_nonneg _) (scaledParam d c n).property.1) ?_
  filter_upwards [eventually_ge_atTop 2, hcut.eventually_le_const hδ] with n hn hh
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn'
  have hE : C*(Real.log (Real.log (n : ℝ)))^2 ≤
      (1/(2*(d : ℝ)))*Real.log (n : ℝ) := by
    rw [← mul_div_assoc] at hh
    exact (div_le_iff₀ hlog).mp hh
  refine mul_le_mul_of_nonneg_right ?_ (scaledParam d c n).property.1
  rw [Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ))]
  apply Real.exp_le_exp.mpr
  convert hE using 1; ring

/-- Any positional factor dominated by a constant times the sharp
quasi-polylogarithmic factor has vanishing product with the Bernoulli p. -/
theorem positional_factor_tends_zero {d : ℕ} {c C A : ℝ} (hd : 0 < d)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hA : 0 ≤ A) (R : ℕ → ℝ)
    (hR0 : ∀ᶠ n in atTop, 0 ≤ R n)
    (hR : ∀ᶠ n in atTop, R n ≤ A*Real.exp (C*(Real.log (Real.log (n : ℝ)))^2)) :
    Tendsto (fun n : ℕ => R n*(scaledParam d c n : ℝ)) atTop (𝓝 0) := by
  have h := (quasipolylog_scaledParam_tends_zero (C := C) hd hc hc1).const_mul A
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact hR0.mono fun n hn => mul_nonneg hn (scaledParam d c n).property.1
  · filter_upwards [hR] with n hn
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn (scaledParam d c n).property.1

/-- Oversized certificate grids with an arbitrary decaying positional-test factor. -/
theorem oversized_certificates_vanish_general {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) {d : ℕ} {c ν B : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (R : ℕ → ℝ) (hR0 : ∀ᶠ n in atTop, 0 ≤ R n)
    (hRP : Tendsto (fun n => R n*(scaledParam d c n : ℝ)) atTop (𝓝 0))
    (hr : 0 < ν*c^d) (hr1 : ν*c^d < 1)
    (hB : 1 + B * Real.log (ν*c^d) < 0)
    (b : ℕ) (N K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(T n w) : Set (ι n)) ⊆ u n)
    (hcard : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (T n w).card = d*(⌈B * Real.log (n : ℝ)⌉₊+i)+(b+j))
    (hcount : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n,
      ((F n i j).card : ℝ) ≤
        (n : ℝ)^(⌈B * Real.log (n : ℝ)⌉₊+i+1) *
        ν^(⌈B * Real.log (n : ℝ)⌉₊+i) * (R n)^(b+j)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam d c n)).real
      (⋃ i ∈ range (N n), ⋃ j ∈ range (K n), ⋃ w ∈ F n i j, testEvent (T n w))) atTop (𝓝 0) := by
  let t (n : ℕ) := R n * (scaledParam d c n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := hRP
  have h0 := hR0
  have ht0 : ∀ᶠ n in atTop, 0 ≤ t n := h0.mono fun n hn =>
    mul_nonneg hn (scaledParam d c n).property.1
  have hν : 0 ≤ ν := by
    by_contra! hν
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hν.le (pow_nonneg hc d))) hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (oversize_grid_vanish hr hr1 hB t ht0 ht N K b)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h0, hT, hcard, hcount, eventually_ge_atTop 1] with n h0n hTn hcardn hcountn hn
  exact certificate_grid_bound (u n) hd hn hc hc1 hν h0n (N n) (K n)
    ⌈B * Real.log (n : ℝ)⌉₊ b (F n) (T n) hTn hcardn hcountn

/-- Rooted certificate grids with arbitrary subcritical positional-test growth. -/
theorem rooted_certificates_vanish_general {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) {d : ℕ} {c ν : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (R : ℕ → ℝ) (hR0 : ∀ᶠ n in atTop, 0 ≤ R n)
    (hRP : Tendsto (fun n => R n*(scaledParam d c n : ℝ)) atTop (𝓝 0))
    (hr : 0 ≤ ν*c^d) (hr1 : ν*c^d < 1)
    (N K : ℕ → ℕ)
    (F : ∀ n, ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      (↑(T n w) : Set (ι n)) ⊆ u n)
    (hcard : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n, ∀ w ∈ F n i j,
      d*i+1+j ≤ (T n w).card)
    (hcount : ∀ᶠ n in atTop, ∀ i < N n, ∀ j < K n,
      ((F n i j).card : ℝ) ≤ (n : ℝ)^i * ν^i * (R n)^(1+j)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam d c n)).real
      (⋃ i ∈ range (N n), ⋃ j ∈ range (K n), ⋃ w ∈ F n i j, testEvent (T n w))) atTop (𝓝 0) := by
  let t (n : ℕ) := R n * (scaledParam d c n : ℝ)
  have ht : Tendsto t atTop (𝓝 0) := hRP
  have ht0 : ∀ᶠ n in atTop, 0 ≤ t n := hR0.mono fun n hn =>
    mul_nonneg hn (scaledParam d c n).property.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (rooted_grid_vanish hr hr1 t ht0 ht N K)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hT, hcard, hcount, eventually_ge_atTop 1] with n hTn hcardn hcountn hn
  exact rooted_certificate_grid_bound (u n) hd hn hc hc1 (N n) (K n)
    (F n) (T n) hTn hcardn hcountn

/-- Actual flag root population with an arbitrary vanishing positional-test factor,
including exp(C(log log n)^2). -/
theorem flag_bad_root_population_vanish_general {κ : ℕ → Type*} {c ν δ : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (R : ℕ → ℝ) (hR0 : ∀ᶠ n in atTop, 0 ≤ R n)
    (hRP : Tendsto (fun n => R n*(scaledParam 3 c n : ℝ)) atTop (𝓝 0))
    (hr : 0 ≤ ν*c^3) (hr1 : ν*c^3 < 1)
    (N K : ℕ → ℕ)
    (F : ∀ n, Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n, Finset (Fin n) → κ n → Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, ¬ e.IsDiag)
    (hAT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootRequired S hS) (T n S w))
    (hBT : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), ∀ hS : S.card = 4,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, Disjoint (squareRootAbsent S hS) (T n S w))
    (hcard : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 3*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S : Finset (Fin n), S.card = 4 →
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(R n)^(1+j)) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | δ*(n : ℝ)^4*(scaledParam 3 c n : ℝ)^4 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n)))
          (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S)) G).card}) atTop (𝓝 0) := by
  let t (n : ℕ) := R n * (scaledParam 3 c n : ℝ)
  let q (n : ℕ) := ∑ i ∈ range (N n), ∑ j ∈ range (K n), (ν*c^3)^i*t n^(1+j)
  have ht : Tendsto t atTop (𝓝 0) := hRP
  have ht0 : ∀ᶠ n : ℕ in atTop, 0 ≤ t n := hR0.mono fun n hn =>
    mul_nonneg hn (scaledParam 3 c n).property.1
  have hq : Tendsto q atTop (𝓝 0) := rooted_grid_vanish hr hr1 t ht0 ht N K
  have hlim : Tendsto (fun n => q n/δ) atTop (𝓝 0) := by simpa using hq.div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, ht0, hT,hAT,hBT,hcard,hcount] with n hn ht0n hTn hATn hBTn hcardn hcountn
  let p := scaledParam 3 c n
  have hp : 0 < (p : ℝ) := by dsimp [p]; rw [scaledParam_coe hn hc.le hc1]; positivity
  have hq0 : 0 ≤ q n := by
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg hr _) (pow_nonneg ht0n _)
  have hprob : ∀ S ∈ powersetCard 4 (univ : Finset (Fin n)),
      (flagGraphLaw n p).real (flagRootGridEvent S (N n) (K n) (F n S) (T n S)) ≤
        (p : ℝ)^4*q n := by
    intro S hS
    have hS' := (mem_powersetCard.mp hS).2
    have h := square_root_grid_bound hn hc.le hc1 S hS' (N n) (K n) (F n S) (T n S)
      (hTn S hS') (hATn S hS') (hBTn S hS') (hcardn S hS') (hcountn S hS')
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    calc
      (p : ℝ)^4*(1-(p : ℝ))^2 ≤ (p : ℝ)^4*1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]))
          (pow_nonneg p.2.1 _)
      _ = _ := mul_one _
  exact realizedRoots_population_tail (flagGraphLaw n p) (powersetCard 4 (univ : Finset (Fin n)))
    (fun S => flagRootGridEvent S (N n) (K n) (F n S) (T n S))
    (by positivity : 0 < (n : ℝ)^4) (pow_pos hp _) hq0 hδ
    (by rw [card_powersetCard,card_univ,Fintype.card_fin]; exact_mod_cast Nat.choose_le_pow n 4)
    (fun _ _ => (Set.toFinite _).measurableSet) hprob

/-- Actual LM root population with an arbitrary vanishing positional-test factor. -/
theorem lm_bad_root_population_vanish_general {κ : ℕ → Type*} {c ν δ : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (R : ℕ → ℝ) (hR0 : ∀ᶠ n in atTop, 0 ≤ R n)
    (hRP : Tendsto (fun n => R n*(scaledParam 2 c n : ℝ)) atTop (𝓝 0))
    (hr : 0 ≤ ν*c^2) (hr1 : ν*c^2 < 1)
    (N K : ℕ → ℕ)
    (F : ∀ n, Finset (Fin n) → ℕ → ℕ → Finset (κ n))
    (T : ∀ n, Finset (Fin n) → κ n → Finset (Finset (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, ∀ e ∈ T n S w, e.card = 3)
    (hcard : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ∀ w ∈ F n S i j, 2*i+1+j ≤ (T n S w).card)
    (hcount : ∀ᶠ n in atTop, ∀ S ∈ triangleRoots n,
      ∀ i < N n, ∀ j < K n, ((F n S i j).card : ℝ) ≤
        (n : ℝ)^i*ν^i*(R n)^(1+j)) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | δ*(n : ℝ)^3 ≤ (realizedRoots (triangleRoots n)
        (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S)) Y).card}) atTop (𝓝 0) := by
  let t (n : ℕ) := R n * (scaledParam 2 c n : ℝ)
  let q (n : ℕ) := ∑ i ∈ range (N n), ∑ j ∈ range (K n), (ν*c^2)^i*t n^(1+j)
  have ht : Tendsto t atTop (𝓝 0) := hRP
  have ht0 : ∀ᶠ n : ℕ in atTop, 0 ≤ t n := hR0.mono fun n hn =>
    mul_nonneg hn (scaledParam 2 c n).property.1
  have hq : Tendsto q atTop (𝓝 0) := rooted_grid_vanish hr hr1 t ht0 ht N K
  have hlim : Tendsto (fun n => q n/δ) atTop (𝓝 0) := by simpa using hq.div_const δ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, ht0,hT,hcard,hcount] with n hn ht0n hTn hcardn hcountn
  let p := scaledParam 2 c n
  have hq0 : 0 ≤ q n := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg hr _) (pow_nonneg ht0n _)
  have hprob : ∀ S ∈ triangleRoots n, (lmLaw n p).real
      (lmRootGridEvent (N n) (K n) (F n S) (T n S)) ≤ 1*q n := by
    intro S hS
    rw [one_mul]
    exact rooted_certificate_grid_bound {e : Finset (Fin n) | e.card = 3}
      (by norm_num : 0 < 2) hn hc hc1 (N n) (K n) (F n S) (T n S)
      (hTn S hS) (hcardn S hS) (hcountn S hS)
  have h := realizedRoots_population_tail (lmLaw n p) (triangleRoots n)
    (fun S => lmRootGridEvent (N n) (K n) (F n S) (T n S))
    (by positivity : 0 < (n : ℝ)^3) zero_lt_one hq0 hδ
    (by rw [triangleRoots_card]; exact_mod_cast Nat.choose_le_pow n 3)
    (fun _ _ => (Set.toFinite _).measurableSet) hprob
  simpa only [mul_one] using h

end RandomThresholds
