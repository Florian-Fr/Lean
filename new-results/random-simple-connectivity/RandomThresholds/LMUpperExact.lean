import RandomThresholds.LMActiveSupply
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
noncomputable section
namespace RandomThresholds.LMUpperExact
open LMActiveSupply LMFiniteCatalogue LMRootActiveLimit LMWitnessCounting LMColumnSupply LMWeakSupply
open PlanarEnumeration
noncomputable local instance (d : ℕ) : Fintype (LMType d) := Fintype.ofFinite _

theorem floor_linear_tendsto {a : ℝ} (ha : 0<a) : Tendsto (linearTarget a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha
  filter_upwards [h.eventually_ge_atTop (b:ℝ)] with n hn
  exact Nat.le_floor hn

theorem floor_scaled_limit {a c : ℝ} (ha : 0<a) (hc : 0<c) (hc1 : c≤1) :
    Tendsto (fun n : ℕ => (linearTarget a n:ℝ)*(scaledParam 2 c n:ℝ)^2) atTop (𝓝 (a*c^2)) := by
  have hinv : Tendsto (fun n : ℕ => c^2/(n:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (c^2)
    simpa [div_eq_mul_inv] using h
  have hlo : Tendsto (fun n : ℕ => a*c^2-c^2/(n:ℝ)) atTop (𝓝 (a*c^2)) := by
    simpa using tendsto_const_nhds.sub hinv (a:=a*c^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [scaledParam_pow (by decide) hn hc.le hc1]
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hf : a*(n:ℝ)-1 ≤ (linearTarget a n:ℝ) := by
      have H := Nat.lt_floor_add_one (a*(n:ℝ))
      unfold linearTarget
      linarith
    calc
      a*c^2-c^2/(n:ℝ) = (a*(n:ℝ)-1)*(c^2/(n:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [scaledParam_pow (by decide) hn hc.le hc1]
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    calc
      _ ≤ (a*(n:ℝ))*(c^2/(n:ℝ)) := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = _ := by field_simp

theorem weak_supply_actual {c : ℝ} (hc : lmCritical<c) (hc1 : c≤1) :
    WeakSupply (scaledParam 2 c) := by
  have hc0 : 0<c := (show 0<lmCritical by unfold lmCritical; positivity).trans hc
  have hc2 : 27/256<c^2 := by
    unfold lmCritical at hc
    have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤27)
    have h0 := Real.sqrt_nonneg (27:ℝ)
    nlinarith
  let a := (1-(27/256)/c^2)/4
  let b := 1-2*a
  have ha : 0<a := by
    dsimp [a]
    have h : (27/256:ℝ)/c^2<1 := (div_lt_iff₀ (sq_pos_of_pos hc0)).2 (by simpa using hc2)
    linarith
  have ha4 : a<1/4 := by
    dsimp [a]
    have h : 0<(27/256:ℝ)/c^2 := by positivity
    linarith
  have hb : 0<b := by dsimp [b]; linarith
  have hcA : a*c^2=(c^2-27/256)/4 := by
    dsimp [a]
    field_simp
  have hy : 27/256<b*c^2 := by
    dsimp [b]
    nlinarith [hcA]
  obtain ⟨L,hL⟩ := intensity_gt_one (s:=a*c^2) (y:=b*c^2) (by positivity) hy
  let Λ := lambda (size (L:=L)) (a*c^2) (b*c^2)
  have hΛ : 1<Λ := hL
  intro δ hδ
  let θ := δ*(1-Λ⁻¹)/16
  have hθ : 0<θ := by
    dsimp [θ]
    have h := (inv_lt_one₀ (show 0<Λ by linarith)).2 hΛ
    positivity
  let ρ := θ*a/2
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  refine ⟨ρ,hρ,?_⟩
  intro k hk
  let m := linearTarget a
  let A := linearTarget b
  let p := scaledParam 2 c
  have hm := floor_linear_tendsto ha
  have hA := floor_linear_tendsto hb
  have hp : Tendsto (fun n => (p n:ℝ)) atTop (𝓝 0) := by
    simpa [p] using polylog_scaledParam_tends_zero (d:=2) (by decide) hc0.le hc1 0
  have hmp := floor_scaled_limit ha hc0 hc1
  have hAp := floor_scaled_limit hb hc0 hc1
  have he := active_fraction_eventually (size (L:=L)) template k m A p (a*c^2) (b*c^2)
    hm hA hp hmp hAp (canonical L) (by positivity) (by positivity) hΛ δ hδ
  have hfit : ∀ᶠ n : ℕ in atTop, 4≤a*(n:ℝ) := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop ha
    exact H.eventually_ge_atTop _
  filter_upwards [he,hfit] with n he hfit
  intro r x hrx
  have hfit' : (m n:ℝ)+1+(A n:ℝ)+3≤n := by
    have hf1 := Nat.floor_le (show 0≤a*(n:ℝ) by positivity)
    have hf2 := Nat.floor_le (show 0≤b*(n:ℝ) by positivity)
    change (m n:ℝ)≤a*(n:ℝ) at hf1
    change (A n:ℝ)≤b*(n:ℝ) at hf2
    dsimp [b] at hf2
    nlinarith
  have hfitNat : (m n+1)+A n+3≤n := by exact_mod_cast hfit'
  obtain ⟨e,her,hex⟩ := exists_pool_embedding hfitNat r x hrx
  have ht : (linearTarget ρ n:ℝ)≤θ*(m n+2) := by
    have hf := Nat.floor_le (show 0≤ρ*(n:ℝ) by positivity)
    change (linearTarget ρ n:ℝ)≤ρ*(n:ℝ) at hf
    have hl := Nat.lt_floor_add_one (a*(n:ℝ))
    change a*(n:ℝ)<(m n:ℝ)+1 at hl
    dsimp [ρ] at hf
    nlinarith [mul_nonneg hθ.le (show 0≤a*(n:ℝ) by positivity),
      mul_nonneg hθ.le (show 0≤(m n:ℝ)+1-a*(n:ℝ) by linarith)]
  refine (active_failure_transfer (L:=L) (k:=k) (M:=linearTarget ρ n) e r x her hex (p n)).trans ?_
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans he
  change ((univ.filter (fun z : Fin (m n+2) =>
    0<LMRootRelabel.rootCount (size (L:=L)) template (k:=k) z ω)).card:ℝ)<θ*(m n+2)
  exact (show ((univ.filter _).card:ℝ)<(linearTarget ρ n:ℝ) by exact_mod_cast hω).trans_le ht

/-- The sharp upper threshold of simple connectivity for the actual
Linial–Meshulam random two-complex. -/
theorem lm_sharp_upper : LMUpperThreshold :=
  lm_upper_of_weakSupply (fun _ hc hc1 => weak_supply_actual hc hc1)

end RandomThresholds.LMUpperExact
