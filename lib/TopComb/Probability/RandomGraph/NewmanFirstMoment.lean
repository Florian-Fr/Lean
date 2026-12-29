module

public import TopComb.Probability.RandomGraph.GrowingDensityBound

/-! # Scalar asymptotics at the Newman scale

The clipped probability is exactly `(a/n)^(1/d)` for sufficiently large
`n`. A subpower support cap means `B(n) ≤ n^ε` eventually for every
positive `ε`; this is the form of `n^{o(1)}` needed by the first moment.
We prove the required monomial limits and instantiate the finite
growing-support estimate without leaving an asymptotic budget hypothesis.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory SimpleGraph unitInterval

namespace TopComb.RandomGraph

/-- The critical-scale edge probability, clipped only at small `n`. -/
def criticalEdgeProb (a : ℝ) (d : ℕ) (n : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((a / (n : ℝ)) ^ ((d : ℝ)⁻¹))

/-- A subpolynomial upper bound, with no lower bound or monotonicity required. -/
def Subpower (B : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤ (n : ℝ) ^ ε

theorem criticalEdgeProb_coe {a : ℝ} {d n : ℕ} (ha : 0 ≤ a)
    (hn : 1 ≤ n) (han : a ≤ (n : ℝ)) :
    (criticalEdgeProb a d n : ℝ) = (a / (n : ℝ)) ^ ((d : ℝ)⁻¹) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [criticalEdgeProb, Set.projIcc_of_mem]
  exact ⟨Real.rpow_nonneg (div_nonneg ha hn0.le) _,
    Real.rpow_le_one (div_nonneg ha hn0.le) ((div_le_one hn0).2 han) (by positivity)⟩

theorem criticalEdgeProb_factor {a : ℝ} {d n : ℕ} (ha : 0 ≤ a)
    (hn : 1 ≤ n) (han : a ≤ (n : ℝ)) :
    (criticalEdgeProb a d n : ℝ) = a ^ ((d : ℝ)⁻¹) *
      (n : ℝ) ^ (-((d : ℝ)⁻¹)) := by
  rw [criticalEdgeProb_coe ha hn han, Real.div_rpow ha (Nat.cast_nonneg n),
    Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

theorem criticalEdgeProb_pow_dimension {a : ℝ} {d n : ℕ} (ha : 0 ≤ a)
    (hd : 0 < d) (hn : 1 ≤ n) (han : a ≤ (n : ℝ)) :
    (criticalEdgeProb a d n : ℝ) ^ d = a / (n : ℝ) := by
  rw [criticalEdgeProb_coe ha hn han]
  exact Real.rpow_inv_natCast_pow (by positivity) hd.ne'

/-- Exact monomial substitution at the critical scale. -/
theorem criticalEdgeProb_monomial_eq {a : ℝ} {d n : ℕ}
    (ha : 0 ≤ a) (hn : 1 ≤ n) (han : a ≤ (n : ℝ)) (k e : ℕ) :
    (n : ℝ)^k * (criticalEdgeProb a d n : ℝ)^e =
      (a ^ ((d : ℝ)⁻¹))^e *
        (n : ℝ)^((k : ℝ) - (e : ℝ) * (d : ℝ)⁻¹) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    (n : ℝ)^k * (criticalEdgeProb a d n : ℝ)^e =
      (n : ℝ)^(k : ℝ) * ((a ^ ((d : ℝ)⁻¹))^e *
        (n : ℝ)^(-((d : ℝ)⁻¹) * (e : ℝ))) := by
          rw [Real.rpow_natCast, criticalEdgeProb_factor ha hn han, mul_pow,
            Real.rpow_mul hn0.le, Real.rpow_natCast]
    _ = (a ^ ((d : ℝ)⁻¹))^e * (n : ℝ)^((k : ℝ) - (e : ℝ) * (d : ℝ)⁻¹) := by
      rw [sub_eq_add_neg, Real.rpow_add hn0, show
        -((d : ℝ)⁻¹) * (e : ℝ) = -((e : ℝ) * (d : ℝ)⁻¹) by ring]
      ring

/-- Every negative-exponent critical-scale monomial stays negligible after
a fixed power of a subpower support cap is inserted. -/
theorem tendsto_subpower_mul_critical_monomial {a : ℝ} {d k e u : ℕ}
    {B : ℕ → ℕ} (ha : 0 ≤ a) (hd : 0 < d) (hB : Subpower B)
    (hne : d*k < e) :
    Tendsto (fun n : ℕ => (B n : ℝ)^u *
      ((n : ℝ)^k * (criticalEdgeProb a d n : ℝ)^e)) atTop (𝓝 0) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hgap : 0 < (e : ℝ) * (d : ℝ)⁻¹ - (k : ℝ) := by
    rw [sub_pos, ← div_eq_mul_inv, lt_div_iff₀ hd']
    exact_mod_cast (show k*d < e by simpa [Nat.mul_comm] using hne)
  let gap : ℝ := (e : ℝ) * (d : ℝ)⁻¹ - (k : ℝ)
  let ε : ℝ := gap / (2 * ((u : ℝ)+1))
  have hε : 0 < ε := div_pos hgap (by positivity)
  have hεu : ε * ((u : ℝ)+1) = gap/2 := by
    dsimp [ε]
    field_simp
  have hεbound : ε*(u : ℝ) ≤ gap/2 := by nlinarith [hεu]
  let C : ℝ := (a ^ ((d : ℝ)⁻¹))^e
  have hC : 0 ≤ C := by positivity
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ)^(-(gap/2))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < gap/2 by exact half_pos hgap)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (criticalEdgeProb a d n).2.1 _))) ?_
  filter_upwards [hB ε hε, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a] with n hnB hn han
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [criticalEdgeProb_monomial_eq ha hn han, show
    (k : ℝ) - (e : ℝ)*(d : ℝ)⁻¹ = -gap by dsimp [gap]; ring]
  change (B n : ℝ)^u * (C * (n : ℝ)^(-gap)) ≤ C * (n : ℝ)^(-(gap/2))
  calc
    (B n : ℝ)^u * (C * (n : ℝ)^(-gap))
        ≤ ((n : ℝ)^ε)^u * (C * (n : ℝ)^(-gap)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hnB _)
            (mul_nonneg hC (Real.rpow_nonneg hn0.le _))
    _ = C * (n : ℝ)^(ε*(u : ℝ) - gap) := by
        rw [← Real.rpow_natCast ((n : ℝ)^ε) u, ← Real.rpow_mul hn0.le,
          sub_eq_add_neg, Real.rpow_add hn0]
        ring
    _ ≤ C * (n : ℝ)^(-(gap/2)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hC

theorem tendsto_critical_monomial_zero {a : ℝ} {d k e : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hne : d*k < e) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * (criticalEdgeProb a d n : ℝ)^e) atTop (𝓝 0) := by
  have hB : Subpower (fun _ => 0) := fun ε _ => Eventually.of_forall fun n => by
    rw [Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg n) ε
  simpa using tendsto_subpower_mul_critical_monomial (u := 0) ha hd hB hne

theorem tendsto_critical_monomial_eq {a : ℝ} {d k e : ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (he : e = d*k) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * (criticalEdgeProb a d n : ℝ)^e) atTop (𝓝 (a^k)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop a] with n hn han
  have heq : (k : ℝ) - (e : ℝ)*(d : ℝ)⁻¹ = 0 := by
    rw [he, Nat.cast_mul]
    field_simp
    ring
  rw [criticalEdgeProb_monomial_eq ha hn han, heq, Real.rpow_zero, mul_one, he,
    pow_mul, Real.rpow_inv_natCast_pow ha hd.ne']

/-- Uniformly no small support has the stated rational density gap at the
critical probability and an arbitrary subpower cap. -/
theorem whp_no_dense_support_critical {a : ℝ} {d l : ℕ} {B : ℕ → ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hl : 0 < l) (hB : Subpower B)
    (e : ℕ → ℕ) (he : ∀ v, 1 ≤ v → (l*d+1)*v ≤ l*e v) :
    WHP (criticalEdgeProb a d) (fun n G =>
      ¬ ∃ v, 1 ≤ v ∧ v ≤ B n ∧ HasDense G v (e v)) := by
  let r : ℕ → ℝ := fun n => (B n : ℝ)^2 * (criticalEdgeProb a d n : ℝ)
  let s : ℕ → ℝ := fun n => (n : ℝ)^l * (r n)^(l*d+1)
  let q : ℕ → ℝ := fun n => (s n)^((l : ℝ)⁻¹)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_subpower_mul_critical_monomial (k := 0) (e := 1) (u := 2)
      ha hd hB (by omega)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := tendsto_subpower_mul_critical_monomial (k := l) (e := l*d+1)
      (u := 2*(l*d+1)) ha hd hB (by rw [Nat.mul_comm d l]; omega)
    convert h using 1
    ext n
    dsimp [s,r]
    rw [mul_pow, ← pow_mul]
    ring
  have hs_nonneg (n : ℕ) : 0 ≤ s n :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (criticalEdgeProb a d n).2.1) _)
  have hq0 : Tendsto q atTop (𝓝 0) := by
    have hl' : (l : ℝ)⁻¹ ≠ 0 := by positivity
    simpa [q, Real.zero_rpow hl'] using hs0.rpow_const
      (Or.inr (by positivity : 0 ≤ (l : ℝ)⁻¹))
  apply whp_no_dense_support_of_scalar_budget _ B d l e q hl he hq0
    (Eventually.of_forall fun n => Real.rpow_nonneg (hs_nonneg n) _)
    (hq0.eventually_lt_const zero_lt_one)
    (hr0.eventually_le_const zero_lt_one)
  refine Eventually.of_forall fun n => ?_
  change s n ≤ (s n ^ ((l : ℝ)⁻¹))^l
  rw [Real.rpow_inv_natCast_pow (hs_nonneg n) hl.ne']

/-- The logarithmic caps in the breadth-first construction are subpower. -/
theorem Subpower.of_le_exp_loglog_sq {B : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ᶠ n : ℕ in atTop, (B n : ℝ) ≤
      Real.exp (C * (Real.log (Real.log (n : ℝ)))^2)) : Subpower B := by
  intro ε hε
  have hδ : 0 < ε/(C+1) := div_pos hε (by linarith)
  have ho := (isLittleO_log_rpow_rpow_atTop (s := 1) 2 zero_lt_one).bound hδ
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hB, hlog.eventually ho, eventually_ge_atTop 2] with n hn hno hn2
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hno' : (Real.log (Real.log (n : ℝ)))^2 ≤ ε/(C+1) * Real.log (n : ℝ) := by
    rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hl.le] at hno
    exact hno
  refine hn.trans ?_
  rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
  have hh : C * (Real.log (Real.log (n : ℝ)))^2 ≤ C *
      (ε/(C+1) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hno' hC
  have hCδ : C * (ε/(C+1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < C+1)]
    nlinarith
  calc C * (Real.log (Real.log (n : ℝ)))^2 ≤
      C * (ε/(C+1) * Real.log (n : ℝ)) := hh
    _ = (C * (ε/(C+1))) * Real.log (n : ℝ) := by ring
    _ ≤ ε * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hCδ hl.le
    _ = Real.log (n : ℝ) * ε := mul_comm _ _

/-- The least integer edge count witnessing the rational density threshold. -/
def rationalDensityThreshold (d l v : ℕ) (hl : 0 < l) : ℕ :=
  Nat.find (show ∃ m : ℕ, (l*d+1)*v ≤ l*m from
    ⟨(l*d+1)*v, Nat.le_mul_of_pos_left _ hl⟩)

theorem rationalDensityThreshold_spec (d l v : ℕ) (hl : 0 < l) :
    (l*d+1)*v ≤ l*rationalDensityThreshold d l v hl := by
  unfold rationalDensityThreshold
  exact Nat.find_spec (p := fun m : ℕ => (l*d+1)*v ≤ l*m) _

theorem rationalDensityThreshold_le {d l v m : ℕ} (hl : 0 < l)
    (hm : (l*d+1)*v ≤ l*m) : rationalDensityThreshold d l v hl ≤ m := by
  unfold rationalDensityThreshold
  exact Nat.find_min' (p := fun m : ℕ => (l*d+1)*v ≤ l*m) _ hm

/-- The actual event in the small-density argument: no support of size at
most `B n` spans a chosen family of at least `(d+1/l)v` edges. -/
theorem whp_no_dense_support_rational_critical {a : ℝ} {d l : ℕ} {B : ℕ → ℕ}
    (ha : 0 ≤ a) (hd : 0 < d) (hl : 0 < l) (hB : Subpower B) :
    WHP (criticalEdgeProb a d) (fun n G => ¬ ∃ v m,
      1 ≤ v ∧ v ≤ B n ∧ (l*d+1)*v ≤ l*m ∧ HasDense G v m) := by
  apply (whp_no_dense_support_critical ha hd hl hB
    (fun v => rationalDensityThreshold d l v hl)
    (fun v _ => rationalDensityThreshold_spec d l v hl)).mono
  intro n G h
  rintro ⟨v,m,hv,hvB,hm,T,hT,F,hF,hcard,hE⟩
  obtain ⟨F',hF',hcard'⟩ := Finset.exists_subset_card_eq
    (show rationalDensityThreshold d l v hl ≤ F.card from
      hcard ▸ rationalDensityThreshold_le hl hm)
  exact h ⟨v,hv,hvB,T,hT,F',hF'.trans hF,hcard',fun e he => hE e (hF' he)⟩

end TopComb.RandomGraph
