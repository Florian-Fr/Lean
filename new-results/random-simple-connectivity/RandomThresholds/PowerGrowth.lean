import RandomThresholds.QuotientAssembly

/-! # Elementary polynomial-growth bookkeeping for concrete graph parameters -/

set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
namespace RandomThresholds

/-- Nonnegative eventual polynomial upper bound. -/
def PowUpper (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ f n ≤ C*(n:ℝ)^a

/-- Eventual positive polynomial lower bound. -/
def PowLower (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^a ≤ f n

def PowExact (f : ℕ → ℝ) (a : ℝ) : Prop := PowUpper f a ∧ PowLower f a

theorem powExact_rpow (a : ℝ) : PowExact (fun n => (n:ℝ)^a) a := by
  exact ⟨⟨1,zero_le_one,Eventually.of_forall fun n => ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,by simp⟩⟩,
    ⟨1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩⟩

theorem powExact_const {c : ℝ} (hc : 0 < c) : PowExact (fun _ => c) 0 := by
  exact ⟨⟨c,hc.le,Eventually.of_forall fun _ => by simp [hc.le]⟩,
    ⟨c,hc,Eventually.of_forall fun _ => by simp⟩⟩

theorem powUpper_mul {f g : ℕ → ℝ} {a b : ℝ} (hf : PowUpper f a) (hg : PowUpper g b) :
    PowUpper (fun n => f n*g n) (a+b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop (1:ℕ)] with n hf hg hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  refine ⟨mul_nonneg hf.1 hg.1,(mul_le_mul hf.2 hg.2 hg.1 (by positivity)).trans_eq ?_⟩
  rw [Real.rpow_add hn']
  ring

theorem powLower_mul {f g : ℕ → ℝ} {a b : ℝ} (hf : PowLower f a) (hg : PowLower g b) :
    PowLower (fun n => f n*g n) (a+b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop (1:ℕ)] with n hf hg hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.rpow_add hn']
  have h := mul_le_mul hf hg (by positivity : 0 ≤ D*(n:ℝ)^b)
    ((by positivity : 0 ≤ C*(n:ℝ)^a).trans hf)
  convert h using 1; ring

theorem powExact_mul {f g : ℕ → ℝ} {a b : ℝ} (hf : PowExact f a) (hg : PowExact g b) :
    PowExact (fun n => f n*g n) (a+b) := ⟨powUpper_mul hf.1 hg.1,powLower_mul hf.2 hg.2⟩

theorem powUpper_add {f g : ℕ → ℝ} {a b : ℝ} (hf : PowUpper f a) (hg : PowUpper g b) :
    PowUpper (fun n => f n+g n) (max a b) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hf,hg,eventually_ge_atTop (1:ℕ)] with n hf hg hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have ha := Real.rpow_le_rpow_of_exponent_le hn' (le_max_left a b)
  have hb := Real.rpow_le_rpow_of_exponent_le hn' (le_max_right a b)
  refine ⟨add_nonneg hf.1 hg.1,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left ha hC,mul_le_mul_of_nonneg_left hb hD]

theorem powUpper_weaken {f : ℕ → ℝ} {a b : ℝ} (h : PowUpper f a) (hab : a ≤ b) :
    PowUpper f b := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn hn'
  exact ⟨hn.1,hn.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') hab) hC)⟩

theorem powUpper_congr {f g : ℕ → ℝ} {a : ℝ}
    (h : PowUpper f a) (he : f =ᶠ[atTop] g) : PowUpper g a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,by filter_upwards [h,he] with n hn hne; simpa [← hne] using hn⟩

theorem powLower_congr {f g : ℕ → ℝ} {a : ℝ}
    (h : PowLower f a) (he : f =ᶠ[atTop] g) : PowLower g a := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,by filter_upwards [h,he] with n hn hne; simpa [← hne] using hn⟩

/-- Any strictly smaller polynomial upper growth is eventually below any
positive larger polynomial lower growth. -/
theorem powUpper_eventually_le {f g : ℕ → ℝ} {a b : ℝ}
    (hf : PowUpper f a) (hg : PowLower g b) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, f n ≤ g n := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : ∀ᶠ n : ℕ in atTop, C/D ≤ (n:ℝ)^(b-a) := h.eventually_ge_atTop _
  filter_upwards [hf,hg,ht,eventually_ge_atTop (1:ℕ)] with n hf hg ht hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  refine hf.2.trans (?_ : C*(n:ℝ)^a ≤ g n)
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hD).mp ht) (Real.rpow_nonneg hn'.le _)).trans ?_
  calc
    _ = D*((n:ℝ)^(b-a)*(n:ℝ)^a) := by ring
    _ = D*(n:ℝ)^b := by rw [← Real.rpow_add hn']; congr 1; ring
    _ ≤ _ := hg

/-- Polynomial upper bound with negative exponent tends to zero. -/
theorem powUpper_tends_zero {f : ℕ → ℝ} {a : ℝ} (hf : PowUpper f a) (ha : a < 0) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,hC,hf⟩ := hf
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := h.const_mul C
  have hlim' : Tendsto (fun n : ℕ => C*(n:ℝ)^a) atTop (𝓝 0) := by simpa [Function.comp_def,neg_neg] using hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (hf.mono fun n h => h.1) (hf.mono fun n h => h.2)


/-- Exponential damping defeats every polynomial at a growing scale. -/
theorem powUpper_exp_neg_tends_zero {f g : ℕ → ℝ} {a b : ℝ}
    (hf : PowUpper f a) (hg : PowLower g b) (hb : 0 < b) :
    Tendsto (fun n => f n*Real.exp (-g n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a/b) D hD).comp
    ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hlim : Tendsto (fun n : ℕ => C*((n:ℝ)^a*Real.exp (-D*(n:ℝ)^b))) atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => C*(((n:ℝ)^b)^(a/b)*Real.exp (-D*(n:ℝ)^b))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using h.const_mul C
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 3
    field_simp [ne_of_gt hb]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact hf.mono (fun n h => mul_nonneg h.1 (Real.exp_nonneg _))
  · filter_upwards [hf,hg] with n hf hg
    rw [← mul_assoc]
    exact mul_le_mul hf.2 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
      (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Positive powers rounded down retain their polynomial exponent. -/
theorem powExact_floor {a : ℝ} (ha : 0 < a) :
    PowExact (fun n : ℕ => (⌊(n:ℝ)^a⌋₊:ℝ)) a := by
  refine ⟨⟨1,zero_le_one,Eventually.of_forall fun n => ⟨Nat.cast_nonneg _,
    by simpa using Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) a)⟩⟩,⟨1/2,by norm_num,?_⟩⟩
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 2] with n hn
  change 2 ≤ (n:ℝ)^a at hn
  have hh := Nat.lt_floor_add_one ((n:ℝ)^a)
  linarith

/-- Positive powers rounded up retain their polynomial exponent. -/
theorem powExact_ceil {a : ℝ} (ha : 0 < a) :
    PowExact (fun n : ℕ => (⌈(n:ℝ)^a⌉₊:ℝ)) a := by
  refine ⟨⟨2,by norm_num,?_⟩,⟨1,zero_lt_one,Eventually.of_forall fun n =>
    by simpa using Nat.le_ceil ((n:ℝ)^a)⟩⟩
  have h := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop 1] with n hn
  change 1 ≤ (n:ℝ)^a at hn
  have hh := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) a)
  exact ⟨Nat.cast_nonneg _,by linarith⟩

theorem powUpper_natPower {f : ℕ → ℝ} {a : ℝ} (hf : PowUpper f a) (k : ℕ) :
    PowUpper (fun n => (f n)^k) (a*k) := by
  induction k with
  | zero => simpa using (powExact_const (c := 1) zero_lt_one).1
  | succ k ih =>
    have h := powUpper_mul ih hf
    convert h using 1
    · ext n; rw [pow_succ]
    · rw [Nat.cast_succ]; ring

theorem powLower_natPower {f : ℕ → ℝ} {a : ℝ} (hf : PowLower f a) (k : ℕ) :
    PowLower (fun n => (f n)^k) (a*k) := by
  induction k with
  | zero => simpa using (powExact_const (c := 1) zero_lt_one).2
  | succ k ih =>
    have h := powLower_mul ih hf
    convert h using 1
    · ext n; rw [pow_succ]
    · rw [Nat.cast_succ]; ring

theorem powExact_natPower {f : ℕ → ℝ} {a : ℝ} (hf : PowExact f a) (k : ℕ) :
    PowExact (fun n => (f n)^k) (a*k) :=
  ⟨powUpper_natPower hf.1 k,powLower_natPower hf.2 k⟩

theorem powUpper_constMul {f : ℕ → ℝ} {a c : ℝ} (hf : PowUpper f a) (hc : 0 < c) :
    PowUpper (fun n => c*f n) a := by
  simpa using powUpper_mul (powExact_const hc).1 hf

theorem powLower_constMul {f : ℕ → ℝ} {a c : ℝ} (hf : PowLower f a) (hc : 0 < c) :
    PowLower (fun n => c*f n) a := by
  simpa using powLower_mul (powExact_const hc).2 hf

theorem powExact_constMul {f : ℕ → ℝ} {a c : ℝ} (hf : PowExact f a) (hc : 0 < c) :
    PowExact (fun n => c*f n) a := ⟨powUpper_constMul hf.1 hc,powLower_constMul hf.2 hc⟩

theorem powExact_scaledParam {d : ℕ} {c : ℝ} (_hd : 0 < d) (hc : 0 < c) (hc1 : c ≤ 1) :
    PowExact (fun n : ℕ => (scaledParam d c n : ℝ)) (-(1/(d:ℝ))) := by
  have h := powExact_constMul (powExact_rpow (-(1/(d:ℝ)))) hc
  have he : (fun n : ℕ => c*(n:ℝ)^(-(1/(d:ℝ)))) =ᶠ[atTop] (fun n => (scaledParam d c n:ℝ)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact (scaledParam_coe hn hc.le hc1).symm
  exact ⟨powUpper_congr h.1 he,powLower_congr h.2 he⟩

/-- Pointwise bounded nonnegative functions inherit polynomial upper bounds. -/
theorem powUpper_of_le {f g : ℕ → ℝ} {a : ℝ} (hg : PowUpper g a)
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ f n ≤ g n) : PowUpper f a := by
  obtain ⟨C,hC,hg⟩ := hg
  exact ⟨C,hC,by filter_upwards [h,hg] with n h hg; exact ⟨h.1,h.2.trans hg.2⟩⟩

theorem powLower_of_le {f g : ℕ → ℝ} {a : ℝ} (hf : PowLower f a)
    (h : ∀ᶠ n : ℕ in atTop, f n ≤ g n) : PowLower g a := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,by filter_upwards [hf,h] with n hf h; exact hf.trans h⟩

theorem powExact_floor_of_growth {f : ℕ → ℝ} {a : ℝ}
    (hf : PowExact f a) (ha : 0 < a) : PowExact (fun n => (⌊f n⌋₊:ℝ)) a := by
  refine ⟨powUpper_of_le hf.1 ?_,?_⟩
  · obtain ⟨C,hC,hf⟩ := hf.1
    exact hf.mono (fun n h => ⟨Nat.cast_nonneg _,Nat.floor_le h.1⟩)
  · have htwo : ∀ᶠ n : ℕ in atTop, (2:ℝ) ≤ f n :=
      powUpper_eventually_le (powExact_const (c := 2) (by norm_num)).1 hf.2 ha
    refine powLower_of_le (powLower_constMul hf.2 (c := 1/2) (by norm_num)) ?_
    filter_upwards [htwo] with n hn
    have hh := Nat.lt_floor_add_one (f n)
    linarith

/-- Exponent domination implies exponential ratio damping. -/
theorem powUpper_exp_div_pow_tends_zero {f g : ℕ → ℝ} {k : ℕ → ℕ} {a b d : ℝ}
    (hf : PowUpper f a) (hg : PowUpper g b) (hk : PowLower (fun n => (k n:ℝ)) d)
    (hbd : b < d) (hd : 0 < d) :
    Tendsto (fun n => f n*Real.exp (g n)/(2:ℝ)^k n) atTop (𝓝 0) := by
  have hlog : 0 < Real.log 2 / 2 := by positivity
  have hh := powUpper_eventually_le hg (powLower_constMul hk hlog) hbd
  have hlim := powUpper_exp_neg_tends_zero hf (powLower_constMul hk hlog) hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · obtain ⟨C,hC,hf⟩ := hf
    exact hf.mono (fun n h => div_nonneg (mul_nonneg h.1 (Real.exp_nonneg _)) (by positivity))
  · obtain ⟨C,hC,hf⟩ := hf
    filter_upwards [hf,hh] with n hf hh
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),mul_div_assoc,← Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ hf.1
    apply Real.exp_le_exp.mpr
    nlinarith

/-- An entropy exponential with strictly smaller polynomial exponent than
the negative testing exponent tends to zero. -/
theorem powUpper_exp_difference_tends_zero {f g : ℕ → ℝ} {a b : ℝ}
    (hf : PowUpper f a) (hg : PowLower g b) (hab : a < b) (hb : 0 < b) :
    Tendsto (fun n => Real.exp (f n-g n)) atTop (𝓝 0) := by
  have hh := powUpper_eventually_le hf (powLower_constMul hg (c := 1/2) (by norm_num)) hab
  have hlim := powUpper_exp_neg_tends_zero (powExact_const (c := 1) zero_lt_one).1
    (powLower_constMul hg (c := 1/2) (by norm_num)) hb
  have hlim' : Tendsto (fun n => Real.exp (-(1/2*g n))) atTop (𝓝 0) := by simpa using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => Real.exp_nonneg _) ?_
  filter_upwards [hh] with n hh
  exact Real.exp_le_exp.mpr (by linarith)

/-- Exact partition into a row set and three disjoint column subblocks. -/
theorem exists_rect_parts (n r : ℕ) (hr : r ≤ n) :
    ∃ (R B : Finset (Fin n)) (C : Fin 3 → Finset (Fin n)),
      R.card = r ∧ B.card = n-r ∧ Disjoint R B ∧ R ∪ B = univ ∧
      (∀ j, C j ⊆ B) ∧ (∀ j, (C j).card = (n-r)/3) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  obtain ⟨R,hR,hRc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hr)
  let B := univ \ R
  have hBc : B.card = n-r := by rw [card_sdiff_of_subset hR,hRc,card_univ,Fintype.card_fin]
  let k := (n-r)/3
  have hk : k ≤ B.card := by rw [hBc]; omega
  obtain ⟨C0,hC0,hC0c⟩ := exists_subset_card_eq hk
  have hk1 : k ≤ (B \ C0).card := by rw [card_sdiff_of_subset hC0,hBc,hC0c]; omega
  obtain ⟨C1,hC1,hC1c⟩ := exists_subset_card_eq hk1
  have hC1B : C1 ⊆ B := hC1.trans sdiff_subset
  have hC01 : Disjoint C0 C1 := Finset.disjoint_left.mpr (fun e he hf => (mem_sdiff.mp (hC1 hf)).2 he)
  have hC01B : C0 ∪ C1 ⊆ B := union_subset hC0 hC1B
  have hk2 : k ≤ (B \ (C0 ∪ C1)).card := by
    rw [card_sdiff_of_subset hC01B,card_union_of_disjoint hC01,hC0c,hC1c,hBc]
    omega
  obtain ⟨C2,hC2,hC2c⟩ := exists_subset_card_eq hk2
  have hC2B := hC2.trans sdiff_subset
  have hC02 : Disjoint C0 C2 := Finset.disjoint_left.mpr (fun e he hf =>
    (mem_sdiff.mp (hC2 hf)).2 (mem_union_left _ he))
  have hC12 : Disjoint C1 C2 := Finset.disjoint_left.mpr (fun e he hf =>
    (mem_sdiff.mp (hC2 hf)).2 (mem_union_right _ he))
  let C : Fin 3 → Finset (Fin n) := fun j => if j = 0 then C0 else if j = 1 then C1 else C2
  refine ⟨R,B,C,hRc,hBc,?_,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr (fun e he hf => (mem_sdiff.mp hf).2 he)
  · ext x; simp [B]
  · intro j; fin_cases j <;> simp [C,hC0,hC1B,hC2B]
  · intro j; fin_cases j <;> simp [C,hC0c,hC1c,hC2c,k]
  · intro i j hne
    fin_cases i <;> fin_cases j <;> simp_all [C,disjoint_comm]

end RandomThresholds
