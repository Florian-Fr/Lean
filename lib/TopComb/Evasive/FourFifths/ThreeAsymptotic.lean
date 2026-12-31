module

public import TopComb.Evasive.FourFifths.ThreeFinite

@[expose] public section

noncomputable section
open Set TopComb
namespace TopComb.Evasive.FourFifths.Three

/-- The exact target intervals in the unequal-center Matomäki–Maynard–Shao adaptation. -/
def mmsWindow (θ:ℝ) (n:ℕ) : ℕ := ⌊((n:ℝ)/1000)^θ⌋₊

theorem mmsWindow_bound {θ:ℝ} (hθ:0≤θ) :
    ∀ᶠ n in Filter.atTop, ((2*mmsWindow θ n+1:ℕ):ℝ)≤3*(n:ℝ)^θ := by
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : 0≤(n:ℝ)/1000 := by positivity
  have hd := Real.rpow_le_rpow hx (show (n:ℝ)/1000≤(n:ℝ) by linarith) hθ
  have hf := Nat.floor_le (Real.rpow_nonneg hx θ)
  have hp := Real.one_le_rpow hn' hθ
  unfold mmsWindow
  push_cast
  linarith

theorem mmsInterval_asymptotic (finite_bound:PrimeFiniteBound) {θ:ℝ}
    (hθ:0≤θ) (hθ':θ<1) (hprime:SymmetricShortIntervals (mmsWindow θ)) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-13*(n:ℝ)^(1+θ)≤k := by
  have h := primeWindow_asymptotic finite_bound (window_of_short_intervals hprime)
    hθ hθ' (by norm_num : (0:ℝ)≤3) (mmsWindow_bound hθ)
  have hconst : (4*(3:ℝ)+1)=13 := by norm_num
  rw [hconst] at h
  exact h

/-- Extend an eventually uniform real inequality to all graph orders by changing the constant. -/
theorem all_orders_of_eventually {α C:ℝ} (hα:0≤α) (hC:0≤C)
    (h : ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^(1+α)≤k) :
    ∃ C':ℝ,0≤C' ∧ ∀ (n:ℕ) (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-C'*(n:ℝ)^(1+α)≤k := by
  obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp h
  let C':ℝ:=C+(N:ℝ)^2
  have hC' : 0≤C' := by positivity
  refine ⟨C',hC',?_⟩
  intro n V _ f k hcard hf
  by_cases hNn:N≤n
  · have hl := hN n hNn V f k hcard hf
    have hc := mul_le_mul_of_nonneg_right (show C≤C' by dsimp [C']; linarith [sq_nonneg (N:ℝ)])
      (Real.rpow_nonneg (Nat.cast_nonneg n) (1+α))
    linarith
  · have hk:(0:ℝ)≤k := Nat.cast_nonneg _
    by_cases hn:n=0
    · rw [hn]
      have hzero : (0:ℝ)^(1+α)=0 := Real.zero_rpow (by linarith)
      simp [hzero]
    · have hn' : (1:ℝ)≤n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hp := Real.one_le_rpow hn' (show 0≤1+α by linarith)
      have hc := mul_le_mul_of_nonneg_left hp hC'
      have hnr : (n:ℝ)≤N := by exact_mod_cast (le_of_not_ge hNn)
      have hsq : (n:ℝ)^2≤(N:ℝ)^2 := by gcongr
      have hC'' : (N:ℝ)^2≤C' := by dsimp [C']; linarith
      have hn2:(0:ℝ)≤(n:ℝ)^2 := by positivity
      linarith

/-- The precise analytic input needed for the paper's exponent; this is not an axiom. -/
def MMSPrimeInput : Prop := ∀ θ:ℝ,(11/20:ℝ)<θ → θ<3/5 → SymmetricShortIntervals (mmsWindow θ)

theorem mms_main_of_finite (finite_bound:PrimeFiniteBound) (prime_input:MMSPrimeInput)
    {ε:ℝ} (hε:0<ε) :
    ∃ C:ℝ,0≤C ∧ ∀ (n:ℕ) (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-C*(n:ℝ)^((31/20:ℝ)+ε)≤k := by
  let θ:ℝ:=11/20+min (ε/2) (1/40:ℝ)
  have hmin : 0<min (ε/2) (1/40:ℝ) := lt_min (by linarith) (by norm_num)
  have hθ:(11/20:ℝ)<θ := by dsimp [θ]; linarith
  have hθ':θ<3/5 := by
    dsimp [θ]
    have h:=min_le_right (ε/2) (1/40:ℝ)
    linarith
  have hθ0:0≤θ := by linarith
  have hθ1:θ<1 := by linarith
  have hθeps:θ≤(11/20:ℝ)+ε := by
    dsimp [θ]
    have h:=min_le_left (ε/2) (1/40:ℝ)
    linarith
  have h:=mmsInterval_asymptotic finite_bound hθ0 hθ1 (prime_input θ hθ hθ')
  have h' : ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-13*(n:ℝ)^(1+((11/20:ℝ)+ε))≤k := by
    filter_upwards [h,Filter.eventually_ge_atTop (1:ℕ)] with n hn hn1
    intro V _ f k hc hf
    have hn1' : (1:ℝ)≤n := by exact_mod_cast hn1
    have hp:=Real.rpow_le_rpow_of_exponent_le hn1' (show 1+θ≤1+((11/20:ℝ)+ε) by linarith)
    have hl:=hn V f k hc hf
    linarith
  have h'' := all_orders_of_eventually (show (0:ℝ)≤11/20+ε by linarith)
    (by norm_num : (0:ℝ)≤13) h'
  have he : (1:ℝ)+(11/20+ε)=31/20+ε := by ring
  rwa [he] at h''

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.mmsWindow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mmsWindow_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.mmsInterval_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mmsInterval_asymptotic
/-- info: 'TopComb.Evasive.FourFifths.Three.all_orders_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.all_orders_of_eventually
/-- info: 'TopComb.Evasive.FourFifths.Three.mms_main_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.mms_main_of_finite
