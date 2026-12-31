module

public import TopComb.Evasive.FourFifths.ThreeArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open TopComb
noncomputable section
namespace TopComb.Evasive.FourFifths.Three

theorem choose_two_real (c:ℕ) :
    (c.choose 2 : ℝ) = (c:ℝ)*((c:ℝ)-1)/2 := by
  have h := Nat.choose_two_right c
  cases c with
  | zero => norm_num
  | succ c =>
    have h' : 2*((c+1).choose 2)=(c+1)*c := by
      have h := Nat.choose_two_right (c+1)
      rw [Nat.add_sub_cancel] at h
      have he : 2∣(c+1)*c := by
        rcases Nat.even_or_odd c with ⟨v,hv⟩|⟨v,hv⟩
        · rw [hv]; exact ⟨(v+v+1)*v,by ring⟩
        · rw [hv]; exact ⟨(v+1)*(v+v+1),by ring⟩
      rw [h,Nat.mul_comm, Nat.div_mul_cancel he]
    have hr : (2:ℝ)*((c+1).choose 2)=((c:ℝ)+1)*(c:ℝ) := by exact_mod_cast h'
    push_cast
    nlinarith

theorem W_real (n c:ℕ) (h:c≤n) :
    (W n c:ℝ) = (n:ℝ)*(c:ℝ)-((c:ℝ)^2+(c:ℝ))/2 := by
  unfold W
  push_cast [Nat.cast_sub h]
  rw [choose_two_real]
  ring

theorem small_prime_lower (n a H:ℕ) (h1:5*a≤n) (h2:n≤5*a+5*H) :
    (2/5:ℝ)*(n:ℝ)^2-4*(n:ℝ)*(H:ℝ) ≤ 10*(a:ℝ)^2 := by
  have h1' : 5*(a:ℝ)≤n := by exact_mod_cast h1
  have h2' : (n:ℝ)≤5*(a:ℝ)+5*(H:ℝ) := by exact_mod_cast h2
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have ha : (0:ℝ)≤a := Nat.cast_nonneg _
  have hH : (0:ℝ)≤H := Nat.cast_nonneg _
  have hprod := mul_le_mul (show (n:ℝ)-5*(a:ℝ)≤5*(H:ℝ) by linarith)
    (show (n:ℝ)+5*(a:ℝ)≤2*(n:ℝ) by linarith) (by positivity) (by positivity)
  nlinarith

theorem large_prime_lower (n c:ℕ) (h1:3*n≤5*c) (h2:c≤n) :
    (2/5:ℝ)*(n:ℝ)^2-(n:ℝ) ≤ (W n c:ℝ) := by
  rw [W_real n c h2]
  have h1' : 3*(n:ℝ)≤5*(c:ℝ) := by exact_mod_cast h1
  have h2' : (c:ℝ)≤n := by exact_mod_cast h2
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hc : (0:ℝ)≤c := Nat.cast_nonneg _
  have hp := mul_nonneg (show 0≤(c:ℝ)-3*(n:ℝ)/5 by linarith)
    (show (0:ℝ)≤n-((c:ℝ)+3*(n:ℝ)/5)/2 by linarith)
  nlinarith

theorem three_bounds (n a s c η H k:ℕ)
    (ha:5*a≤n) (hs:5*s≤n) (hal:n≤5*a+5*H) (hsl:n≤5*s+5*H)
    (hsum:n+η=a+s+c) (hη:η≤1) (ha2:2≤a) (hs2:2≤s)
    (hk:(k:ℝ)<(2/5:ℝ)*(n:ℝ)^2-4*(n:ℝ)*(H:ℝ)-(n:ℝ)) :
    k<10*a^2 ∧ k<10*s^2 ∧ k<W n c := by
  have hA:=small_prime_lower n a H ha hal
  have hS:=small_prime_lower n s H hs hsl
  have hc: c≤n := by omega
  have hC:=large_prime_lower n c (by omega) hc
  have hn:(0:ℝ)≤n:=Nat.cast_nonneg _
  have hH:(0:ℝ)≤H:=Nat.cast_nonneg _
  have hnh := mul_nonneg hn hH
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (k:ℝ)<10*(a:ℝ)^2 by linarith)
  · exact_mod_cast (show (k:ℝ)<10*(s:ℝ)^2 by linarith)
  · exact_mod_cast (show (k:ℝ)<(W n c:ℝ) by linarith)

/-- The explicit prime-window hypothesis used by the final analytic transfer. -/
def PrimeWindow (H:ℕ→ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, ∃ a s c : ℕ,
    a.Prime ∧ s.Prime ∧ c.Prime ∧
    n+(if Even n then 1 else 0)=a+s+c ∧
    5*a≤n ∧ 5*s≤n ∧ n≤5*a+5*H n ∧ n≤5*s+5*H n

/-- The precise Halupczok-style symmetric short-prime intervals. -/
def SymmetricShortIntervals (Y : ℕ→ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, ∃ a s c : ℕ,
    a.Prime ∧ s.Prime ∧ c.Prime ∧
    n+(if Even n then 1 else 0)=a+s+c ∧
    n/5-2*Y n≤a ∧ a≤n/5-Y n ∧
    n/5-2*Y n≤s ∧ s≤n/5-Y n

theorem window_of_short_intervals {Y:ℕ→ℕ} (h:SymmetricShortIntervals Y) :
    PrimeWindow (fun n=>2*Y n+1) := by
  filter_upwards [h] with n hn
  obtain ⟨a,s,c,ha,hs,hc,hN,hal,hau,hsl,hsu⟩:=hn
  exact ⟨a,s,c,ha,hs,hc,hN,by omega,by omega,by omega,by omega⟩

/-- A symbolic exact bound on the exponent-dependent loss. -/
theorem error_of_window {n H:ℕ} {α L:ℝ} (hn:1≤n)
    (hα:0≤α) (_hL:0≤L) (hH:(H:ℝ)≤L*(n:ℝ)^α) :
    4*(n:ℝ)*(H:ℝ)+n ≤ (4*L+1)*(n:ℝ)^(1+α) := by
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hpos : (0:ℝ)≤n := by linarith
  have hpow : (1:ℝ)≤(n:ℝ)^α := Real.one_le_rpow hnr hα
  have he := mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ)≤4*(n:ℝ))
  have hp := mul_nonneg hpos (sub_nonneg.mpr hpow)
  rw [Real.rpow_add (by positivity),Real.rpow_one]
  nlinarith


/-- Finite prime theorem interface, supplied by the actual graph-combinatorial formalization. -/
def PrimeFiniteBound : Prop :=
  ∀ (V:Type) [Fintype V] (f:GraphProperty V) (n a s c η k:ℕ),
    Fintype.card V=n → DecidesWithin f k →
    a.Prime → s.Prime → c.Prime →
    n+η=a+s+c → η≤1 →
    5*a≤n → n≤6*a → 5*s≤n → n≤6*s →
    k<10*a^2 → k<10*s^2 → k<W n c → False

theorem primeWindow_error (finite_bound:PrimeFiniteBound) {H:ℕ→ℕ} (window:PrimeWindow H)
    (small : ∀ᶠ n in Filter.atTop, 30*H n≤n) :
    ∀ᶠ n in Filter.atTop, ∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-4*(n:ℝ)*(H n:ℝ)-(n:ℝ)≤k := by
  filter_upwards [window,small] with n hw hsmall
  intro V _ f k hn hf
  by_contra! hk
  obtain ⟨a,s,c,ha,hs,hc,hN,h5a,h5s,hla,hls⟩:=hw
  let η:=if Even n then 1 else 0
  have hη:η≤1 := by dsimp [η]; split_ifs <;> omega
  have h6a:n≤6*a := by omega
  have h6s:n≤6*s := by omega
  obtain ⟨h1,h2,h3⟩:=three_bounds n a s c η (H n) k h5a h5s hla hls hN hη ha.two_le hs.two_le hk
  exact finite_bound V f n a s c η k hn hf ha hs hc hN hη h5a h6a h5s h6s h1 h2 h3

theorem window_eventually_small {α L:ℝ} {H:ℕ→ℕ} (hα:α<1) (_hL:0≤L)
    (hH:∀ᶠ n in Filter.atTop, (H n:ℝ)≤L*(n:ℝ)^α) :
    ∀ᶠ n in Filter.atTop, 30*H n≤n := by
  have ht : Filter.Tendsto (fun n:ℕ=>(n:ℝ)^(1-α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0<1-α)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hH,ht.eventually_ge_atTop (30*L), Filter.eventually_ge_atTop (1:ℕ)] with n hn hn' h1
  have hnr : 1≤(n:ℝ) := by exact_mod_cast h1
  have hnp : 0<(n:ℝ) := by linarith
  have hpow := mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg hnp.le α)
  rw [←Real.rpow_add hnp,sub_add_cancel,Real.rpow_one] at hpow
  have hr : (30:ℝ)*(H n:ℝ)≤(n:ℝ) := by linarith
  exact_mod_cast hr

/-- Conditional on the quantified prime-window input, the exponent may be arbitrary in [0,1). -/
theorem primeWindow_asymptotic (finite_bound:PrimeFiniteBound) {H:ℕ→ℕ} {α L:ℝ}
    (window:PrimeWindow H) (hα:0≤α) (hα':α<1) (hL:0≤L)
    (hH:∀ᶠ n in Filter.atTop, (H n:ℝ)≤L*(n:ℝ)^α) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-(4*L+1)*(n:ℝ)^(1+α)≤k := by
  filter_upwards [primeWindow_error finite_bound window (window_eventually_small hα' hL hH),
    hH, Filter.eventually_ge_atTop (1:ℕ)] with n hn hHn h1
  intro V _ f k hcard hf
  have he:=error_of_window h1 hα hL hHn
  have hl:=hn V f k hcard hf
  linarith

def ceilWindow (α:ℝ) (n:ℕ) : ℕ := ⌈(n:ℝ)^α⌉₊

theorem ceilWindow_bound {α:ℝ} (hα:0≤α) :
    ∀ᶠ n in Filter.atTop, ((2*ceilWindow α n+1:ℕ):ℝ) ≤ 5*(n:ℝ)^α := by
  filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hpow := Real.one_le_rpow hn' hα
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) α)
  unfold ceilWindow
  push_cast
  linarith

/-- Conditional form of Halupczok's exact symmetric prime interval assertion at exponent α,
    with explicit loss coefficient 21; no analytic prime theorem is assumed as an axiom. -/
theorem shortInterval_asymptotic (finite_bound:PrimeFiniteBound) {α:ℝ}
    (hα:0≤α) (hα':α<1) (hprime:SymmetricShortIntervals (ceilWindow α)) :
    ∀ᶠ n in Filter.atTop,∀ (V:Type) [Fintype V] (f:GraphProperty V) (k:ℕ),
      Fintype.card V=n → DecidesWithin f k →
      (2/5:ℝ)*(n:ℝ)^2-21*(n:ℝ)^(1+α)≤k := by
  have h := primeWindow_asymptotic finite_bound (window_of_short_intervals hprime)
    hα hα' (by norm_num : (0:ℝ)≤5) (ceilWindow_bound hα)
  have hconst : (4*(5:ℝ)+1)=21 := by norm_num
  rw [hconst] at h
  exact h

end TopComb.Evasive.FourFifths.Three
/-- info: 'TopComb.Evasive.FourFifths.Three.choose_two_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.choose_two_real
/-- info: 'TopComb.Evasive.FourFifths.Three.W_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.W_real
/-- info: 'TopComb.Evasive.FourFifths.Three.small_prime_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.small_prime_lower
/-- info: 'TopComb.Evasive.FourFifths.Three.large_prime_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.large_prime_lower
/-- info: 'TopComb.Evasive.FourFifths.Three.three_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.three_bounds
/-- info: 'TopComb.Evasive.FourFifths.Three.window_of_short_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.window_of_short_intervals
/-- info: 'TopComb.Evasive.FourFifths.Three.error_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.error_of_window
/-- info: 'TopComb.Evasive.FourFifths.Three.primeWindow_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primeWindow_error
/-- info: 'TopComb.Evasive.FourFifths.Three.window_eventually_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.window_eventually_small
/-- info: 'TopComb.Evasive.FourFifths.Three.primeWindow_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.primeWindow_asymptotic
/-- info: 'TopComb.Evasive.FourFifths.Three.ceilWindow_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.ceilWindow_bound
/-- info: 'TopComb.Evasive.FourFifths.Three.shortInterval_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.Three.shortInterval_asymptotic
