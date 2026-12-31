import RandomThresholds.LMRelativeWeight
import RandomThresholds.LMStrictProbability
import RandomThresholds.LocalGlobalSmallBoundaryProbability
import RandomThresholds.LocalGlobalNearSurfaceProbability
import RandomThresholds.LocalGlobalEntropyCutoff
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace RandomThresholds
open LocalGlobal

theorem lm_relative_atlas_cap {q h d D L cap : ℕ} (hq : q ≤ cap)
    (hH : h ≤ 2*cap^3+10) (hd : d ≤ 70*cap+25) (hL : L ≤ cap)
    (hD : D ≤ mergerRoleBudget 3000000 q (h+d)) :
    ((max (q+D) L:ℕ):ℝ) ≤ (2000000000:ℝ)*((cap:ℝ)+2)^3 := by
  have hr := mergerRoleBudget_bound 3000000 q (h+d)
  have hsum : q+(h+d)+2 ≤ 200*(cap+2)^3 := by
    have hh : cap^3 ≤ (cap+2)^3 := Nat.pow_le_pow_left (by omega) _
    have hc : cap ≤ (cap+2)^3 := by
      have ht : cap ≤ (cap+2) := by omega
      exact ht.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ cap+2) (by decide : 1 ≤ 3))
    have hp : 1 ≤ (cap+2)^3 := by simpa using Nat.pow_le_pow_left (by omega : 1≤cap+2) 3
    omega
  have hqD : q+D ≤ 2000000000*(cap+2)^3 := by
    have h' := hr.trans (Nat.mul_le_mul_left (2*3000000+1) hsum)
    omega
  have hL' : L ≤ 2000000000*(cap+2)^3 := by
    have h' : cap ≤ (cap+2)^3 := by
      exact (by omega : cap ≤ cap+2).trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ cap+2) (by decide : 1 ≤ 3))
    omega
  exact_mod_cast max_le hqD hL'

theorem lm_small_d_log_bound {ρ ℓ : ℝ} {q j : ℕ} (hρ : 0<ρ) (hρ1 : ρ<1)
    (hc : smallBoundaryCut ρ ℓ q j) :
    ((j+1:ℕ):ℝ)*ℓ ≤ (-Real.log ρ/7)*(q:ℝ) := by
  have hh : 0< -Real.log ρ := neg_pos.mpr (Real.log_neg hρ hρ1)
  unfold smallBoundaryCut at hc
  have hdiv := (div_le_iff₀ hh).mp (show 7*((j:ℝ)+1)*ℓ/(-Real.log ρ) ≤ q by
    convert hc using 1; ring)
  push_cast
  linarith

theorem lm_near_d_log_bound {ℓ B : ℝ} {q R : ℕ}
    (_hℓ : 0 ≤ ℓ) (hB : 0<B) (hR : ℓ ≤ (R:ℝ)) (hq : B*ℓ ≤ q) :
    (lmNearCodeFree q R:ℝ)*ℓ ≤ (63+20/B)*(q:ℝ) := by
  let j := 9*q/R
  have hj : j*R ≤ 9*q := Nat.div_mul_le_self _ _
  have hj' : (j:ℝ)*(R:ℝ) ≤ 9*(q:ℝ) := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) j)
  have hB' : ℓ ≤ (q:ℝ)/B := (le_div_iff₀ hB).mpr (by simpa [mul_comm] using hq)
  unfold lmNearCodeFree
  push_cast
  change (7*(j:ℝ)+20)*ℓ ≤ _
  have h20 : 20*ℓ ≤ (20/B)*(q:ℝ) := by
    calc
      _ ≤ 20*((q:ℝ)/B) := mul_le_mul_of_nonneg_left hB' (by norm_num)
      _=_ := by ring
  nlinarith

def lmSmallRelativeBad {n : ℕ} {κ : Type} (L Q J H : ℕ) (ρ : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) : Set (Set (Finset (Fin n))) :=
  ⋃ q∈range Q,⋃ j∈range J,⋃ h∈range H,⋃ x∈lmSmallRelativeFamily L ρ F C q j h,
    testEvent (lmSmallRelativeTests L C x)

def lmNearRelativeBad {n : ℕ} {κ : Type} (L R Q H : ℕ) (δ B : ℝ)
    (F : Finset κ) (C : κ→TestedCandidate (Fin n) (Finset (Fin n))) : Set (Set (Finset (Fin n))) :=
  ⋃ q∈range Q,⋃ h∈range H,⋃ x∈lmNearRelativeFamily L R δ B F C q h,
    testEvent (lmNearRelativeTests L R δ C x)

/-- Actual small-boundary event probability from sharp ordinary atlas entropy.
Only scalar cutoff inequalities and the exact decorated child mass remain
as inputs; the entire top test alphabet and all valid tuple sums are actual. -/
theorem lm_small_relative_bad_vanish {κ : ℕ→Type} {c ε ν' C0 : ℝ}
    (hc : 0<c) (hc1 : c ≤ 1) (hε : 0<ε)
    (hν' : (256/27:ℝ)*Real.exp ε ≤ ν') (hρ1 : ν'*c^2<1) (hC0 : 0 ≤ C0)
    (L Q J H : ℕ→ℕ)
    (F : ∀ n,Finset (κ n)) (C : ∀ n,κ n→TestedCandidate (Fin n) (Finset (Fin n)))
    (hL : ∀ᶠ n in atTop,L n ≤ crudeRoleCap C0 n)
    (hQ : ∀ᶠ n in atTop,Q n ≤ crudeRoleCap C0 n+1)
    (hJ : ∀ᶠ n in atTop,J n ≤ crudeRoleCap C0 n+1)
    (hH : ∀ᶠ n in atTop,H n ≤ 2*(crudeRoleCap C0 n)^3+10)
    (hchild : ∀ᶠ n : ℕ in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 2 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card)
         ≤ (ν'/((256/27:ℝ)*Real.exp ε))*n) :
    Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
      (lmSmallRelativeBad (L n) (Q n) (J n) (H n) (ν'*c^2) (F n) (C n))) atTop (𝓝 0) := by
  let ν := (256/27:ℝ)*Real.exp ε
  have hν : 0<ν := by positivity
  have hν'p : 0<ν' := hν.trans_le hν'
  have hρ : 0<ν'*c^2 := by positivity
  let J0 := -Real.log (ν'*c^2)/7
  have hJ0 : 0<J0 := div_pos (neg_pos.mpr (Real.log_neg hρ hρ1)) (by norm_num)
  obtain ⟨E,hE,hTop⟩ := eventually_relative_ordinary_event_count (ε:=ε) (C0:=C0)
    (κ:=2000000000) (J:=J0) (K:=3000000) (k:=3) (b:=0)
    hε hC0 (by norm_num) hJ0 (by decide)
  apply smallBoundary_weighted_certificates_vanish
    (fun n=>{t : Finset (Fin n) | t.card=3}) (scaledParam 2 c) 2 (ν'*c^2) c E
    (by norm_num) hρ hρ1 hE.le (smallBoundaryPenalty C0)
    (Eventually.of_forall fun _=>sq_nonneg _) (smallBoundaryPenalty_over_log_tends_zero C0 hC0)
    Q J H (fun n q j h=>lmSmallRelativeFamily (L n) (ν'*c^2) (F n) (C n) q j h)
    (fun n=>lmSmallRelativeTests (L n) (C n))
  · exact Eventually.of_forall fun n q hq j hj h hh x hx=>
      lmSmallRelativeTests_valid (L n) (ν'*c^2) (F n) (C n) q j h hx
  · filter_upwards [hTop,hchild,hL,hQ,hJ,hH,eventually_ge_atTop 1] with n htop hchildn hLn hQn hJn hHn hn
    intro q hq j hj h hh
    apply lmSmallRelative_weight (F n) (C n) hn hc hc1 hν hν' _ hchildn
    intro hcut
    have h := htop q h (j+1) (lmSmallCodeBudget q j h) (L n)
      (lmSmallCodeBudget_pos q j h) (lm_small_d_log_bound hρ hρ1 hcut)
      (lmSmallCodeBudget_le q j h)
      (lm_relative_atlas_cap (q:=q) (h:=h) (d:=j+1) (by omega) (by omega) (by omega) hLn (lmSmallCodeBudget_le q j h))
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hU : 0 ≤ smallBoundaryPenalty C0 n := sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hE.le) hU)) (by positivity))

/-- Actual near-surface event probability, using the true integer ceiling
budget and explicit free-edge allowance 9q/R. -/
theorem lm_near_relative_bad_vanish {κ : ℕ→Type} {c ε ν' C0 δ B : ℝ}
    (hc : 0<c) (hc1 : c ≤ 1) (hε : 0<ε)
    (hν' : (256/27:ℝ)*Real.exp ε ≤ ν') (hρ1 : ν'*c^2<1) (hC0 : 0 ≤ C0)
    (hδ : 0 ≤ δ) (hB : 0<B) (hδsmall : δ/2 ≤  -(Real.log (ν'*c^2))/4)
    (L R Q H : ℕ→ℕ)
    (F : ∀ n,Finset (κ n)) (C : ∀ n,κ n→TestedCandidate (Fin n) (Finset (Fin n)))
    (hL : ∀ᶠ n in atTop,L n ≤ crudeRoleCap C0 n)
    (hR : ∀ᶠ n : ℕ in atTop,Real.log (n:ℝ) ≤ (R n:ℝ))
    (hQ : ∀ᶠ n in atTop,Q n ≤ crudeRoleCap C0 n+1)
    (hH : ∀ᶠ n in atTop,H n ≤ 2*(crudeRoleCap C0 n)^3+10)
    (hchild : ∀ᶠ n : ℕ in atTop,
      (∑ y∈firstRoleCandidates (F n) (C n),(scaledParam 2 c n:ℝ)^(firstRoleCandidate (C n) y).tests.card)
         ≤ (ν'/((256/27:ℝ)*Real.exp ε))*n) :
    Tendsto (fun n : ℕ=>(lmLaw n (scaledParam 2 c n)).real
      (lmNearRelativeBad (L n) (R n) (Q n) (H n) δ B (F n) (C n))) atTop (𝓝 0) := by
  let ν := (256/27:ℝ)*Real.exp ε
  have hν : 0<ν := by positivity
  have hν'p : 0<ν' := hν.trans_le hν'
  let J0 := 63+20/B
  have hJ0 : 0<J0 := by dsimp [J0]; positivity
  obtain ⟨E,hE,hTop⟩ := eventually_relative_ordinary_event_count (ε:=ε) (C0:=C0)
    (κ:=2000000000) (J:=J0) (K:=3000000) (k:=3) (b:=0)
    hε hC0 (by norm_num) hJ0 (by decide)
  apply nearSurface_lm_weighted_vanish (fun n=>{t : Finset (Fin n) | t.card=3})
    hν'p hc hρ1 hE.le (by norm_num : 0 ≤ (0:ℝ)) hδ hB hδsmall hC0 Q H
    (fun n q h=>lmNearRelativeFamily (L n) (R n) δ B (F n) (C n) q h)
    (fun n=>lmNearRelativeTests (L n) (R n) δ (C n))
  · exact Eventually.of_forall fun n q hq h hh x hx=>
      lmNearRelativeTests_valid (L n) (R n) δ B (F n) (C n) q h hx
  · filter_upwards [hTop,hchild,hL,hR,hQ,hH,eventually_ge_atTop 2,log_nat_eventually_ge_one] with n htop hchildn hLn hRn hQn hHn hn hlog
    intro q hq h hh
    apply lmNearRelative_weight (F n) (C n) hn hc hc1 hν hν' _ hchildn
    intro hcut
    let r := nearSurfaceBudget 2 δ (Real.log (n:ℝ)) q+h
    have hr : r ≤ 2*q+h := Nat.add_le_add_right (nearSurfaceBudget_le_two q hδ (by linarith)) _
    have hd : lmNearCodeFree q (R n) ≤ 70*crudeRoleCap C0 n+25 := by
      unfold lmNearCodeFree
      have hq' : q ≤ crudeRoleCap C0 n := by omega
      have hj := Nat.div_le_self (9*q) (R n)
      omega
    have ht := htop q h (lmNearCodeFree q (R n)) (lmNearCodeBudget q r (R n)) (L n)
      (lmNearCodeBudget_pos _ _ _) (lm_near_d_log_bound (by linarith) hB hRn hcut)
      (lmNearCodeBudget_le hr)
      (lm_relative_atlas_cap (q:=q) (h:=h) (d:=lmNearCodeFree q (R n)) (by omega) (by omega) hd hLn (lmNearCodeBudget_le hr))
    simpa [LMNearAlphabet,r] using ht

end RandomThresholds
