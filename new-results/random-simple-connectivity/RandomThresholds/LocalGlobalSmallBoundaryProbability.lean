import RandomThresholds.LocalGlobalSmallBoundarySum

/-! Actual Bernoulli certificate sum at the sharp parameter p=c n^(-1/a).
The tested sets may be produced by arbitrary adaptive merger histories;
the union bound uses only genuine distinct tests and counted codes.
The identity m+j+a=a q+H is used over the integers, not truncated
natural subtraction. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

theorem smallBoundaryWeight_eq_actual {a n q j h m : ℕ} {ν c C U : ℝ}
    (ha : 0 < a) (hn : 1 ≤ n) (hν : 0 < ν) (hc : 0 < c) (hc1 : c ≤ 1)
    (hm : m+j+a=a*q+h) :
    (n:ℝ)^q*ν^q*Real.exp (C*((j:ℝ)+h+1)*U)*(scaledParam a c n : ℝ)^m =
      smallBoundaryWeight a (ν*c^a) c C (Real.log (n:ℝ)) U q j h := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  rw [scaledParam_coe hn hc.le hc1]
  have hp : 0 < c*(n:ℝ)^(-(1/(a:ℝ))) := by positivity
  have hprod : 0 < (n:ℝ)^q*ν^q*Real.exp (C*((j:ℝ)+h+1)*U)*(c*(n:ℝ)^(-(1/(a:ℝ))))^m := by positivity
  rw [← Real.exp_log hprod]
  unfold smallBoundaryWeight
  congr 1
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,Real.log_exp,
    Real.log_pow,Real.log_mul hc.ne' (by positivity),Real.log_rpow hn0,
    Real.log_mul hν.ne' (by positivity),Real.log_pow]
  have hm' : (m:ℝ)+j+a=a*q+h := by exact_mod_cast hm
  have ha' : (a:ℝ) ≠ 0 := ha0.ne'
  have hmEq : (m:ℝ) = (a:ℝ)*q+h-j-a := by linarith
  rw [hmEq]
  field_simp
  ring
  
/-- Every finite grid of actual certificate codes with the indicated
test count and cardinality is dominated by the exact scalar sum.
A certificate family outside the excluded q-range is empty. -/
theorem smallBoundary_certificate_grid_bound {ι κ : Type*}
    (u : Set ι) {a n : ℕ} {ν c C U : ℝ}
    (ha : 0<a) (hn : 1≤n) (hν : 0<ν) (hc : 0<c) (hc1 : c≤1)
    (Q J H : ℕ) (F : ℕ → ℕ → ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ q<Q, ∀ j<J, ∀ h<H, ∀ x ∈ F q j h, (↑(T x) : Set ι) ⊆ u)
    (hcard : ∀ q<Q, ∀ j<J, ∀ h<H, ∀ x ∈ F q j h, (T x).card+j+a=a*q+h)
    (hcut : ∀ q<Q, ∀ j<J, ∀ h<H, (F q j h).Nonempty →
      smallBoundaryCut (ν*c^a) (Real.log (n:ℝ)) q j)
    (hcount : ∀ q<Q, ∀ j<J, ∀ h<H,
      ((F q j h).card:ℝ) ≤ (n:ℝ)^q*ν^q*Real.exp (C*((j:ℝ)+h+1)*U)) :
    (setBernoulli u (scaledParam a c n)).real
      (⋃ q ∈ range Q, ⋃ j ∈ range J, ⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) ≤
      smallBoundarySum a (ν*c^a) c C (Real.log (n:ℝ)) U Q J H := by
  classical
  have hpoint : ∀ q<Q, ∀ j<J, ∀ h<H,
      (setBernoulli u (scaledParam a c n)).real (⋃ x∈ F q j h, testEvent (T x)) ≤
        smallBoundaryTerm a (ν*c^a) c C (Real.log (n:ℝ)) U q j h := by
    intro q hq j hj h hh
    by_cases he : (F q j h).Nonempty
    · obtain ⟨x,hx⟩ := he
      let m := (T x).card
      have hm := hcard q hq j hj h hh x hx
      have hm' : m+j+a=a*q+h := hm
      have hcost := test_certificate_count_bound u (scaledParam a c n) (F q j h) T m
        (hT q hq j hj h hh) (fun y hy => by have := hcard q hq j hj h hh y hy; omega)
      refine hcost.trans ?_
      unfold smallBoundaryTerm
      rw [ite_eq_left (hcut q hq j hj h hh ⟨x,hx⟩),← smallBoundaryWeight_eq_actual ha hn hν hc hc1 hm']
      exact mul_le_mul_of_nonneg_right (hcount q hq j hj h hh) (pow_nonneg (scaledParam a c n).property.1 _)
    · rw [Finset.not_nonempty_iff_eq_empty] at he
      rw [he]
      simpa using smallBoundaryTerm_nonneg (a:ℝ) (ν*c^a) c C (Real.log (n:ℝ)) U q j h
  unfold smallBoundarySum
  calc
    _ ≤ ∑ q ∈ range Q, (setBernoulli u (scaledParam a c n)).real
        (⋃ j ∈ range J, ⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range Q, ∑ j ∈ range J, (setBernoulli u (scaledParam a c n)).real
        (⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range Q, ∑ j ∈ range J, ∑ h ∈ range H, (setBernoulli u (scaledParam a c n)).real
        (⋃ x ∈ F q j h, testEvent (T x)) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun h hh => hpoint q (mem_range.mp hq) j (mem_range.mp hj) h (mem_range.mp hh)

/-- Actual Bernoulli event excluding all large small-boundary supports
once the corresponding genuine certificate code counts are supplied.
The cutoffs Q,J,H can be arbitrary functions of n. -/
theorem smallBoundary_certificates_vanish {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) {a : ℕ} {ν c C : ℝ} (ha : 0<a) (hν : 0<ν)
    (hc : 0<c) (hc1 : c≤1) (hC : 0≤C) (hρ1 : ν*c^a<1)
    (U : ℕ → ℝ) (hU : ∀ᶠ n in atTop, 0≤U n)
    (hsmall : Tendsto (fun n : ℕ => U n/Real.log (n:ℝ)) atTop (𝓝 0))
    (Q J H : ℕ → ℕ) (F : ∀ n, ℕ → ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n, ∀ x∈F n q j h,
      (↑(T n x) : Set (ι n)) ⊆ u n)
    (hcard : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n, ∀ x∈F n q j h,
      (T n x).card+j+a=a*q+h)
    (hcut : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n, (F n q j h).Nonempty →
      smallBoundaryCut (ν*c^a) (Real.log (n:ℝ)) q j)
    (hcount : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n,
      ((F n q j h).card:ℝ) ≤ (n:ℝ)^q*ν^q*Real.exp (C*((j:ℝ)+h+1)*U n)) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam a c n)).real
      (⋃ q ∈ range (Q n), ⋃ j ∈ range (J n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q j h,
        testEvent (T n x))) atTop (𝓝 0) := by
  have ha' : (1:ℝ)≤a := by exact_mod_cast ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (smallBoundarySum_tends_zero a (ν*c^a) c C ha' (by positivity) hρ1 hC U hU hsmall Q J H)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,hT,hcard,hcut,hcount] with n hn hTn hcardn hcutn hcountn
  exact smallBoundary_certificate_grid_bound (u n) ha hn hν hc hc1 (Q n) (J n) (H n)
    (F n) (T n) hTn hcardn hcutn hcountn

/-- The actual weighted form handles internal tests of merged classes,
which need not have common cardinality. The counted cross tests can
be separated from their weighted internal-class costs before using
this union bound. -/
theorem smallBoundary_weighted_grid_bound {ι κ : Type*}
    (u : Set ι) (p : unitInterval) (a ρ c C L U : ℝ)
    (Q J H : ℕ) (F : ℕ → ℕ → ℕ → Finset κ) (T : κ → Finset ι)
    (hT : ∀ q<Q, ∀ j<J, ∀ h<H, ∀ x∈F q j h, (↑(T x) : Set ι) ⊆ u)
    (hweight : ∀ q<Q, ∀ j<J, ∀ h<H,
      (∑ x ∈ F q j h, (p:ℝ)^(T x).card) ≤ smallBoundaryTerm a ρ c C L U q j h) :
    (setBernoulli u p).real
      (⋃ q ∈ range Q, ⋃ j ∈ range J, ⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) ≤
      smallBoundarySum a ρ c C L U Q J H := by
  have hpoint : ∀ q<Q, ∀ j<J, ∀ h<H,
      (setBernoulli u p).real (⋃ x∈F q j h, testEvent (T x)) ≤
        smallBoundaryTerm a ρ c C L U q j h := by
    intro q hq j hj h hh
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ = ∑ x ∈ F q j h, (p:ℝ)^(T x).card :=
        Finset.sum_congr rfl fun x hx => real_testEvent u p (T x) (hT q hq j hj h hh x hx)
      _ ≤ _ := hweight q hq j hj h hh
  unfold smallBoundarySum
  calc
    _ ≤ ∑ q ∈ range Q, (setBernoulli u p).real
        (⋃ j ∈ range J, ⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range Q, ∑ j ∈ range J, (setBernoulli u p).real
        (⋃ h ∈ range H, ⋃ x ∈ F q j h, testEvent (T x)) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range Q, ∑ j ∈ range J, ∑ h ∈ range H, (setBernoulli u p).real
        (⋃ x ∈ F q j h, testEvent (T x)) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun h hh => hpoint q (mem_range.mp hq) j (mem_range.mp hj) h (mem_range.mp hh)

/-- Actual weighted-code event version, allowing different internal
test counts and arbitrary intersections of different witnesses. -/
theorem smallBoundary_weighted_certificates_vanish {ι κ : ℕ → Type*}
    (u : ∀ n, Set (ι n)) (p : ℕ → unitInterval)
    (a ρ c C : ℝ) (ha : 1≤a) (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C)
    (U : ℕ → ℝ) (hU : ∀ᶠ n in atTop, 0≤U n)
    (hsmall : Tendsto (fun n : ℕ => U n/Real.log (n:ℝ)) atTop (𝓝 0))
    (Q J H : ℕ → ℕ) (F : ∀ n, ℕ → ℕ → ℕ → Finset (κ n)) (T : ∀ n, κ n → Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n, ∀ x∈F n q j h,
      (↑(T n x) : Set (ι n)) ⊆ u n)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n,
      (∑ x ∈ F n q j h, (p n:ℝ)^(T n x).card) ≤
        smallBoundaryTerm a ρ c C (Real.log (n:ℝ)) (U n) q j h) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (p n)).real
      (⋃ q ∈ range (Q n), ⋃ j ∈ range (J n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q j h,
        testEvent (T n x))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (smallBoundarySum_tends_zero a ρ c C ha hρ hρ1 hC U hU hsmall Q J H)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hT,hweight] with n hTn hwn
  exact smallBoundary_weighted_grid_bound (u n) (p n) a ρ c C _ _ (Q n) (J n) (H n)
    (F n) (T n) hTn hwn

/-- Same sharp scalar estimate for arbitrary actual event families.
This permits direct use with the simple-graph law, not just its
edge-coordinate Bernoulli representation. -/
theorem smallBoundary_weighted_events_vanish {Ω κ : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (a ρ c C : ℝ) (ha : 1≤a) (hρ : 0<ρ) (hρ1 : ρ<1) (hC : 0≤C)
    (U : ℕ → ℝ) (hU : ∀ᶠ n in atTop, 0≤U n)
    (hsmall : Tendsto (fun n : ℕ => U n/Real.log (n:ℝ)) atTop (𝓝 0))
    (Q J H : ℕ → ℕ) (F : ∀ n, ℕ → ℕ → ℕ → Finset (κ n)) (A : ∀ n, κ n → Set (Ω n))
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n,
      (∑ x ∈ F n q j h, (μ n).real (A n x)) ≤
        smallBoundaryTerm a ρ c C (Real.log (n:ℝ)) (U n) q j h) :
    Tendsto (fun n : ℕ => (μ n).real
      (⋃ q ∈ range (Q n), ⋃ j ∈ range (J n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q j h,
        A n x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (smallBoundarySum_tends_zero a ρ c C ha hρ hρ1 hC U hU hsmall Q J H)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hweight] with n hwn
  unfold smallBoundarySum
  calc
    _ ≤ ∑ q ∈ range (Q n), (μ n).real
        (⋃ j ∈ range (J n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q j h, A n x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ j ∈ range (J n), (μ n).real
        (⋃ h ∈ range (H n), ⋃ x ∈ F n q j h, A n x) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ j ∈ range (J n), ∑ h ∈ range (H n),
        (μ n).real (⋃ x ∈ F n q j h, A n x) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ j ∈ range (J n), ∑ h ∈ range (H n),
        ∑ x ∈ F n q j h, (μ n).real (A n x) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun j hj =>
      Finset.sum_le_sum fun h hh => hwn q (mem_range.mp hq) j (mem_range.mp hj) h (mem_range.mp hh)

/-- The actual flag graph-law version with the manuscript's literal
penalty and sharp base ν c³. No diagonal test is allowed. -/
theorem smallBoundary_flag_weighted_vanish {κ : ℕ → Type*}
    {ν c C C0 : ℝ} (hν : 0<ν) (hc : 0<c) (hC : 0≤C) (hC0 : 0≤C0)
    (hρ1 : ν*c^3<1) (Q J H : ℕ→ℕ)
    (F : ∀ n, ℕ→ℕ→ℕ→Finset (κ n)) (T : ∀ n, κ n→Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n, ∀ x∈F n q j h,
      ∀ t ∈ T n x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ j<J n, ∀ h<H n,
      (∑ x ∈ F n q j h, (scaledParam 3 c n:ℝ)^(T n x).card) ≤
        smallBoundaryTerm 3 (ν*c^3) c C (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q j h) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      (⋃ q ∈ range (Q n), ⋃ j ∈ range (J n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q j h,
        {G | ∀ t∈T n x, t ∈ G.edgeSet})) atTop (𝓝 0) := by
  apply smallBoundary_weighted_events_vanish (fun n => flagGraphLaw n (scaledParam 3 c n))
    3 (ν*c^3) c C (by norm_num) (by positivity) hρ1 hC (smallBoundaryPenalty C0)
    (Eventually.of_forall fun _ => sq_nonneg _) (smallBoundaryPenalty_over_log_tends_zero C0 hC0) Q J H F
      (fun n x => {G | ∀ t∈T n x, t ∈ G.edgeSet})
  filter_upwards [hT,hweight] with n hTn hwn
  intro q hq j hj h hh
  refine le_trans ?_ (hwn q hq j hj h hh)
  exact le_of_eq (Finset.sum_congr rfl fun x hx => flagGraphLaw_real_tests n (scaledParam 3 c n)
    (T n x) (hTn q hq j hj h hh x hx))

#print axioms smallBoundary_weighted_events_vanish
#print axioms smallBoundary_flag_weighted_vanish
#print axioms smallBoundary_weighted_grid_bound
#print axioms smallBoundary_weighted_certificates_vanish
#print axioms smallBoundaryWeight_eq_actual
#print axioms smallBoundary_certificate_grid_bound
#print axioms smallBoundary_certificates_vanish
end RandomThresholds
