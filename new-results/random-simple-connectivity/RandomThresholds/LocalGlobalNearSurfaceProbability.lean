import RandomThresholds.LocalGlobalNearSurfaceSum
import RandomThresholds.LocalGlobalSmallBoundaryProbability

/-! Exact ceiling test budget in the large near-surface margin event.
The rounded integer budget B=ceil((a−β/log n)q) has no adverse
effect on an upper probability bound. Weighted code families handle
all the independent internal tests of already merged classes. -/
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

def nearSurfaceBudget (a : ℕ) (β L : ℝ) (q : ℕ) : ℕ :=
  ⌈((a:ℝ)-β/L)*(q:ℝ)⌉₊

theorem nearSurfaceWeight_ge_actual {a n q h : ℕ} {ν c C D β U : ℝ}
    (ha : 0<a) (hn : 2≤n) (hν : 0<ν) (hc : 0<c) (hc1 : c≤1) :
    (n:ℝ)^q*ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2 + C*(h:ℝ)*U)*
      (scaledParam a c n:ℝ)^(nearSurfaceBudget a β (Real.log (n:ℝ)) q+h) ≤
    nearSurfaceWeight a (ν*c^a) c C D β (Real.log (n:ℝ)) U q h := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hL0 : 0<Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  let L := Real.log (n:ℝ)
  let p := (scaledParam a c n : ℝ)
  have hp : 0<p := by
    dsimp [p]
    rw [scaledParam_coe (by omega) hc.le hc1]
    positivity
  have hp1 : p≤1 := (scaledParam a c n).property.2
  have hlogp : Real.log p = Real.log c - L/a := by
    dsimp [p,L]
    rw [scaledParam_coe (by omega) hc.le hc1,Real.log_mul hc.ne' (by positivity),Real.log_rpow hn0]
    ring
  have hceil : ((a:ℝ)-β/L)*(q:ℝ) ≤ (nearSurfaceBudget a β L q:ℝ) := Nat.le_ceil _
  have hround := mul_le_mul_of_nonpos_right hceil (Real.log_nonpos hp.le hp1)
  have hprod : 0 < (n:ℝ)^q*ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+C*(h:ℝ)*U)*
      p^(nearSurfaceBudget a β L q+h) := by positivity
  change _ * p^(nearSurfaceBudget a β L q+h) ≤ _
  rw [← Real.exp_log hprod]
  unfold nearSurfaceWeight
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow,Real.log_exp,Real.log_pow,
    Real.log_mul hν.ne' (by positivity),Real.log_pow]
  push_cast
  calc
    _ ≤ (q:ℝ)*(L+Real.log ν)+(D*(Real.log ((q:ℝ)+2))^2+C*(h:ℝ)*U)+
        (((a:ℝ)-β/L)*(q:ℝ)+(h:ℝ))*Real.log p := by
      dsimp [L] at *
      nlinarith only [hround]
    _ = _ := by
      rw [hlogp]
      dsimp [L]
      field_simp
      ring

/-- Direct weighted count on arbitrary actual sample spaces. -/
theorem nearSurface_weighted_events_vanish {Ω κ : ℕ→Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    (a ρ c C D β B C0 : ℝ) (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1)
    (hC : 0≤C) (hD : 0≤D) (hβ : 0≤β) (hB : 0<B)
    (hβsmall : β/a≤ -(Real.log ρ)/4) (hC0 : 0≤C0)
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n)) (A : ∀ n, κ n→Set (Ω n))
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x ∈ F n q h, (μ n).real (A n x)) ≤
        nearSurfaceTerm a ρ c C D β B (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h) :
    Tendsto (fun n : ℕ => (μ n).real
      (⋃ q ∈ range (Q n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q h, A n x)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (nearSurfaceSum_actual_penalty_tends_zero a ρ c C D β B C0 ha hρ hρ1 hC hD hβ hB hβsmall hC0 Q H)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hweight] with n hwn
  unfold nearSurfaceSum
  calc
    _ ≤ ∑ q ∈ range (Q n), (μ n).real (⋃ h ∈ range (H n), ⋃ x ∈ F n q h, A n x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ h ∈ range (H n), (μ n).real (⋃ x ∈ F n q h, A n x) :=
      Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ range (Q n), ∑ h ∈ range (H n), ∑ x ∈ F n q h, (μ n).real (A n x) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h hh =>
      hwn q (mem_range.mp hq) h (mem_range.mp hh)

/-- Actual LM weighted test-event form at the sharp scale. -/
theorem nearSurface_lm_weighted_vanish {ι κ : ℕ→Type*}
    (u : ∀ n, Set (ι n)) {ν c C D β B C0 : ℝ} (hν : 0<ν) (hc : 0<c)
    (hρ1 : ν*c^2<1) (hC : 0≤C) (hD : 0≤D) (hβ : 0≤β) (hB : 0<B)
    (hβsmall : β/2≤ -(Real.log (ν*c^2))/4) (hC0 : 0≤C0)
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n)) (T : ∀ n, κ n→Finset (ι n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, (↑(T n x): Set (ι n)) ⊆ u n)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x ∈ F n q h, (scaledParam 2 c n:ℝ)^(T n x).card) ≤
        nearSurfaceTerm 2 (ν*c^2) c C D β B (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h) :
    Tendsto (fun n : ℕ => (setBernoulli (u n) (scaledParam 2 c n)).real
      (⋃ q ∈ range (Q n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q h, testEvent (T n x)))
      atTop (𝓝 0) := by
  apply nearSurface_weighted_events_vanish (fun n => setBernoulli (u n) (scaledParam 2 c n))
    2 (ν*c^2) c C D β B C0 (by norm_num) (by positivity) hρ1 hC hD hβ hB hβsmall hC0 Q H F
      (fun n x => testEvent (T n x))
  filter_upwards [hT,hweight] with n hTn hwn
  intro q hq h hh
  refine le_trans ?_ (hwn q hq h hh)
  exact le_of_eq (Finset.sum_congr rfl fun x hx =>
    real_testEvent (u n) (scaledParam 2 c n) (T n x) (hTn q hq h hh x hx))

/-- Direct flag graph-law weighted near-surface event, same sharp base
and genuine nonloop tests. -/
theorem nearSurface_flag_weighted_vanish {κ : ℕ→Type*}
    {ν c C D β B C0 : ℝ} (hν : 0<ν) (hc : 0<c)
    (hρ1 : ν*c^3<1) (hC : 0≤C) (hD : 0≤D) (hβ : 0≤β) (hB : 0<B)
    (hβsmall : β/3≤ -(Real.log (ν*c^3))/4) (hC0 : 0≤C0)
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n)) (T : ∀ n, κ n→Finset (Sym2 (Fin n)))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t ∈ T n x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x ∈ F n q h, (scaledParam 3 c n:ℝ)^(T n x).card) ≤
        nearSurfaceTerm 3 (ν*c^3) c C D β B (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h) :
    Tendsto (fun n : ℕ => (flagGraphLaw n (scaledParam 3 c n)).real
      (⋃ q ∈ range (Q n), ⋃ h ∈ range (H n), ⋃ x ∈ F n q h,
        {G | ∀ t∈T n x, t ∈ G.edgeSet})) atTop (𝓝 0) := by
  apply nearSurface_weighted_events_vanish (fun n => flagGraphLaw n (scaledParam 3 c n))
    3 (ν*c^3) c C D β B C0 (by norm_num) (by positivity) hρ1 hC hD hβ hB hβsmall hC0 Q H F
      (fun n x => {G | ∀ t∈T n x, t ∈ G.edgeSet})
  filter_upwards [hT,hweight] with n hTn hwn
  intro q hq h hh
  refine le_trans ?_ (hwn q hq h hh)
  exact le_of_eq (Finset.sum_congr rfl fun x hx => flagGraphLaw_real_tests n (scaledParam 3 c n)
    (T n x) (hTn q hq h hh x hx))

#print axioms nearSurfaceWeight_ge_actual
#print axioms nearSurface_weighted_events_vanish
#print axioms nearSurface_lm_weighted_vanish
#print axioms nearSurface_flag_weighted_vanish
end RandomThresholds
