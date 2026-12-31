import RandomThresholds.LocalGlobalRootedWeightedProbability
import RandomThresholds.LocalGlobalRelativeEventEntropy

/-! The root-marked relative atlas has one harmless residual positional
factor exp(E0 U). Since U/log n tends to zero, the strict polynomial
root-population gap absorbs it, without changing k0 or the base. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical BigOperators
namespace RandomThresholds

theorem eventually_positional_overhead_le_power (E0 C0 δ : ℝ)
    (hC0 : 0≤C0) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, Real.exp (E0*smallBoundaryPenalty C0 n)≤(n:ℝ)^δ := by
  have h := (smallBoundaryPenalty_over_log_tends_zero C0 hC0).const_mul E0
  rw [mul_zero] at h
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually_le_const hδ,hlog.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hn hln hn1
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_def_of_pos hn0]
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc] at hn
  exact ((div_le_iff₀ (show 0<Real.log (n:ℝ) by linarith)).mp hn).trans_eq (by ring)

theorem rootedWeightedSum_overhead_tends_zero (a ρ c C D k0 P C0 E0 : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (hD : 0≤D) (hk0 : 0≤k0)
    (hP : k0/a<P) (hC0 : 0≤C0) (Q H : ℕ→ℕ) :
    Tendsto (fun n : ℕ => Real.exp (E0*smallBoundaryPenalty C0 n)*
      rootedWeightedSum a ρ c C D k0 (Real.log (n:ℝ))
      (smallBoundaryPenalty C0 n) (Q n) (H n)/(n:ℝ)^P) atTop (𝓝 0) := by
  let δ := (P-k0/a)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hP' : k0/a<P-δ := by dsimp [δ]; linarith
  have hlim := rootedWeightedSum_normalized_tends_zero a ρ c C D k0 (P-δ) C0 ha hρ hρ1 hD hk0 hP' hC0 Q H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => div_nonneg (mul_nonneg (Real.exp_nonneg _)
      (rootedWeightedSum_nonneg a ρ c C D k0 _ _ _ _)) (Real.rpow_nonneg (by positivity) _)) ?_
  filter_upwards [eventually_positional_overhead_le_power E0 C0 δ hC0 hδ,eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let S := rootedWeightedSum a ρ c C D k0 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) (Q n) (H n)
  have hS : 0≤S := rootedWeightedSum_nonneg a ρ c C D k0 _ _ _ _
  change Real.exp (E0*smallBoundaryPenalty C0 n)*S/(n:ℝ)^P ≤ S/(n:ℝ)^(P-δ)
  calc
    _≤(n:ℝ)^δ*S/(n:ℝ)^P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn hS) (by positivity)
    _=S/(n:ℝ)^(P-δ) := by
      rw [Real.rpow_sub hn0]
      field_simp

theorem rooted_weighted_population_vanish_overhead {Ω α κ : ℕ→Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (R : ∀ n, Finset (α n)) (Bad : ∀ n, α n→Set (Ω n))
    (a ρ c C D k0 P C0 δ E0 : ℝ)
    (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (hD : 0≤D) (hk0 : 0≤k0)
    (hP : k0/a<P) (hC0 : 0≤C0) (hδ : 0<δ)
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (A : ∀ n, ℕ→ℕ→κ n→Set (Ω n)) (tag : ∀ n, ℕ→ℕ→κ n→α n)
    (hE : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, MeasurableSet (A n q h x))
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(μ n).real (A n q h x))≤
        Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedTerm a ρ c C D k0 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ ω : Ω n, ∀ r∈R n, ω∈Bad n r →
      ∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=r ∧ ω∈A n q h x) :
    Tendsto (fun n => (μ n).real {ω | δ*(n:ℝ)^P ≤ (realizedRoots (R n) (Bad n) ω).card})
      atTop (𝓝 0) := by
  have hlim := (rootedWeightedSum_overhead_tends_zero a ρ c C D k0 P C0 E0
    ha hρ hρ1 hD hk0 hP hC0 Q H).div_const δ
  rw [zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,hE,hweight,hcover] with n hn hEn hwn hcov
  let T := taggedCandidateFamily (Q n) (H n) (F n)
  let E (x : ℕ×ℕ×κ n) := A n x.1 x.2.1 x.2.2
  have hmeas : ∀ x∈T, MeasurableSet (E x) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hx
    obtain ⟨h,hh,hxh⟩ := mem_biUnion.mp hxq
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hxh
    exact hEn q (mem_range.mp hq) h (mem_range.mp hh) y hy
  have hp : 0<δ*(n:ℝ)^P := by
    have : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    positivity
  have hsub : {ω | δ*(n:ℝ)^P ≤ (realizedRoots (R n) (Bad n) ω).card} ⊆
      {ω | δ*(n:ℝ)^P≤rootEventCount T E ω} := by
    intro ω hω
    exact hω.trans (realizedRoots_le_tagged_codes (R n) (Bad n) (Q n) (H n) (F n) (A n)
      (tag n) ω (hcov ω))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((rootEventCount_markov (μ n) T E hmeas hp).trans ?_)
  have hs : (∑ x∈T,(μ n).real (E x))≤
      Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedSum a ρ c C D k0 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) (Q n) (H n) := by
    rw [taggedCandidateFamily_sum]
    unfold rootedWeightedSum
    simp_rw [Finset.mul_sum]
    exact sum_le_sum fun q hq => sum_le_sum fun h hh => hwn q (mem_range.mp hq) h (mem_range.mp hh)
  calc
    _ ≤ _/(δ*(n:ℝ)^P) := div_le_div_of_nonneg_right hs hp.le
    _ = _ := by ring

theorem sharp_rooted_merged_bin_bound_overhead {V ι κ η : Type*}
    [DecidableEq V] [DecidableEq ι] [Fintype V]
    {q H r a n k0 : ℕ}
    (support : ι→Finset V) (u : Set ι) (hsupport : ∀ t∈u,(support t).Nonempty)
    (F : Finset κ) (B : Finset η) (C : κ→TestedCandidate V ι)
    (top : η→(Fin q→κ)→Finset ι) (good : Finset (η×(Fin q→κ)))
    {ν ν' c E D U E0 : ℝ}
    (ha : 0<a) (hn : 1≤n) (hc : 0<c) (hc1 : c≤1) (hν : 0<ν) (hν' : ν≤ν')
    (hbudget : r+k0=a*q+H)
    (hTop : (B.card:ℝ)≤ν^q*Real.exp (D*(Real.log ((q:ℝ)+2))^2+E*(H:ℝ)*U+E0*U))
    (hchild : (∑ y∈F,(scaledParam a c n:ℝ)^(C y).tests.card)≤(ν'/ν)*n)
    (hgood : ∀ x∈good,x.1∈B ∧ ∀ i,x.2 i∈F)
    (hinternal : ∀ x∈good, ∀ i,(C (x.2 i)).Internal support)
    (hdisj : ∀ x∈good,(Set.univ : Set (Fin q)).PairwiseDisjoint (fun i => (C (x.2 i)).labels))
    (hcross : ∀ x∈good,∀ t∈top x.1 x.2,∀ i,¬support t⊆(C (x.2 i)).labels)
    (hu : ∀ x∈good,∀ i,(↑(C (x.2 i)).tests:Set ι)⊆u)
    (htop : ∀ x∈good,(↑(top x.1 x.2):Set ι)⊆u)
    (hr : ∀ x∈good,r≤(top x.1 x.2).card) :
    ∑ x∈good,(scaledParam a c n:ℝ)^(mergeCandidate (fun i=>C (x.2 i)) (top x.1 x.2)).tests.card ≤
      Real.exp (E0*U)*rootedWeightedTerm a (ν'*c^a) c E D k0 (Real.log (n:ℝ)) U q H := by
  have h := sharp_merged_family_weighted_count support u hsupport (scaledParam a c n) F B C top good r n
    hν hν' (Real.exp_nonneg _) hTop hchild hgood hinternal hdisj hcross hu htop hr
  rw [← rootedWeightedTerm_eq_actual ha hn (hν.trans_le hν') hc hc1 hbudget]
  refine h.trans_eq ?_
  rw [Real.exp_add]
  ring

theorem flag_rooted_weighted_population_vanish_overhead {κ : ℕ→Type*} {ν c C D C0 E0 : ℝ}
    (hν : 0<ν) (hc : 0<c) (hc1 : c≤1) (hρ1 : ν*c^3<1)
    (hD : 0≤D) (hC0 : 0≤C0)
    (Bad : ∀ n, Finset (Fin n)→Set (SimpleGraph (Fin n)))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Sym2 (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x, ¬t.IsDiag)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 3 c n:ℝ)^(T n q h x).card)≤
        Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedTerm 3 (ν*c^3) c C D 7 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), ∀ S∈powersetCard 4 (univ : Finset (Fin n)),
      G∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧
        ∀ t∈T n q h x,t∈G.edgeSet) :
    Tendsto (fun n => (flagGraphLaw n (scaledParam 3 c n)).real
      {G | (n:ℝ)^4*(scaledParam 3 c n:ℝ)^4/6144 ≤
        (realizedRoots (powersetCard 4 (univ : Finset (Fin n))) (Bad n) G).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish_overhead (fun n => flagGraphLaw n (scaledParam 3 c n))
    (fun n => powersetCard 4 (univ : Finset (Fin n))) Bad 3 (ν*c^3) c C D 7 (8/3) C0 (c^4/6144) E0
    (by norm_num) (by positivity) hρ1 hD (by norm_num) (by norm_num) hC0 (by positivity)
    Q H F (fun n q h x => {G : SimpleGraph (Fin n) | ∀ t∈T n q h x,t∈G.edgeSet}) tag
    (Eventually.of_forall fun n q hq h hh x hx => (Set.toFinite _).measurableSet)
    (by
      filter_upwards [hT,hweight] with n hTn hwn
      intro q hq h hh
      refine le_trans ?_ (hwn q hq h hh)
      exact le_of_eq (sum_congr rfl fun x hx => flagGraphLaw_real_tests n _ (T n q h x) (hTn q hq h hh x hx)))
    hcover
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hscale : (c^4/6144)*((n:ℝ)^(8/3:ℝ)) = (n:ℝ)^4*(scaledParam 3 c n:ℝ)^4/6144 := by
    have hPow : (scaledParam 3 c n:ℝ)^4 = c^4*(n:ℝ)^(-(4:ℝ)/3) := by
      rw [scaledParam_coe hn hc.le hc1,mul_pow]
      norm_num
      rw [← Real.rpow_natCast ((n:ℝ)^(-(1/(3:ℝ)))) 4, ← Real.rpow_mul hn0.le]
      norm_num
    have hN : (n:ℝ)^4*(n:ℝ)^(-(4:ℝ)/3) = (n:ℝ)^(8/3:ℝ) := by
      rw [← Real.rpow_natCast (n:ℝ) 4, ← Real.rpow_add hn0]
      norm_num
    rw [hPow]
    calc
      _ = (c^4/6144)*((n:ℝ)^4*(n:ℝ)^(-(4:ℝ)/3)) := by rw [hN]
      _ = _ := by ring
  rw [hscale]

/-- Direct faithful LM-law global bad-root population, normalized by
n³/192 and with actual root deficit five. -/
theorem lm_rooted_weighted_population_vanish_overhead {κ : ℕ→Type*} {ν c C D C0 E0 : ℝ}
    (hν : 0<ν) (hc : 0<c) (hρ1 : ν*c^2<1) (hD : 0≤D) (hC0 : 0≤C0)
    (Bad : ∀ n, Finset (Fin n)→Set (Set (Finset (Fin n))))
    (Q H : ℕ→ℕ) (F : ∀ n, ℕ→ℕ→Finset (κ n))
    (T : ∀ n, ℕ→ℕ→κ n→Finset (Finset (Fin n)))
    (tag : ∀ n, ℕ→ℕ→κ n→Finset (Fin n))
    (hT : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n, ∀ x∈F n q h, ∀ t∈T n q h x,t.card=3)
    (hweight : ∀ᶠ n in atTop, ∀ q<Q n, ∀ h<H n,
      (∑ x∈F n q h,(scaledParam 2 c n:ℝ)^(T n q h x).card)≤
        Real.exp (E0*smallBoundaryPenalty C0 n)*rootedWeightedTerm 2 (ν*c^2) c C D 5 (Real.log (n:ℝ)) (smallBoundaryPenalty C0 n) q h)
    (hcover : ∀ᶠ n in atTop, ∀ Y : Set (Finset (Fin n)), ∀ S∈triangleRoots n,
      Y∈Bad n S→∃ q<Q n, ∃ h<H n, ∃ x∈F n q h, tag n q h x=S ∧ Y∈testEvent (T n q h x)) :
    Tendsto (fun n => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n:ℝ)^3/192 ≤ (realizedRoots (triangleRoots n) (Bad n) Y).card})
      atTop (𝓝 0) := by
  have hmain := rooted_weighted_population_vanish_overhead (fun n => lmLaw n (scaledParam 2 c n))
    triangleRoots Bad 2 (ν*c^2) c C D 5 3 C0 (1/192) E0
    (by norm_num) (by positivity) hρ1 hD (by norm_num) (by norm_num) hC0 (by norm_num)
    Q H F (fun n q h x => testEvent (T n q h x)) tag
    (Eventually.of_forall fun n q hq h hh x hx => (Set.toFinite _).measurableSet)
    (by
      filter_upwards [hT,hweight] with n hTn hwn
      intro q hq h hh
      refine le_trans ?_ (hwn q hq h hh)
      exact le_of_eq (sum_congr rfl fun x hx => lmLaw_real_tests n _ (T n q h x) (hTn q hq h hh x hx)))
    hcover
  refine hmain.congr ?_
  intro n
  rw [show (1/192:ℝ)*(n:ℝ)^(3:ℝ)=(n:ℝ)^3/192 by norm_num; ring]

#print axioms eventually_positional_overhead_le_power
#print axioms rootedWeightedSum_overhead_tends_zero
#print axioms rooted_weighted_population_vanish_overhead
#print axioms sharp_rooted_merged_bin_bound_overhead
#print axioms flag_rooted_weighted_population_vanish_overhead
#print axioms lm_rooted_weighted_population_vanish_overhead
end RandomThresholds
