import RandomThresholds.RootRelabel

open Finset Function MeasureTheory ProbabilityTheory unitInterval
open scoped BigOperators
noncomputable section

namespace RandomThresholds.RootAggregate
open ActualWitnessPaths WitnessCounting UpperPathMoments RootProductMoments RootRelabel WitnessTransport SplitRootMoments
variable {K : Type*} [Fintype K] (typ : K → DiskType) (T : ∀ h, BalancedTemplate (typ h))
variable {k m A B D : ℕ}

abbrev Tp := fun h => (T h).toTemplate

theorem count_mean_image {ι κ X : Type*} [DecidableEq ι] [DecidableEq κ] [Finite ι] [Finite κ]
    [Fintype X] (e : ι ↪ κ) (p : unitInterval) (F : X → Finset ι) :
    (∫ ω, pathCount (fun x => (F x).image e) ω ∂(setBernoulli Set.univ p)) =
    (∫ ω, pathCount F ω ∂(setBernoulli Set.univ p)) := by
  classical
  unfold pathCount
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _ (fun _ _ => testEvent_measurable _),
      PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _ (fun _ _ => testEvent_measurable _)]
  apply sum_congr rfl
  intro x _
  rw [real_testEvent _ _ _ (Set.subset_univ _),real_testEvent _ _ _ (Set.subset_univ _),
      Finset.card_image_of_injective _ e.injective]

theorem root_mean (r : Fin (m+1)) (p : unitInterval) :
    (∫ ω, rootCount typ (Tp typ T) (k:=k) (A:=A) (B:=B) (D:=D) r ω ∂(setBernoulli Set.univ p)) =
    (∫ ω, pathCount (pathTests typ (Tp typ T) (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω
      ∂(setBernoulli Set.univ p)) := by
  unfold rootCount rootTests
  exact count_mean_image ⟨Sym2.map (rootPoolEquiv r),Sym2.map.injective (rootPoolEquiv r).injective⟩ p _

def avg (ω : Set (Sym2 (FullPool m A B D))) : ℝ :=
  (∑ r : Fin (m+1), rootCount typ (Tp typ T) (k:=k) r ω) / (m+1)

def avgSq (ω : Set (Sym2 (FullPool m A B D))) : ℝ :=
  (∑ r : Fin (m+1), rootCount typ (Tp typ T) (k:=k) r ω ^2) / (m+1)

def singleMean (p : unitInterval) : ℝ :=
  ∫ ω, pathCount (pathTests typ (Tp typ T) (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω
    ∂(setBernoulli Set.univ p)

def singleSecond (p : unitInterval) : ℝ :=
  ∫ ω, pathCount (pathTests typ (Tp typ T) (k:=k) (N:=m+1) (A:=A) (B:=B) (D:=D)) ω ^2
    ∂(setBernoulli Set.univ p)

theorem avg_mean (p : unitInterval) :
    (∫ ω, avg typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) ω ∂(setBernoulli Set.univ p)) =
      singleMean typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) p := by
  unfold avg
  rw [integral_div,integral_finsetSum _ (f:=fun r : Fin (m+1) => rootCount typ (Tp typ T) (k:=k) (A:=A) (B:=B) (D:=D) r) (fun r _ => (pathCount_memLp _ p _).integrable (by norm_num))]
  simp_rw [root_mean]
  simp [singleMean,nsmul_eq_mul,Nat.cast_add]
  field_simp

theorem avgSq_mean (p : unitInterval) :
    (∫ ω, avgSq typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) ω ∂(setBernoulli Set.univ p)) =
      singleSecond typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) p := by
  unfold avgSq
  rw [integral_div,integral_finsetSum _ (f:=fun r : Fin (m+1) => fun ω => rootCount typ (Tp typ T) (k:=k) (A:=A) (B:=B) (D:=D) r ω ^2) (fun r _ => (pathCount_memLp _ p _).integrable_sq)]
  simp_rw [root_second_moment]
  simp [singleSecond,nsmul_eq_mul,Nat.cast_add]
  field_simp

theorem avg_memLp (p : unitInterval) :
    MemLp (avg typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D)) 2 (setBernoulli Set.univ p) := by
  unfold avg
  have hh : MemLp (fun ω => ∑ r : Fin (m+1), rootCount typ (Tp typ T) (k:=k) (A:=A) (B:=B) (D:=D) r ω)
      2 (setBernoulli Set.univ p) :=
    memLp_finsetSum _ (fun r _ => pathCount_memLp _ _ _)
  have h := hh.const_mul (1/(m+1 : ℝ))
  convert h using 1
  funext ω
  simp [div_eq_mul_inv,mul_comm]

/-- The finite population second moment uses only two path witnesses,
    not a fourth-moment independence assumption. -/
theorem avg_second_le (p : unitInterval) (t : ℝ) (ht : 0<t) :
    (∫ ω, avg typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) ω ^2 ∂(setBernoulli Set.univ p)) ≤
    singleSecond typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p / (m+2) +
      splitMomentSum typ T k (m+1) A B D p +
        (t*k/(m+1)+1/t)*singleSecond typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p := by
  classical
  let Z := fun r : Fin (m+2) => rootCount typ (Tp typ T) (k:=k) (A:=A) (B:=B) (D:=D) r
  let μ := setBernoulli (Set.univ : Set (Sym2 (FullPool (m+1) A B D))) p
  let M := singleSecond typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p
  let C := splitMomentSum typ T k (m+1) A B D p + (t*k/(m+1)+1/t)*M
  have hC : 0≤C := by
    unfold C M singleSecond
    apply add_nonneg
    · rw [← split_cross_moment]
      exact integral_nonneg fun ω => mul_nonneg (pathCount_nonneg _ _) (pathCount_nonneg _ _)
    · exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hprod (r s : Fin (m+2)) : Integrable (fun ω => Z r ω*Z s ω) μ :=
    (pathCount_memLp _ p _).integrable_mul (pathCount_memLp _ p _)
  have he (ω) : avg typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) ω ^2 =
      (∑ r, ∑ s, Z r ω*Z s ω) / ((m+2 : ℝ)^2) := by
    unfold avg
    rw [div_pow,pow_two,sum_mul]
    simp_rw [mul_sum]
    simp [Z,Nat.cast_add]; ring
  simp_rw [he]
  rw [integral_div,integral_finsetSum _ (fun r _ => integrable_finsetSum _ fun s _ => hprod r s)]
  simp_rw [integral_finsetSum _ (fun s _ => hprod _ s)]
  have hbound (r s : Fin (m+2)) : (∫ ω, Z r ω*Z s ω ∂μ) ≤ (if r=s then M else C) := by
    split
    · rename_i hrs
      subst s
      simp_rw [← pow_two]
      exact le_of_eq (root_second_moment typ (Tp typ T) r p)
    · rename_i hrs
      exact root_cross_moment_le typ r s hrs p T t ht
  have hh : (∑ r : Fin (m+2), ∑ s : Fin (m+2), ∫ ω,Z r ω*Z s ω ∂μ) ≤
      ∑ r : Fin (m+2), ∑ s : Fin (m+2), if r=s then M else C :=
    sum_le_sum fun r _ => sum_le_sum fun s _ => hbound r s
  have hrow (r : Fin (m+2)) : (∑ s : Fin (m+2), if r=s then M else C) = M + (m+1 : ℝ)*C := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
    rw [ite_eq_left rfl]
    have he : (∑ s ∈ (Finset.univ : Finset (Fin (m+2))).erase r, if r=s then M else C) =
        ∑ _s ∈ (Finset.univ : Finset (Fin (m+2))).erase r,C := by
      apply sum_congr rfl
      intro s hs
      rw [ite_eq_right (Finset.mem_erase.mp hs).1.symm]
    rw [he]
    simp [Finset.card_erase_of_mem (Finset.mem_univ r),nsmul_eq_mul]
    ring
  simp_rw [hrow] at hh
  simp only [sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at hh
  have hpos : (0:ℝ)<m+2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hh (sq_nonneg (m+2:ℝ))
  have heq : ((m+2:ℝ)*(M+(m+1)*C))/((m+2)^2) =
      M/(m+2) + ((m+1)/(m+2))*C := by field_simp
  rw [heq] at hdiv
  have hc : ((m+1:ℝ)/(m+2))*C ≤ C :=
    mul_le_of_le_one_left hC ((div_le_one hpos).mpr (by linarith))
  change _ ≤ M/(m+2) + splitMomentSum typ T k (m+1) A B D p + (t*k/(m+1)+1/t)*M
  dsimp only [C] at hdiv hc
  linarith

theorem avg_variance_le (p : unitInterval) (t : ℝ) (ht : 0<t) :
    Var[avg typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D);setBernoulli Set.univ p] ≤
      singleSecond typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p / (m+2) +
      splitMomentSum typ T k (m+1) A B D p +
      (t*k/(m+1)+1/t)*singleSecond typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p -
      (singleMean typ T (k:=k) (m:=m+1) (A:=A) (B:=B) (D:=D) p)^2 := by
  rw [variance_eq_sub (avg_memLp typ T p)]
  simp only [Pi.pow_apply]
  rw [avg_mean]
  exact sub_le_sub_right (avg_second_le typ T p t ht) _

/-- Actual active-root tail using Chebyshev only for the first aggregate
    and Markov for the sum of squared counts. -/
theorem active_root_tail (p : unitInterval) (a b ε : ℝ) (ha : 0<a) (hb : 0<b)
    (hε : 0<ε) (hmean : a+ε ≤ singleMean typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) p) :
    (setBernoulli Set.univ p).real {ω : Set (Sym2 (FullPool m A B D)) |
      ((Finset.univ.filter fun r : Fin (m+1) => 0<rootCount typ (Tp typ T) (k:=k) r ω).card : ℝ) <
        a^2/b*(m+1)} ≤
      Var[avg typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D);setBernoulli Set.univ p]/ε^2 +
      singleSecond typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) p / b := by
  classical
  let μ := setBernoulli (Set.univ : Set (Sym2 (FullPool m A B D))) p
  let X := avg typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D)
  let Y := avgSq typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D)
  let U := {ω | ε≤ |X ω - ∫ z,X z ∂μ|}
  let V := {ω | b≤ Y ω}
  have hsub : {ω : Set (Sym2 (FullPool m A B D)) |
      ((Finset.univ.filter fun r : Fin (m+1) => 0<rootCount typ (Tp typ T) (k:=k) r ω).card : ℝ) <
        a^2/b*(m+1)} ⊆ U ∪ V := by
    intro ω hw
    by_contra hn
    have hnx : |X ω - ∫ z,X z ∂μ| < ε := lt_of_not_ge (fun he => hn (Or.inl he))
    have hny : Y ω < b := lt_of_not_ge (fun he => hn (Or.inr he))
    have hx : a ≤ X ω := by
      have he := neg_abs_le (X ω - ∫ z,X z ∂μ)
      have hm : a+ε ≤ ∫ z,X z ∂μ := by rw [show (∫ z,X z ∂μ)=_ from avg_mean typ T p]; exact hmean
      linarith
    have hm : (0:ℝ)<m+1 := by positivity
    have hx' : a*(m+1) ≤ ∑ r : Fin (m+1), rootCount typ (Tp typ T) (k:=k) r ω := (le_div_iff₀ hm).mp hx
    have hy' : (∑ r : Fin (m+1), rootCount typ (Tp typ T) (k:=k) r ω ^2) ≤ b*(m+1) :=
      (div_le_iff₀ hm).mp hny.le
    exact (not_lt_of_ge (deterministic_many_positive_roots _ (fun _ => pathCount_nonneg _ _) _ _ _ hm ha hb hx' hy')) hw
  have hU : μ.real U ≤ Var[X;μ]/ε^2 := by
    have hh := meas_ge_le_variance_div_sq (μ:=μ) (avg_memLp typ T (k:=k) p) hε
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hh
  have hY : Integrable Y μ := by
    unfold Y avgSq
    exact (integrable_finsetSum _ (fun r _ => (pathCount_memLp _ p _).integrable_sq)).div_const _
  have hV : μ.real V ≤ singleSecond typ T (k:=k) (m:=m) (A:=A) (B:=B) (D:=D) p / b := by
    have h := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (fun ω => div_nonneg (sum_nonneg fun r _ => sq_nonneg (rootCount typ (Tp typ T) (k:=k) r ω)) (by positivity))) hY b
    change b * μ.real V ≤ ∫ ω,Y ω ∂μ at h
    rw [show (∫ ω,Y ω ∂μ)=_ from avgSq_mean typ T p] at h
    apply (le_div_iff₀ hb).2
    simpa only [mul_comm] using h
  calc
    _ ≤ μ.real (U∪V) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real U + μ.real V := measureReal_union_le _ _
    _ ≤ _ := add_le_add hU hV

end RandomThresholds.RootAggregate
