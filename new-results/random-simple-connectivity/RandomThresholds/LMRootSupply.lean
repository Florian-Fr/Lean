import RandomThresholds.CandidateSystems
import RandomThresholds.ThresholdStatements

/-!
# Robust absent-triangle root supply in Linial–Meshulam complexes

The random complex has a complete graph as its one-skeleton. Its absent triangle
roots can survive both an adaptive exceptional label set and a small exceptional
root set. Only the local nullity and globalization deductions remain separate.
-/

set_option autoImplicit false
noncomputable section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace RandomThresholds

/-- All three-element original label sets. -/
def triangleRoots (n : ℕ) : Finset (Finset (Fin n)) := powersetCard 3 univ

open scoped Classical in
/-- The actually sampled triangle roots. -/
def presentTriangleRoots {n : ℕ} (Y : Set (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  (triangleRoots n).filter (fun t => t ∈ Y)

theorem triangleRoots_card (n : ℕ) : (triangleRoots n).card = n.choose 3 := by
  simp [triangleRoots]

/-- A single original triangle is sampled with probability p. -/
theorem lm_present_root_probability {n : ℕ} (p : unitInterval) (t : Finset (Fin n))
    (ht : t ∈ triangleRoots n) :
    (lmLaw n p).real {Y | t ∈ Y} = (p : ℝ) := by
  have hset : {Y : Set (Finset (Fin n)) | t ∈ Y} = testEvent {t} := by
    ext Y; simp [testEvent]
  rw [hset, lmLaw_real_tests n p _ (by
    intro t' ht'
    have h' := mem_singleton.mp ht'
    subst t'
    exact (mem_powersetCard.mp ht).2), card_singleton, pow_one]

/-- Present-root count is the finite sum of actual root indicators. -/
theorem presentTriangleRoots_count_eq {n : ℕ} (Y : Set (Finset (Fin n))) :
    ((presentTriangleRoots Y).card : ℝ) =
      rootEventCount (triangleRoots n) (fun t => {Y' | t ∈ Y'}) Y := by
  classical
  unfold presentTriangleRoots rootEventCount
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

theorem lm_present_count_expectation (n : ℕ) (p : unitInterval) :
    ∫ Y, ((presentTriangleRoots Y).card : ℝ) ∂(lmLaw n p) = (n.choose 3 : ℝ)*(p : ℝ) := by
  classical
  simp_rw [presentTriangleRoots_count_eq]
  unfold rootEventCount
  rw [PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ => (Set.toFinite _).measurableSet)]
  rw [Finset.sum_congr rfl (fun t ht => lm_present_root_probability p t ht), sum_const,
    nsmul_eq_mul, triangleRoots_card]

/-- At most n³ possible triangle roots, each retained independently with probability p.
Markov excludes more than n³/192 present roots with probability at most 192p. -/
theorem lm_present_count_tail (n : ℕ) (p : unitInterval) (hn : 1 ≤ n) :
    (lmLaw n p).real {Y | (n : ℝ)^3/192 ≤ (presentTriangleRoots Y).card} ≤
      192*(p : ℝ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hE : {Y : Set (Finset (Fin n)) | (n : ℝ)^3/192 ≤ (presentTriangleRoots Y).card} =
      {Y | (n : ℝ)^3/192 ≤ rootEventCount (triangleRoots n) (fun t => {Y' | t ∈ Y'}) Y} := by
    ext Y; simp [presentTriangleRoots_count_eq]
  rw [hE]
  refine (rootEventCount_markov (lmLaw n p) (triangleRoots n) (fun t => {Y' | t ∈ Y'})
    (fun _ _ => (Set.toFinite _).measurableSet) (by positivity : 0 < (n : ℝ)^3/192)).trans ?_
  rw [Finset.sum_congr rfl (fun t ht => lm_present_root_probability p t ht), Finset.sum_const,
    nsmul_eq_mul, triangleRoots_card]
  have hN : (n.choose 3 : ℝ) ≤ (n : ℝ)^3 := by exact_mod_cast Nat.choose_le_pow n 3
  calc
    _ ≤ ((n : ℝ)^3*(p : ℝ))/((n : ℝ)^3/192) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hN p.2.1) (by positivity)
    _ = _ := by field_simp [hn0.ne']

/-- Actual probability that n³/192 or more triangle roots are present tends to zero
at the LM density. -/
theorem lm_present_count_failure_vanish {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | (n : ℝ)^3/192 ≤ (presentTriangleRoots Y).card}) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (scaledParam 2 c n : ℝ)) atTop (𝓝 0) := by
    simpa using polylog_scaledParam_tends_zero (by norm_num : 0 < 2) hc hc1 0
  have h := hp.const_mul 192
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact lm_present_count_tail n _ hn

open scoped Classical in
/-- The triangle roots that meet an arbitrary exceptional vertex set. -/
def triangleRootsHit {n : ℕ} (U : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (triangleRoots n).filter (fun t => (t ∩ U).Nonempty)

/-- Each original label occurs in at most n² distinct triangle roots. -/
theorem triangleRoots_incidence {n : ℕ} (v : Fin n) :
    ((triangleRoots n).filter (fun S => v ∈ S)).card ≤ n^2 := by
  classical
  have h := card_le_card_of_injOn (s := (triangleRoots n).filter (fun S => v ∈ S))
    (t := powersetCard 2 (univ : Finset (Fin n))) (fun S => S.erase v)
    (by
      intro S hS
      have hsize := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      exact mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem (mem_filter.mp hS).2,hsize]⟩)
    (by
      intro S hS T hT h
      have hSv := (mem_filter.mp hS).2
      have hTv := (mem_filter.mp hT).2
      change S.erase v = T.erase v at h
      rw [← insert_erase hSv, ← insert_erase hTv,h])
  rw [card_powersetCard, card_univ, Fintype.card_fin] at h
  exact h.trans (Nat.choose_le_pow n 2)

/-- A set U hits at most |U| n² original triangle roots, regardless of how
it was selected. -/
theorem triangleRootsHit_bound {n : ℕ} (U : Finset (Fin n)) :
    (triangleRootsHit U).card ≤ U.card*n^2 := by
  classical
  have hsub : triangleRootsHit U ⊆ U.biUnion (fun v => (triangleRoots n).filter (fun S => v ∈ S)) := by
    intro S hS
    obtain ⟨v,hv⟩ := (mem_filter.mp hS).2
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
      mem_filter.mpr ⟨(mem_filter.mp hS).1,(mem_inter.mp hv).1⟩⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ U, n^2 := Finset.sum_le_sum fun v _ => triangleRoots_incidence v
    _ = _ := by simp

/-- The LM complete one-skeleton supplies an absent triangle outside the exceptional
labels and exceptional roots, with explicit finite numerical margins. -/
theorem robust_absent_triangle_exists {n : ℕ} (Y : Set (Finset (Fin n)))
    (U : Finset (Fin n)) (bad : Finset (Finset (Fin n))) (hn : 6 ≤ n)
    (hU : (U.card : ℝ) ≤ (n : ℝ)/1000)
    (hbad : (bad.card : ℝ) ≤ (n : ℝ)^3/192)
    (hpresent : ((presentTriangleRoots Y).card : ℝ) ≤ (n : ℝ)^3/192) :
    ∃ t ∈ triangleRoots n, t ∉ Y ∧ Disjoint t U ∧ t ∉ bad := by
  classical
  by_contra! hfail
  have hsub : triangleRoots n ⊆ presentTriangleRoots Y ∪ triangleRootsHit U ∪ bad := by
    intro t ht
    by_cases hp : t ∈ Y
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨ht,hp⟩))))
    · by_cases hD : Disjoint t U
      · exact mem_union.mpr (Or.inr (hfail t ht hp hD))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨ht,Finset.nonempty_iff_ne_empty.mpr fun he => hD (Finset.disjoint_iff_inter_eq_empty.mpr he)⟩))))
  have hN : (n : ℝ)^3/48 ≤ ((triangleRoots n).card : ℝ) := by
    rw [triangleRoots_card]
    have hh := Nat.pow_le_choose (α := ℝ) 3 n
    have hh' : (n : ℝ)/2 ≤ ((n+1-3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc
      _ = ((n : ℝ)/2)^3/6 := by ring
      _ ≤ ((n+1-3 : ℕ) : ℝ)^3/6 := by gcongr
      _ ≤ _ := by norm_num at hh ⊢; exact hh
  have hcard : (triangleRoots n).card ≤
      (presentTriangleRoots Y).card+(triangleRootsHit U).card+bad.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hcard' : ((triangleRoots n).card : ℝ) ≤
      ((presentTriangleRoots Y).card : ℝ)+((triangleRootsHit U).card : ℝ)+(bad.card : ℝ) := by
    exact_mod_cast hcard
  have hhit : ((triangleRootsHit U).card : ℝ) ≤ (U.card : ℝ)*(n : ℝ)^2 := by
    exact_mod_cast triangleRootsHit_bound U
  have hhit' : (U.card : ℝ)*(n : ℝ)^2 ≤ (n : ℝ)^3/1000 := by
    calc
      _ ≤ ((n : ℝ)/1000)*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hU (by positivity)
      _ = _ := by ring
  have hpos : 0 < (n : ℝ)^3 := by positivity
  linarith


/-- Unconditional high-probability robust supply of absent LM triangle roots.
Both small exceptional sets may be selected after observing the complex. -/
theorem lm_robust_absent_triangle_supply {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun n : ℕ => (lmLaw n (scaledParam 2 c n)).real
      {Y | ∀ U : Finset (Fin n), ∀ bad : Finset (Finset (Fin n)),
        (U.card : ℝ) ≤ (n : ℝ)/1000 → (bad.card : ℝ) ≤ (n : ℝ)^3/192 →
        ∃ t ∈ triangleRoots n, t ∉ Y ∧ Disjoint t U ∧ t ∉ bad}) atTop (𝓝 1) := by
  refine tendsto_prob_one_of_bad (fun n => lmLaw n (scaledParam 2 c n)) _ _
    (fun _ => (Set.toFinite _).measurableSet) (lm_present_count_failure_vanish hc hc1) ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  intro Y hY
  change (n : ℝ)^3/192 ≤ (presentTriangleRoots Y).card
  by_contra! hbad
  exact hY (fun U bad hU hb => robust_absent_triangle_exists Y U bad hn hU hb hbad.le)

end RandomThresholds
