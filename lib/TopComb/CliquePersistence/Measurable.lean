module

public import TopComb.CliquePersistence.Sparse

/-!
# Measurability of maximal persistence

Strict lower tests for the supremum reduce to countably many pairs of rational times.
Each graph appearing in the filtration also occurs at a positive rational time, by
finiteness of the set of arrival times. Almost surely the initial graph is empty,
so the set of ratios is bounded in every positive degree.
-/

@[expose] public section

noncomputable section

namespace TopComb.CliquePersistence

open MeasureTheory SetChain Finset unitInterval SimpleGraph

variable {n k : ℕ} {K : Type} [Field K]

private abbrev RationalTime := {p : ℚ // (p : ℝ) ∈ I}

private def time (p : RationalTime) : I := ⟨p.val, p.property⟩

private theorem rational_same_graph (ω : Clock n) (p : I) :
    ∃ r : RationalTime, 0 < (time r : ℝ) ∧ graphAt ω (time r) = graphAt ω p := by
  let S := univ.filter fun e => p < ω e
  rcases S.eq_empty_or_nonempty with hS | hS
  · let r : RationalTime := ⟨1, by norm_num⟩
    have hr : (time r : ℝ) = 1 := by simp [time, r]
    refine ⟨r, by rw [hr]; exact one_pos, le_antisymm ?_ (graphAt_mono ω ?_)⟩
    · intro u v h
      refine ⟨show ω s(u,v) ≤ p from le_of_not_gt fun he => ?_, h.2⟩
      have : s(u, v) ∈ S := mem_filter.mpr ⟨mem_univ _, he⟩
      simp [hS] at this
    · change (p : ℝ) ≤ (time r : ℝ)
      rw [hr]
      exact p.2.2
  · obtain ⟨e, he, hmin⟩ := S.exists_min_image ω hS
    obtain ⟨x, hx, hx'⟩ := exists_rat_btwn
      (show (p : ℝ) < ω e from (mem_filter.mp he).2)
    have hx0 := p.2.1.trans_lt hx
    let r : RationalTime := ⟨x, hx0.le, hx'.le.trans (ω e).2.2⟩
    refine ⟨r, hx0, le_antisymm ?_ (graphAt_mono ω hx.le)⟩
    intro u v h
    refine ⟨show ω s(u,v) ≤ p from le_of_not_gt fun hu => ?_, h.2⟩
    have hle : ω e ≤ time r := (hmin s(u,v) (mem_filter.mpr ⟨mem_univ _, hu⟩)).trans h.1
    exact hx'.not_ge hle

/-- In positive degree the set of multiplicative persistence ratios is almost surely
bounded, including for sample sizes too small to support any cycles. -/
theorem ae_bddAbove_ratios (K : Type) [Field K] (n : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂law n, BddAbove (ratios K k ω) := by
  have h : ∀ᵐ G ∂(law n).map (fun ω => graphAt ω 0), G = ⊥ := by
    rw [map_graphAt, binomialRandom_zero]
    simp
  filter_upwards [ae_of_ae_map (measurable_graphAt _).aemeasurable h] with ω hω
  obtain ⟨r, hr, he⟩ := rational_same_graph ω 0
  refine bddAbove_ratios hr fun p hp => ?_
  have hempty : graphAt ω p = ⊥ :=
    le_bot_iff.mp ((graphAt_mono ω hp).trans_eq (he.trans hω))
  rw [hempty]
  refine acyc_of_card_lt K fun s hs => ?_
  exact Nat.lt_succ_of_le ((card_le_one_iff_subsingleton.mpr hs.2.subsingleton).trans hk)

private theorem exists_ratio_iff (ω : Clock n) (x : ℝ) :
    (∃ r ∈ ratios K k ω, x < r) ↔
      ∃ u v : RationalTime, 0 < (time u : ℝ) ∧ time u ≤ time v ∧
        Persists K k (graphAt ω (time u)) (graphAt ω (time v)) ∧
        x < (time v : ℝ) / time u := by
  constructor
  · rintro ⟨_, ⟨p, q, hp, hpq, hz, rfl⟩, hx⟩
    rcases hpq.eq_or_lt with rfl | hpq
    · obtain ⟨u, hu, he⟩ := rational_same_graph ω p
      rw [div_self hp.ne'] at hx
      exact ⟨u, u, hu, le_rfl, by rwa [he], by rwa [div_self hu.ne']⟩
    have h1 : 1 < (q : ℝ) / p := (one_lt_div hp).mpr hpq
    have hmax : 0 < max x 1 := zero_lt_one.trans_le (le_max_right _ _)
    have hlt : (p : ℝ) < (q : ℝ) / max x 1 := by
      rw [lt_div_iff₀ hmax, mul_comm]
      exact (lt_div_iff₀ hp).mp (max_lt hx h1)
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hlt
    have ha0 := hp.trans ha
    have hma := (lt_div_iff₀ hmax).mp ha'
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hma
    have hab : (a : ℝ) < b := (le_mul_of_one_le_right ha0.le (le_max_right x 1)).trans_lt hb
    let u : RationalTime := ⟨a, ha0.le, hab.le.trans (hb'.le.trans q.2.2)⟩
    let v : RationalTime := ⟨b, (ha0.trans hab).le, hb'.le.trans q.2.2⟩
    refine ⟨u, v, ha0, hab.le, hz.restrict (graphAt_mono ω ha.le) (graphAt_mono ω hb'.le), ?_⟩
    apply (lt_div_iff₀ ha0).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left x 1) ha0.le).trans_lt hb
  · rintro ⟨u, v, hu, huv, hz, hx⟩
    exact ⟨_, ⟨_, _, hu, huv, hz, rfl⟩, hx⟩

private theorem measurable_exists_ratio (K : Type) [Field K] (k : ℕ) (x : ℝ) :
    Measurable (fun ω : Clock n => ∃ r ∈ ratios K k ω, x < r) := by
  simp_rw [exists_ratio_iff]
  refine Measurable.exists fun u => Measurable.exists fun v => ?_
  refine measurable_const.and (measurable_const.and (Measurable.and ?_ measurable_const))
  exact (measurable_of_countable
    (fun t : SimpleGraph (Fin n) × SimpleGraph (Fin n) => Persists K k t.1 t.2)).comp
      ((measurable_graphAt (time u)).prodMk (measurable_graphAt (time v)))

private theorem measurable_bddAbove_ratios (K : Type) [Field K] (k : ℕ) :
    Measurable (fun ω : Clock n => BddAbove (ratios K k ω)) := by
  have he (ω : Clock n) : BddAbove (ratios K k ω) ↔
      ∃ m : ℕ, ¬ ∃ r ∈ ratios K k ω, (m : ℝ) < r := by
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨m, hm⟩ := exists_nat_gt b
      exact ⟨m, fun ⟨r, hr, h⟩ => h.not_ge ((hb hr).trans hm.le)⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, fun r hr => le_of_not_gt fun h => hm ⟨r, hr, h⟩⟩
  simp_rw [he]
  exact Measurable.exists fun m => (measurable_exists_ratio K k m).not

/-- The statistic of Section 4 of arXiv:2209.05713 is measurable in the arrival times. -/
theorem measurable_maximalPersistence (K : Type) [Field K] (k n : ℕ) :
    Measurable (maximalPersistence K k : Clock n → ℝ) := by
  apply measurable_of_Ioi
  intro x
  rcases lt_or_ge x 0 with hx | hx
  · have h0 (ω : Clock n) : 0 ≤ maximalPersistence K k ω := by
      apply Real.sSup_nonneg
      rintro _ ⟨p, q, hp, _, _, rfl⟩
      exact div_nonneg q.2.1 hp.le
    rw [show (maximalPersistence K k : Clock n → ℝ) ⁻¹' Set.Ioi x = Set.univ by
      ext ω; exact iff_of_true (hx.trans_le (h0 ω)) (Set.mem_univ _)]
    exact MeasurableSet.univ
  have he (ω : Clock n) : x < maximalPersistence K k ω ↔
      BddAbove (ratios K k ω) ∧ ∃ r ∈ ratios K k ω, x < r := by
    unfold maximalPersistence
    by_cases hb : BddAbove (ratios K k ω)
    · rcases (ratios K k ω).eq_empty_or_nonempty with h | h
      · simp [h, Real.sSup_empty, hx.not_gt]
      · rw [lt_csSup_iff hb h, and_iff_right hb]
    · rw [csSup_of_not_bddAbove hb, Real.sSup_empty]
      simp [hb, hx.not_gt]
  change MeasurableSet {ω : Clock n | x < maximalPersistence K k ω}
  simp_rw [he]
  exact ((measurable_bddAbove_ratios K k).and (measurable_exists_ratio K k x)).setOf

end TopComb.CliquePersistence
