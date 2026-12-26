module

public import TopComb.LengthStructures.Basic
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.Monotone
import TauCeti.Topology.EMetricSpace.PartitionVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering a length structure from its distance

Let `L` be a length structure that is compatible with the topology of `X`, and suppose that the
length is lower semi-continuous for pointwise convergence of admissible paths. Then the length of an
admissible path is its length for the associated distance
(`LengthStructure.len_eq_eVariationOn_toSpace`). This is Theorem 2.4.3 of D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry* (2001).

The main step is an approximation theorem that needs neither the compatibility nor the
semi-continuity: a curve of finite length for the associated distance is a pointwise limit of
admissible paths whose lengths are at most its length plus a term tending to `0`
(`LengthStructure.exists_seq_tendsto`). The curve need not be continuous. For this reason the
theorem includes the paths of infinite length.
-/

@[expose] public section

open Set Filter TauCeti
open scoped Topology ENNReal NNReal

namespace TopComb.LengthStructures

/-! ### Fine partitions -/

/-- A finite set of points of `[a, b]` is contained in a finite set of points of `[a, b]`,
containing `a` and `b`, whose gaps are smaller than `δ`. -/
theorem exists_finset_gap_lt {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (S : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ Icc a b) :
    ∃ P : Finset ℝ, S ⊆ P ∧ (P : Set ℝ) ⊆ Icc a b ∧ a ∈ P ∧ b ∈ P ∧
      ∀ p ∈ P, ∀ q ∈ P, p < q → (∀ r ∈ P, r ≤ p ∨ q ≤ r) → q - p < δ := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).finite_cover_balls (half_pos hδ)
  refine ⟨insert a (insert b (S ∪ hfin.toFinset)), ?_, ?_, by simp, by simp, ?_⟩
  · intro x hx
    simp [hx]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finite.mem_toFinset] at hx
    rcases hx with rfl | rfl | hx | hx
    exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab, hS hx, hs hx]
  · intro p hp q hq hpq hadj
    have hmem {x : ℝ} (hx : x ∈ insert a (insert b (S ∪ hfin.toFinset))) : x ∈ Icc a b := by
      simp only [Finset.mem_insert, Finset.mem_union, Finite.mem_toFinset] at hx
      rcases hx with rfl | rfl | hx | hx
      exacts [left_mem_Icc.2 hab, right_mem_Icc.2 hab, hS hx, hs hx]
    have hm : (p + q) / 2 ∈ Icc a b :=
      ⟨by linarith [(hmem hp).1], by linarith [(hmem hq).2]⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcover hm)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hxy
    rcases hadj y (by simp [hy]) with h | h <;> linarith [hxy.1, hxy.2]

/-- A point of `[a, b]` that does not belong to a finite set containing `a` and `b` lies between two
adjacent points of the set. -/
theorem exists_adjacent {a b t : ℝ} {P : Finset ℝ} (ha : a ∈ P) (hb : b ∈ P) (ht : t ∈ Icc a b)
    (htP : t ∉ P) :
    ∃ p ∈ P, ∃ q ∈ P, p < t ∧ t < q ∧ ∀ r ∈ P, r ≤ p ∨ q ≤ r := by
  classical
  have hat : a < t := ht.1.lt_of_ne fun h => htP (h ▸ ha)
  have htb : t < b := ht.2.lt_of_ne fun h => htP (h ▸ hb)
  obtain ⟨p, hp, hpmax⟩ := (P.filter (· < t)).exists_max_image id ⟨a, by simp [ha, hat]⟩
  obtain ⟨q, hq, hqmin⟩ := (P.filter (t < ·)).exists_min_image id ⟨b, by simp [hb, htb]⟩
  simp only [Finset.mem_filter, id] at hp hq hpmax hqmin
  refine ⟨p, hp.1, q, hq.1, hp.2, hq.2, fun r hr => ?_⟩
  rcases lt_trichotomy r t with h | rfl | h
  · exact .inl (hpmax r ⟨hr, h⟩)
  · exact (htP hr).elim
  · exact .inr (hqmin r ⟨hr, h⟩)

namespace LengthStructure

variable {X : Type*} [TopologicalSpace X] {L : LengthStructure X} {γ : ℝ → X} {a b : ℝ}

/-! ### Approximation by admissible paths -/

/-- Let `P` be a finite set of points of `[a, b]` containing `a` and `b`. A curve `γ` of finite
length for the associated distance agrees on `P` with an admissible path that is at most a little
longer. Between two adjacent points of `P` the two curves are close to each other if the length of
`γ` between these points is small. -/
theorem exists_adm_eqOn_finset (hfin : BoundedVariationOn (L.toSpace ∘ γ) (Icc a b)) {P : Finset ℝ}
    (hP : (P : Set ℝ) ⊆ Icc a b) (ha : a ∈ P) (hb : b ∈ P) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ τ, L.Adm τ a b ∧ L.len τ a b ≤ eVariationOn (L.toSpace ∘ γ) (Icc a b) + ε ∧
      (∀ t ∈ P, τ t = γ t) ∧
      ∀ p ∈ P, ∀ q ∈ P, p < q → (∀ r ∈ P, r ≤ p ∨ q ≤ r) → ∀ t ∈ Icc p q,
        L.pathEDist (γ t) (τ t) ≤ 2 * eVariationOn (L.toSpace ∘ γ) (Icc p q) + ε := by
  classical
  set g := L.toSpace ∘ γ with hg
  obtain ⟨u, humono, hustrict, hus, himage, hzero, hlast⟩ := P.exists_strictMonoOn_Iic_surj ⟨a, ha⟩
  set k := P.card - 1 with hk
  have hu0 : u 0 = a :=
    hzero.trans (le_antisymm (P.min'_le a ha) (hP (P.min'_mem ⟨a, ha⟩)).1)
  have huk : u k = b :=
    hlast.trans (le_antisymm (hP (P.max'_mem ⟨a, ha⟩)).2 (P.le_max' b hb))
  have huI (i : ℕ) : u i ∈ Icc a b := hP (hus i)
  -- The error is distributed over the `k` pieces.
  set η : ℝ≥0 := ε / (k + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηε : (η : ℝ≥0∞) ≤ ε := by
    rw [ENNReal.coe_le_coe, hη]
    exact div_le_self zero_le (by simp)
  have hkη : (k : ℝ≥0∞) * η ≤ ε := by
    have : (k : ℝ≥0) * η ≤ ε := by
      rw [hη, mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
      gcongr
      simp
    exact_mod_cast this
  have hdist (i : ℕ) : L.pathEDist (γ (u i)) (γ (u (i + 1))) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.edist_le g (huI i) (huI (i + 1)))
  have hex (i : ℕ) : ∃ σ, i < k → L.Adm σ (u i) (u (i + 1)) ∧ σ (u i) = γ (u i) ∧
      σ (u (i + 1)) = γ (u (i + 1)) ∧
      L.len σ (u i) (u (i + 1)) < L.pathEDist (γ (u i)) (γ (u (i + 1))) + η := by
    by_cases hi : i < k
    · obtain ⟨σ, h⟩ := exists_adm_of_pathEDist_lt
        (ENNReal.lt_add_right (hdist i) (ENNReal.coe_pos.2 hη0).ne')
        (hustrict (mem_Iic.2 hi.le) (mem_Iic.2 hi) i.lt_succ_self)
      exact ⟨σ, fun _ => h⟩
    · exact ⟨γ, fun h => (hi h).elim⟩
  choose σ hσ using hex
  obtain ⟨τ, hτ, hτ0, hτk, hτe, hτl⟩ := exists_concat_range (L := L) (u := u)
    (p := fun i => γ (u i)) (σ := σ) k (fun i hi => (hσ i hi).1) (fun i hi => (hσ i hi).2.1)
    fun i hi => (hσ i hi).2.2.1
  have hτu (i : ℕ) (hi : i ≤ k) : τ (u i) = γ (u i) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hτk
    · rw [hτe i hi (left_mem_Icc.2 (humono i.le_succ)), (hσ i hi).2.1]
  have hPu (t : ℝ) (ht : t ∈ P) : ∃ i ≤ k, u i = t := by
    have : t ∈ u '' Iic k := by rw [himage]; exact ht
    simpa using this
  rw [hu0, huk] at hτ hτl
  refine ⟨τ, hτ, ?_, ?_, ?_⟩
  · -- The length of the concatenation.
    rw [hτl]
    calc ∑ i ∈ Finset.range k, L.len (σ i) (u i) (u (i + 1))
        ≤ ∑ i ∈ Finset.range k, (edist (g (u (i + 1))) (g (u i)) + η) :=
          Finset.sum_le_sum fun i hi => by
            rw [edist_comm]
            exact (hσ i (Finset.mem_range.1 hi)).2.2.2.le
      _ = ∑ i ∈ Finset.range k, edist (g (u (i + 1))) (g (u i)) + k * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := add_le_add (eVariationOn.sum_le humono huI) hkη
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := hPu t ht
    exact hτu i hi
  · -- The distance between adjacent points of `P`.
    intro p hp q hq hpq hadj t ht
    obtain ⟨i, hi, rfl⟩ := hPu p hp
    obtain ⟨j, hj, rfl⟩ := hPu q hq
    have hij : i < j := humono.reflect_lt hpq
    have hj' : j = i + 1 := by
      by_contra hne
      have h1 : i + 1 < j := lt_of_le_of_ne hij (Ne.symm hne)
      have h2 := hustrict (mem_Iic.2 hi) (mem_Iic.2 (h1.le.trans hj)) i.lt_succ_self
      have h3 := hustrict (mem_Iic.2 (h1.le.trans hj)) (mem_Iic.2 hj) h1
      rcases hadj _ (hus (i + 1)) with h | h
      · exact h.not_gt h2
      · exact h.not_gt h3
    subst hj'
    have hik : i < k := hj
    obtain ⟨hσ1, hσ2, hσ3, hσ4⟩ := hσ i hik
    have h1 : L.pathEDist (γ t) (γ (u i)) ≤ eVariationOn g (Icc (u i) (u (i + 1))) :=
      eVariationOn.edist_le g ht (left_mem_Icc.2 hpq.le)
    have h2 : L.pathEDist (γ (u i)) (τ t) ≤ eVariationOn g (Icc (u i) (u (i + 1))) + ε := by
      rw [hτe i hik ht, ← hσ2]
      refine (pathEDist_le_len (L.adm_mono hσ1 le_rfl ht.1 ht.2)).trans
        ((len_mono hσ1 le_rfl ht.1 ht.2).trans (hσ4.le.trans (add_le_add ?_ hηε)))
      exact eVariationOn.edist_le g (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le)
    calc L.pathEDist (γ t) (τ t) ≤ _ := L.pathEDist_triangle _ (γ (u i)) _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by rw [two_mul, add_assoc]

/-- **Approximation by admissible paths.** Let `γ` be a curve on `[a, b]` of finite length for the
distance associated with the length structure `L`; it need not be continuous. There are admissible
paths `σ n` that converge to `γ` pointwise for this distance, such that the length of `σ n` is at
most the length of `γ` for the associated distance plus `1 / (n + 1)`. -/
theorem exists_seq_tendsto (hab : a ≤ b) (hfin : BoundedVariationOn (L.toSpace ∘ γ) (Icc a b)) :
    ∃ σ : ℕ → ℝ → X, (∀ n, L.Adm (σ n) a b) ∧
      (∀ n, L.len (σ n) a b ≤ eVariationOn (L.toSpace ∘ γ) (Icc a b) + (1 / (n + 1) : ℝ≥0)) ∧
      ∀ t ∈ Icc a b, Tendsto (fun n => L.toSpace (σ n t)) atTop (𝓝 (L.toSpace (γ t))) := by
  classical
  set g := L.toSpace ∘ γ with hg
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  -- The points where the length of `γ` on `[a, t]` jumps are countably many.
  set v := variationOnFromTo g (Icc a b) a with hv
  have hvmono : MonotoneOn v (Icc a b) :=
    variationOnFromTo.monotoneOn hfin.locallyBoundedVariationOn haI
  obtain ⟨c, hc⟩ := ((hvmono.countable_not_continuousWithinAt).insert a).exists_eq_range
    (insert_nonempty _ _)
  have hcI (i : ℕ) : c i ∈ Icc a b := by
    have h : c i ∈ insert a {x | x ∈ Icc a b ∧ ¬ContinuousWithinAt v (Icc a b) x} :=
      hc ▸ mem_range_self i
    rcases h with h | h
    exacts [h ▸ haI, h.1]
  -- The `n`-th partition contains the first `n` of them and has gaps smaller than `1 / (n + 1)`.
  have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  choose P hcP hPI haP hbP hgap using fun n : ℕ =>
    exists_finset_gap_lt hab (hpos n) ((Finset.range n).image c) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := by simpa using hx
      exact hcI i)
  have hε (n : ℕ) : (0 : ℝ≥0) < 1 / (n + 1) := by positivity
  choose σ hσ hσl hσP hσd using fun n : ℕ =>
    exists_adm_eqOn_finset hfin (hPI n) (haP n) (hbP n) (hε n)
  refine ⟨σ, hσ, hσl, fun t ht => ?_⟩
  by_cases hct : t ∈ range c
  · -- At a jump the values are eventually equal.
    obtain ⟨i, rfl⟩ := hct
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    rw [hσP n (c i) (hcP n (Finset.mem_image_of_mem c (Finset.mem_range.2 hn)))]
  · have hcont : ContinuousWithinAt v (Icc a b) t := by
      by_contra h
      exact hct (hc ▸ mem_insert_of_mem _ ⟨ht, h⟩)
    refine EMetric.tendsto_nhds.2 fun e he => ?_
    obtain ⟨e', he', hee⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
    have he'0 : 0 < e' := by exact_mod_cast he'
    obtain ⟨δ, hδ, hδv⟩ := Metric.continuousWithinAt_iff.1 hcont (e' / 8 : ℝ) (by positivity)
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [hlim.eventually_lt_const hδ,
      hlim.eventually_lt_const (by positivity : (0 : ℝ) < e' / 4)] with n hn hn'
    by_cases htP : t ∈ P n
    · rw [hσP n t htP, edist_self]
      exact he
    obtain ⟨p, hp, q, hq, hpt, htq, hadj⟩ := exists_adjacent (haP n) (hbP n) ht htP
    have hpq := hgap n p hp q hq (hpt.trans htq) hadj
    have hpI := hPI n hp
    have hqI := hPI n hq
    have h1 := hδv hpI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h2 := hδv hqI (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at h1 h2
    -- The length of `γ` between `p` and `q` is small.
    have h3 : eVariationOn g (Icc p q) ≤ ENNReal.ofReal (e' / 4) := by
      have e1 : v q - v p = (eVariationOn g (Icc p q)).toReal := by
        rw [hv, variationOnFromTo.sub_right hfin.locallyBoundedVariationOn haI hqI hpI,
          variationOnFromTo.eq_of_le _ _ (hpt.trans htq).le,
          inter_eq_right.2 (Icc_subset_Icc hpI.1 hqI.2)]
      rw [← ENNReal.ofReal_toReal (hfin.mono (Icc_subset_Icc hpI.1 hqI.2)), ← e1]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h4 := hσd n p hp q hq (hpt.trans htq) hadj t ⟨hpt.le, htq.le⟩
    rw [edist_comm]
    refine lt_of_le_of_lt (h4.trans (add_le_add (mul_le_mul_right h3 2) le_rfl)) ?_
    refine lt_of_lt_of_le ?_ hee.le
    have e2 : ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal, ENNReal.coe_inj, ← NNReal.coe_inj, Real.coe_toNNReal _ (hpos n).le]
      push_cast
      rfl
    rw [e2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (hpos n).le, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast he'0)).2 (by linarith)

/-! ### The theorem -/

/-- A length structure is **lower semi-continuous** if `L(γ) ≤ liminf L(σ n)` whenever the
admissible paths `σ n` on `[a, b]` converge pointwise to the admissible path `γ`. -/
def IsLowerSemicontinuous (L : LengthStructure X) : Prop :=
  ∀ (a b : ℝ) (γ : ℝ → X) (σ : ℕ → ℝ → X), L.Adm γ a b → (∀ n, L.Adm (σ n) a b) →
    (∀ t ∈ Icc a b, Tendsto (fun n => σ n t) atTop (𝓝 (γ t))) →
    L.len γ a b ≤ liminf (fun n => L.len (σ n) a b) atTop

/-- **The length of a lower semi-continuous length structure is the length of its distance**
(D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 2.4.3). If `L` is
compatible with the topology and lower semi-continuous, then `L(γ)` is the length of `γ` for the
associated distance, for every admissible path `γ`, also if it is infinite. -/
theorem len_eq_eVariationOn_toSpace (hL : L.IsCompatible) (hs : L.IsLowerSemicontinuous)
    (h : L.Adm γ a b) : L.len γ a b = eVariationOn (L.toSpace ∘ γ) (Icc a b) := by
  refine le_antisymm ?_ (eVariationOn_toSpace_le h)
  by_cases hfin : BoundedVariationOn (L.toSpace ∘ γ) (Icc a b)
  · obtain ⟨σ, hσ, hσl, hσt⟩ := exists_seq_tendsto (L.le_of_adm h) hfin
    refine (hs a b γ σ h hσ fun t ht => ?_).trans ?_
    · exact (hL.continuous.tendsto _).comp (hσt t ht)
    · have hlim : Tendsto (fun n : ℕ => eVariationOn (L.toSpace ∘ γ) (Icc a b) +
          ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop
          (𝓝 (eVariationOn (L.toSpace ∘ γ) (Icc a b) + ((0 : ℝ≥0) : ℝ≥0∞))) := by
        refine tendsto_const_nhds.add (ENNReal.tendsto_coe.2 ?_)
        exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      rw [ENNReal.coe_zero, add_zero] at hlim
      exact (liminf_le_liminf (Eventually.of_forall hσl)).trans_eq hlim.liminf_eq
  · rw [BoundedVariationOn, not_not] at hfin
    rw [hfin]
    exact le_top

end LengthStructure

/-- The length structure of a metric is lower semi-continuous. -/
theorem isLowerSemicontinuous_ofMetric (X : Type*) [PseudoEMetricSpace X] :
    (ofMetric X).IsLowerSemicontinuous := by
  intro a b γ σ _ _ hσ
  exact eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall fun _ => le_rfl) hσ

end TopComb.LengthStructures
