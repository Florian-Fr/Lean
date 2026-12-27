module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TopComb.Piercing.Duality
public import TopComb.Piercing.ManyNets
public import TopComb.Probability.BinomialLowerTail
public import TopComb.VCDimension.Basic

/-!
# ε-nets for probability measures

Let `μ` be a probability measure on a set `X` and `𝓕` a family of subsets of `X`. A set `N ⊆ X` is
an *ε-net* for `𝓕` with respect to `μ` if it meets every member of measure at least `ε`. If the
Vapnik–Chervonenkis dimension of `𝓕` is at most `d`, then there are ε-nets with at most `⌈32 (d / ε)
log₂ (2 / ε)⌉` points in the following cases:

* `TopComb.VCDimension.exists_epsNet_of_countable`: `𝓕` is a countable family of measurable sets.
* `TopComb.VCDimension.exists_epsNet_of_isClosed`: `X` is a compact space and `𝓕` is an arbitrary
  family of closed sets.
* `TopComb.VCDimension.exists_epsNet_mass`: `μ` is given by weights on finitely many points, and `𝓕`
  is arbitrary; the net consists of points of positive weight.

Some condition on the family is needed. On an uncountable well-ordered set whose proper initial
segments are countable, the final segments have dimension `1`, and all of them have measure `1` for
the measure that is `0` on countable sets and `1` on their complements, but no countable set meets
all of them.

* `TopComb.VCDimension.measure_exists_forall_notMem_mul_le`: the probability that `s` independent
  random points are not an ε-net is at most `2 Φ 2^(-⌈ε s / 2⌉)` with
  `Φ = C(2 s, 0) + ⋯ + C(2 s, d)`.

## The proof

It is the proof of Haussler and Welzl, after an idea of Vapnik and Chervonenkis. Choose `s` random
points `x i` and `s` further random points `y i`. If the points `x i` miss a member `S` with
`μ S ≥ ε`, then with probability at least `1 / 2` at least `ε s / 2` of the points `y i` lie in `S`.
Then exchange `x i` and `y i` for a random set of indices. This does not change the distribution.
For given points and a given trace on them, the probability that all points of `S` are on the side
of the `y i`, and that there are `k` of them, is at most `2^(-k)`; and there are at most `Φ` traces.
For closed sets in a compact space the sequences of `s` points that meet the members of a finite
subfamily form a closed subset of a compact space.

## References

* D. Haussler, E. Welzl, *ε-nets and simplex range queries*, Discrete Comput. Geom. 2 (1987),
  127–151.
* J. Matoušek, *Lectures on Discrete Geometry*, Theorem 10.2.4.
-/

@[expose] public section

open Finset MeasureTheory TopComb.AbstractConvexity TopComb.Piercing

open scoped ENNReal

namespace TopComb.VCDimension

variable {X : Type*} {𝓕 : Set (Set X)} {d s : ℕ} {ε : ℝ}

/-- An *ε-net* for the family `𝓕` with respect to the measure `μ`: a set `N` that meets all members
of `𝓕` of measure at least `ε` (J. Matoušek, *Lectures on Discrete Geometry*, Definition 10.2.2). -/
def IsMeasureEpsNet [MeasurableSpace X] (μ : Measure X) (𝓕 : Set (Set X)) (ε : ℝ) (N : Set X) :
    Prop :=
  ∀ S ∈ 𝓕, ε ≤ μ.real S → (N ∩ S).Nonempty

/-- An *ε-net* for the family `𝓕` with respect to weights `w` on finitely many points: a set `N`
that meets all members of `𝓕` of total weight at least `ε`. -/
def IsWeightEpsNet (w : X →₀ ℝ) (𝓕 : Set (Set X)) (ε : ℝ) (N : Set X) : Prop :=
  ∀ S ∈ 𝓕, ε ≤ mass w S → (N ∩ S).Nonempty

/-! ### The exchange of pairs -/

/-- The pairs `ω i`, exchanged for the indices with `σ i = true`. -/
private def exchangePairs (σ : Fin s → Bool) (ω : Fin s → X × X) (i : Fin s) : X × X :=
  if σ i then (ω i).swap else ω i

/-- For a set `B` of the `2 s` positions the number of the functions `σ` such that no position
`(i, σ i)` and at least `k` positions `(i, ! σ i)` belong to `B` is at most `2^(s - k)`. -/
private theorem card_filter_positions_mul_le (B : Finset (Fin s × Bool)) (k : ℕ) :
    #{σ : Fin s → Bool | (∀ i, (i, σ i) ∉ B) ∧ k ≤ #{i | (i, !σ i) ∈ B}} * 2 ^ k ≤ 2 ^ s := by
  set A : Finset (Fin s → Bool) :=
    {σ | (∀ i, (i, σ i) ∉ B) ∧ k ≤ #{i | (i, !σ i) ∈ B}} with hA
  rcases A.eq_empty_or_nonempty with h0 | ⟨σ₀, hσ₀⟩
  · simp [h0]
  set T : Finset (Fin s) := {i | (i, !σ₀ i) ∈ B} with hT
  have h2 := (mem_filter.1 hσ₀).2.2
  have hsub : A ⊆ ({σ | ∀ i ∈ T, σ i = σ₀ i} : Finset (Fin s → Bool)) := by
    intro σ hσ
    refine mem_filter.2 ⟨mem_univ _, fun i hi => ?_⟩
    have h3 := (mem_filter.1 hσ).2.1 i
    have h4 := (mem_filter.1 hi).2
    by_contra hne
    rw [Bool.eq_not_of_ne hne] at h3
    exact h3 h4
  calc #A * 2 ^ k ≤ #{σ : Fin s → Bool | ∀ i ∈ T, σ i = σ₀ i} * Fintype.card Bool ^ #T := by
        rw [Fintype.card_bool]
        exact Nat.mul_le_mul (card_le_card hsub) (Nat.pow_le_pow_right two_pos h2)
    _ = Fintype.card (Fin s → Bool) := by convert card_filter_eqOn_mul_pow T σ₀
    _ = 2 ^ s := by simp

/-- The pairs of sequences for which a member of `𝓕` misses the first sequence and contains at least
`k` entries of the second one. -/
private def missedPairs (𝓕 : Set (Set X)) (s k : ℕ) : Set (Fin s → X × X) :=
  {ω | ∃ S ∈ 𝓕, (∀ i, (ω i).1 ∉ S) ∧ k ≤ {i | (ω i).2 ∈ S}.ncard}

open scoped Classical in
private theorem card_filter_exchange_mem_mul_le (h : VCDimLE 𝓕 d) (k : ℕ) (ω : Fin s → X × X) :
    #{σ | exchangePairs σ ω ∈ missedPairs 𝓕 s k} * 2 ^ k ≤
      (∑ i ∈ range (d + 1), (2 * s).choose i) * 2 ^ s := by
  let z : Fin s × Bool → X := fun q => if q.2 then (ω q.1).2 else (ω q.1).1
  have hz : #(indexTraces 𝓕 z) ≤ ∑ i ∈ range (d + 1), (2 * s).choose i := by
    refine (card_indexTraces_le h z).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm s]
  have hsub : ({σ | exchangePairs σ ω ∈ missedPairs 𝓕 s k} : Finset (Fin s → Bool)) ⊆
      (indexTraces 𝓕 z).biUnion fun B =>
        {σ | (∀ i, (i, σ i) ∉ B) ∧ k ≤ #{i | (i, !σ i) ∈ B}} := by
    intro σ hσ
    obtain ⟨S, hS, h1, h2⟩ := (mem_filter.1 hσ).2
    have h5 (i) : (exchangePairs σ ω i).1 = z (i, σ i) ∧
        (exchangePairs σ ω i).2 = z (i, !σ i) := by
      unfold exchangePairs
      cases σ i <;> simp [z]
    refine mem_biUnion.2 ⟨({b | z b ∈ S} : Finset _), mem_indexTraces.2 ⟨S, hS, by simp⟩,
      mem_filter.2 ⟨mem_univ _, fun i => ?_, ?_⟩⟩
    · rw [mem_filter, ← (h5 i).1]
      exact fun h => h1 i h.2
    · refine h2.trans (le_of_eq ?_)
      rw [← Set.ncard_coe_finset]
      congr 1
      ext i
      simp [(h5 i).2]
  calc _ ≤ (∑ B ∈ indexTraces 𝓕 z,
          #{σ : Fin s → Bool | (∀ i, (i, σ i) ∉ B) ∧ k ≤ #{i | (i, !σ i) ∈ B}}) * 2 ^ k :=
        Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _B ∈ indexTraces 𝓕 z, 2 ^ s := by
        rw [sum_mul]
        exact sum_le_sum fun B _ => card_filter_positions_mul_le B k
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hz

/-! ### Random points -/

section Measure

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem measurableSet_missedPairs (hc : 𝓕.Countable) (hm : ∀ S ∈ 𝓕, MeasurableSet S)
    (k : ℕ) : MeasurableSet (missedPairs 𝓕 s k) := by
  classical
  have h1 : missedPairs 𝓕 s k = ⋃ S ∈ 𝓕, {ω : Fin s → X × X | (∀ i, (ω i).1 ∉ S) ∧
      k ≤ ∑ i, if (ω i).2 ∈ S then 1 else 0} := by
    ext ω
    simp only [missedPairs, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    refine exists_congr fun S => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← card_filter, ← Set.ncard_coe_finset]
    simp
  rw [h1]
  refine MeasurableSet.biUnion hc fun S hS => MeasurableSet.inter
    (s₁ := {ω : Fin s → X × X | ∀ i, (ω i).1 ∉ S})
    (s₂ := {ω : Fin s → X × X | k ≤ ∑ i, if (ω i).2 ∈ S then 1 else 0}) ?_ ?_
  · have h2 : {ω : Fin s → X × X | ∀ i, (ω i).1 ∉ S} =
        ⋂ i, (fun ω : Fin s → X × X => (ω i).1) ⁻¹' Sᶜ := by
      ext ω
      simp
    exact h2 ▸ MeasurableSet.iInter fun i =>
      (measurable_fst.comp (measurable_pi_apply i)) (hm S hS).compl
  · refine measurableSet_le measurable_const (Finset.measurable_fun_sum _ fun i _ => ?_)
    exact Measurable.ite ((measurable_snd.comp (measurable_pi_apply i)) (hm S hS))
      measurable_const measurable_const

/-- The second estimate: random exchanges of the pairs. -/
private theorem measure_missedPairs_mul_le (h : VCDimLE 𝓕 d) (hc : 𝓕.Countable)
    (hm : ∀ S ∈ 𝓕, MeasurableSet S) (k : ℕ) :
    (Measure.pi fun _ : Fin s => μ.prod μ) (missedPairs 𝓕 s k) * 2 ^ k ≤
      (∑ i ∈ range (d + 1), (2 * s).choose i : ℕ) := by
  classical
  set Q := Measure.pi fun _ : Fin s => μ.prod μ with hQ
  set B := missedPairs 𝓕 s k with hB
  have hBm : MeasurableSet B := measurableSet_missedPairs hc hm k
  have hσ (σ : Fin s → Bool) : MeasurePreserving (exchangePairs (X := X) σ) Q Q := by
    refine measurePreserving_pi (f := fun i (p : X × X) => if σ i then p.swap else p) _ _
      fun i => ?_
    cases σ i
    · exact MeasurePreserving.id (μ.prod μ)
    · simpa using Measure.measurePreserving_swap (μ := μ) (ν := μ)
  set Φ := ∑ i ∈ range (d + 1), (2 * s).choose i with hΦ
  have h1 : 2 ^ s * (Q B * 2 ^ k) ≤ 2 ^ s * (Φ : ℝ≥0∞) := by
    calc 2 ^ s * (Q B * 2 ^ k)
        = (∑ σ : Fin s → Bool, Q (exchangePairs σ ⁻¹' B)) * 2 ^ k := by
          rw [sum_congr rfl fun σ _ => (hσ σ).measure_preimage hBm.nullMeasurableSet, sum_const,
            card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
            mul_assoc]
          push_cast
          rfl
      _ = (∫⁻ ω, ∑ σ : Fin s → Bool, (exchangePairs σ ⁻¹' B).indicator 1 ω ∂Q) * 2 ^ k := by
          rw [lintegral_finsetSum _ fun σ _ =>
            measurable_one.indicator ((hσ σ).measurable hBm)]
          congr 1
          exact sum_congr rfl fun σ _ =>
            (lintegral_indicator_one ((hσ σ).measurable hBm)).symm
      _ = ∫⁻ ω, (∑ σ : Fin s → Bool, (exchangePairs σ ⁻¹' B).indicator 1 ω) * 2 ^ k ∂Q :=
          (lintegral_mul_const _ (Finset.measurable_fun_sum _ fun σ _ =>
            measurable_one.indicator ((hσ σ).measurable hBm))).symm
      _ ≤ ∫⁻ _ω, (Φ * 2 ^ s : ℕ) ∂Q := by
          refine lintegral_mono fun ω => ?_
          have h2 : ∑ σ : Fin s → Bool,
              (exchangePairs σ ⁻¹' B).indicator (1 : (Fin s → X × X) → ℝ≥0∞) ω =
              (#{σ | exchangePairs σ ω ∈ B} : ℕ) := by
            simp [Set.indicator_apply]
          rw [h2]
          exact_mod_cast card_filter_exchange_mem_mul_le h k ω
      _ = 2 ^ s * (Φ : ℝ≥0∞) := by
          rw [lintegral_const, measure_univ, mul_one, mul_comm Φ]
          push_cast
          rfl
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h1

/-- The first estimate: if the points `x i` miss a member of `𝓕`, then the second sequence has many
entries in it with probability at least `1 / 2`. -/
private theorem measure_missed_le (hc : 𝓕.Countable) (hm : ∀ S ∈ 𝓕, MeasurableSet S)
    (hε : ∀ S ∈ 𝓕, ε ≤ μ.real S) (hs : 8 ≤ ε * s) :
    (Measure.pi fun _ : Fin s => μ) {x | ∃ S ∈ 𝓕, ∀ i, x i ∉ S} ≤
      2 * (Measure.pi fun _ : Fin s => μ.prod μ) (missedPairs 𝓕 s ⌈ε * s / 2⌉₊) := by
  classical
  set P := Measure.pi fun _ : Fin s => μ with hP
  set k := ⌈ε * s / 2⌉₊ with hk
  set E : Set (Fin s → X) := {x | ∃ S ∈ 𝓕, ∀ i, x i ∉ S} with hE
  have hEm : MeasurableSet E := by
    have h1 : E = ⋃ S ∈ 𝓕, ⋂ i, (fun x : Fin s → X => x i) ⁻¹' Sᶜ := by
      ext x
      simp [hE]
    rw [h1]
    exact MeasurableSet.biUnion hc fun S hS => MeasurableSet.iInter fun i =>
      (measurable_pi_apply i) (hm S hS).compl
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin s)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin s => μ.prod μ) (P.prod P) :=
    measurePreserving_arrowProdEquivProdArrow X X (Fin s) (fun _ => μ) fun _ => μ
  have hBm : MeasurableSet (e.symm ⁻¹' missedPairs 𝓕 s k) :=
    e.symm.measurable (measurableSet_missedPairs hc hm k)
  have h1 : (Measure.pi fun _ : Fin s => μ.prod μ) (missedPairs 𝓕 s k) =
      ∫⁻ x, P (Prod.mk x ⁻¹' (e.symm ⁻¹' missedPairs 𝓕 s k)) ∂P := by
    rw [← Measure.prod_apply hBm, ← he.measure_preimage hBm.nullMeasurableSet]
    congr 1
  have h2 (x : Fin s → X) (hx : x ∈ E) :
      (2 : ℝ≥0∞)⁻¹ ≤ P (Prod.mk x ⁻¹' (e.symm ⁻¹' missedPairs 𝓕 s k)) := by
    obtain ⟨S, hS, hxS⟩ := hx
    have h3 := half_le_measureReal_pi_card (ι := Fin s) (hm S hS) (hε S hS)
      (by simpa [mul_comm] using hs)
    have h4 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]
      simp
    rw [h4]
    refine (ENNReal.ofReal_le_of_le_toReal h3).trans (measure_mono fun y hy => ?_)
    refine ⟨S, hS, hxS, Nat.ceil_le.2 ?_⟩
    rw [Set.mem_ofPred_eq, Fintype.card_fin, mul_comm (s : ℝ)] at hy
    refine hy.trans (le_of_eq ?_)
    rw [← Set.ncard_coe_finset]
    congr 2
    ext i
    simp [e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  calc P E = 2 * (2⁻¹ * P E) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = 2 * ∫⁻ _x in E, 2⁻¹ ∂P := by rw [setLIntegral_const]
    _ ≤ 2 * ∫⁻ x in E, P (Prod.mk x ⁻¹' (e.symm ⁻¹' missedPairs 𝓕 s k)) ∂P := by
        gcongr 2 * ?_
        exact setLIntegral_mono' hEm h2
    _ ≤ _ := by
        rw [h1]
        gcongr 2 * ?_
        exact setLIntegral_le_lintegral _ _

/-- **Random points are an ε-net.** Let `𝓕` be a countable family of measurable sets of measure at
least `ε`, of Vapnik–Chervonenkis dimension at most `d`, and let `ε s ≥ 8`. The probability `P` that
some member of `𝓕` contains none of `s` independent random points satisfies
`P 2^⌈ε s / 2⌉ ≤ 2 (C(2 s, 0) + ⋯ + C(2 s, d))`. -/
theorem measure_exists_forall_notMem_mul_le (h : VCDimLE 𝓕 d) (hc : 𝓕.Countable)
    (hm : ∀ S ∈ 𝓕, MeasurableSet S) (hε : ∀ S ∈ 𝓕, ε ≤ μ.real S) (hs : 8 ≤ ε * s) :
    (Measure.pi fun _ : Fin s => μ) {x | ∃ S ∈ 𝓕, ∀ i, x i ∉ S} * 2 ^ ⌈ε * s / 2⌉₊ ≤
      2 * (∑ i ∈ range (d + 1), (2 * s).choose i : ℕ) := by
  refine (mul_le_mul_left (measure_missed_le hc hm hε hs) _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (measure_missedPairs_mul_le h hc hm _) _

/-- For a countable family of measurable sets of dimension at most `d`, a sequence of `netSize d ε`
independent random points is not an ε-net with probability at most `1 / 4`. -/
theorem measure_not_epsNet_le (h : VCDimLE 𝓕 d) (hc : 𝓕.Countable)
    (hm : ∀ S ∈ 𝓕, MeasurableSet S) (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Measure.pi fun _ : Fin (netSize d ε) => μ)
      {x | ∃ S ∈ 𝓕, ε ≤ μ.real S ∧ ∀ i, x i ∉ S} ≤ 4⁻¹ := by
  obtain ⟨h1, h2⟩ := netSize_spec hd hε hε1
  have h3 := measure_exists_forall_notMem_mul_le (μ := μ) (𝓕 := {S ∈ 𝓕 | ε ≤ μ.real S})
    (h.anti fun S hS => hS.1) (hc.mono fun S hS => hS.1) (fun S hS => hm S hS.1)
    (fun S hS => hS.2) h1
  have h4 : {x : Fin (netSize d ε) → X | ∃ S ∈ 𝓕, ε ≤ μ.real S ∧ ∀ i, x i ∉ S} =
      {x | ∃ S ∈ {S ∈ 𝓕 | ε ≤ μ.real S}, ∀ i, x i ∉ S} := by
    ext x
    simp [and_assoc]
  rw [h4]
  set k := ⌈ε * netSize d ε / 2⌉₊
  rw [← Nat.range_succ_eq_Iic] at h2
  have h5 : (2 * (∑ i ∈ range (d + 1), (2 * netSize d ε).choose i : ℕ) : ℝ≥0∞) ≤
      4⁻¹ * 2 ^ k := by
    set Φ := ∑ i ∈ range (d + 1), (2 * netSize d ε).choose i
    calc (2 * Φ : ℝ≥0∞) = 4⁻¹ * (4 * (2 * Φ)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
      _ = 4⁻¹ * (8 * Φ : ℕ) := by
          push_cast
          rw [← mul_assoc 4 2]
          norm_num
      _ ≤ 4⁻¹ * (2 ^ k : ℕ) := mul_le_mul_right (Nat.cast_le.2 h2) _
      _ = 4⁻¹ * 2 ^ k := by push_cast; rfl
  exact (ENNReal.mul_le_mul_iff_left (by simp) (by simp)).1 (h3.trans h5)

variable (μ) in
/-- **The epsilon net theorem for countable families** (J. Matoušek, *Lectures on Discrete
Geometry*, Theorem 10.2.4). For a countable family of measurable sets of dimension at most `d`, `d ≥
1`, and `0 < ε ≤ 1` there is an ε-net of at most `⌈32 (d / ε) log₂ (2 / ε)⌉` points. -/
theorem exists_epsNet_of_countable (h : VCDimLE 𝓕 d) (hc : 𝓕.Countable)
    (hm : ∀ S ∈ 𝓕, MeasurableSet S) (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : Fin (netSize d ε) → X, IsMeasureEpsNet μ 𝓕 ε (Set.range x) := by
  by_contra! hcon
  have h1 := measure_not_epsNet_le (μ := μ) h hc hm hd hε hε1
  have h2 : {x : Fin (netSize d ε) → X | ∃ S ∈ 𝓕, ε ≤ μ.real S ∧ ∀ i, x i ∉ S} = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    have h3 := hcon x
    simp only [IsMeasureEpsNet, not_forall, exists_prop] at h3
    obtain ⟨S, hS, hSε, hne⟩ := h3
    exact ⟨S, hS, hSε, fun i hi => hne ⟨x i, ⟨i, rfl⟩, hi⟩⟩
  rw [h2, measure_univ] at h1
  exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num)))

end Measure

/-- **The epsilon net theorem for closed sets** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 10.2.4). For an arbitrary family of closed subsets of a compact space, of dimension at most
`d`, `d ≥ 1`, for every probability measure on the Borel sets and `0 < ε ≤ 1` there is an ε-net of
at most `⌈32 (d / ε) log₂ (2 / ε)⌉` points. -/
theorem exists_epsNet_of_isClosed [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (h : VCDimLE 𝓕 d)
    (hF : ∀ S ∈ 𝓕, IsClosed S) (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : Fin (netSize d ε) → X, IsMeasureEpsNet μ 𝓕 ε (Set.range x) := by
  let 𝓖 := {S ∈ 𝓕 | ε ≤ μ.real S}
  let Z (S : 𝓖) : Set (Fin (netSize d ε) → X) := {x | ∃ i, x i ∈ (S : Set X)}
  have hZ (S : 𝓖) : IsClosed (Z S) := by
    have h1 : Z S = ⋃ i, (fun x : Fin (netSize d ε) → X => x i) ⁻¹' (S : Set X) := by
      ext x
      simp [Z]
    rw [h1]
    exact isClosed_iUnion_of_finite fun i => (hF S S.2.1).preimage (continuous_apply i)
  obtain ⟨x, hx⟩ : (⋂ S, Z S).Nonempty := by
    refine CompactSpace.iInter_nonempty hZ fun u => ?_
    obtain ⟨x, hx⟩ := exists_epsNet_of_countable μ (𝓕 := (fun S : 𝓖 => (S : Set X)) '' u)
      (h.anti (by rintro _ ⟨S, -, rfl⟩; exact S.2.1)) (u.finite_toSet.image _).countable
      (by rintro _ ⟨S, -, rfl⟩; exact (hF S S.2.1).measurableSet) hd hε hε1
    refine ⟨x, Set.mem_iInter₂.2 fun S hS => ?_⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx S ⟨S, hS, rfl⟩ S.2.2
    exact ⟨i, hi⟩
  refine ⟨x, fun S hS hSε => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iInter.1 hx ⟨S, hS, hSε⟩
  exact ⟨x i, ⟨i, rfl⟩, hi⟩

/-- **The epsilon net theorem for weights** (J. Matoušek, *Lectures on Discrete Geometry*,
Theorem 10.2.4). Let `w` be nonnegative weights on finitely many points with the sum `1`. For an
arbitrary family of dimension at most `d`, `d ≥ 1`, and `0 < ε ≤ 1` there is an ε-net of at most
`⌈32 (d / ε) log₂ (2 / ε)⌉` points, and these points have positive weight. -/
theorem exists_epsNet_mass (h : VCDimLE 𝓕 d) {w : X →₀ ℝ} (hw : 0 ≤ w)
    (hw1 : mass w Set.univ = 1) (hd : 1 ≤ d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N ⊆ w.support, #N ≤ netSize d ε ∧ IsWeightEpsNet w 𝓕 ε N := by
  classical
  let Y := w.support
  let _ : MeasurableSpace Y := ⊤
  let μ : Measure Y := ∑ y : Y, ENNReal.ofReal (w y) • Measure.dirac y
  have hμ (S : Set X) : μ ((↑) ⁻¹' S) = ENNReal.ofReal (mass w S) := by
    have h1 : mass w S = ∑ y : Y, if (y : X) ∈ S then w y else 0 := by
      rw [mass_eq_sum (s := Y) subset_rfl, ← sum_coe_sort Y]
    rw [h1, ENNReal.ofReal_sum_of_nonneg fun y _ => by
      split_ifs
      exacts [hw y, le_rfl]]
    simp only [μ, sum_apply, smul_apply, smul_eq_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Measure.dirac_apply' _ (MeasurableSpace.measurableSet_top)]
    by_cases hy : (y : X) ∈ S <;> simp [hy]
  have : IsProbabilityMeasure μ := ⟨by simpa [hw1] using hμ Set.univ⟩
  obtain ⟨x, hx⟩ := exists_epsNet_of_countable μ (vcDimLE_preimage h ((↑) : Y → X))
    (Set.toFinite _).countable (fun _ _ => MeasurableSpace.measurableSet_top) hd hε hε1
  refine ⟨univ.image fun i => (x i : X), fun y hy => ?_, card_image_le.trans (by simp), ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact (x i).2
  · intro S hS hSε
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hx _ ⟨S, hS, rfl⟩ (by
      rwa [measureReal_def, hμ, ENNReal.toReal_ofReal (mass_nonneg hw S)])
    exact ⟨x i, by simp, hi⟩

end TopComb.VCDimension
