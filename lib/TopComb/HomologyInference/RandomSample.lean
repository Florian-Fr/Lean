module

public import TopComb.HomologyInference.SmoothEmbedding
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Homology of a set of positive reach from random samples

Let `μ` be a probability measure on a metric space `M`, let `X ⊆ M`, and let `Y i` be independent
random points with law `μ`, for `i` in a finite set of `n` elements.

* `measureReal_exists_forall_lt_dist_le`: if the balls of radius `s` about the points of a finite
  set `T` cover `X`, and the balls of radius `ρ` about these points have measure at least `p`, then
  with probability at least `1 - |T| (1 - p)ⁿ` every point of `X` has distance at most `s + ρ` from
  the sample.
* `exists_finset_card_le_inv`: if the closed balls of radius `s / 2` about the points of `X` have
  measure at least `q > 0`, then there is such a set `T ⊆ X` with at most `1 / q` elements.
* `one_sub_le_measureReal_forall_exists_dist_le`: **the number of points.** If the closed balls of
  radii `ε / 4` and `ε / 2` about the points of `X` have measure at least `q > 0` and `p > 0`, and

  `n ≥ (log (1 / q) + log (1 / δ)) / p`,

  then with probability at least `1 - δ` every point of `X` has distance at most `ε` from the
  sample.
* `ae_eventually_forall_exists_dist_le`: for a sequence of independent points, almost surely the
  first `n` points have this property for all large `n`.

Together with the deterministic theorems this gives the homotopy type of `X ⊆ ℝᵈ` with high
probability. Let `X` have reach at least `τ > 0`.

* `one_sub_le_measureReal_deformsOnto`: **the theorem of Niyogi, Smale and Weinberger** for sets of
  positive reach. For `0 < r ≤ 4 τ / 5` the union of the balls of radius `r` about the random points
  deformation retracts to `X` with probability at least `1 - δ`, for `n` as above with `ε = r / 2`.
* `one_sub_le_measureReal_deformsOnto_range`: for submanifolds and the radius `√(4 √2 - 5) τ`, with
  `ε ≤ (2 - √2) τ`.
* `one_sub_le_measureReal_deformsOnto_of_noise`: for points with distance at most `η` from `X`.

P. Niyogi, S. Smale and S. Weinberger, *Finding the homology of submanifolds with high confidence
from random samples* (2008), take the uniform measure on a compact submanifold and a lower bound for
the volume of its balls. Here the lower bound is the hypothesis, and any probability measure is
allowed.
-/

@[expose] public section

noncomputable section

open Set Metric Manifold MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TopComb.HomologyInference

/-! ### The probability that a sample is dense -/

section Dense

variable {Ω M ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [PseudoMetricSpace M]
  [MeasurableSpace M] {μ : Measure M} {Y : ι → Ω → M} {X : Set M} {p q s ρ ε δ : ℝ}

omit [PseudoMetricSpace M] in
/-- The probability that none of `n` independent points with law `μ` lies in `A` is
`(1 - μ(A)) ^ n`. -/
theorem measureReal_forall_notMem [Fintype ι] [IsProbabilityMeasure μ] (hY : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) {A : Set M} (hA : MeasurableSet A) :
    P.real {ω | ∀ i, Y i ω ∉ A} = (1 - μ.real A) ^ Fintype.card ι := by
  have h1 : {ω | ∀ i, Y i ω ∉ A} = ⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' Aᶜ := by
    ext ω
    simp
  have h2 (i : ι) : P (Y i ⁻¹' Aᶜ) = μ Aᶜ := (hlaw i).measure_eq hA.compl
  rw [measureReal_def, h1, hY.measure_inter_preimage_eq_mul _ fun _ _ => hA.compl]
  simp only [h2, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  rw [← measureReal_def, probReal_compl_eq_one_sub hA]

variable [OpensMeasurableSpace M]

/-- **Covering bound.** Let the closed balls of radius `s` about the points of a finite set `T`
cover `X`, and let the closed balls of radius `ρ` about these points have measure at least `p`. Then
the probability that some point of `X` has distance larger than `s + ρ` from all of `n` independent
points with law `μ` is at most `|T| (1 - p) ^ n`. -/
theorem measureReal_exists_forall_lt_dist_le [Fintype ι] [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) {T : Finset M}
    (hT : ∀ x ∈ X, ∃ t ∈ T, dist x t ≤ s) (hp : ∀ t ∈ T, p ≤ μ.real (closedBall t ρ)) :
    P.real {ω | ∃ x ∈ X, ∀ i, s + ρ < dist x (Y i ω)} ≤ T.card * (1 - p) ^ Fintype.card ι := by
  calc P.real {ω | ∃ x ∈ X, ∀ i, s + ρ < dist x (Y i ω)}
      ≤ P.real (⋃ t ∈ T, {ω | ∀ i, Y i ω ∉ closedBall t ρ}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro ω ⟨x, hx, h⟩
        obtain ⟨t, ht, hxt⟩ := hT x hx
        refine mem_iUnion₂.2 ⟨t, ht, fun i hi => (h i).not_ge ?_⟩
        rw [mem_closedBall, dist_comm] at hi
        exact (dist_triangle _ t _).trans (add_le_add hxt hi)
    _ ≤ ∑ t ∈ T, P.real {ω | ∀ i, Y i ω ∉ closedBall t ρ} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ t ∈ T, (1 - p) ^ Fintype.card ι := Finset.sum_le_sum fun t ht => by
        rw [measureReal_forall_notMem hY hlaw measurableSet_closedBall]
        exact pow_le_pow_left₀ (sub_nonneg.2 measureReal_le_one) (sub_le_sub_left (hp t ht) 1) _
    _ = T.card * (1 - p) ^ Fintype.card ι := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Covering number from a lower bound for the measure of balls.** If the closed balls of radius
`s / 2` about the points of `X` have measure at least `q > 0`, then `X` is covered by the closed
balls of radius `s` about at most `1 / q` of its points. -/
theorem exists_finset_card_le_inv [IsProbabilityMeasure μ] (hq : 0 < q)
    (h : ∀ x ∈ X, q ≤ μ.real (closedBall x (s / 2))) :
    ∃ T : Finset M, ↑T ⊆ X ∧ (T.card : ℝ) ≤ q⁻¹ ∧ ∀ x ∈ X, ∃ t ∈ T, dist x t ≤ s := by
  classical
  let N : Set ℕ := {n | ∃ T : Finset M, ↑T ⊆ X ∧ (T : Set M).Pairwise (fun x y => s < dist x y) ∧
    T.card = n}
  have hcard {T : Finset M} (hTX : ↑T ⊆ X)
      (hT : (T : Set M).Pairwise fun x y => s < dist x y) : (T.card : ℝ) ≤ q⁻¹ := by
    rw [← one_div, le_div_iff₀ hq]
    calc (T.card : ℝ) * q = ∑ _t ∈ T, q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ T, μ.real (closedBall t (s / 2)) := Finset.sum_le_sum fun t ht => h t (hTX ht)
      _ = μ.real (⋃ t ∈ T, closedBall t (s / 2)) := by
        refine (measureReal_biUnion_finset (fun x hx y hy hxy => ?_)
          fun _ _ => measurableSet_closedBall).symm
        exact closedBall_disjoint_closedBall ((add_halves s).trans_lt (hT hx hy hxy))
      _ ≤ 1 := measureReal_le_one
  have hbdd : BddAbove N := ⟨⌊q⁻¹⌋₊, by
    rintro _ ⟨T, hTX, hT, rfl⟩
    exact Nat.le_floor (hcard hTX hT)⟩
  obtain ⟨T, hTX, hT, hTc⟩ := Nat.sSup_mem (s := N) ⟨0, ∅, by simp, by simp, rfl⟩ hbdd
  refine ⟨T, hTX, hcard hTX hT, fun x hx => ?_⟩
  by_contra! hxT
  by_cases hxmem : x ∈ T
  · -- the ball of radius `s / 2` about `x` is nonempty, so `s` is nonnegative
    have h0 := hxT x hxmem
    rw [dist_self] at h0
    have h1 := h x hx
    rw [closedBall_eq_empty.2 (by linarith), measureReal_empty] at h1
    exact hq.not_ge h1
  · have hmem : (insert x T).card ∈ N := by
      refine ⟨insert x T, ?_, ?_, rfl⟩
      · rw [Finset.coe_insert]
        exact insert_subset hx hTX
      · rw [Finset.coe_insert]
        refine hT.insert fun y hy _ => ⟨hxT y hy, ?_⟩
        rw [dist_comm]
        exact hxT y hy
    have := le_csSup hbdd hmem
    rw [← hTc, Finset.card_insert_of_notMem hxmem] at this
    omega

/-- **An exponential bound.** Let the closed balls of radii `ε / 4` and `ε / 2` about the points of
`X` have measure at least `q > 0` and at least `p`. Then the probability that some point of `X` has
distance larger than `ε` from all of `n` independent points with law `μ` is at most
`(1 / q) exp (- p n)`. -/
theorem measureReal_exists_forall_lt_dist_le_exp [Fintype ι] [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hq : 0 < q)
    (hqX : ∀ x ∈ X, q ≤ μ.real (closedBall x (ε / 4)))
    (hpX : ∀ x ∈ X, p ≤ μ.real (closedBall x (ε / 2))) :
    P.real {ω | ∃ x ∈ X, ∀ i, ε < dist x (Y i ω)} ≤ q⁻¹ * Real.exp (-(p * Fintype.card ι)) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simpa using by positivity
  have hp1 : p ≤ 1 := (hpX x₀ hx₀).trans measureReal_le_one
  obtain ⟨T, hTX, hTc, hT⟩ := exists_finset_card_le_inv (s := ε / 2) hq fun x hx => by
    rw [div_div]
    norm_num
    exact hqX x hx
  have h := measureReal_exists_forall_lt_dist_le hY hlaw hT fun t ht => hpX t (hTX ht)
  rw [add_halves] at h
  refine h.trans (mul_le_mul hTc ?_ (pow_nonneg (sub_nonneg.2 hp1) _) (inv_nonneg.2 hq.le))
  calc (1 - p) ^ Fintype.card ι ≤ Real.exp (-p) ^ Fintype.card ι :=
        pow_le_pow_left₀ (sub_nonneg.2 hp1) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-(p * Fintype.card ι)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **The number of random points.** Let the closed balls of radii `ε / 4` and `ε / 2` about the
points of `X` have measure at least `q > 0` and at least `p > 0`. Let `Y i` be `n` independent
points with law `μ`, where `n ≥ (log (1 / q) + log (1 / δ)) / p`. Then with probability at least `1
- δ` every point of `X` has distance at most `ε` from some `Y i`. -/
theorem one_sub_le_measureReal_forall_exists_dist_le [Fintype ι] [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hq : 0 < q)
    (hp : 0 < p) (hδ : 0 < δ) (hqX : ∀ x ∈ X, q ≤ μ.real (closedBall x (ε / 4)))
    (hpX : ∀ x ∈ X, p ≤ μ.real (closedBall x (ε / 2)))
    (hn : (Real.log q⁻¹ + Real.log δ⁻¹) / p ≤ Fintype.card ι) :
    1 - δ ≤ P.real {ω | ∀ x ∈ X, ∃ i, dist x (Y i ω) ≤ ε} := by
  have h := measureReal_exists_forall_lt_dist_le_exp hY hlaw hq hqX hpX
  have h1 : Real.exp (-(p * Fintype.card ι)) ≤ q * δ := by
    rw [← Real.exp_log (mul_pos hq hδ), Real.exp_le_exp, Real.log_mul hq.ne' hδ.ne']
    rw [div_le_iff₀ hp, Real.log_inv, Real.log_inv] at hn
    linarith
  have h2 : q⁻¹ * Real.exp (-(p * Fintype.card ι)) ≤ δ :=
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hq.le)).trans_eq (inv_mul_cancel_left₀ hq.ne' δ)
  have h3 : {ω | ∃ x ∈ X, ∀ i, ε < dist x (Y i ω)} =
      {ω | ∀ x ∈ X, ∃ i, dist x (Y i ω) ≤ ε}ᶜ := by
    ext ω
    simp
  have h4 := measureReal_union_le (μ := P) {ω | ∀ x ∈ X, ∃ i, dist x (Y i ω) ≤ ε}
    {ω | ∀ x ∈ X, ∃ i, dist x (Y i ω) ≤ ε}ᶜ
  rw [union_compl_self, probReal_univ, ← h3] at h4
  linarith

/-- **Samples become dense almost surely.** Let `Y i`, for `i : ℕ`, be independent points with law
`μ`. If for every `ρ > 0` there is a positive lower bound for the measure of the closed balls of
radius `ρ` about the points of `X`, then for every `ε > 0` almost surely for all large `n` every
point of `X` has distance at most `ε` from one of the first `n` points. -/
theorem ae_eventually_forall_exists_dist_le [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {Y : ℕ → Ω → M} (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (hX : ∀ ρ > 0, ∃ q > 0, ∀ x ∈ X, q ≤ μ.real (closedBall x ρ)) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ x ∈ X, ∃ i < n, dist x (Y i ω) ≤ ε := by
  obtain ⟨q, hq, hqX⟩ := hX (ε / 4) (by positivity)
  obtain ⟨p, hp, hpX⟩ := hX (ε / 2) (by positivity)
  have h (n : ℕ) : P.real {ω | ∃ x ∈ X, ∀ i : Fin n, ε < dist x (Y i ω)} ≤
      q⁻¹ * Real.exp (-(p * n)) := by
    simpa using measureReal_exists_forall_lt_dist_le_exp (Y := fun i : Fin n => Y i)
      (hY.precomp Fin.val_injective) (fun i => hlaw i) hq hqX hpX
  have hlim : Tendsto (fun n : ℕ => q⁻¹ * Real.exp (-(p * n))) atTop (𝓝 0) := by
    rw [← mul_zero q⁻¹]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
    exact tendsto_natCast_atTop_atTop.const_mul_atTop hp
  have h0 : P.real {ω | ∀ n : ℕ, ∃ x ∈ X, ∀ i : Fin n, ε < dist x (Y i ω)} = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun n =>
      (measureReal_mono (ofPred_subset_ofPred.2 fun _ hω => hω n)
        (measure_ne_top _ _)).trans (h n)) measureReal_nonneg
  rw [measureReal_eq_zero_iff] at h0
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro ω hω n
  by_contra! hn
  refine hω (eventually_atTop.2 ⟨n, fun m hm x hx => ?_⟩)
  obtain ⟨i, hi⟩ := hn x hx
  exact ⟨i, i.2.trans_le hm, hi⟩

end Dense

/-! ### Homotopy types from random samples -/

section Reach

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
  {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
  {Y : ι → Ω → EuclideanSpace ℝ (Fin d)} {X : Set (EuclideanSpace ℝ (Fin d))}
  {p q r τ ε η δ : ℝ}

/-- If a property of the sample holds for all samples that are `ε`-dense in `X` and whose points
satisfy a condition that holds for almost every point, then it has probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_of_forall (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P)
    (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ) (hqX : ∀ x ∈ X, q ≤ μ.real (closedBall x (ε / 4)))
    (hpX : ∀ x ∈ X, p ≤ μ.real (closedBall x (ε / 2)))
    (hn : (Real.log q⁻¹ + Real.log δ⁻¹) / p ≤ Fintype.card ι)
    {A : EuclideanSpace ℝ (Fin d) → Prop} (hA : ∀ᵐ x ∂μ, A x)
    {B : Set (EuclideanSpace ℝ (Fin d)) → Prop}
    (hB : ∀ S, (∀ s ∈ S, A s) → (∀ x ∈ X, ∃ s ∈ S, dist x s ≤ ε) → B S) :
    1 - δ ≤ P.real {ω | B (range fun i => Y i ω)} := by
  refine (one_sub_le_measureReal_forall_exists_dist_le hY hlaw hq hp hδ hqX hpX hn).trans ?_
  have h : ∀ᵐ ω ∂P, ∀ i, A (Y i ω) := ae_all_iff.2 fun i =>
    ae_of_ae_map (hlaw i).aemeasurable (by rwa [(hlaw i).map_eq])
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h] with ω hω hdense
  exact hB _ (forall_mem_range.2 hω) fun x hx => (hdense x hx).elim fun i hi => ⟨_, ⟨i, rfl⟩, hi⟩

/-- **The theorem of Niyogi, Smale and Weinberger on random samples, for sets of positive reach.**
Let `X ⊆ ℝᵈ` be a set of reach at least `τ`, and `μ` a probability measure with `μ(X) = 1`. Let
`0 < r ≤ 4 τ / 5`, and suppose that the closed balls of radii `r / 8` and `r / 4` about the points
of `X` have measure at least `q > 0` and at least `p > 0`. Let `Y i` be `n` independent points with
law `μ`, where

`n ≥ (log (1 / q) + log (1 / δ)) / p`.

Then with probability at least `1 - δ` the union of the open balls of radius `r` about the points
`Y i` deformation retracts to `X`; in particular it has the homology of `X`.

P. Niyogi, S. Smale and S. Weinberger, *Finding the homology of submanifolds with high confidence
from random samples* (2008), prove this for the uniform measure on a compact submanifold and
`r < √(3 / 5) τ`, with lower bounds for the volume of balls in the submanifold. -/
theorem one_sub_le_measureReal_deformsOnto (h : HasReachAtLeast X τ) (hr : 0 < r)
    (hrτ : r ≤ 4 / 5 * τ) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hY : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ)
    (hqX : ∀ x ∈ X, q ≤ μ.real (closedBall x (r / 8)))
    (hpX : ∀ x ∈ X, p ≤ μ.real (closedBall x (r / 4)))
    (hn : (Real.log q⁻¹ + Real.log δ⁻¹) / p ≤ Fintype.card ι) :
    1 - δ ≤ P.real {ω | DeformsOnto (thickening r (range fun i => Y i ω)) X} :=
  one_sub_le_measureReal_of_forall (ε := r / 2) hY hlaw hq hp hδ
    (by rwa [show r / 2 / 4 = r / 8 by ring]) (by rwa [show r / 2 / 2 = r / 4 by ring]) hn hμ
    (B := fun S => DeformsOnto (thickening r S) X) fun _ hSX hX =>
      deformsOnto_thickening_of_subset_of_le_four_fifths h hr hrτ hSX hX

/-- **Random samples with noise.** Let `X ⊆ ℝᵈ` be a set of reach at least `τ > 0`, and `μ` a
probability measure such that almost every point has distance at most `η` from a point of `X`. Let
`ε + √2 η ≤ (√2 - 1) τ`, and suppose that the closed balls of radii `ε / 4` and `ε / 2` about the
points of `X` have measure at least `q > 0` and at least `p > 0`. Then for `n` independent points
with law `μ`, where `n ≥ (log (1 / q) + log (1 / δ)) / p`, the union of the open balls of radius
`(τ - η) / √2` about the points deformation retracts to `X` with probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_deformsOnto_of_noise (h : HasReachAtLeast X τ) (hτ : 0 < τ)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hc : ε + √2 * η ≤ (√2 - 1) * τ)
    (hμ : ∀ᵐ y ∂μ, ∃ x ∈ X, dist y x ≤ η) (hY : iIndepFun Y P)
    (hlaw : ∀ i, HasLaw (Y i) μ P) (hq : 0 < q) (hp : 0 < p) (hδ : 0 < δ)
    (hqX : ∀ x ∈ X, q ≤ μ.real (closedBall x (ε / 4)))
    (hpX : ∀ x ∈ X, p ≤ μ.real (closedBall x (ε / 2)))
    (hn : (Real.log q⁻¹ + Real.log δ⁻¹) / p ≤ Fintype.card ι) :
    1 - δ ≤ P.real {ω | DeformsOnto (thickening ((τ - η) / √2) (range fun i => Y i ω)) X} :=
  one_sub_le_measureReal_of_forall hY hlaw hq hp hδ hqX hpX hn hμ
    (B := fun S => DeformsOnto (thickening ((τ - η) / √2) S) X) fun _ hS hX =>
      deformsOnto_thickening_sample_of_le h hτ hε hη hX hS hc

/-- **Random samples of submanifolds.** Let `f : M → ℝᵈ` be a `Cⁿ` embedding, `n ≥ 1`, of a manifold
without boundary whose image `X` has reach at least `τ > 0`, and `μ` a probability measure with
`μ(X) = 1`. Let `ε ≤ (2 - √2) τ`, and suppose that the closed balls of radii `ε / 4` and `ε / 2`
about the points of `X` have measure at least `q > 0` and at least `p > 0`. Then for `k` independent
points with law `μ`, where `k ≥ (log (1 / q) + log (1 / δ)) / p`, the union of the open balls of
radius `√(4 √2 - 5) τ` about the points deformation retracts to `X` with probability at least `1 -
δ`. -/
theorem one_sub_le_measureReal_deformsOnto_range {E' H M : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    [TopologicalSpace M] [ChartedSpace H M] [I.Boundaryless]
    {f : M → EuclideanSpace ℝ (Fin d)} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) n f)
    (h : HasReachAtLeast (range f) τ) (hτ : 0 < τ) (hε : 0 ≤ ε) (hc : ε ≤ (2 - √2) * τ)
    (hμ : ∀ᵐ x ∂μ, x ∈ range f) (hY : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) μ P) (hq : 0 < q)
    (hp : 0 < p) (hδ : 0 < δ) (hqX : ∀ m, q ≤ μ.real (closedBall (f m) (ε / 4)))
    (hpX : ∀ m, p ≤ μ.real (closedBall (f m) (ε / 2)))
    (hk : (Real.log q⁻¹ + Real.log δ⁻¹) / p ≤ Fintype.card ι) :
    1 - δ ≤ P.real {ω |
      DeformsOnto (thickening (√(4 * √2 - 5) * τ) (range fun i => Y i ω)) (range f)} :=
  one_sub_le_measureReal_of_forall hY hlaw hq hp hδ (forall_mem_range.2 hqX)
    (forall_mem_range.2 hpX) hk hμ
    (B := fun S => DeformsOnto (thickening (√(4 * √2 - 5) * τ) S) (range f)) fun _ hS hX =>
      deformsOnto_thickening_range hn hf h hτ hε hS (fun m => hX _ ⟨m, rfl⟩) hc

end Reach

/-! ### Independent points as coordinates of a product -/

/-- The coordinates of the product of `n` copies of a probability measure `μ` are independent random
points with law `μ`. So the theorems of this module can be applied with `P = μⁿ`. -/
theorem iIndepFun_eval_and_hasLaw {M ι : Type*} [MeasurableSpace M] [Fintype ι] (μ : Measure M)
    [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ι) (x : ι → M) => x i) (Measure.pi fun _ => μ) ∧
      ∀ i : ι, HasLaw (fun x : ι → M => x i) μ (Measure.pi fun _ => μ) :=
  ⟨iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id,
    fun i => (measurePreserving_eval (fun _ => μ) i).hasLaw⟩

end TopComb.HomologyInference
