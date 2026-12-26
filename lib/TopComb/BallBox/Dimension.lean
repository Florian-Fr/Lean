module

public import TopComb.BallBox.Comparison
public import TopComb.LengthStructures.FiniteDistance
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Hausdorff dimension of a sub-Riemannian metric of step two

Let `L` be the Carnot–Carathéodory distance on an open subset `Ω` of an `n`-dimensional space `E`.
Suppose that near each point the metric is given by fields of class `C²` whose values and first
brackets span `E`, and that the values of the fields span a subspace of the same dimension `m` at
all points. Then the Hausdorff dimension of `Ω` with this distance is `2 n - m`
(`dimH_image_toSpace_eq`). For a contact distribution in dimension three this is `2 · 3 - 2 = 4`.

The proof combines the ball-box theorem at each point with two facts.

* `exists_forall_measure_flagBox`: the measure of the box of size `r` lies between two positive
  multiples of `r ^ (m + 2 (n - m))`.
* `dimH_eq_of_measure_closedEBall`: if the measure of the balls of small radius `r` about each point
  of a set `s` of positive measure lies between two positive multiples of `r ^ d`, then `s` has the
  Hausdorff dimension `d`. The multiples may depend on the point. So no uniform version of the
  ball-box theorem is needed.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 5.4.11.
-/

@[expose] public section

open Set Filter MeasureTheory Measure TopComb.LengthStructures TopComb.CarnotCaratheodory
open LengthStructure Module
open scoped Topology ENNReal NNReal

namespace TopComb.BallBox

/-! ### Dimension and the measure of balls -/

section Density

private theorem dimH_eq_of_measure_closedBall {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ] {d : ℕ}
    {s : Set X} (h : ∀ x ∈ s, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      .ofReal (c * r ^ d) ≤ μ (Metric.closedBall x r) ∧
        μ (Metric.closedBall x r) ≤ .ofReal (C * r ^ d)) :
    dimH s ≤ d ∧ (μ s ≠ 0 → d ≤ dimH s) := by
  -- The points for which the constants are `1 / (N + 1)` and `N + 1`.
  set A : ℕ → Set X := fun N => {x | x ∈ s ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    .ofReal (1 / ((N : ℝ) + 1) * r ^ d) ≤ μ (Metric.closedBall x r) ∧
      μ (Metric.closedBall x r) ≤ .ofReal (((N : ℝ) + 1) * r ^ d)} with hA
  have hAs : s = ⋃ N, A N := by
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun N x hx => hx.1)
    obtain ⟨c, C, hc, hC, h1⟩ := h x hx
    obtain ⟨N, hN⟩ := exists_nat_gt (max c⁻¹ C)
    refine mem_iUnion.2 ⟨N, hx, ?_⟩
    filter_upwards [h1, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans hr.1, hr.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · gcongr
      rw [one_div, inv_le_comm₀ (by positivity) hc]
      linarith [le_max_left c⁻¹ C]
    · gcongr
      linarith [le_max_right c⁻¹ C]
  have hpow (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K) : ENNReal.ofReal (K / 2 ^ d) *
      ENNReal.ofReal (2 * r) ^ (d : ℝ) = .ofReal (K * r ^ d) := by
    rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_pow]
    congr 1
    field_simp
  constructor
  · let U := μ.finiteSpanningSetsInOpen'
    have hcov : s ⊆ ⋃ N, ⋃ n, A N ∩ U.set n := by
      intro x hx
      rw [hAs] at hx
      obtain ⟨N, hN⟩ := mem_iUnion.1 hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 (U.spanning.ge (mem_univ x))
      exact mem_iUnion₂.2 ⟨N, n, hN, hn⟩
    refine (dimH_mono hcov).trans ?_
    simp only [dimH_iUnion]
    refine iSup₂_le fun N n => ?_
    have h1 := mul_hausdorffMeasure_le_measure_of_isOpen μ (d := (d : ℝ)) (by positivity)
      (c := .ofReal (1 / ((N : ℝ) + 1) / 2 ^ d)) (A := A N ∩ U.set n) (U.set_mem n)
      inter_subset_right fun x hx => by
        refine Eventually.frequently ?_
        filter_upwards [hx.1.2, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
        rw [hpow r _ hr0 (by positivity)]
        exact hr.1
    have h2 : μH[((d : ℝ≥0) : ℝ)] (A N ∩ U.set n) ≠ ∞ := fun htop => by
      rw [NNReal.coe_natCast] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at h1
      exact (h1.trans_lt (U.finite n)).ne rfl
    simpa using dimH_le_of_hausdorffMeasure_ne_top h2
  · intro hs
    obtain ⟨N, hN⟩ : ∃ N, μ (A N) ≠ 0 := by
      by_contra! h0
      exact hs (hAs ▸ measure_iUnion_null h0)
    have h1 := measure_le_mul_hausdorffMeasure μ (d := (d : ℝ))
      (c := .ofReal (((N : ℝ) + 1) / 2 ^ d)) (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top (A := A N) fun x hx => by
        filter_upwards [hx.2, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
        rw [hpow r _ hr0 (by positivity)]
        exact hr.2
    have h2 : μH[((d : ℝ≥0) : ℝ)] (A N) ≠ 0 := fun h0 => by
      rw [NNReal.coe_natCast] at h0
      rw [h0, mul_zero] at h1
      exact hN (le_zero_iff.1 h1)
    have h3 := le_dimH_of_hausdorffMeasure_ne_zero h2
    rw [ENNReal.coe_natCast] at h3
    exact h3.trans (dimH_mono (hAs ▸ subset_iUnion A N))

/-- **The Hausdorff dimension from the measure of small balls.** Let `μ` be a locally finite measure
on an extended metric space with a countable base. If for each point `x` of `s` the measure of the
balls of small radius `r` about `x` lies between two positive multiples of `r ^ d`, then the
dimension of `s` is at most `d`, and it is `d` if `μ s ≠ 0`. The multiples may depend on `x`. -/
theorem dimH_eq_of_measure_closedEBall {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsLocallyFiniteMeasure μ] {d : ℕ}
    {s : Set X} (h : ∀ x ∈ s, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      .ofReal (c * r ^ d) ≤ μ (Metric.closedEBall x (.ofReal r)) ∧
        μ (Metric.closedEBall x (.ofReal r)) ≤ .ofReal (C * r ^ d)) :
    dimH s ≤ d ∧ (μ s ≠ 0 → dimH s = d) := by
  -- The components of finiteness are open metric spaces.
  have key (x₀ : X) : dimH (s ∩ finiteComponent x₀) ≤ d ∧
      (μ (s ∩ finiteComponent x₀) ≠ 0 → d ≤ dimH (s ∩ finiteComponent x₀)) := by
    have ho : IsOpen (finiteComponent x₀) := (isClopen_finiteComponent x₀).isOpen
    have he : MeasurableEmbedding ((↑) : finiteComponent x₀ → X) :=
      .subtype_coe ho.measurableSet
    have hiso : Isometry ((↑) : finiteComponent x₀ → X) := fun p q => rfl
    let ν : Measure (finiteComponent x₀) := μ.comap (↑)
    have : IsLocallyFiniteMeasure ν := ⟨fun x => by
      obtain ⟨U, hU, hUμ⟩ := μ.finiteAt_nhds (x : X)
      refine ⟨(↑) ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU, ?_⟩
      rw [he.comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt hUμ⟩
    have himg : ((↑) : finiteComponent x₀ → X) '' ((↑) ⁻¹' s) = s ∩ finiteComponent x₀ := by
      rw [Subtype.image_preimage_coe, inter_comm]
    have hball (x : finiteComponent x₀) {r : ℝ} (hr : 0 < r) :
        ν (Metric.closedBall x r) = μ (Metric.closedEBall (x : X) (.ofReal r)) := by
      rw [he.comap_apply]
      congr 1
      ext y
      simp only [mem_image, Metric.mem_closedBall, Metric.mem_closedEBall]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← edist_finiteComponent, edist_dist]
        exact ENNReal.ofReal_le_ofReal hy
      · intro hy
        have hy' : y ∈ finiteComponent x₀ := by
          rw [finiteComponent_eq (mem_finiteComponent.1 x.2), mem_finiteComponent, edist_comm]
          exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
        refine ⟨⟨y, hy'⟩, ?_, rfl⟩
        rwa [← ENNReal.ofReal_le_ofReal_iff hr.le, ← edist_dist]
    have h1 := dimH_eq_of_measure_closedBall ν (d := d) (s := (↑) ⁻¹' s) fun x hx => by
      obtain ⟨c, C, hc, hC, h2⟩ := h x hx
      refine ⟨c, C, hc, hC, ?_⟩
      filter_upwards [h2, self_mem_nhdsWithin] with r hr hr0
      rwa [hball x hr0]
    rwa [he.comap_apply, himg, ← hiso.dimH_image, himg] at h1
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds fun x : X =>
    (isClopen_finiteComponent x).isOpen.mem_nhds (self_mem_finiteComponent x)
  have hs : s = ⋃ x ∈ T, s ∩ finiteComponent x := by
    rw [← inter_iUnion₂, hcov, inter_univ]
  have hle : dimH s ≤ d := by
    rw [hs, dimH_bUnion hT]
    exact iSup₂_le fun x _ => (key x).1
  refine ⟨hle, fun h0 => hle.antisymm ?_⟩
  obtain ⟨x, -, hx⟩ : ∃ x ∈ T, μ (s ∩ finiteComponent x) ≠ 0 := by
    by_contra! h1
    exact h0 (hs ▸ (measure_biUnion_null_iff hT).2 h1)
  exact ((key x).2 hx).trans (dimH_mono inter_subset_left)

end Density

/-! ### The measure of a box -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The measure of a box.** In a space of dimension `n` with a Haar measure, the measure of the
box of size `r ≤ 1` for a subspace of dimension `m` lies between two positive multiples of
`r ^ (m + 2 (n - m))`. -/
theorem exists_forall_measure_flagBox [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (H : Submodule ℝ E) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a : E) (r : ℝ),
      0 < r → r ≤ 1 →
        .ofReal (c * r ^ (finrank ℝ H + 2 * (finrank ℝ E - finrank ℝ H))) ≤ μ (flagBox H a r) ∧
        μ (flagBox H a r) ≤ .ofReal (C * r ^ (finrank ℝ H + 2 * (finrank ℝ E - finrank ℝ H))) := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨K, hK⟩ := H.exists_isCompl
  let e := Submodule.prodEquivOfIsCompl H K hK
  -- The projections to `H` and `K`, with values in `E`.
  let p : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (H.subtype ∘ₗ LinearMap.fst ℝ H K ∘ₗ (e.symm : E →ₗ[ℝ] H × K))
  let q : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    (K.subtype ∘ₗ LinearMap.snd ℝ H K ∘ₗ (e.symm : E →ₗ[ℝ] H × K))
  have hpq (v : E) : p v + q v = v := e.apply_symm_apply v
  have hpH (v : E) : p v ∈ H := (e.symm v).1.2
  have hqH (v : E) (hv : v ∈ H) : q v = 0 := by
    change ((e.symm v).2 : E) = 0
    rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H K hK).2 hv]
    rfl
  -- The dilations.
  let δ : ℝ → E →ₗ[ℝ] E := fun r => (r • p + r ^ 2 • q : E →L[ℝ] E)
  have hδ (r : ℝ) (v : E) : δ r v = r • p v + r ^ 2 • q v := rfl
  have hpp (v : E) : p (p v) = p v := by
    have h1 := hpq (p v)
    rwa [hqH _ (hpH v), add_zero] at h1
  have hqp (v : E) : q (p v) = 0 := hqH _ (hpH v)
  have hpq' (v : E) : p (q v) = 0 := by
    have h1 := congrArg p (hpq v)
    rwa [map_add, hpp, add_eq_left] at h1
  have hqq (v : E) : q (q v) = q v := by
    have h1 := congrArg q (hpq v)
    rwa [map_add, hqp, zero_add] at h1
  have hdet (r : ℝ) : LinearMap.det (δ r) =
      r ^ (finrank ℝ H + 2 * (finrank ℝ E - finrank ℝ H)) := by
    have h1 : δ r = (e : H × K →ₗ[ℝ] E) ∘ₗ
        ((r • LinearMap.id).prodMap (r ^ 2 • LinearMap.id)) ∘ₗ (e.symm : E →ₗ[ℝ] H × K) := by
      ext v
      rfl
    have h2 : finrank ℝ K = finrank ℝ E - finrank ℝ H := by
      have := Submodule.finrank_add_eq_of_isCompl hK
      omega
    rw [h1, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
      LinearMap.det_id, LinearMap.det_id, mul_one, mul_one, h2, ← pow_mul, ← pow_add]
  set A := max 1 (max ‖p‖ ‖q‖)
  have hA : 0 < A := lt_max_of_lt_left one_pos
  have hp (v : E) : ‖p v‖ ≤ A * ‖v‖ := (p.le_opNorm v).trans (by
    gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  have hq (v : E) : ‖q v‖ ≤ A * ‖v‖ := (q.le_opNorm v).trans (by
    gcongr; exact (le_max_right _ _).trans (le_max_right _ _))
  have htrans (a : E) (r : ℝ) : μ (flagBox H a r) = μ (flagBox H 0 r) := by
    have h1 : flagBox H a r = (fun x => x + -a) ⁻¹' flagBox H 0 r := by
      ext x
      simp [mem_flagBox, sub_eq_add_neg]
    rw [h1, measure_preimage_add_right]
  have hlow (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      δ r '' Metric.closedBall 0 (2 * A)⁻¹ ⊆ flagBox H 0 r := by
    rintro _ ⟨v, hv, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    have h1 : A * ‖v‖ ≤ 1 / 2 := by
      calc A * ‖v‖ ≤ A * (2 * A)⁻¹ := by gcongr
        _ = 1 / 2 := by field_simp
    have h2 : r ^ 2 ≤ r := by nlinarith
    have h3 : ‖r ^ 2 • q v‖ ≤ r ^ 2 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [hq v, sq_nonneg r]
    rw [mem_flagBox, sub_zero, hδ]
    constructor
    · refine (norm_add_le _ _).trans ?_
      have h4 : ‖r • p v‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hr.le]
        nlinarith [hp v]
      linarith
    · refine (Metric.infDist_le_dist_of_mem (H.smul_mem r (hpH v))).trans ?_
      rw [dist_eq_norm, add_sub_cancel_left]
      nlinarith [sq_nonneg r]
  have hup (r : ℝ) (hr : 0 < r) : flagBox H 0 r ⊆ δ r '' Metric.closedBall 0 (2 * A) := by
    rintro x ⟨h1, h2⟩
    rw [sub_zero] at h1 h2
    refine ⟨r⁻¹ • p x + (r ^ 2)⁻¹ • q x, ?_, ?_⟩
    · obtain ⟨h, hh, h3⟩ := H.isClosed_of_finiteDimensional.exists_infDist_eq_dist
        ⟨0, H.zero_mem⟩ x
      have h4 : ‖q x‖ ≤ A * r ^ 2 := by
        have h5 := hq (x - h)
        rw [map_sub, hqH h hh, sub_zero, ← dist_eq_norm, ← h3] at h5
        exact h5.trans (by gcongr)
      have h6 : ‖p x‖ ≤ A * r := (hp x).trans (by gcongr)
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_inv, norm_inv, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (by positivity), two_mul]
      refine add_le_add ?_ ?_
      · rwa [inv_mul_le_iff₀ hr, mul_comm]
      · rwa [inv_mul_le_iff₀ (by positivity), mul_comm]
    · rw [hδ]
      simp only [map_add, map_smul, hpp, hqq, hqp, hpq', smul_zero, add_zero, zero_add, smul_smul]
      rw [mul_inv_cancel₀ hr.ne', mul_inv_cancel₀ (by positivity), one_smul, one_smul, hpq]
  have hvol (R : ℝ) (hR : 0 < R) : 0 < μ (Metric.closedBall 0 R) ∧
      μ (Metric.closedBall 0 R) ≠ ∞ :=
    ⟨Metric.measure_closedBall_pos μ _ hR, measure_closedBall_lt_top.ne⟩
  have h1 := hvol (2 * A)⁻¹ (by positivity)
  have h2 := hvol (2 * A) (by positivity)
  refine ⟨(μ (Metric.closedBall 0 (2 * A)⁻¹)).toReal, (μ (Metric.closedBall 0 (2 * A))).toReal,
    ENNReal.toReal_pos h1.1.ne' h1.2, ENNReal.toReal_pos h2.1.ne' h2.2, fun a r hr hr1 => ?_⟩
  rw [htrans, mul_comm, mul_comm (μ (Metric.closedBall 0 (2 * A))).toReal,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal h1.2, ENNReal.ofReal_toReal h2.2]
  have h3 (S : Set E) : μ (δ r '' S) =
      .ofReal (r ^ (finrank ℝ H + 2 * (finrank ℝ E - finrank ℝ H))) * μ S := by
    rw [addHaar_image_linearMap, hdet, abs_of_pos (by positivity)]
  exact ⟨h3 _ ▸ measure_mono (hlow r hr hr1), h3 _ ▸ measure_mono (hup r hr)⟩

/-! ### The dimension of the space -/

variable {F : E → E → ℝ≥0∞} {hF : ∀ x (k : ℝ) v, F x (k • v) = ‖k‖ₑ * F x v} {Ω : Set E}

/-- The length `F(x, v)` is given near the point `a` by fields of step two with values of rank `m`:
there are finitely many fields of class `C²` near `a` whose values and first brackets span the space
at `a`, whose values at `a` span a space of dimension `m`, and `F` is comparable with their control
norm. -/
def IsStepTwoCostAt (F : E → E → ℝ≥0∞) (m : ℕ) (a : E) : Prop :=
  ∃ (k : ℕ) (V : Fin k → E → E), (∀ i, ContDiffAt ℝ 2 (V i) a) ∧ IsStepTwoAt V a ∧
    finrank ℝ (Submodule.span ℝ (range fun i => V i a)) = m ∧ IsComparableCost V a F

omit [FiniteDimensional ℝ E] in
/-- The length structure is compatible with the topology if `F` is given near each point by fields
of step two. -/
theorem isCompatible_of_isStepTwoCostAt {m : ℕ} (h : ∀ a ∈ Ω, IsStepTwoCostAt F m a) :
    (finslerOn F hF Ω).IsCompatible := by
  refine isCompatible_finslerOn fun a ha => ?_
  obtain ⟨k, V, hV, -, -, hcost⟩ := h a ha
  obtain ⟨K, hK, h1⟩ := hcost.controlNorm_le
  obtain ⟨M, hM, h2⟩ := exists_enorm_le_mul_controlNorm fun i => (hV i).continuousAt
  refine ⟨(ENNReal.ofReal (M * K))⁻¹, by simp, ?_⟩
  filter_upwards [h1, h2] with x h3 h4 v
  rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    ENNReal.ofReal_mul hM.le, mul_assoc]
  exact (h4 v).trans (by gcongr; exact h3 v)

/-- The distance is continuous if `F` is given near each point by fields of step two. -/
theorem continuous_toSpace_of_isStepTwoCostAt {m : ℕ} (hΩ : IsOpen Ω)
    (h : ∀ a ∈ Ω, IsStepTwoCostAt F m a) : Continuous (finslerOn F hF Ω).toSpace := by
  refine continuous_toSpace_iff.2 fun a ε hε => ?_
  obtain ⟨k, V, hV, h2, -, hcost⟩ := h a a.2
  obtain ⟨C, -, N, hN, h3⟩ := exists_pathEDist_le_sqrt (hF := hF) (hΩ.mem_nhds a.2) hV h2 hcost
  have h4 : Tendsto (fun x : Ω => ENNReal.ofReal (C * √‖(x : E) - a‖)) (𝓝 a) (𝓝 0) := by
    have h5 : Continuous fun x : Ω => ENNReal.ofReal (C * √‖(x : E) - a‖) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using h5.tendsto a
  filter_upwards [h4.eventually_lt_const hε,
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN]
    with x h5 h6
  exact (h3 a x (mem_of_mem_nhds hN) h6).trans_lt h5

/-- **The Hausdorff dimension of a sub-Riemannian metric of step two.** Let `Ω` be an open subset of
an `n`-dimensional space, and let the length `F(x, v)` be given near each point of `Ω` by fields of
class `C²` whose values and first brackets span the space, and whose values span a subspace of the
same dimension `m` at all points. Then each nonempty open subset of `Ω` has the Hausdorff
dimension `m + 2 (n - m)` for the distance. Points of `Ω` may have infinite distance. -/
theorem dimH_image_toSpace_eq {m : ℕ} (hΩ : IsOpen Ω) (h : ∀ a ∈ Ω, IsStepTwoCostAt F m a)
    {s : Set Ω} (hs : IsOpen s) (hne : s.Nonempty) :
    @dimH _ (emetricSpace (isCompatible_of_isStepTwoCostAt (hF := hF) h))
      ((finslerOn F hF Ω).toSpace '' s) = (m + 2 * (finrank ℝ E - m) : ℕ) := by
  set L := finslerOn F hF Ω
  have hL : L.IsCompatible := isCompatible_of_isStepTwoCostAt h
  let _ : EMetricSpace L.Space := emetricSpace hL
  let e : Ω ≃ₜ L.Space := homeomorph hL (continuous_toSpace_of_isStepTwoCostAt hΩ h)
  borelize E
  borelize L.Space
  have hemb : Topology.IsOpenEmbedding (fun x : L.Space => (e.symm x : E)) :=
    hΩ.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
  have hme : MeasurableEmbedding (fun x : L.Space => (e.symm x : E)) := hemb.measurableEmbedding
  have : SecondCountableTopology L.Space := hemb.isEmbedding.secondCountableTopology
  let μ : Measure E := addHaar
  let ν : Measure L.Space := μ.comap fun x => (e.symm x : E)
  have : IsLocallyFiniteMeasure ν := ⟨fun x => by
    obtain ⟨U, hU, hUμ⟩ := μ.finiteAt_nhds (e.symm x : E)
    refine ⟨_, hemb.continuous.continuousAt.preimage_mem_nhds hU, ?_⟩
    rw [hme.comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt hUμ⟩
  refine (dimH_eq_of_measure_closedEBall ν (s := L.toSpace '' s) ?_).2 ?_
  · rintro _ ⟨a, -, rfl⟩
    obtain ⟨k, V, hV, h2, hm, hcost⟩ := h a a.2
    obtain ⟨c, C, hc, hcC, h3⟩ := exists_flagBox_subset (hF := hF) (hΩ.mem_nhds a.2) hV h2 hcost
    set H := Submodule.span ℝ (range fun i => V i a)
    have hC : 0 < C := hc.trans hcC
    obtain ⟨c', C', hc', hC', h4⟩ := exists_forall_measure_flagBox μ H
    rw [hm] at h4
    set Q := m + 2 * (finrank ℝ E - m)
    refine ⟨c' * c ^ Q, C' * C ^ Q, by positivity, by positivity, ?_⟩
    filter_upwards [h3, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < C⁻¹ by positivity))] with r h5 (hr : 0 < r) (hrC : r < C⁻¹)
    have hr1 : C * r ≤ 1 := by
      calc C * r ≤ C * C⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ hC.ne'
    have h6 : (fun x : L.Space => (e.symm x : E)) '' Metric.closedEBall (L.toSpace a) (.ofReal r) =
        ((↑) : Ω → E) ''
          {x | L.pathEDist ⟨a, mem_of_mem_nhds (hΩ.mem_nhds a.2)⟩ x ≤ .ofReal r} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e.symm x, ?_, rfl⟩
        rw [Metric.mem_closedEBall, edist_comm] at hx
        exact hx
      · rintro ⟨x, hx, rfl⟩
        refine ⟨L.toSpace x, ?_, rfl⟩
        rw [Metric.mem_closedEBall, edist_comm]
        exact hx
    rw [hme.comap_apply, h6]
    constructor
    · rw [mul_assoc, ← mul_pow]
      refine (h4 a (c * r) (by positivity) (by nlinarith)).1.trans (measure_mono (h5.1.trans ?_))
      refine image_mono fun x hx => ?_
      rw [mem_ofPred_eq] at hx ⊢
      exact hx.le
    · rw [mul_assoc, ← mul_pow]
      exact (measure_mono h5.2).trans (h4 a (C * r) (by positivity) hr1).2
  · rw [hme.comap_apply]
    have h7 : IsOpen ((fun x : L.Space => (e.symm x : E)) '' (L.toSpace '' s)) :=
      hemb.isOpenMap _ (e.isOpenMap s hs)
    exact (h7.measure_pos μ ((hne.image _).image _)).ne'

/-- **The Hausdorff dimension** of the Carnot–Carathéodory distance of fields `V i` of class `C²` on
an open set `Ω`. If the values and the first brackets of the fields span the `n`-dimensional space
at each point, and the values span a space of the same dimension `m` at all points, then the
dimension is `m + 2 (n - m)`. -/
theorem dimH_controlStructure {k m : ℕ} {V : Fin k → E → E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hV : ∀ i, ContDiffOn ℝ 2 (V i) Ω) (h2 : ∀ a ∈ Ω, IsStepTwoAt V a)
    (hm : ∀ a ∈ Ω, finrank ℝ (Submodule.span ℝ (range fun i => V i a)) = m) :
    @dimH _ (emetricSpace (isCompatible_controlStructure hΩ fun i => (hV i).continuousOn))
      (univ : Set (controlStructure V Ω).Space) = (m + 2 * (finrank ℝ E - m) : ℕ) := by
  have := hne.to_subtype
  have h1 := dimH_image_toSpace_eq (hF := controlNorm_smul V) (m := m) hΩ
    (fun a ha => ⟨k, V, fun i => (hV i).contDiffAt (hΩ.mem_nhds ha), h2 a ha, hm a ha,
      isComparableCost_controlNorm⟩) isOpen_univ univ_nonempty
  rwa [image_univ_of_surjective (Equiv.surjective _)] at h1

omit [FiniteDimensional ℝ E] in
/-- A distribution that is spanned near the point `a` by `m` fields of step two that are linearly
independent at `a` has a length of step two and rank `m` at `a`. -/
theorem isStepTwoCostAt_horizontalNorm {m : ℕ} {D : E → Submodule ℝ E} {a : E}
    (h : ∃ V : Fin m → E → E, (∀ i, ContDiffAt ℝ 2 (V i) a) ∧
      LinearIndependent ℝ (fun i => V i a) ∧
      (∀ᶠ x in 𝓝 a, D x = Submodule.span ℝ (range fun i => V i x)) ∧ IsStepTwoAt V a) :
    IsStepTwoCostAt (horizontalNorm D) m a := by
  obtain ⟨V, hV, hli, hD, h2⟩ := h
  exact ⟨m, V, hV, h2, by simpa using finrank_span_eq_card hli,
    isComparableCost_horizontalNorm (fun i => (hV i).continuousAt) hli hD⟩

/-- The Carnot–Carathéodory distances of a distribution on a connected open set are finite if the
distribution is spanned near each point `a` by fields of step two that are linearly independent
at `a`. The number `m` of the fields is the rank of the distribution. -/
theorem horizontalDistance_ne_top_of_isStepTwoAt {m : ℕ} {D : E → Submodule ℝ E}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (h : ∀ a ∈ Ω, ∃ V : Fin m → E → E, (∀ i, ContDiffAt ℝ 2 (V i) a) ∧
      LinearIndependent ℝ (fun i => V i a) ∧
      (∀ᶠ x in 𝓝 a, D x = Submodule.span ℝ (range fun i => V i x)) ∧ IsStepTwoAt V a) (x y : Ω) :
    horizontalDistance D Ω x y ≠ ∞ :=
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  pathEDist_ne_top_of_continuous_toSpace (continuous_toSpace_of_isStepTwoCostAt hΩ fun a ha =>
    isStepTwoCostAt_horizontalNorm (h a ha)) x y

/-- **The Hausdorff dimension** of the Carnot–Carathéodory distance of a distribution `D` of rank
`m` on an open set `Ω` (compare D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Exercise 5.4.11). Near each point `a` of `Ω` let the distribution be spanned by `m` fields of
class `C²` that are linearly independent at `a`, and let the values of these fields and of their
first brackets at `a` span the `n`-dimensional space. Then the dimension is `m + 2 (n - m)`. -/
theorem dimH_horizontalStructure {m : ℕ} {D : E → Submodule ℝ E} (hΩ : IsOpen Ω)
    (hne : Ω.Nonempty) (h : ∀ a ∈ Ω, ∃ V : Fin m → E → E, (∀ i, ContDiffAt ℝ 2 (V i) a) ∧
      LinearIndependent ℝ (fun i => V i a) ∧
      (∀ᶠ x in 𝓝 a, D x = Submodule.span ℝ (range fun i => V i x)) ∧ IsStepTwoAt V a) :
    @dimH _ (emetricSpace isCompatible_horizontalStructure)
      (univ : Set (horizontalStructure D Ω).Space) = (m + 2 * (finrank ℝ E - m) : ℕ) := by
  have := hne.to_subtype
  have h1 := dimH_image_toSpace_eq (hF := horizontalNorm_smul D) (m := m) hΩ
    (fun a ha => isStepTwoCostAt_horizontalNorm (h a ha)) isOpen_univ univ_nonempty
  rwa [image_univ_of_surjective (Equiv.surjective _)] at h1

end TopComb.BallBox
