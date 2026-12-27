module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TopComb.Convex.HalfspaceDepth
import Mathlib.Tactic

/-!
# Half-spaces near the centre of gravity of a convex body

By Grünbaum's theorem a half-space that contains the centre of gravity of a convex body `K` in `ℝⁿ`
contains at least the part `(n / (n + 1))ⁿ` of the volume. This module bounds the volume of the part
of `K` in a half-space `{t ≤ φ}` whose boundary passes the centre of gravity `c` at a small
distance.

* `TopComb.pow_mul_measureReal_halfspace_le`: let `p` be a point of `K` and `c < t ≤ φ p`. The
  homothety with centre `p` and ratio `(φ p - t) / (φ p - c)` maps the part of `K` in `{c ≤ φ}` into
  the part in `{t ≤ φ}`.
* `TopComb.pow_mul_volume_pi_le_of_centroid`: Grünbaum's theorem in the space `ι → ℝ`.
* `TopComb.pow_mul_volume_pi_le_of_centroid_lt`: the two results together.

## References

* B. Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific J.
  Math. 10 (1960), 1257–1261.
* J. Matoušek, *Lectures on Discrete Geometry*, Section 12.3.
-/

@[expose] public section

open MeasureTheory Module

namespace TopComb

section Homothety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Let `K` be convex of dimension `n`, let `p` be a point of `K`, and let `c < t ≤ φ p`. The part
of `K` in the half-space `{t ≤ φ}` has at least `((φ p - t) / (φ p - c))ⁿ` times the measure of the
part in the half-space `{c ≤ φ}`. -/
theorem pow_mul_measureReal_halfspace_le (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK : Convex ℝ K) (hKf : μ K ≠ ⊤) (φ : E →ₗ[ℝ] ℝ) {p : E} (hp : p ∈ K) {c t : ℝ} (hct : c < t)
    (ht : t ≤ φ p) :
    ((φ p - t) / (φ p - c)) ^ finrank ℝ E * μ.real {x ∈ K | c ≤ φ x} ≤
      μ.real {x ∈ K | t ≤ φ x} := by
  set l := (φ p - t) / (φ p - c) with hl
  have h0 : 0 < φ p - c := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) h0.le
  have hl1 : l ≤ 1 := (div_le_one h0).2 (by linarith)
  have hl2 : l * (φ p - c) = φ p - t := div_mul_cancel₀ _ h0.ne'
  have h1 := Measure.addHaar_image_homothety μ p l {x ∈ K | c ≤ φ x}
  have h2 : μ.real (AffineMap.homothety p l '' {x ∈ K | c ≤ φ x}) =
      l ^ finrank ℝ E * μ.real {x ∈ K | c ≤ φ x} := by
    rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (by positivity), measureReal_def]
  rw [← h2]
  refine measureReal_mono ?_ (ne_top_of_le_ne_top hKf (measure_mono fun x hx => hx.1))
  rintro _ ⟨x, ⟨hx, hcx⟩, rfl⟩
  have h3 : AffineMap.homothety p l x = (1 - l) • p + l • x := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  rw [h3]
  refine ⟨hK hp hx (by linarith) hl0 (by ring), ?_⟩
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hcx hl0]

end Homothety

variable {ι : Type*} [Fintype ι]

/-- **Grünbaum's theorem on the centroid**, for convex bodies in the space `ι → ℝ`: a half-space
with the centre of gravity of `K` on its boundary contains at least the part `(n / (n + 1))ⁿ` of the
volume of `K`, where `n` is the number of coordinates. -/
theorem pow_mul_volume_pi_le_of_centroid {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ((Fintype.card ι : ℝ) / (Fintype.card ι + 1)) ^ Fintype.card ι * volume.real K ≤
      volume.real {x ∈ K | φ (⨍ y in K, y) ≤ φ x} := by
  let L := PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ
  have hL : MeasurePreserving L := PiLp.volume_preserving_ofLp ι
  have hemb : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hvol (A : Set (ι → ℝ)) : volume.real (L ⁻¹' A) = volume.real A := by
    rw [measureReal_def, hL.measure_preimage_emb hemb, measureReal_def]
  have hK' : Convex ℝ (L ⁻¹' K) := hK.linear_preimage L.toLinearEquiv.toLinearMap
  have hKc' : IsCompact (L ⁻¹' K) := L.toHomeomorph.isCompact_preimage.2 hKc
  have hfin : IsFiniteMeasure (volume.restrict (L ⁻¹' K)) := ⟨by simpa using hKc'.measure_lt_top⟩
  have h := mem_depthRegion_iff.1 (centroid_mem_depthRegion hK' hKc')
    (φ.toContinuousLinearMap.comp L.toContinuousLinearMap)
  have hmean : L (⨍ x in L ⁻¹' K, x) = ⨍ y in K, y := by
    rw [setAverage_eq, setAverage_eq, map_smul, hvol,
      ← hL.setIntegral_preimage_emb hemb (fun y => y) K]
    congr 1
    refine (L.toContinuousLinearMap.integral_comp_comm ?_).symm
    exact continuous_id.continuousOn.integrableOn_compact hKc'
  have hset : (volume.restrict (L ⁻¹' K)).real {x | φ (⨍ y in K, y) ≤ φ (L x)} =
      volume.real {x ∈ K | φ (⨍ y in K, y) ≤ φ x} := by
    have hφ : Continuous φ := φ.continuous_of_finiteDimensional
    have hm : MeasurableSet {x | φ (⨍ y in K, y) ≤ φ (L x)} :=
      measurableSet_le measurable_const (hφ.comp L.continuous).measurable
    rw [measureReal_restrict_apply hm, Set.inter_comm, ← hvol]
    rfl
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearEquiv.coe_coe, hmean, hset, measureReal_restrict_apply_univ, hvol,
    finrank_euclideanSpace] at h
  exact h

/-- Let `K` be a convex body in the space `ι → ℝ` of dimension `n` with the centre of gravity `c`,
let `p` be a point of `K`, and let `φ c < t ≤ φ p`. The half-space `{t ≤ φ}` contains at least the
part `((φ p - t) / (φ p - φ c) · n / (n + 1))ⁿ` of the volume of `K`. -/
theorem pow_mul_volume_pi_le_of_centroid_lt {K : Set (ι → ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) {p : ι → ℝ} (hp : p ∈ K) {t : ℝ} (hct : φ (⨍ y in K, y) < t)
    (ht : t ≤ φ p) :
    ((φ p - t) / (φ p - φ (⨍ y in K, y)) * (Fintype.card ι / (Fintype.card ι + 1))) ^
        Fintype.card ι * volume.real K ≤ volume.real {x ∈ K | t ≤ φ x} := by
  have h := pow_mul_measureReal_halfspace_le volume hK hKc.measure_lt_top.ne φ hp hct ht
  rw [finrank_pi] at h
  refine le_trans ?_ h
  rw [mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left (pow_mul_volume_pi_le_of_centroid hK hKc φ) ?_
  exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _

end TopComb
