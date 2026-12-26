module

public import TopComb.MetricVolume.LipschitzImage
public import Mathlib.Topology.UnitInterval
import TopComb.MetricVolume.CubeFaces
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Connected.HausdorffMeasure

/-!
# The Besikovitch inequality

Let `h` be a continuous map of the cube `[0, 1]ⁿ` to a space `X`, and let `dᵢ` be the distance in
`X` between the images of the opposite faces `xᵢ = 0` and `xᵢ = 1`. The **Besikovitch inequality**
bounds the volume of the image of the cube from below by the product of the numbers `dᵢ`:

* `prod_le_riemannianVolume_range`: if `X` is a Riemannian manifold of dimension `n` with a
  continuous metric, possibly with boundary or corners, then `∏ᵢ dᵢ ≤ Vol (h [0, 1]ⁿ)`;
* `prod_le_hausdorffMeasure_range`: if `X` is any metric space, then `∏ᵢ dᵢ ≤ μH[n] (h [0, 1]ⁿ)`,
  for the Hausdorff measure `μH[n]` in Mathlib's normalization, in which the cube has measure one
  for the *supremum* distance.

The map `h` is only assumed to be continuous. The numbers `dᵢ` enter as lower bounds `rᵢ` for the
distances between points of opposite faces, so no infimum has to be formed;
`prod_iInf_edist_le_riemannianVolume_range` states the inequality with the infimum. Distances may be
infinite in `X`, but the image of the cube is connected, so the numbers `rᵢ` are finite.

For the cube itself with a Riemannian metric see `TopComb.MetricVolume.CubeMetric`.

The inequality is Theorem 5.6.9 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*
(2001). The proof there is followed: the cut-off distances from the faces `xᵢ = 0` are the
coordinates of a map to a box, which has Jacobian at most one. That the map covers the box is the
theorem of Poincaré and Miranda (`exists_eq_of_le_on_faces`).
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti Metric
open scoped ENNReal NNReal Manifold Topology unitInterval

namespace TopComb.MetricVolume

variable {n : ℕ}

section Metric

variable {X : Type*} [EMetricSpace X]

/-- The distance from a set, cut off at a finite number, is a nonexpanding function. -/
theorem lipschitzWith_toReal_min_infEDist {r : ℝ≥0∞} (hr : r ≠ ∞) (s : Set X) :
    LipschitzWith 1 fun x ↦ (min r (infEDist x s)).toReal := by
  have hfin : ∀ x, min r (infEDist x s) ≠ ∞ := fun x ↦ ((min_le_left _ _).trans_lt hr.lt_top).ne
  have key : ∀ x y, ENNReal.ofReal ((min r (infEDist x s)).toReal -
      (min r (infEDist y s)).toReal) ≤ edist x y := fun x y ↦ by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin x),
      ENNReal.ofReal_toReal (hfin y), tsub_le_iff_left, min_add]
    exact le_min ((min_le_left _ _).trans le_self_add)
      ((min_le_right _ _).trans infEDist_le_infEDist_add_edist)
  intro x y
  rw [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  rcases abs_choice ((min r (infEDist x s)).toReal - (min r (infEDist y s)).toReal) with h | h
  · rw [h]; exact key x y
  · rw [h, neg_sub, edist_comm]; exact key y x

variable {h : (Fin n → I) → X} {r : Fin n → ℝ≥0∞}

/-- A lower bound for the distances between points of opposite faces of a cube in a metric space is
finite. -/
theorem ne_top_of_forall_le_edist_faces (hh : Continuous h)
    (hr : ∀ i x y, x i = 0 → y i = 1 → r i ≤ edist (h x) (h y)) (i : Fin n) : r i ≠ ∞ :=
  ((hr i (fun _ ↦ 0) (fun _ ↦ 1) rfl rfl).trans_lt
    ((isPreconnected_range hh).edist_ne_top (mem_range_self _) (mem_range_self _)).lt_top).ne

/-- Let the points of opposite faces of a cube in a metric space `X` have distance at least `rᵢ`.
Then there are `n` nonexpanding functions on `X` that map the cube onto the box with sides `rᵢ`. -/
theorem exists_lipschitzWith_one_Icc_subset (hh : Continuous h)
    (hr : ∀ i x y, x i = 0 → y i = 1 → r i ≤ edist (h x) (h y)) :
    ∃ f : X → Fin n → ℝ, (∀ i, LipschitzWith 1 fun x ↦ f x i) ∧
      Icc 0 (fun i ↦ (r i).toReal) ⊆ f '' range h := by
  have hfin := ne_top_of_forall_le_edist_faces hh hr
  let f : X → Fin n → ℝ := fun x i ↦ (min (r i) (infEDist x (h '' {z | z i = 0}))).toReal
  have hf : ∀ i, LipschitzWith 1 fun x ↦ f x i := fun i ↦
    lipschitzWith_toReal_min_infEDist (hfin i) _
  refine ⟨f, hf, ?_⟩
  rw [← range_comp]
  refine Icc_subset_range_of_faces ((continuous_pi fun i ↦ (hf i).continuous).comp hh) ?_ ?_
  · intro i x hx
    have : infEDist (h x) (h '' {z | z i = 0}) = 0 := infEDist_zero_of_mem ⟨x, hx, rfl⟩
    simp [f, this]
  · intro i x hx
    have : r i ≤ infEDist (h x) (h '' {z | z i = 0}) := by
      refine le_infEDist.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [edist_comm]
      exact hr i z x hz hx
    simp [f, min_eq_left this]

theorem volume_Icc_zero_toReal {r : Fin n → ℝ≥0∞} (hr : ∀ i, r i ≠ ∞) :
    volume (Icc 0 fun i ↦ (r i).toReal) = ∏ i, r i := by
  rw [Real.volume_Icc_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [ENNReal.ofReal_toReal (hr i)]

/-- The **Besikovitch inequality** in a metric space: if the points of the `i`-th pair of opposite
faces of a cube have distance at least `rᵢ`, then the `n`-dimensional Hausdorff measure of the cube
is at least `∏ᵢ rᵢ`. The measure `μH[n]` is normalized so that the standard cube with the supremum
distance has measure one, and for this cube equality holds. -/
theorem prod_le_hausdorffMeasure_range [MeasurableSpace X] [BorelSpace X] (hh : Continuous h)
    (hr : ∀ i x y, x i = 0 → y i = 1 → r i ≤ edist (h x) (h y)) :
    ∏ i, r i ≤ μH[n] (range h) := by
  obtain ⟨f, hf, hsub⟩ := exists_lipschitzWith_one_Icc_subset hh hr
  have hf' : LipschitzWith 1 f := fun x y ↦ edist_pi_le_iff.2 fun i ↦ hf i x y
  calc ∏ i, r i = volume (Icc 0 fun i ↦ (r i).toReal) :=
        (volume_Icc_zero_toReal (ne_top_of_forall_le_edist_faces hh hr)).symm
    _ ≤ volume (f '' range h) := measure_mono hsub
    _ = μH[n] (f '' range h) := by rw [← hausdorffMeasure_pi_real, Fintype.card_fin]
    _ ≤ μH[n] (range h) := by simpa using hf'.hausdorffMeasure_image_le n.cast_nonneg (range h)

end Metric

/-- The volume of a set in the Euclidean space `ℝⁿ` is its volume as a set of tuples. -/
theorem volume_image_toLp {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    volume ((fun x ↦ WithLp.toLp 2 x : (ι → ℝ) → EuclideanSpace ℝ ι) '' s) = volume s := by
  have : (fun x ↦ WithLp.toLp 2 x : (ι → ℝ) → EuclideanSpace ℝ ι) '' s =
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm ⁻¹' s := by
    rw [MeasurableEquiv.preimage_symm]
    rfl
  rw [this]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).measure_preimage_equiv _

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace J x)] [IsRiemannianManifold J M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace J x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- The **Besikovitch inequality** for a cube in a Riemannian manifold `M` of dimension `n`: if the
points of the `i`-th pair of opposite faces of the cube have distance at least `rᵢ` in `M`, then the
volume of the cube is at least `∏ᵢ rᵢ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Theorem 5.6.9.) -/
theorem prod_le_riemannianVolume_range (hn : finrank ℝ E = n) {h : (Fin n → I) → M}
    (hh : Continuous h) {r : Fin n → ℝ≥0∞}
    (hr : ∀ i x y, x i = 0 → y i = 1 → r i ≤ edist (h x) (h y)) :
    ∏ i, r i ≤ riemannianVolume J M (range h) := by
  obtain ⟨f, hf, hsub⟩ := exists_lipschitzWith_one_Icc_subset hh hr
  let F : M → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 (f x)
  have hvol : volume (F '' range h) = volume (f '' range h) := by
    rw [← volume_image_toLp, image_image]
  calc ∏ i, r i = volume (Icc 0 fun i ↦ (r i).toReal) :=
        (volume_Icc_zero_toReal (ne_top_of_forall_le_edist_faces hh hr)).symm
    _ ≤ volume (f '' range h) := measure_mono hsub
    _ = volume (F '' range h) := hvol.symm
    _ ≤ (∏ _i : Fin n, ((1 : ℝ≥0) : ℝ≥0∞)) * riemannianVolume J M (range h) :=
        volume_image_le_prod_mul hn hf (isCompact_range hh).isClosed.measurableSet
    _ = riemannianVolume J M (range h) := by simp

/-- The Besikovitch inequality for a cube in a Riemannian manifold, with the distances of the images
of opposite faces. -/
theorem prod_iInf_edist_le_riemannianVolume_range (hn : finrank ℝ E = n) {h : (Fin n → I) → M}
    (hh : Continuous h) :
    ∏ i, ⨅ (x : Fin n → I) (_ : x i = 0) (y : Fin n → I) (_ : y i = 1), edist (h x) (h y) ≤
      riemannianVolume J M (range h) :=
  prod_le_riemannianVolume_range hn hh fun _ x y hx hy ↦
    (iInf₂_le x hx).trans (iInf₂_le y hy)

end Riemannian

end TopComb.MetricVolume
