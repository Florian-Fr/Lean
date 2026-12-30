module

public import TopComb.MetricThickening.CriticalSphere.CriticalDisks
public import TopComb.MetricThickening.WeakTopology
import Mathlib.Analysis.Convex.Integral
import TopComb.Riemannian.Jung.Euclidean

@[expose] public section

/-!
# Probability measures on the sphere with mean zero up to the critical scale

Let `S` be the unit sphere of a Euclidean space `E` of dimension `d ≥ 1` with the angular metric,
and let `ζ = arccos (-1/d)` be the diameter of an inscribed regular simplex. This file contains
Lemma 2.3 of S. Lim, F. Mémoli, Q. Wang, *The first plateau for the Vietoris–Rips coindex of
spheres*, arXiv:2612.10355, for Borel probability measures `μ` on `S`; there `d = m + 1`.

* `integral_ne_zero_of_diam_support_lt`: if the support of `μ` has diameter less than `ζ`, then the
  mean of `μ` is not zero.
* `existsUnique_zeroMeanLaw`: if the support has diameter at most `ζ` and the mean is zero, then `μ`
  is the uniform measure on the vertices of a unique inscribed regular simplex.
* `zeroMeanMeasures E` is the subspace of these measures in the space of Borel probability measures
  with the topology of weak convergence, and `zeroMeanHomeomorph` is the homeomorphism from the space
  `zeroMeanLaws E` of the uniform laws of the inscribed regular simplices onto it.

The proof reduces the statement to finite sets: the mean lies in the convex hull of the support,
hence in the convex hull of a finite subset `t` of the support. By the statement for finite sets
`t` and `t ∪ {u}` are vertex sets of regular simplices for every point `u` of the support, so
`t` is the support.
-/

noncomputable section

open MeasureTheory Set Topology Real TopComb.Discontinuity TopComb.CriticalSphere
open scoped RealInnerProductSpace

namespace TopComb.Rips.Plateau

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)]

omit [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)] in
/-- A finite set of diameter at most the angle of a regular simplex whose convex hull contains the
origin is the vertex set of a regular simplex. -/
theorem isRegularSphereSimplex_of_dist_le (hdim : 0 < Module.finrank ℝ E)
    {t : Finset (AngSphere E)} (ht : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ regularSimplexAngle E)
    (h0 : (0 : E) ∈ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' (t : Set _))) :
    IsRegularSphereSimplex t := by
  have hne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at h0
  by_contra hreg
  exact ((critical_face_iff hdim (s := t) ⟨hne, ht⟩).2 hreg).2 h0

/-- The mean of a probability measure on the sphere lies in the convex hull of its support. -/
theorem integral_mem_convexHull_support (μ : Measure (AngSphere E)) [IsProbabilityMeasure μ] :
    ∫ x, (x : E) ∂μ ∈ convexHull ℝ ((fun x : AngSphere E => (x : E)) '' μ.support) := by
  have := FiniteDimensional.completeSpace ℝ E
  have hc : IsCompact ((fun x : AngSphere E => (x : E)) '' μ.support) :=
    μ.isClosed_support.isCompact.image AngSphere.continuous_coe
  refine (convex_convexHull ℝ _).integral_mem (Jung.isCompact_convexHull_of_isCompact hc).isClosed ?_ ?_
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact subset_convexHull ℝ _ (mem_image_of_mem _ hx)
  · exact AngSphere.continuous_coe.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The support of a probability measure on the sphere with mean zero and support of diameter at most
the angle of a regular simplex is the vertex set of an inscribed regular simplex. -/
theorem exists_support_eq_of_integral_eq_zero (hdim : 0 < Module.finrank ℝ E)
    (μ : Measure (AngSphere E)) [IsProbabilityMeasure μ]
    (hμ : ∀ x ∈ μ.support, ∀ y ∈ μ.support, dist x y ≤ regularSimplexAngle E)
    (h0 : ∫ x, (x : E) ∂μ = 0) :
    ∃ t : Finset (AngSphere E), μ.support = t ∧ IsRegularSphereSimplex t := by
  classical
  have hm := integral_mem_convexHull_support μ
  rw [h0, convexHull_eq_union_convexHull_finite_subsets] at hm
  simp only [mem_iUnion] at hm
  obtain ⟨t', ht', hm⟩ := hm
  obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 ht'
  rw [Finset.coe_image] at hm
  have hreg := isRegularSphereSimplex_of_dist_le hdim
    (fun x hx y hy => hμ x (ht hx) y (ht hy)) hm
  refine ⟨t, Subset.antisymm (fun u hu => ?_) ht, hreg⟩
  have hins : ((insert u t : Finset (AngSphere E)) : Set (AngSphere E)) ⊆ μ.support := by
    rw [Finset.coe_insert]
    exact insert_subset hu ht
  have hreg' := isRegularSphereSimplex_of_dist_le hdim (t := insert u t)
    (fun x hx y hy => hμ x (hins hx) y (hins hy))
    (convexHull_mono (image_mono (by simp)) hm)
  by_contra hut
  have h := hreg'.1
  rw [Finset.card_insert_of_notMem hut, hreg.1] at h
  omega

/-- **Lemma 2.3 (ii) of arXiv:2612.10355.** A Borel probability measure on the sphere with mean zero
whose support has diameter at most the angle of an inscribed regular simplex is the uniform measure
on the vertices of a unique inscribed regular simplex. -/
theorem existsUnique_zeroMeanLaw (hdim : 0 < Module.finrank ℝ E)
    (μ : Measure (AngSphere E)) [IsProbabilityMeasure μ]
    (hμ : Metric.diam μ.support ≤ regularSimplexAngle E) (h0 : ∫ x, (x : E) ∂μ = 0) :
    ∃! ν : zeroMeanLaws E, ν.1.1.toMeasure = μ := by
  have := FiniteDimensional.completeSpace ℝ E
  have hμ' : ∀ x ∈ μ.support, ∀ y ∈ μ.support, dist x y ≤ regularSimplexAngle E := fun x hx y hy =>
    (Metric.dist_le_diam_of_mem μ.isClosed_support.isCompact.isBounded hx hy).trans hμ
  obtain ⟨t, ht, -⟩ := exists_support_eq_of_integral_eq_zero hdim μ hμ' h0
  have hae : ∀ᵐ x ∂μ, x ∈ t := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    rwa [ht] at hx
  let ν := FiniteProbability.ofMeasure μ t hae
  have hν : ν.toMeasure = μ := FiniteProbability.toMeasure_ofMeasure μ t hae
  have hsupp : (ν.weights.support : Set (AngSphere E)) = μ.support := by
    rw [← FiniteProbability.support_toMeasure, hν]
  refine ⟨⟨⟨ν, ν.support_nonempty, fun x hx y hy => hμ' x (hsupp ▸ hx) y (hsupp ▸ hy)⟩, ?_⟩, hν,
    fun ν' hν' => ?_⟩
  · change sphereMean ν = 0
    rw [← h0, ← hν, FiniteProbability.integral_toMeasure]
    rfl
  · exact Subtype.ext (Subtype.ext (FiniteProbability.toMeasure_injective (hν'.trans hν.symm)))

omit [FiniteDimensional ℝ E] [MeasurableSpace (AngSphere E)] [BorelSpace (AngSphere E)] in
/-- The vertex set of an inscribed regular simplex contains two points at the critical distance. -/
theorem exists_dist_eq_of_isRegularSphereSimplex (hdim : 0 < Module.finrank ℝ E)
    {t : Finset (AngSphere E)} (ht : IsRegularSphereSimplex t) :
    ∃ x ∈ t, ∃ y ∈ t, dist x y = regularSimplexAngle E := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by rw [ht.1]; omega : 1 < t.card)
  exact ⟨x, hx, y, hy, by rw [AngSphere.dist_eq_arccos, ht.2 x hx y hy hxy]; rfl⟩

/-- **Lemma 2.3 (i) of arXiv:2612.10355.** A Borel probability measure on the sphere whose support
has diameter less than the angle of an inscribed regular simplex does not have mean zero. -/
theorem integral_ne_zero_of_diam_support_lt (hdim : 0 < Module.finrank ℝ E)
    (μ : Measure (AngSphere E)) [IsProbabilityMeasure μ]
    (hμ : Metric.diam μ.support < regularSimplexAngle E) : ∫ x, (x : E) ∂μ ≠ 0 := by
  intro h0
  have hb := μ.isClosed_support.isCompact.isBounded
  obtain ⟨t, ht, hreg⟩ := exists_support_eq_of_integral_eq_zero hdim μ
    (fun x hx y hy => (Metric.dist_le_diam_of_mem hb hx hy).trans hμ.le) h0
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_of_isRegularSphereSimplex hdim hreg
  exact (hxy ▸ Metric.dist_le_diam_of_mem hb (ht.ge hx) (ht.ge hy)).not_gt hμ

variable (E) in
/-- The Borel probability measures on the unit sphere of `E` with mean zero whose support has
diameter at most the angle of an inscribed regular simplex, the space `Z_m` of arXiv:2612.10355. -/
def zeroMeanMeasures : Set (ProbabilityMeasure (AngSphere E)) :=
  {μ | Metric.diam (μ : Measure (AngSphere E)).support ≤ regularSimplexAngle E ∧
    ∫ x, (x : E) ∂(μ : Measure (AngSphere E)) = 0}

/-- The uniform law of an inscribed regular simplex as a Borel probability measure, the map `emp` of
arXiv:2612.10355. -/
def empirical (ν : zeroMeanLaws E) : ProbabilityMeasure (AngSphere E) :=
  ν.1.1.toProbabilityMeasure

omit [FiniteDimensional ℝ E] in
theorem continuous_empirical : Continuous (empirical (E := E)) :=
  FiniteProbability.continuous_toProbabilityMeasure.comp
    (continuous_subtype_val.comp continuous_subtype_val)

theorem empirical_mem (ν : zeroMeanLaws E) : empirical ν ∈ zeroMeanMeasures E := by
  have := FiniteDimensional.completeSpace ℝ E
  constructor
  · change Metric.diam (ν.1.1.toMeasure).support ≤ _
    rw [FiniteProbability.support_toMeasure]
    exact Metric.diam_le_of_forall_dist_le (arccos_nonneg _) fun x hx y hy => ν.1.2.2 x hx y hy
  · change ∫ x, (x : E) ∂ν.1.1.toMeasure = 0
    rw [FiniteProbability.integral_toMeasure]
    exact ν.2

/-- The measures with mean zero at the critical scale are the uniform measures on the vertices of
the inscribed regular simplices. -/
theorem range_empirical (hdim : 0 < Module.finrank ℝ E) :
    range (empirical (E := E)) = zeroMeanMeasures E := by
  refine Subset.antisymm (range_subset_iff.2 empirical_mem) fun μ hμ => ?_
  obtain ⟨ν, hν, -⟩ := existsUnique_zeroMeanLaw hdim (μ : Measure (AngSphere E)) hμ.1 hμ.2
  exact ⟨ν, Subtype.ext hν⟩

omit [FiniteDimensional ℝ E] in
theorem empirical_injective : Function.Injective (empirical (E := E)) := fun _ _ h =>
  Subtype.ext (Subtype.ext (FiniteProbability.toProbabilityMeasure_injective h))

/-- **Lemma 2.3 of arXiv:2612.10355, last part.** The space of the inscribed regular simplices is
homeomorphic to the space of the measures with mean zero at the critical scale. -/
def zeroMeanHomeomorph (hdim : 0 < Module.finrank ℝ E) :
    zeroMeanLaws E ≃ₜ zeroMeanMeasures E :=
  have : CompactSpace (zeroMeanLaws E) := isCompact_iff_compactSpace.1 (isCompact_zeroMeanLaws hdim)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun ν => ⟨empirical ν, empirical_mem ν⟩)
    ⟨fun _ _ h => empirical_injective (congrArg Subtype.val h), fun μ => by
      obtain ⟨ν, hν⟩ := (range_empirical hdim).ge μ.2
      exact ⟨ν, Subtype.ext hν⟩⟩) (continuous_empirical.subtype_mk _)

@[simp] theorem coe_zeroMeanHomeomorph (hdim : 0 < Module.finrank ℝ E) (ν : zeroMeanLaws E) :
    (zeroMeanHomeomorph hdim ν : ProbabilityMeasure (AngSphere E)) = empirical ν := rfl

end TopComb.Rips.Plateau
