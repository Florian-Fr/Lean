module

public import TopComb.MetricVolume.LipschitzImage
public import TopComb.MetricCoverings.LocalIsometries
import TopComb.MetricVolume.Besikovitch
import TopComb.MetricVolume.HausdorffVolume
import TauCeti.Geometry.Manifold.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Volumes and maps with nonexpanding coordinate functions

A measure `ν` on a metric space `X` has a **Lipschitz volume bound** in dimension `n` if for every
map `f : X → ℝⁿ` whose coordinate functions are nonexpanding the integral over `ℝⁿ` of the number of
preimages in a measurable set `s` is at most `ν s`. This is the property of volumes on which the
Besikovitch inequality and its consequences for surfaces rest.

* `hasLipschitzVolumeBound_riemannianVolume`: the Riemannian volume of an `n`-dimensional manifold
  has this property.
* `HasLipschitzVolumeBound.of_isLocalIsometry`: for the `n`-dimensional Hausdorff measure the
  property is inherited under local isometries, for example by lifted metrics on coverings.
* `lintegral_encard_fiber_eq`: for a local isometry the integral of the number of preimages in `s`
  is the `n`-dimensional Hausdorff measure of `s`; `euclideanHausdorffMeasure_eq_mul_of_encard_eq`:
  a covering with `k` sheets multiplies the total measure by `k`.
-/

@[expose] public section

open Bundle Manifold MeasureTheory Measure Set Filter Module TauCeti Metric
open TopComb.MetricVolume TopComb.MetricCoverings
open scoped ENNReal NNReal Manifold Topology

namespace TopComb.SystolicGeometry

/-- A measure `ν` on a metric space has a **Lipschitz volume bound** in dimension `n` if for every
map `f` to `ℝⁿ` whose coordinate functions are nonexpanding, and for every measurable set `s`, the
number of preimages in `s` is a measurable function almost everywhere with integral at most
`ν s`. -/
def HasLipschitzVolumeBound (n : ℕ) {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (ν : Measure X) : Prop :=
  ∀ f : X → Fin n → ℝ, (∀ i, LipschitzWith 1 fun x ↦ f x i) → ∀ s, MeasurableSet s →
    AEMeasurable (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ∧
      ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ≤ ν s

section Basic

variable {n : ℕ} {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {ν : Measure X}

/-- If every point of `t` has at least `k` preimages in `s`, then `k * vol t ≤ ν s`. -/
theorem HasLipschitzVolumeBound.mul_volume_le (h : HasLipschitzVolumeBound n ν)
    {f : X → Fin n → ℝ} (hf : ∀ i, LipschitzWith 1 fun x ↦ f x i) {s : Set X}
    (hs : MeasurableSet s) {k : ℕ} {t : Set (Fin n → ℝ)} (ht : MeasurableSet t)
    (hk : ∀ y ∈ t, (k : ℕ∞) ≤ (s ∩ f ⁻¹' {y}).encard) : k * volume t ≤ ν s := by
  calc (k : ℝ≥0∞) * volume t = ∫⁻ _ in t, (k : ℝ≥0∞) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in t, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) :=
        setLIntegral_mono' ht fun y hy ↦ by exact_mod_cast hk y hy
    _ ≤ ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := setLIntegral_le_lintegral _ _
    _ ≤ ν s := (h f hf s hs).2

/-- The volume of a measurable subset of the image of `s` is at most `ν s`. -/
theorem HasLipschitzVolumeBound.volume_le_of_subset_image (h : HasLipschitzVolumeBound n ν)
    {f : X → Fin n → ℝ} (hf : ∀ i, LipschitzWith 1 fun x ↦ f x i) {s : Set X}
    (hs : MeasurableSet s) {t : Set (Fin n → ℝ)} (ht : MeasurableSet t) (hts : t ⊆ f '' s) :
    volume t ≤ ν s := by
  have := h.mul_volume_le hf hs (k := 1) ht fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hts hy
    rw [Nat.cast_one, one_le_encard_iff_nonempty]
    exact ⟨x, hx, rfl⟩
  simpa using this

end Basic

/-! ### Riemannian manifolds -/

/-- **The Riemannian volume has a Lipschitz volume bound** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Proposition 5.5.10 with the area formula). The manifold may have a
boundary and corners. -/
theorem hasLipschitzVolumeBound_riemannianVolume {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [EMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] {n : ℕ} (hn : finrank ℝ E = n) :
    HasLipschitzVolumeBound n (riemannianVolume I M) := by
  intro f hf s hs
  have := isContinuousRiemannianBundle_vectorSpace (EuclideanSpace ℝ (Fin n))
  let F : M → EuclideanSpace ℝ (Fin n) := fun x ↦ WithLp.toLp 2 (f x)
  have hF : ∀ i, LipschitzWith 1 fun x ↦ F x i := hf
  have hF' : LocallyLipschitz F := by
    have h1 : LipschitzWith 1 f := fun x y ↦ edist_pi_le_iff.2 fun i ↦ hf i x y
    exact ((PiLp.lipschitzWith_toLp 2 _).comp h1).locallyLipschitz
  have h0 : ∀ᵐ x ∂riemannianVolume I M, I.IsInteriorPoint x := by
    borelize E
    have := (TauCeti.isNullSet_boundary (I := I) (M := M))
    filter_upwards [compl_mem_ae_iff.2 (isNullSet_iff_riemannianVolume_eq_zero.1 this)] with x hx
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hcomp : (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) ∘
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm = fun y ↦ ((s ∩ F ⁻¹' {y}).encard : ℝ≥0∞) := by
    funext y
    change ((s ∩ f ⁻¹' {_}).encard : ℝ≥0∞) = _
    congr 3
    ext x
    exact ⟨fun h ↦ congrArg (WithLp.toLp 2) h, fun h ↦ congrArg WithLp.ofLp h⟩
  refine ⟨?_, ?_⟩
  · have h1 := aemeasurable_encard_fiber I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) hF' hs
    rw [hn, EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← hcomp] at h1
    rw [← hmp.map_eq]
    exact ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding.aemeasurable_map_iff).2 h1
  calc ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)
      = ∫⁻ y : EuclideanSpace ℝ (Fin n), ((s ∩ F ⁻¹' {y}).encard : ℝ≥0∞) := by
        rw [← hcomp]
        exact (hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) _).symm
    _ = ∫⁻ y, ((s ∩ F ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[finrank ℝ E] := by
        rw [hn, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    _ = ∫⁻ x in s, ENNReal.ofReal (jacobian I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) F x)
          ∂riemannianVolume I M := (lintegral_jacobian_eq_lintegral_encard hF' hs).symm
    _ ≤ ∫⁻ _ in s, 1 ∂riemannianVolume I M := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [h0, ae_mdifferentiableAt_of_locallyLipschitz (I := I)
          (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hF'] with x hx hd
        have h1 := jacobian_le_prod hn hF hx hd
        simp only [NNReal.coe_one, Finset.prod_const_one] at h1
        exact (ENNReal.ofReal_le_ofReal h1).trans_eq ENNReal.ofReal_one
    _ = _ := by simp

/-! ### Local isometries -/

section LocalIsometry

variable {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] [EMetricSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {p : X → Y}

/-- A nonexpanding real function on a set of finite diameter extends to a nonexpanding function on
the whole space, also if the distance has infinite values. -/
theorem exists_lipschitzWith_one_extension {Z : Type*} [PseudoEMetricSpace Z] {A : Set Z} {R : ℝ≥0∞}
    (hR : R ≠ ⊤) (hA : ∀ x ∈ A, ∀ y ∈ A, edist x y ≤ R) {f : Z → ℝ} (hf : LipschitzOnWith 1 f A) :
    ∃ g : Z → ℝ, LipschitzWith 1 g ∧ EqOn f g A := by
  let D : PseudoMetricSpace Z :=
    { dist := fun x y ↦ (min R (edist x y)).toReal
      dist_self := fun x ↦ by simp
      dist_comm := fun x y ↦ by rw [edist_comm]
      dist_triangle := fun x y z ↦ by
        have h (a b : Z) : min R (edist a b) ≠ ⊤ := ((min_le_left _ _).trans_lt hR.lt_top).ne
        rw [← ENNReal.toReal_add (h _ _) (h _ _)]
        refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h _ _, h _ _⟩) ?_
        rw [add_min, min_add, min_add]
        refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
        · exact (min_le_left _ _).trans le_self_add
        · exact (min_le_left _ _).trans le_add_self
        · exact (min_le_left _ _).trans le_self_add
        · exact (min_le_right _ _).trans (edist_triangle _ _ _) }
  have hD (x y : Z) : D.dist x y = (min R (edist x y)).toReal := rfl
  have h1 : @LipschitzOnWith Z ℝ D.toPseudoEMetricSpace _ 1 f A := by
    refine @LipschitzOnWith.of_dist_le_mul Z ℝ D _ _ _ _ fun x hx y hy ↦ ?_
    have := hf hx hy
    rw [ENNReal.coe_one, one_mul, edist_dist] at this
    rw [hD, min_eq_right (hA x hx y hy), NNReal.coe_one, one_mul]
    exact (ENNReal.ofReal_le_iff_le_toReal ((hA x hx y hy).trans_lt hR.lt_top).ne).1 this
  obtain ⟨g, hg, hfg⟩ := @LipschitzOnWith.extend_real Z D f A 1 h1
  refine ⟨g, fun x y ↦ ?_, hfg⟩
  have := @LipschitzWith.dist_le_mul Z ℝ D _ 1 g hg x y
  rw [hD, NNReal.coe_one, one_mul] at this
  rw [ENNReal.coe_one, one_mul, edist_dist]
  refine (ENNReal.ofReal_le_ofReal this).trans ?_
  rw [ENNReal.ofReal_toReal ((min_le_left _ _).trans_lt hR.lt_top).ne]
  exact min_le_right _ _

/-- A space with a local isometry to another space is a countable disjoint union of measurable sets
on which the map is isometric, with images of finite diameter. The images of measurable subsets are
measurable. -/
theorem exists_partition_of_isLocalIsometry [LindelofSpace X] (hp : IsLocalIsometry p) :
    ∃ A : ℕ → Set X, (∀ k, MeasurableSet (A k)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      ⋃ k, A k = univ ∧ (∀ k, ∀ x ∈ A k, ∀ y ∈ A k, edist (p x) (p y) = edist x y) ∧
      (∀ k, ∀ x ∈ A k, ∀ y ∈ A k, edist x y ≤ 2) ∧
      ∀ k, ∀ s ⊆ A k, MeasurableSet s → MeasurableSet (p '' s) := by
  have h1 (x : X) : ∃ U ∈ 𝓝 x, IsOpen U ∧ (∀ a ∈ U, ∀ b ∈ U, edist (p a) (p b) = edist a b) ∧
      ∀ a ∈ U, ∀ b ∈ U, edist a b ≤ 2 := by
    obtain ⟨U, hU, -, hiso⟩ := hp x
    refine ⟨interior U ∩ eball x 1, inter_mem (interior_mem_nhds.2 hU) (eball_mem_nhds x one_pos),
      isOpen_interior.inter isOpen_eball,
      fun a ha b hb ↦ hiso a (interior_subset ha.1) b (interior_subset hb.1), fun a ha b hb ↦ ?_⟩
    calc edist a b ≤ edist a x + edist b x := edist_triangle_right _ _ _
      _ ≤ 1 + 1 := add_le_add (mem_eball.1 ha.2).le (mem_eball.1 hb.2).le
      _ = 2 := one_add_one_eq_two
  choose U hU hUo hiso hdiam using h1
  obtain ⟨A, hAm, hAd, hAU, hA⟩ := exists_partition_of_mem_nhds hU
  have key (k : ℕ) : ∃ V : Set X, IsOpen V ∧ A k ⊆ V ∧
      (∀ a ∈ V, ∀ b ∈ V, edist (p a) (p b) = edist a b) ∧ ∀ a ∈ V, ∀ b ∈ V, edist a b ≤ 2 := by
    rcases hA k with h | ⟨x, hx⟩
    · exact ⟨∅, isOpen_empty, h.subset, by simp, by simp⟩
    · exact ⟨U x, hUo x, hx, hiso x, hdiam x⟩
  choose V hVo hAV hViso hVdiam using key
  refine ⟨A, hAm, hAd, hAU, fun k x hx y hy ↦ hViso k x (hAV k hx) y (hAV k hy),
    fun k x hx y hy ↦ hVdiam k x (hAV k hx) y (hAV k hy), fun k s hs hsm ↦ ?_⟩
  have hinj : Isometry ((V k).domRestrict p) := fun a b ↦ hViso k a a.2 b b.2
  have hopen : Topology.IsOpenEmbedding ((V k).domRestrict p) :=
    .of_continuous_injective_isOpenMap hinj.continuous hinj.injective
      (hp.isLocalHomeomorph.isOpenMap.domRestrict (hVo k))
  have : p '' s = (V k).domRestrict p '' ((↑) ⁻¹' s) := by
    rw [image_domRestrict, inter_eq_left.2 (hs.trans (hAV k))]
  rw [this]
  exact hopen.measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe hsm)

/-- A map that is isometric on a set preserves its Hausdorff measure. -/
theorem euclideanHausdorffMeasure_image_eq {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (p x) (p y) = edist x y) (n : ℕ) : μHE[n] (p '' s) = μHE[n] s := by
  apply le_antisymm
  · simpa using euclideanHausdorffMeasure_image_le_image (K := 1) (f := p) (g := id) (s := s)
      (fun x hx y hy ↦ by simp [h x hx y hy]) n
  · simpa using euclideanHausdorffMeasure_image_le_image (K := 1) (f := id) (g := p) (s := s)
      (fun x hx y hy ↦ by simp [h x hx y hy]) n

omit [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem encard_inter_fiber {Z : Type*} {A : ℕ → Set X}
    (hAd : Pairwise (Function.onFun Disjoint A)) (hAU : ⋃ n, A n = univ) (s : Set X) (f : X → Z)
    (y : Z) :
    ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) = ∑' n, ((s ∩ A n ∩ f ⁻¹' {y}).encard : ℝ≥0∞) := by
  have h (t : Set X) (ht : MeasurableSet[⊤] t) : (t.encard : ℝ≥0∞) = @count X ⊤ t :=
    (@count_apply X ⊤ t ht).symm
  let : MeasurableSpace X := ⊤
  have h1 : s ∩ f ⁻¹' {y} = ⋃ n, s ∩ A n ∩ f ⁻¹' {y} := by
    rw [← iUnion_inter, ← inter_iUnion, hAU, inter_univ]
  rw [← count_apply (by trivial), h1, measure_iUnion ?_ fun _ ↦ by trivial]
  · exact tsum_congr fun n ↦ count_apply (by trivial)
  · intro m n hmn
    exact (hAd hmn).mono (inter_subset_left.trans inter_subset_right)
      (inter_subset_left.trans inter_subset_right)

variable [LindelofSpace X] (hp : IsLocalIsometry p)

include hp

/-- **The area formula for local isometries**: the integral of the number of preimages in `s` with
respect to the `n`-dimensional Hausdorff measure of the target is the measure of `s`. -/
theorem lintegral_encard_fiber_eq (n : ℕ) {s : Set X} (hs : MeasurableSet s) :
    ∫⁻ y, ((s ∩ p ⁻¹' {y}).encard : ℝ≥0∞) ∂μHE[n] = μHE[n] s := by
  obtain ⟨A, hAm, hAd, hAU, hiso, -, himg⟩ := exists_partition_of_isLocalIsometry hp
  have h1 (k : ℕ) (y : Y) : ((s ∩ A k ∩ p ⁻¹' {y}).encard : ℝ≥0∞) =
      (p '' (s ∩ A k)).indicator 1 y := by
    by_cases hy : y ∈ p '' (s ∩ A k)
    · obtain ⟨x, hx, rfl⟩ := hy
      have : s ∩ A k ∩ p ⁻¹' {p x} = {x} := by
        ext z
        refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [mem_singleton_iff.1 hz]; exact ⟨hx, rfl⟩⟩
        have h2 := hiso k z hz.1.2 x hx.2
        rw [show p z = p x from hz.2, edist_self] at h2
        exact edist_eq_zero.1 h2.symm
      rw [this, encard_singleton, indicator_of_mem (mem_image_of_mem p hx)]
      simp
    · have : s ∩ A k ∩ p ⁻¹' {y} = ∅ :=
        eq_empty_of_forall_notMem fun z hz ↦ hy ⟨z, hz.1, hz.2⟩
      rw [this, encard_empty, indicator_of_notMem hy]
      simp
  have hm (k : ℕ) : MeasurableSet (p '' (s ∩ A k)) :=
    himg k _ inter_subset_right (hs.inter (hAm k))
  have h3 (y : Y) : ((s ∩ p ⁻¹' {y}).encard : ℝ≥0∞) =
      ∑' k, (p '' (s ∩ A k)).indicator 1 y :=
    (encard_inter_fiber hAd hAU s p y).trans (tsum_congr fun k ↦ h1 k y)
  rw [lintegral_congr h3]
  rw [lintegral_tsum fun k ↦ (measurable_one.indicator (hm k)).aemeasurable]
  have h2 (k : ℕ) : ∫⁻ y, (p '' (s ∩ A k)).indicator 1 y ∂μHE[n] = μHE[n] (s ∩ A k) := by
    rw [lintegral_indicator_one (hm k),
      euclideanHausdorffMeasure_image_eq (s := s ∩ A k) fun x hx y hy ↦ hiso k x hx.2 y hy.2]
  simp_rw [h2]
  rw [← measure_iUnion (fun i j hij ↦ (hAd hij).mono inter_subset_right inter_subset_right)
    fun k ↦ hs.inter (hAm k), ← inter_iUnion, hAU, inter_univ]

/-- If a local isometry has `k` preimages for every point, then the total `n`-dimensional Hausdorff
measure of the source is `k` times that of the target. -/
theorem euclideanHausdorffMeasure_eq_mul_of_encard_eq (n : ℕ) {k : ℕ}
    (hk : ∀ y, (p ⁻¹' {y}).encard = k) :
    (μHE[n] : Measure X) univ = k * (μHE[n] : Measure Y) univ := by
  rw [← lintegral_encard_fiber_eq hp n .univ]
  simp_rw [univ_inter, hk]
  rw [lintegral_const]
  rfl

/-- A local isometry that is injective on a measurable set `s` does not decrease its measure:
the `n`-dimensional Hausdorff measure of `s` is at most the total measure of the target. -/
theorem euclideanHausdorffMeasure_le_univ_of_injOn (n : ℕ) {s : Set X} (hs : MeasurableSet s)
    (hinj : InjOn p s) : μHE[n] s ≤ (μHE[n] : Measure Y) univ := by
  rw [← lintegral_encard_fiber_eq hp n hs, ← lintegral_one]
  refine lintegral_mono fun y ↦ ?_
  have : (s ∩ p ⁻¹' {y}).encard ≤ 1 :=
    encard_le_one_iff.2 fun a b ha hb ↦ hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
  calc ((s ∩ p ⁻¹' {y}).encard : ℝ≥0∞) ≤ ((1 : ℕ∞) : ℝ≥0∞) := by exact_mod_cast this
    _ = 1 := by simp

/-- **Lipschitz volume bounds lift along local isometries.** If the `n`-dimensional Hausdorff
measure of `Y` has a Lipschitz volume bound and `p : X → Y` is a local isometry, then the
`n`-dimensional Hausdorff measure of `X` has one. -/
theorem HasLipschitzVolumeBound.of_isLocalIsometry {n : ℕ}
    (h : HasLipschitzVolumeBound n (μHE[n] : Measure Y)) :
    HasLipschitzVolumeBound n (μHE[n] : Measure X) := by
  intro f hf s hs
  obtain ⟨A, hAm, hAd, hAU, hiso, hdiam, himg⟩ := exists_partition_of_isLocalIsometry hp
  have key (k : ℕ) : ∃ g : Y → Fin n → ℝ, (∀ i, LipschitzWith 1 fun y ↦ g y i) ∧
      ∀ x ∈ A k, g (p x) = f x := by
    rcases (A k).eq_empty_or_nonempty with h0 | ⟨x₀, -⟩
    · exact ⟨fun _ _ ↦ 0, fun i ↦ LipschitzWith.const' 0, by simp [h0]⟩
    have hinj : InjOn p (A k) := fun x hx y hy hxy ↦ by
      have := hiso k x hx y hy
      rw [hxy, edist_self] at this
      exact edist_eq_zero.1 this.symm
    have : Nonempty X := ⟨x₀⟩
    let q := Function.invFunOn p (A k)
    have hq : ∀ x ∈ A k, q (p x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
    have hex (i : Fin n) : ∃ g : Y → ℝ, LipschitzWith 1 g ∧
        EqOn (fun y ↦ f (q y) i) g (p '' A k) := by
      refine exists_lipschitzWith_one_extension (R := 2) (by simp) ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hiso k x hx y hy]
        exact hdiam k x hx y hy
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change edist (f (q (p x)) i) (f (q (p y)) i) ≤ _
        rw [hq x hx, hq y hy, hiso k x hx y hy]
        exact hf i x y
    choose g hg hgq using hex
    refine ⟨fun y i ↦ g i y, hg, fun x hx ↦ funext fun i ↦ ?_⟩
    refine (hgq i ⟨x, hx, rfl⟩).symm.trans ?_
    change f (q (p x)) i = _
    rw [hq x hx]
  choose g hg hgf using key
  have heq (k : ℕ) (y : Fin n → ℝ) : (s ∩ A k ∩ f ⁻¹' {y}).encard =
      (p '' (s ∩ A k) ∩ g k ⁻¹' {y}).encard := by
    have hinj : InjOn p (s ∩ A k ∩ f ⁻¹' {y}) := fun a ha b hb hab ↦ by
      have := hiso k a ha.1.2 b hb.1.2
      rw [hab, edist_self] at this
      exact edist_eq_zero.1 this.symm
    rw [← hinj.encard_image]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, (hgf k x hx.1.2).trans hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hgf k x hx.2).symm.trans hz⟩, rfl⟩
  have hk (k : ℕ) := h (g k) (hg k) _ (himg k _ inter_subset_right (hs.inter (hAm k)))
  have h3 : (fun y ↦ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) =
      fun y ↦ ∑' k, ((p '' (s ∩ A k) ∩ g k ⁻¹' {y}).encard : ℝ≥0∞) := funext fun y ↦
    (encard_inter_fiber hAd hAU s f y).trans (tsum_congr fun k ↦ by rw [heq])
  rw [h3]
  refine ⟨AEMeasurable.tsum fun k ↦ (hk k).1, ?_⟩
  rw [lintegral_tsum fun k ↦ (hk k).1]
  calc ∑' k, ∫⁻ y, ((p '' (s ∩ A k) ∩ g k ⁻¹' {y}).encard : ℝ≥0∞)
      ≤ ∑' k, μHE[n] (s ∩ A k) := tsum_le_tsum fun k ↦ (hk k).2.trans_eq
        (euclideanHausdorffMeasure_image_eq (s := s ∩ A k) (fun x hx y hy ↦ hiso k x hx.2 y hy.2) n)
    _ = μHE[n] s := by
        rw [← measure_iUnion (fun i j hij ↦ (hAd hij).mono inter_subset_right inter_subset_right)
          fun k ↦ hs.inter (hAm k), ← inter_iUnion, hAU, inter_univ]

end LocalIsometry

end TopComb.SystolicGeometry
