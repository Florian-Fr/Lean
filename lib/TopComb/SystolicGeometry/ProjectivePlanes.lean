module

public import TopComb.SystolicGeometry.QuadrilateralAreas
public import TopComb.SystolicGeometry.Systole
public import TopComb.MetricCoverings.LiftedMetric
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
import TopComb.LengthSpaces.HopfRinow

/-!
# The systole and the area of projective planes

* `systole_sq_le_of_involution`: let a space `M` be covered twofold by a compact length space `X`
  that is simply connected and stays so if a point is removed. If the area of `M` has a Lipschitz
  volume bound, then `sys(M)² ≤ 4 area(M)`.
* `systole_sq_le_of_homeomorph_realProjectivePlane`: this holds for all metrics on the real
  projective plane, with the two-dimensional Hausdorff measure as area.

The proof takes a point `x` of the sphere that has the least distance from its antipode `x'` in the
lifted metric. A shortest path from `x` to `x'` and its image under the antipodal map form a
quadrilateral with vertices `x`, the midpoint, `x'` and the antipode of the midpoint, whose opposite
sides have distance at least half of the systole.

The best constant is `π / 2` in place of `4` (theorem of Pu); it is not proved here.
-/

@[expose] public section

open MeasureTheory Set Metric TauCeti TopComb.MetricVolume TopComb.MetricCoverings
open scoped ENNReal NNReal unitInterval MeasureTheory

namespace TopComb.SystolicGeometry

/-- **The systolic inequality for twofold quotients of spheres.** Let `p : X → M` be a covering and
a local isometry, where `X` is a compact length space that is simply connected and stays so if a
point is removed, and let the fibres of `p` be the pairs `{x, τ x}` with `τ x ≠ x`. If the
two-dimensional Hausdorff measure of `M` has a Lipschitz volume bound, then `sys(M)² ≤ 4 area(M)`.
-/
theorem systole_sq_le_of_involution {X M : Type*} [MetricSpace X] [IsLengthSpace X] [CompactSpace X]
    [SimplyConnectedSpace X] (hX : ∀ x : X, SimplyConnectedSpace ({x}ᶜ : Set X))
    [EMetricSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : HasLipschitzVolumeBound 2 (μHE[2] : Measure M)) {p : X → M} (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (hp' : IsLocalIsometry p) {τ : X → X} (hτ : Continuous τ)
    (hpτ : ∀ x, p (τ x) = p x) (hne : ∀ x, τ x ≠ x)
    (hfib : ∀ x y, p y = p x → y = x ∨ y = τ x) :
    systole M ^ 2 ≤ 4 * (μHE[2] : Measure M) univ := by
  borelize X
  have hinv (x : X) : τ (τ x) = x :=
    ((hfib x (τ (τ x)) ((hpτ _).trans (hpτ x))).resolve_right (hne _))
  -- the involution is an isometry
  let e : X ≃ₜ X := ⟨⟨τ, τ, hinv, hinv⟩, hτ, hτ⟩
  have hiso : Isometry τ := isometry_of_comp_eq (e := e) hp'.isArcwiseIsometry
    hp'.isArcwiseIsometry (funext hpτ)
  -- a point with the least displacement
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := X))
    ((continuous_id.dist hτ).continuousOn)
  set L := dist x₀ (τ x₀)
  have hL (x : X) : L ≤ dist x (τ x) := hx₀ (mem_univ x)
  have hsys : systole M ≤ ENNReal.ofReal L := by
    rw [← edist_dist]
    exact systole_le_edist hp hp'.isArcwiseIsometry (hpτ x₀).symm (hne x₀).symm
  -- the quadrilateral
  have : IsGeodesicSpace X := LengthSpaces.isGeodesicSpace_of_completeSpace
  obtain ⟨g, hg⟩ := IsGeodesicSpace.exists_isGeodesicSegment x₀ (τ x₀)
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h12' : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨α, hα⟩ := exists_path_of_isGeodesicSegment hg le_rfl h12 h12'
  obtain ⟨β, hβ⟩ := exists_path_of_isGeodesicSegment hg h12 h12' le_rfl
  have hdist {x y : X} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hst : |s - t| ≤ 1 / 2) (hx : x = g s) (hy : y = g t) :
      ENNReal.ofReal (L / 2) ≤ edist x (τ y) := by
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hL y
    have h2 := dist_triangle y x (τ y)
    have h3 : dist y x ≤ 1 / 2 * L := by
      rw [hx, hy, hg.dist_eq t ht s hs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hst dist_nonneg
    linarith
  have h1 : τ (g 1) = g 0 := by rw [hg.target, hg.source, hinv]
  have h0 : τ (g 0) = g 1 := by rw [hg.target, hg.source]
  have key := two_mul_le_of_quadrilateral hX (hM.of_isLocalIsometry hp') α β
    ((α.map hτ).cast h0.symm rfl) ((β.map hτ).cast rfl h1.symm)
    (r₁ := ENNReal.ofReal (L / 2)) (r₂ := ENNReal.ofReal (L / 2)) (fun s t ↦ by
      obtain ⟨u, hu, hu'⟩ := hβ s
      obtain ⟨v, hv, hv'⟩ := hβ t
      rw [edist_comm]
      refine hdist (Icc_subset_Icc_left h12 hv) (Icc_subset_Icc_left h12 hu) ?_ hv' hu'
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]) (fun s t ↦ by
      obtain ⟨u, hu, hu'⟩ := hα s
      obtain ⟨v, hv, hv'⟩ := hα t
      refine hdist (Icc_subset_Icc_right h12' hu) (Icc_subset_Icc_right h12' hv) ?_ hu' hv'
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2])
  -- the area of the covering is twice the area of the base
  have hcard (y : M) : (p ⁻¹' {y}).encard = (2 : ℕ) := by
    obtain ⟨x, rfl⟩ := hs y
    have : p ⁻¹' {p x} = {x, τ x} := by
      ext z
      refine ⟨fun hz ↦ hfib x z hz, ?_⟩
      rintro (rfl | hz)
      · rfl
      · rw [mem_singleton_iff.1 hz]; exact hpτ x
    rw [this, encard_pair (hne x).symm]
    rfl
  rw [euclideanHausdorffMeasure_eq_mul_of_encard_eq hp' 2 hcard, Nat.cast_ofNat] at key
  have key' : ENNReal.ofReal (L / 2) * ENNReal.ofReal (L / 2) ≤ (μHE[2] : Measure M) univ :=
    (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 key
  calc systole M ^ 2 ≤ ENNReal.ofReal L ^ 2 := by gcongr
    _ = 4 * (ENNReal.ofReal (L / 2) * ENNReal.ofReal (L / 2)) := by
        have hL0 : 0 ≤ L := dist_nonneg
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hL0,
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
    _ ≤ _ := by gcongr

/-- **The systolic inequality for the projective plane**: for a length space `M` homeomorphic to the
real projective plane whose two-dimensional Hausdorff measure has a Lipschitz volume bound, for
example a Riemannian manifold, `sys(M)² ≤ 4 area(M)`. (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Exercise 5.6.12, has the constant `16`.) -/
theorem systole_sq_le_of_homeomorph_realProjectivePlane {M : Type*} [EMetricSpace M]
    [IsLengthSpace M] [MeasurableSpace M] [BorelSpace M]
    (hM : HasLipschitzVolumeBound 2 (μHE[2] : Measure M)) (e : M ≃ₜ RealProjectiveSpace 2) :
    systole M ^ 2 ≤ 4 * (μHE[2] : Measure M) univ := by
  have hsc : SimplyConnectedSpace TwoSphere :=
    simplyConnectedSpace_of_homeomorph_sphere (.refl TwoSphere)
  let p : TwoSphere → M := e.symm ∘ RealProjectiveSpace.mk 2
  have hp : IsCoveringMap p := (RealProjectiveSpace.isCoveringMap_mk 2).homeomorph_comp e.symm
  exact @systole_sq_le_of_involution TwoSphere M (liftMetricSpace p hp.isLocalHomeomorph)
    (isLengthSpace_liftMetricSpace hp.isLocalHomeomorph) inferInstance hsc
    (simplyConnectedSpace_compl_singleton_of_homeomorph_sphere (.refl TwoSphere)) _ _ _ hM p hp
    (e.symm.surjective.comp (RealProjectiveSpace.mk_surjective 2))
    (isLocalIsometry_liftMetricSpace hp.isLocalHomeomorph) (fun x ↦ -x) continuous_neg
    (fun x ↦ congrArg e.symm (RealProjectiveSpace.mk_neg 2 x))
    (fun x h ↦ by
      have h1 : -(x : EuclideanSpace ℝ (Fin 3)) = x := congrArg Subtype.val h
      refine ne_zero_of_mem_sphere one_ne_zero x ?_
      ext i
      have h2 : -((x : EuclideanSpace ℝ (Fin 3)) i) = (x : EuclideanSpace ℝ (Fin 3)) i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h1
      exact neg_eq_self.1 h2)
    (fun x y h ↦ (RealProjectiveSpace.mk_eq_mk_iff 2 y x).1 (e.symm.injective h))

end TopComb.SystolicGeometry
