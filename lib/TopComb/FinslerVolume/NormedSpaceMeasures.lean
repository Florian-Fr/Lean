module

public import TopComb.FinslerVolume.FinslerComparison
import TopComb.MetricVolume.VolumeFunctional

/-!
# Finsler volumes from measures on normed spaces

Let every normed space `X` of dimension `n` carry a translation invariant Borel measure `W X`, such
that `W ℝⁿ` is Lebesgue measure and linear isomorphisms that do not increase norms do not increase
the measure (`IsNormedMeasureFamily`). Then there is a local Finsler volume functional that has the
values `W X` on normed spaces, and it is unique (`IsNormedMeasureFamily.exists_isFinslerVolume`,
`IsFinslerVolume.eq_of_normed`).

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Proposition 5.5.12
-/

@[expose] public section

open Manifold MeasureTheory Set Module
open scoped ENNReal NNReal Manifold ContDiff Pointwise

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

open FinslerSpace

/-- The conditions on a family of Borel measures on the normed spaces of dimension `n`. Since the
inverse of a linear isometry is an isometry, the condition `mono` implies that linear isometries
preserve the measures. All measures are finite on bounded sets and positive on nonempty open sets,
see `IsNormedMeasureFamily.apply_image`. -/
structure IsNormedMeasureFamily (n : ℕ)
    (W : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], @Measure X (borel X)) : Prop where
  /-- The measures are translation invariant. -/
  translation (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hX : finrank ℝ X = n) (a : X) (s : Set X) (hs : MeasurableSet[borel X] s) :
    W X ((fun x ↦ a + x) '' s) = W X s
  /-- The measure of the Euclidean space `ℝⁿ` is Lebesgue measure. -/
  euclidean (s : Set (𝔼 n)) (hs : MeasurableSet s) : W (𝔼 n) s = MeasureTheory.volume s
  /-- Linear isomorphisms that do not increase norms do not increase the measure. -/
  mono (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (hX : finrank ℝ X = n)
    (e : X ≃L[ℝ] Y) (he : ∀ v, ‖e v‖ ≤ ‖v‖) (s : Set X) (hs : MeasurableSet[borel X] s) :
    W Y (e '' s) ≤ W X s

namespace IsNormedMeasureFamily

variable {n : ℕ} {W : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X], @Measure X (borel X)}

theorem measurableSet_borel_iff {s : Set (𝔼 n)} :
    MeasurableSet[borel (𝔼 n)] s ↔ MeasurableSet s := by
  rw [borel_euclideanSpace_eq]

/-- Images of Borel sets under linear isomorphisms are Borel sets. -/
theorem measurableSet_image {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X ≃L[ℝ] Y) {s : Set X}
    (hs : MeasurableSet[borel X] s) : MeasurableSet[borel Y] (L '' s) :=
  MetricVolume.RiemannianSpace.measurableSet_borel_image L.toHomeomorph.isOpenEmbedding hs

/-- In linear coordinates every measure of the family is a multiple of Lebesgue measure. -/
theorem apply_image (hW : IsNormedMeasureFamily n W) {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (L : 𝔼 n ≃L[ℝ] X) {s : Set (𝔼 n)} (hs : MeasurableSet s) :
    W X (L '' s) = ENNReal.ofReal (W X (L '' unitCube n)).toReal * MeasureTheory.volume s := by
  have hfin : FiniteDimensional ℝ X := L.toLinearEquiv.finiteDimensional
  have hX : finrank ℝ X = n := L.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  let μ : @Measure (𝔼 n) (borel (𝔼 n)) := @Measure.map X (𝔼 n) (borel X) (borel (𝔼 n)) L.symm (W X)
  have hmeas : @Measurable X (𝔼 n) (borel X) (borel (𝔼 n)) L.symm :=
    L.symm.continuous.borel_measurable
  have hμ (s : Set (𝔼 n)) (hs : MeasurableSet[borel (𝔼 n)] s) : μ s = W X (L '' s) := by
    rw [Measure.map_apply hmeas hs]
    congr 1
    exact (L.toEquiv.image_eq_preimage_symm s).symm
  -- Comparison with the Euclidean space.
  set C : ℝ := ‖(L : 𝔼 n →L[ℝ] X)‖ + 1
  have hC : 0 < C := by positivity
  let D : 𝔼 n ≃L[ℝ] 𝔼 n := ContinuousLinearEquiv.smulLeft (Units.mk0 C⁻¹ (by positivity))
  have hD (x : 𝔼 n) : D x = C⁻¹ • x := rfl
  have hDs (x : 𝔼 n) : D.symm x = C • x := by
    rw [D.symm_apply_eq, hD, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  have hbound (s : Set (𝔼 n)) (hs : MeasurableSet[borel (𝔼 n)] s) :
      μ s ≤ ENNReal.ofReal (C ^ n) * lebesgueMeasure n s := by
    have h1 := hW.mono (𝔼 n) X finrank_euclideanSpace_fin (D.trans L) (fun v ↦ by
      rw [ContinuousLinearEquiv.trans_apply, hD, map_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC]
      refine ((L : 𝔼 n →L[ℝ] X).le_opNorm v).trans ?_
      gcongr
      linarith) (D.symm '' s) (measurableSet_image D.symm hs)
    have h2 : (D.trans L) '' (D.symm '' s) = L '' s := by
      rw [image_image]
      exact image_congr fun x _ ↦ congrArg L (D.apply_symm_apply x)
    have h3 : D.symm '' s = C • s := (image_congr fun x _ ↦ hDs x).trans image_smul
    rw [h2, hW.euclidean _ (measurableSet_borel_iff.1 (measurableSet_image D.symm hs)), h3,
      Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h1
    rw [hμ s hs]
    exact h1
  obtain ⟨c, hc⟩ := exists_eq_mul_volume (borel (𝔼 n)) (@BorelSpace.mk _ _ (borel (𝔼 n)) rfl) μ
    (fun a s hs ↦ by
      have hs' : MeasurableSet[borel (𝔼 n)] ((fun x ↦ a + x) '' s) :=
        MetricVolume.RiemannianSpace.measurableSet_borel_image
          (Homeomorph.addLeft a).isOpenEmbedding hs
      have h4 : L '' ((fun x ↦ a + x) '' s) = (fun x ↦ L a + x) '' (L '' s) := by
        rw [image_image, image_image]
        exact image_congr fun x _ ↦ map_add L a x
      rw [hμ _ hs', hμ s hs, h4]
      exact (hW.translation X hX (L a) _ (measurableSet_image L hs)).le)
    ENNReal.ofReal_ne_top hbound
  have hQ := measurableSet_borel_iff.2 (measurableSet_unitCube n)
  have h5 : μ (unitCube n) = c * MeasureTheory.volume (unitCube n) := hc _ hQ
  rw [volume_unitCube, mul_one, hμ _ hQ] at h5
  have hs' := measurableSet_borel_iff.2 hs
  rw [h5, ENNReal.coe_toReal, ENNReal.ofReal_coe_nnreal, ← hμ s hs']
  exact hc s hs'

theorem apply_image_unitCube_ne_top (hW : IsNormedMeasureFamily n W) {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : 𝔼 n ≃L[ℝ] X) : W X (L '' unitCube n) ≠ ⊤ := by
  rw [hW.apply_image L (measurableSet_unitCube n), volume_unitCube, mul_one]
  exact ENNReal.ofReal_ne_top

/-- Two linear coordinate systems with an inequality between the norms. -/
theorem toReal_apply_le (hW : IsNormedMeasureFamily n W) {X Y : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : 𝔼 n ≃L[ℝ] X)
    (L' : 𝔼 n ≃L[ℝ] Y) (h : ∀ v, ‖L' v‖ ≤ ‖L v‖) :
    (W Y (L' '' unitCube n)).toReal ≤ (W X (L '' unitCube n)).toReal := by
  have hfin : FiniteDimensional ℝ X := L.toLinearEquiv.finiteDimensional
  have hfin' : FiniteDimensional ℝ Y := L'.toLinearEquiv.finiteDimensional
  have hX : finrank ℝ X = n := L.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  refine ENNReal.toReal_mono (hW.apply_image_unitCube_ne_top L) ?_
  have h1 := hW.mono X Y hX (L.symm.trans L') (fun v ↦ by
    simpa using h (L.symm v)) (L '' unitCube n)
    (measurableSet_image L (measurableSet_borel_iff.2 (measurableSet_unitCube n)))
  have h2 : (L.symm.trans L') '' (L '' unitCube n) = L' '' unitCube n := by
    rw [image_image]
    exact image_congr fun x _ ↦ congrArg L' (L.symm_apply_apply x)
  rwa [h2] at h1

open Classical in
/-- The measure of the unit cube in the normed space `(ℝⁿ, p)`. -/
noncomputable def cubeVolume (W : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X],
    @Measure X (borel X)) (p : Seminorm ℝ (𝔼 n)) : ℝ :=
  if hp : IsDefinite p then
    letI := hp.exists_continuousLinearEquiv.choose_spec.choose
    letI := hp.exists_continuousLinearEquiv.choose_spec.choose_spec.choose
    (W hp.exists_continuousLinearEquiv.choose
      (hp.exists_continuousLinearEquiv.choose_spec.choose_spec.choose_spec.choose ''
        unitCube n)).toReal
  else 0

theorem cubeVolume_eq (hW : IsNormedMeasureFamily n W) {p : Seminorm ℝ (𝔼 n)} {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : 𝔼 n ≃L[ℝ] X) (hL : ∀ v, ‖L v‖ = p v) :
    cubeVolume W p = (W X (L '' unitCube n)).toReal := by
  have hp : IsDefinite p := fun v hv ↦ by
    rw [← hL, norm_eq_zero] at hv
    exact (map_eq_zero_iff L L.injective).1 hv
  rw [cubeVolume, dite_eq_left hp]
  let _ := hp.exists_continuousLinearEquiv.choose_spec.choose
  let _ := hp.exists_continuousLinearEquiv.choose_spec.choose_spec.choose
  have h := hp.exists_continuousLinearEquiv.choose_spec.choose_spec.choose_spec.choose_spec
  exact (hW.toReal_apply_le L _ fun v ↦ (h v).trans_le (hL v).ge).antisymm
    (hW.toReal_apply_le _ L fun v ↦ (hL v).trans_le (h v).ge)

/-- The measure of the unit cube is a volume of norms. -/
theorem isNormVolume_cubeVolume (hW : IsNormedMeasureFamily n W) :
    IsNormVolume (cubeVolume W : Seminorm ℝ (𝔼 n) → ℝ) where
  euclidean := by
    have h1 : (ContinuousLinearEquiv.refl ℝ (𝔼 n)) '' unitCube n = unitCube n := image_id _
    rw [hW.cubeVolume_eq (.refl ℝ (𝔼 n)) fun v ↦ rfl, h1,
      hW.euclidean _ (measurableSet_unitCube n), volume_unitCube, ENNReal.toReal_one]
  comp {p} hp {A} hA := by
    obtain ⟨X, _, _, L, hL⟩ := hp.exists_continuousLinearEquiv
    let T : 𝔼 n ≃L[ℝ] 𝔼 n := (LinearMap.equivOfDetNeZero A hA).toContinuousLinearEquiv
    have h1 : (T.trans L) '' unitCube n = L '' (A '' unitCube n) := by
      rw [image_image]
      rfl
    have h2 : MeasurableSet (A '' unitCube n) :=
      T.toHomeomorph.measurableEmbedding.measurableSet_image.2 (measurableSet_unitCube n)
    rw [hW.cubeVolume_eq (p := p.comp A) (T.trans L) fun v ↦ hL (A v), hW.cubeVolume_eq L hL, h1,
      hW.apply_image L h2, Measure.addHaar_image_linearMap, volume_unitCube, mul_one,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
  mono {p q} hp h := by
    obtain ⟨X, _, _, L, hL⟩ := hp.exists_continuousLinearEquiv
    obtain ⟨Y, _, _, L', hL'⟩ := (hp.mono h).exists_continuousLinearEquiv
    rw [hW.cubeVolume_eq L hL, hW.cubeVolume_eq L' hL']
    exact hW.toReal_apply_le L' L fun v ↦ by
      rw [hL, hL']
      exact h v

/-- **Measures on normed spaces extend to Finsler manifolds.** For a family of measures on the
normed spaces of dimension `n` there is a local Finsler volume functional that has the given values
on all normed spaces, written in linear coordinates (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Proposition 5.5.12). -/
theorem exists_isFinslerVolume (hW : IsNormedMeasureFamily n W) :
    ∃ V : ∀ M : FinslerSpace n, Measure M, IsFinslerVolume V ∧ IsLocalFinslerVolume V ∧
      ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (L : 𝔼 n ≃L[ℝ] X)
        (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p), (∀ v, ‖L v‖ = p v) →
        ∀ s : Set (𝔼 n), MeasurableSet s → V (.normed p hp) s = W X (L '' s) := by
  have hν := hW.isNormVolume_cubeVolume
  refine ⟨fun M ↦ M.finsler.volume (cubeVolume W), isFinslerVolume_volume hν,
    isLocalFinslerVolume_volume hν, fun X _ _ L p hp hL s hs ↦ ?_⟩
  exact (volume_normed hν hp hs).trans
    ((congrArg (fun a ↦ ENNReal.ofReal a * _) (hW.cubeVolume_eq L hL)).trans
      (hW.apply_image L hs).symm)

end IsNormedMeasureFamily

/-- Local Finsler volume functionals that agree on normed spaces are equal. -/
theorem IsFinslerVolume.eq_of_normed {n : ℕ} {V V' : ∀ M : FinslerSpace n, Measure M}
    (hV : IsFinslerVolume V) (hloc : IsLocalFinslerVolume V) (hV' : IsFinslerVolume V')
    (hloc' : IsLocalFinslerVolume V')
    (h : ∀ (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p) (s : Set (𝔼 n)), MeasurableSet s →
      V (.normed p hp) s = V' (.normed p hp) s) : V = V' := by
  have key (p : Seminorm ℝ (𝔼 n)) : normVolumeOf V p = normVolumeOf V' p := by
    rw [normVolumeOf, normVolumeOf]
    split_ifs with hp
    · rw [h p hp _ (measurableSet_unitCube n)]
    · rfl
  funext M
  rw [hV.eq_volume hloc M, hV'.eq_volume hloc' M, funext key]

end TopComb.FinslerVolume
