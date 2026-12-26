module

public import TopComb.FinslerVolume.FinslerMeasure
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Geometry.Manifold.ChartedSpace
import TopComb.MetricVolume.VolumeFunctional

/-!
# Finsler volume functionals

A Finsler volume functional of dimension `n` associates with every Finsler manifold of dimension
`n` a Borel measure on it, such that

* on the Euclidean space `ℝⁿ` it is Lebesgue measure, and
* a diffeomorphism that does not increase distances does not increase volumes

(`IsFinslerVolume`). It is *local* if the measure of a subset of an open set `U` is the same in the
manifold and in `U` with the restricted structure (`IsLocalFinslerVolume`).

## Main results

* `IsFinslerVolume.apply_normedSpace`: on a normed space `(ℝⁿ, p)` a Finsler volume functional is
  `ν(p)` times Lebesgue measure, where `ν(p)` is the volume of the unit cube (`normVolumeOf`).
* `IsFinslerVolume.isNormVolume_normVolumeOf`: the function `ν` is a volume of norms.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Sections 5.5.3 and 5.5.4
-/

@[expose] public section

open Bundle Manifold MeasureTheory Set Filter Module TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold Topology ContDiff Pointwise

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

/-- A Finsler manifold of dimension `n`: a Hausdorff Lindelöf space with a smooth atlas modelled on
`ℝⁿ` (without boundary) and a Finsler structure. -/
structure FinslerSpace (n : ℕ) where
  /-- The set of points. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [lindelofSpace : LindelofSpace carrier]
  [chartedSpace : ChartedSpace (𝔼 n) carrier]
  [isManifold : IsManifold (𝓡 n) ∞ carrier]
  /-- The norms on the tangent spaces. -/
  finsler : FinslerStructure (𝔼 n) carrier

namespace FinslerSpace

variable {n : ℕ}

instance : CoeSort (FinslerSpace n) Type := ⟨carrier⟩

attribute [instance] topologicalSpace t2Space lindelofSpace chartedSpace isManifold

variable (M : FinslerSpace n)

instance : MeasurableSpace M := borel M

instance : BorelSpace M := ⟨rfl⟩

instance : SecondCountableTopology M := ChartedSpace.secondCountable_of_lindelof (𝔼 n) M

/-- An open subset of a Finsler manifold, with the restricted structure. Its distance is the infimum
of the lengths of curves in the subset. -/
noncomputable def openSubset (U : Opens M) : FinslerSpace n where
  carrier := U
  finsler := M.finsler.comap Subtype.val contMDiff_subtype_val
    TauCeti.Manifold.mfderiv_subtype_val_injective

/-- The Finsler structure of a normed space `(ℝⁿ, p)`: the norm `p` on every tangent space. -/
noncomputable def constStructure {p : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) :
    FinslerStructure (𝔼 n) (𝔼 n) where
  norm _ := p
  definite _ := hp
  continuous := hp.continuous.comp
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous)

/-- The normed space `(ℝⁿ, p)`. -/
noncomputable def normed (p : Seminorm ℝ (𝔼 n)) (hp : IsDefinite p) : FinslerSpace n where
  carrier := 𝔼 n
  finsler := constStructure hp

/-- The Euclidean space `ℝⁿ`. -/
noncomputable def euclidean (n : ℕ) : FinslerSpace n :=
  normed (normSeminorm ℝ (𝔼 n)) (IsDefinite.normSeminorm _)

end FinslerSpace

open FinslerSpace

/-- The conditions on a **Finsler volume functional** `V`, a function that associates with every
Finsler manifold of dimension `n` a Borel measure on it. -/
structure IsFinslerVolume {n : ℕ} (V : ∀ M : FinslerSpace n, Measure M) : Prop where
  /-- On the Euclidean space `ℝⁿ` the functional is Lebesgue measure. -/
  euclidean (s : Set (𝔼 n)) (hs : MeasurableSet s) :
    V (.euclidean n) s = MeasureTheory.volume s
  /-- The functional is monotone: a diffeomorphism that does not increase distances does not
  increase volumes. -/
  mono {M N : FinslerSpace n} (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hf : ∀ x y, N.finsler.edist (f x) (f y) ≤ M.finsler.edist x y) (s : Set M)
    (hs : MeasurableSet s) : V N (f '' s) ≤ V M s

/-- The functional `V` is *local*: the measure of a subset of an open set `U` is the same in the
manifold and in `U` with the restricted structure. -/
def IsLocalFinslerVolume {n : ℕ} (V : ∀ M : FinslerSpace n, Measure M) : Prop :=
  ∀ (M : FinslerSpace n) (U : Opens M) (s : Set (M.openSubset U)), MeasurableSet s →
    V (M.openSubset U) s = V M (Subtype.val '' s)

/-- The unit cube `[0, 1]ⁿ`. -/
def unitCube (n : ℕ) : Set (𝔼 n) := WithLp.ofLp ⁻¹' Icc (0 : Fin n → ℝ) 1

theorem measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measurable measurableSet_Icc

theorem volume_unitCube (n : ℕ) : MeasureTheory.volume (unitCube n) = 1 := by
  rw [unitCube, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

open Classical in
/-- The volume of the unit cube `[0, 1]ⁿ` in the normed space `(ℝⁿ, p)`. -/
noncomputable def normVolumeOf {n : ℕ} (V : ∀ M : FinslerSpace n, Measure M)
    (p : Seminorm ℝ (𝔼 n)) : ℝ :=
  if hp : IsDefinite p then (V (.normed p hp) (unitCube n)).toReal else 0

theorem borel_euclideanSpace_eq (n : ℕ) :
    (WithLp.measurableSpace 2 (Fin n → ℝ) : MeasurableSpace (𝔼 n)) = borel (𝔼 n) :=
  BorelSpace.measurable_eq

/-- Lebesgue measure on `ℝⁿ`, with the measurable sets of the product. -/
noncomputable abbrev lebesgueMeasure (n : ℕ) : Measure (𝔼 n) := MeasureTheory.volume

/-- A translation invariant measure on `ℝⁿ` that is bounded by a multiple of Lebesgue measure is a
multiple of Lebesgue measure. -/
theorem exists_eq_mul_volume {n : ℕ} (m : MeasurableSpace (𝔼 n)) (hm : @BorelSpace (𝔼 n) _ m)
    (μ : @Measure (𝔼 n) m) (h1 : ∀ a s, MeasurableSet s → μ ((fun x ↦ a + x) '' s) ≤ μ s)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (h2 : ∀ s, MeasurableSet s → μ s ≤ C * lebesgueMeasure n s) :
    ∃ c : ℝ≥0, ∀ s, MeasurableSet s → μ s = c * lebesgueMeasure n s := by
  obtain rfl : m = WithLp.measurableSpace 2 (Fin n → ℝ) :=
    hm.measurable_eq.trans (borel_euclideanSpace_eq n).symm
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK ↦ (h2 K hK.measurableSet).trans_lt
    (ENNReal.mul_lt_top hC.lt_top hK.measure_lt_top)⟩
  have h3 (a : 𝔼 n) (s : Set (𝔼 n)) (hs : MeasurableSet s) :
      μ ((fun x ↦ a + x) '' s) = μ s := by
    refine (h1 a s hs).antisymm ?_
    have h4 := h1 (-a) ((fun x ↦ a + x) '' s)
      ((measurableEmbedding_addLeft a).measurableSet_image.2 hs)
    rw [image_image] at h4
    simpa using h4
  have : μ.IsAddLeftInvariant := ⟨fun a ↦ by
    ext s hs
    rw [Measure.map_apply (measurable_const_add a) hs, ← h3 a _ (measurable_const_add a hs)]
    congr 1
    exact image_preimage_eq s (add_left_surjective a)⟩
  refine ⟨Measure.addHaarScalarFactor μ MeasureTheory.volume, fun s _ ↦ ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ MeasureTheory.volume]
  rfl

section Normed

variable {n : ℕ} {V : ∀ M : FinslerSpace n, Measure M} {p q : Seminorm ℝ (𝔼 n)}

/-- A diffeomorphism whose differentials do not increase norms does not increase volumes. -/
theorem IsFinslerVolume.mono_of_norm (hV : IsFinslerVolume V) {M N : FinslerSpace n}
    (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hf : ∀ x v, N.finsler.norm (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ M.finsler.norm x v)
    {s : Set M} (hs : MeasurableSet s) : V N (f '' s) ≤ V M s :=
  hV.mono f (M.finsler.edist_le_of_norm_mfderiv_le N.finsler
    (f.contMDiff.of_le (by simp)) hf) s hs

/-- An affine isomorphism `x ↦ a + L x`, as a diffeomorphism. -/
noncomputable def affineDiffeomorph (a : 𝔼 n) (L : 𝔼 n ≃L[ℝ] 𝔼 n) : 𝔼 n ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝔼 n where
  toFun x := a + L x
  invFun x := L.symm (-a + x)
  left_inv x := by simp
  right_inv x := by simp
  contMDiff_toFun := (contDiff_const.add L.contDiff).contMDiff
  contMDiff_invFun := (L.symm.contDiff.comp (contDiff_const.add contDiff_id)).contMDiff

/-- An affine isomorphism that does not increase norms does not increase volumes. -/
theorem IsFinslerVolume.apply_affine_le (hV : IsFinslerVolume V) (hp : IsDefinite p)
    (hq : IsDefinite q) (a : 𝔼 n) (L : 𝔼 n ≃L[ℝ] 𝔼 n) (h : ∀ v, q (L v) ≤ p v) {s : Set (𝔼 n)}
    (hs : MeasurableSet[borel (𝔼 n)] s) :
    V (.normed q hq) ((fun x : 𝔼 n ↦ a + L x) '' s : Set (𝔼 n)) ≤ V (.normed p hp) s := by
  let f : normed p hp ≃ₘ⟮𝓡 n, 𝓡 n⟯ normed q hq := affineDiffeomorph a L
  refine hV.mono_of_norm f (fun x v ↦ ?_) hs
  have h1 : HasFDerivAt (affineDiffeomorph a L) (L : 𝔼 n →L[ℝ] 𝔼 n) x :=
    L.hasFDerivAt.const_add a
  have h2 : mfderiv (𝓡 n) (𝓡 n) (affineDiffeomorph a L) x = (L : 𝔼 n →L[ℝ] 𝔼 n) :=
    mfderiv_eq_fderiv.trans h1.fderiv
  refine le_trans (le_of_eq ?_) (h v)
  exact congrArg (fun T : 𝔼 n →L[ℝ] 𝔼 n ↦ q (T v)) h2

/-- **The volume of a normed space.** On `(ℝⁿ, p)` a Finsler volume functional is Lebesgue measure
multiplied by the volume of the unit cube. -/
theorem IsFinslerVolume.apply_normedSpace (hV : IsFinslerVolume V) (hp : IsDefinite p)
    {s : Set (𝔼 n)} (hs : MeasurableSet s) :
    V (.normed p hp) s = ENNReal.ofReal (normVolumeOf V p) * MeasureTheory.volume s := by
  have hborel : ∀ {s : Set (𝔼 n)}, MeasurableSet s ↔ MeasurableSet[borel (𝔼 n)] s := fun {s} ↦ by
    rw [BorelSpace.measurable_eq (α := 𝔼 n)]
  obtain ⟨c, hc, C, hC, hb⟩ := hp.exists_bounds
  let L : 𝔼 n ≃L[ℝ] 𝔼 n := ContinuousLinearEquiv.smulLeft (Units.mk0 C⁻¹ (by positivity))
  have hL (x : 𝔼 n) : L x = C⁻¹ • x := rfl
  have hLs (x : 𝔼 n) : L.symm x = C • x := by
    rw [L.symm_apply_eq, hL, smul_smul, inv_mul_cancel₀ hC.ne', one_smul]
  obtain ⟨c, hc⟩ := exists_eq_mul_volume (borel (𝔼 n))
    (@BorelSpace.mk _ _ (borel (𝔼 n)) rfl) (V (.normed p hp))
    (fun a s hs ↦ hV.apply_affine_le hp hp a (.refl ℝ _) (fun v ↦ le_rfl) hs)
    (C := ENNReal.ofReal (C ^ n)) ENNReal.ofReal_ne_top fun s hs ↦ by
      have hs0 : MeasurableSet s := hborel.2 hs
      have hs' : MeasurableSet (L.symm '' s) :=
        (L.symm.toHomeomorph.measurableEmbedding.measurableSet_image).2 hs0
      have h1 := hV.apply_affine_le (IsDefinite.normSeminorm (𝔼 n)) hp 0 L (fun v ↦ by
        rw [hL, map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hC]
        exact (hb v).2) (hborel.1 hs')
      have h2 : (fun x ↦ 0 + L x) '' (L.symm '' s) = s := by
        simp [image_image]
      rw [h2] at h1
      refine (h1.trans_eq (hV.euclidean _ hs')).trans_eq ?_
      have h3 : L.symm '' s = C • s := (image_congr fun x _ ↦ hLs x).trans image_smul
      rw [h3, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  have h1 : V (.normed p hp) (unitCube n) = c * MeasureTheory.volume (unitCube n) :=
    hc _ (hborel.1 (measurableSet_unitCube n))
  rw [volume_unitCube, mul_one] at h1
  rw [normVolumeOf, dite_eq_left hp, h1, ENNReal.coe_toReal, ENNReal.ofReal_coe_nnreal]
  exact hc s (hborel.1 hs)

theorem normVolumeOf_nonneg (V : ∀ M : FinslerSpace n, Measure M) (p : Seminorm ℝ (𝔼 n)) :
    0 ≤ normVolumeOf V p := by
  rw [normVolumeOf]
  split_ifs
  exacts [ENNReal.toReal_nonneg, le_rfl]

/-- The volume of the unit cube is a volume of norms. -/
theorem IsFinslerVolume.isNormVolume_normVolumeOf (hV : IsFinslerVolume V) :
    IsNormVolume (normVolumeOf V) := by
  have hborel : ∀ {s : Set (𝔼 n)}, MeasurableSet s ↔ MeasurableSet[borel (𝔼 n)] s := fun {s} ↦ by
    rw [BorelSpace.measurable_eq (α := 𝔼 n)]
  have hQ := measurableSet_unitCube n
  have key {p q : Seminorm ℝ (𝔼 n)} (hp : IsDefinite p) (hq : IsDefinite q) (L : 𝔼 n ≃L[ℝ] 𝔼 n)
      (h : ∀ v, q (L v) ≤ p v) :
      |LinearMap.det (L : 𝔼 n →ₗ[ℝ] 𝔼 n)| * normVolumeOf V q ≤ normVolumeOf V p := by
    have h1 := hV.apply_affine_le hp hq 0 L h (hborel.1 hQ)
    have h2 : (fun x ↦ 0 + L x) '' unitCube n = (L : 𝔼 n →ₗ[ℝ] 𝔼 n) '' unitCube n := by
      simp
    have h3 : MeasurableSet ((L : 𝔼 n →ₗ[ℝ] 𝔼 n) '' unitCube n) :=
      (L.toHomeomorph.measurableEmbedding.measurableSet_image).2 hQ
    rw [h2, hV.apply_normedSpace hq h3, hV.apply_normedSpace hp hQ, volume_unitCube,
      Measure.addHaar_image_linearMap, volume_unitCube, mul_one, mul_one, mul_comm,
      ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (normVolumeOf_nonneg V p)] at h1
    exact h1
  refine ⟨?_, fun {p} hp {A} hA ↦ ?_, fun {p q} hp h ↦ ?_⟩
  · have h1 := hV.euclidean _ hQ
    rw [volume_unitCube] at h1
    rw [normVolumeOf, dite_eq_left (IsDefinite.normSeminorm (𝔼 n))]
    exact (congrArg ENNReal.toReal h1).trans ENNReal.toReal_one
  · let L : 𝔼 n ≃L[ℝ] 𝔼 n := (LinearMap.equivOfDetNeZero A hA).toContinuousLinearEquiv
    have hLA (x : 𝔼 n) : L x = A x := rfl
    have hpA := hp.comp (injective_of_det_ne_zero hA)
    have h1 := key hpA hp L fun v ↦ le_rfl
    have h2 := key hp hpA L.symm fun v ↦ by
      rw [Seminorm.comp_apply, ← hLA, L.apply_symm_apply]
    have h3 : |LinearMap.det (L.symm : 𝔼 n →ₗ[ℝ] 𝔼 n)| = |LinearMap.det A|⁻¹ := by
      rw [← abs_inv]
      congr 1
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← LinearMap.det_comp, ← LinearMap.det_id (M := 𝔼 n) (A := ℝ)]
      congr 1
      ext1 x
      exact L.symm_apply_apply x
    rw [h3, inv_mul_le_iff₀ (abs_pos.2 hA)] at h2
    exact h2.antisymm h1
  · have h1 := key (hp.mono h) hp (.refl ℝ _) h
    have h2 : LinearMap.det ((ContinuousLinearEquiv.refl ℝ (𝔼 n) : 𝔼 n ≃L[ℝ] 𝔼 n) :
        𝔼 n →ₗ[ℝ] 𝔼 n) = 1 := LinearMap.det_id
    rwa [h2, abs_one, one_mul] at h1

end Normed

end TopComb.FinslerVolume
