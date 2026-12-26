module

public import TopComb.FinslerVolume.CubeVolumes
public import TopComb.FinslerVolume.FinslerComparison
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Descriptions of the comass, ellipsoid and Holmes–Thompson volumes

* `comassVolume_mul_volume_eq`: for an affine cube `Q` of smallest volume that contains the unit
  ball of the norm, the comass volume of `Q` is `2ⁿ`.
* `inscribedVolume_mul_volume_eq`, `circumscribedVolume_mul_volume_eq`: the ellipsoid of largest
  volume in the unit ball, and the ellipsoid of smallest volume that contains it, have the volume of
  the Euclidean unit ball.
* `isLeast_inscribedVolume`, `isGreatest_circumscribedVolume`: the inscribed Euclidean volume of a
  norm `p` is the smallest volume of a Euclidean norm `≥ p`, and the circumscribed Euclidean
  volume is the largest volume of a Euclidean norm `≤ p`. A Euclidean norm on `ℝⁿ` is written as
  `x ↦ ‖L x‖`, and its volume is `|det L|`.
* `FinslerStructure.volume_holmesThompson_image`: in a local parametrization the Holmes–Thompson
  volume is the Lebesgue measure on `ℝⁿ × ℝⁿ` of the set of pairs `(x, ξ)` such that `ξ` is in the
  polar set of the unit ball at `x`, divided by the volume of the Euclidean unit ball.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Examples 5.5.14–5.5.16
-/

@[expose] public section

open Module Set Metric MeasureTheory Manifold
open scoped NNReal ENNReal RealInnerProductSpace Manifold ContDiff

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p : Seminorm ℝ (𝔼 n)}

/-! ### Sets of extremal volume -/

/-- **Comass volume.** Let `Q = A([-1, 1]ⁿ)` be an affine cube of smallest volume that contains the
unit ball of `p`. Then the comass volume of `Q` is `2ⁿ`. -/
theorem comassVolume_mul_volume_eq (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hA : LinearMap.det A ≠ 0)
    (hsub : p.closedBall 0 1 ⊆ A '' (cubeNorm n).closedBall 0 1)
    (hmin : ∀ A' : 𝔼 n →ₗ[ℝ] 𝔼 n, LinearMap.det A' ≠ 0 →
      p.closedBall 0 1 ⊆ A' '' (cubeNorm n).closedBall 0 1 →
      volume.real (A '' (cubeNorm n).closedBall 0 1) ≤
        volume.real (A' '' (cubeNorm n).closedBall 0 1)) :
    comassVolume p * volume.real (A '' (cubeNorm n).closedBall 0 1) = 2 ^ n := by
  have h := isLeast_volume_image (isDefinite_cubeNorm n) hp
  have h1 := h.unique ⟨⟨A, hA, hsub, rfl⟩, by
    rintro _ ⟨A', hA', hsub', rfl⟩
    exact hmin A' hA' hsub'⟩
  rw [← h1, volume_real_closedBall_cubeNorm, comassVolume,
    mul_div_cancel₀ _ (maxDet_pos (isDefinite_cubeNorm n) hp).ne']

/-- **Inscribed Euclidean volume.** The ellipsoid `A(B)` of largest volume in the unit ball of `p`
has the volume of the Euclidean unit ball `B`. -/
theorem inscribedVolume_mul_volume_eq (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hsub : A '' closedBall 0 1 ⊆ p.closedBall 0 1)
    (hmax : ∀ A' : 𝔼 n →ₗ[ℝ] 𝔼 n, A' '' closedBall 0 1 ⊆ p.closedBall 0 1 →
      volume.real (A' '' closedBall 0 1) ≤ volume.real (A '' closedBall 0 1)) :
    inscribedVolume p * volume.real (A '' closedBall 0 1) = euclideanBallVolume n := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have h := isGreatest_volume_image hE hp
  rw [closedBall_normSeminorm_eq] at h
  have h1 := h.unique ⟨⟨A, hsub, rfl⟩, by
    rintro _ ⟨A', hsub', rfl⟩
    exact hmax A' hsub'⟩
  rw [← h1, inscribedVolume, inv_mul_cancel_left₀ (maxDet_pos hp hE).ne']
  rfl

/-- **Circumscribed Euclidean volume.** The ellipsoid `A(B)` of smallest volume that contains the
unit ball of `p` has the volume of the Euclidean unit ball `B`. -/
theorem circumscribedVolume_mul_volume_eq (hp : IsDefinite p) {A : 𝔼 n →ₗ[ℝ] 𝔼 n}
    (hA : LinearMap.det A ≠ 0) (hsub : p.closedBall 0 1 ⊆ A '' closedBall 0 1)
    (hmin : ∀ A' : 𝔼 n →ₗ[ℝ] 𝔼 n, LinearMap.det A' ≠ 0 →
      p.closedBall 0 1 ⊆ A' '' closedBall 0 1 →
      volume.real (A '' closedBall 0 1) ≤ volume.real (A' '' closedBall 0 1)) :
    circumscribedVolume p * volume.real (A '' closedBall 0 1) = euclideanBallVolume n := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  have h := isLeast_volume_image hE hp
  rw [closedBall_normSeminorm_eq] at h
  have h1 := h.unique ⟨⟨A, hA, hsub, rfl⟩, by
    rintro _ ⟨A', hA', hsub', rfl⟩
    exact hmin A' hA' hsub'⟩
  rw [← h1, circumscribedVolume, mul_div_cancel₀ _ (maxDet_pos hE hp).ne']
  rfl

/-- A linear map with `p(x) ≤ ‖L x‖` for a norm `p` has a nonzero determinant. -/
theorem det_ne_zero_of_le_norm (hp : IsDefinite p) {L : 𝔼 n →ₗ[ℝ] 𝔼 n} (h : ∀ x, p x ≤ ‖L x‖) :
    LinearMap.det L ≠ 0 := by
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun x hx ↦ hp x
    (le_antisymm ((h x).trans_eq (by rw [hx, norm_zero])) (apply_nonneg p x))
  exact ((LinearMap.isUnit_iff_isUnit_det L).1 ((LinearMap.isUnit_iff_ker_eq_bot L).2
    (LinearMap.ker_eq_bot.2 hinj))).ne_zero

/-- **The inscribed Euclidean volume** of a norm `p` is the smallest volume of a Euclidean norm that
is greater than or equal to `p`. -/
theorem isLeast_inscribedVolume (hp : IsDefinite p) :
    IsLeast {r | ∃ L : 𝔼 n →ₗ[ℝ] 𝔼 n, (∀ x, p x ≤ ‖L x‖) ∧ r = |LinearMap.det L|}
      (inscribedVolume p) := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  constructor
  · obtain ⟨A, hA, h1, h2, -⟩ := exists_maxDet hp hE
    have hA0 : LinearMap.det A ≠ 0 := abs_pos.1 (h1.symm ▸ h2)
    obtain ⟨L, hAL, -, hL⟩ := exists_inverse hA0
    refine ⟨L, fun x ↦ ?_, by rw [hL, abs_inv, h1, inscribedVolume]⟩
    have h3 := hA (L x)
    rwa [Seminorm.comp_apply, ← LinearMap.comp_apply A, hAL] at h3
  · rintro _ ⟨L, hL, rfl⟩
    have hL0 := det_ne_zero_of_le_norm hp hL
    obtain ⟨A, hLA, -, hA⟩ := exists_inverse hL0
    have h1 := abs_det_le_maxDet hp hE (L := A) fun x ↦ by
      have h2 := hL (A x)
      rwa [← LinearMap.comp_apply L, hLA] at h2
    rw [hA, abs_inv] at h1
    exact inv_le_of_inv_le₀ (abs_pos.2 hL0) h1

/-- **The circumscribed Euclidean volume** of a norm `p` is the largest volume of a Euclidean
(semi)norm that is less than or equal to `p`. -/
theorem isGreatest_circumscribedVolume (hp : IsDefinite p) :
    IsGreatest {r | ∃ L : 𝔼 n →ₗ[ℝ] 𝔼 n, (∀ x, ‖L x‖ ≤ p x) ∧ r = |LinearMap.det L|}
      (circumscribedVolume p) := by
  have hE := IsDefinite.normSeminorm (𝔼 n)
  constructor
  · obtain ⟨L, hL, h1, -⟩ := exists_maxDet hE hp
    exact ⟨L, hL, h1.symm⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact abs_det_le_maxDet hE hp hL

/-! ### The Holmes–Thompson volume and the unit co-ball bundle -/

namespace FinslerStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (𝔼 n) M] [IsManifold (𝓡 n) ∞ M]

/-- The set of the pairs `(x, ξ)` such that `x ∈ s` and the covector `ξ` has at most the norm `1`
with respect to the norm that is dual to `Φ ∘ dφₓ`. Covectors on `ℝⁿ` are written as vectors. -/
def coBall (Φ : FinslerStructure (𝔼 n) M) (φ : 𝔼 n → M) (s : Set (𝔼 n)) : Set (𝔼 n × 𝔼 n) :=
  {z | z.1 ∈ s ∧ z.2 ∈ polarBall (Φ.read φ z.1)}

/-- **The Holmes–Thompson volume is the projection of the symplectic volume** of the unit co-ball
bundle. In a local parametrization `φ` of the manifold, with the corresponding coordinates `(x, ξ)`
of the cotangent bundle, the symplectic volume is a constant multiple of the Lebesgue measure
`dx dξ`. -/
theorem volume_holmesThompson_image [T2Space M] [LindelofSpace M] [MeasurableSpace M]
    [BorelSpace M] (Φ : FinslerStructure (𝔼 n) M) {φ : 𝔼 n → M} {Ω s : Set (𝔼 n)}
    (hΩ : IsOpen Ω) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) 1 φ Ω)
    (hd : ∀ x ∈ Ω, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ x)) (hinj : InjOn φ Ω)
    (hs : MeasurableSet s) (hsΩ : s ⊆ Ω) :
    Φ.volume holmesThompsonVolume (φ '' s) =
      (ENNReal.ofReal (euclideanBallVolume n))⁻¹ *
        (MeasureTheory.volume : Measure (𝔼 n)).prod MeasureTheory.volume (Φ.coBall φ s) := by
  have hF := Φ.isFinsler_read hΩ hφ hd
  -- The set of all pairs over `Ω` is relatively closed.
  have hmeas : MeasurableSet (Φ.coBall φ s) := by
    have hcl (v : 𝔼 n) : ContinuousOn (fun z : 𝔼 n × 𝔼 n ↦ ⟪z.2, v⟫ - Φ.read φ z.1 v)
        (Ω ×ˢ univ) := by
      refine ContinuousOn.sub (by fun_prop) ?_
      exact hF.continuousOn.comp (f := fun z : 𝔼 n × 𝔼 n ↦ (z.1, v)) (by fun_prop)
        fun z hz ↦ ⟨hz.1, mem_univ _⟩
    have hopen : IsOpen (⋃ v : 𝔼 n, Ω ×ˢ univ ∩
        (fun z : 𝔼 n × 𝔼 n ↦ ⟪z.2, v⟫ - Φ.read φ z.1 v) ⁻¹' Ioi 0) :=
      isOpen_iUnion fun v ↦ (hcl v).isOpen_inter_preimage (hΩ.prod isOpen_univ) isOpen_Ioi
    have hset : Φ.coBall φ s = (s ×ˢ univ) \ ⋃ v : 𝔼 n, Ω ×ˢ univ ∩
        (fun z : 𝔼 n × 𝔼 n ↦ ⟪z.2, v⟫ - Φ.read φ z.1 v) ⁻¹' Ioi 0 := by
      ext z
      simp only [coBall, mem_ofPred_eq, mem_sdiff, mem_prod, mem_univ, and_true, mem_iUnion,
        mem_inter_iff, mem_preimage, mem_Ioi, sub_pos, not_exists, not_and, not_lt]
      refine and_congr_right fun hz ↦ ?_
      rw [mem_polarBall_iff (Φ.isDefinite_read (hd _ (hsΩ hz)))]
      exact forall_congr' fun v ↦ ⟨fun h _ ↦ h, fun h ↦ h (hsΩ hz)⟩
    rw [hset]
    exact (hs.prod .univ).diff hopen.measurableSet
  have hslice (x : 𝔼 n) : MeasureTheory.volume (Prod.mk x ⁻¹' Φ.coBall φ s) =
      s.indicator (fun x ↦ MeasureTheory.volume (polarBall (Φ.read φ x))) x := by
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      congr 1
      ext ξ
      simp [coBall, hx]
    · rw [indicator_of_notMem hx]
      have h : Prod.mk x ⁻¹' Φ.coBall φ s = ∅ := by
        ext ξ
        simp [coBall, hx]
      rw [h, measure_empty]
  have hα : ENNReal.ofReal (euclideanBallVolume n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (euclideanBallVolume_pos n)).ne'
  rw [Measure.prod_apply hmeas, lintegral_congr hslice, lintegral_indicator hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hα),
    Φ.volume_image isNormVolume_holmesThompsonVolume hs (hinj.mono hsΩ)
      (fun x hx ↦ (hφ.contMDiffAt (hΩ.mem_nhds (hsΩ hx))).mdifferentiableAt one_ne_zero)
      fun x hx ↦ hd x (hsΩ hx)]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  have hp := Φ.isDefinite_read (hd x (hsΩ hx))
  change ENNReal.ofReal (holmesThompsonVolume (Φ.read φ x)) = _
  rw [holmesThompsonVolume, ENNReal.ofReal_div_of_pos (euclideanBallVolume_pos n), Measure.real,
    ENNReal.ofReal_toReal (volume_polarBall_ne_top hp), ENNReal.div_eq_inv_mul]

end FinslerStructure

end TopComb.FinslerVolume
