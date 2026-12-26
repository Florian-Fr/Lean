module

public import TopComb.FinslerVolume.NormVolume
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Volumes of norms from the volume of balls and of polar sets

Let `p` be a norm on `ℝⁿ` with closed unit ball `B`, and let `αₙ` be the volume of the Euclidean
unit ball (`euclideanBallVolume n`).

* `busemannVolume p = αₙ / vol B`: the volume for which `B` has the measure `αₙ`.
* `holmesThompsonVolume p = vol B° / αₙ`, where `B° = {x | ⟪x, y⟫ ≤ 1 for all y ∈ B}` is the polar
  set (`polarBall`).

Both are volumes of norms (`isNormVolume_busemannVolume`, `isNormVolume_holmesThompsonVolume`).

The volumes that are defined with largest determinants are described by sets of extremal volume:

* `isLeast_volume_image`: among the images `A(K)` of the unit ball `K` of a norm `q` under linear
  automorphisms `A` with `B ⊆ A(K)`, the smallest volume is `vol K / maxDet q p`;
* `isGreatest_volume_image`: among the images `A(K) ⊆ B` the largest volume is
  `maxDet p q · vol K`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Section 5.5.3
-/

@[expose] public section

open Module Set Metric MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace TopComb.FinslerVolume

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {p q : Seminorm ℝ (𝔼 n)}

/-! ### Unit balls -/

/-- A norm is at most another one if and only if its unit ball contains the other unit ball. -/
theorem le_iff_closedBall_subset (hp : IsDefinite p) :
    q ≤ p ↔ p.closedBall 0 1 ⊆ q.closedBall 0 1 := by
  simp only [subset_def, Seminorm.mem_closedBall_zero]
  refine ⟨fun h x hx ↦ (h x).trans hx, fun h x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' := hp.pos hx
    have h1 := h ((p x)⁻¹ • x) (by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx'.ne'])
    rwa [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hx', mul_one] at h1

/-- The unit ball of a norm is a neighbourhood of `0`, and it is bounded. -/
theorem exists_ball_subset_closedBall (hp : IsDefinite p) :
    ∃ r > 0, ∃ R, ball (0 : 𝔼 n) r ⊆ p.closedBall 0 1 ∧ p.closedBall 0 1 ⊆ closedBall 0 R := by
  obtain ⟨c, hc, C, hC, h⟩ := hp.exists_bounds
  refine ⟨C⁻¹, by positivity, c⁻¹, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Seminorm.mem_closedBall_zero]
    rw [mem_ball_zero_iff] at hx
    calc p x ≤ C * ‖x‖ := (h x).2
      _ ≤ C * C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC.ne'
  · rw [Seminorm.mem_closedBall_zero] at hx
    rw [mem_closedBall_zero_iff, ← mul_one c⁻¹, le_inv_mul_iff₀ hc]
    exact (h x).1.trans hx

theorem volume_closedBall_ne_top (hp : IsDefinite p) : volume (p.closedBall 0 1) ≠ ∞ := by
  obtain ⟨-, -, R, -, h⟩ := exists_ball_subset_closedBall hp
  exact ((measure_mono h).trans_lt measure_closedBall_lt_top).ne

theorem volume_closedBall_pos (hp : IsDefinite p) : 0 < volume.real (p.closedBall 0 1) := by
  obtain ⟨r, hr, -, h, -⟩ := exists_ball_subset_closedBall hp
  exact ENNReal.toReal_pos ((measure_ball_pos volume 0 hr).trans_le (measure_mono h)).ne'
    (volume_closedBall_ne_top hp)

/-- The volume `αₙ` of the closed Euclidean unit ball in `ℝⁿ`. -/
noncomputable def euclideanBallVolume (n : ℕ) : ℝ := volume.real (closedBall (0 : 𝔼 n) 1)

theorem closedBall_normSeminorm_eq :
    (normSeminorm ℝ (𝔼 n)).closedBall 0 1 = Metric.closedBall 0 1 := by
  rw [closedBall_normSeminorm]

theorem euclideanBallVolume_pos (n : ℕ) : 0 < euclideanBallVolume n := by
  rw [euclideanBallVolume, ← closedBall_normSeminorm_eq]
  exact volume_closedBall_pos (IsDefinite.normSeminorm _)

theorem volume_real_image (A : 𝔼 n →ₗ[ℝ] 𝔼 n) (s : Set (𝔼 n)) :
    volume.real (A '' s) = |LinearMap.det A| * volume.real s := by
  rw [Measure.real, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]

/-! ### Extremal images of a unit ball -/

/-- The image of the unit ball of `q` under a linear automorphism is the unit ball of `q ∘ A⁻¹`. -/
theorem image_closedBall_eq {A B : 𝔼 n →ₗ[ℝ] 𝔼 n} (hAB : A ∘ₗ B = LinearMap.id)
    (hBA : B ∘ₗ A = LinearMap.id) :
    A '' q.closedBall 0 1 = (q.comp B).closedBall 0 1 := by
  ext x
  simp only [mem_image, Seminorm.mem_closedBall_zero, Seminorm.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← LinearMap.comp_apply, hBA]
  · exact fun h ↦ ⟨B x, h, by rw [← LinearMap.comp_apply, hAB, LinearMap.id_apply]⟩

/-- **Circumscribed images.** Let `K` be the unit ball of the norm `q` and `B` the unit ball of `p`.
Among the sets `A(K) ⊇ B`, where `A` is a linear automorphism, there is one of smallest volume, and
its volume is `vol K / maxDet q p`. -/
theorem isLeast_volume_image (hq : IsDefinite q) (hp : IsDefinite p) :
    IsLeast {v | ∃ A : 𝔼 n →ₗ[ℝ] 𝔼 n, LinearMap.det A ≠ 0 ∧
      p.closedBall 0 1 ⊆ A '' q.closedBall 0 1 ∧ v = volume.real (A '' q.closedBall 0 1)}
      (volume.real (q.closedBall 0 1) / maxDet q p) := by
  have hK := volume_closedBall_pos hq
  constructor
  · obtain ⟨L, hL, h1, h2, -⟩ := exists_maxDet hq hp
    have hL0 : LinearMap.det L ≠ 0 := abs_pos.1 (h1.symm ▸ h2)
    obtain ⟨A, hLA, hAL, hA⟩ := exists_inverse hL0
    refine ⟨A, by rw [hA]; exact inv_ne_zero hL0, ?_, ?_⟩
    · rw [image_closedBall_eq hAL hLA]
      exact (le_iff_closedBall_subset hp).1 hL
    · rw [volume_real_image, hA, abs_inv, h1, div_eq_inv_mul]
  · rintro _ ⟨A, hA, hsub, rfl⟩
    obtain ⟨L, hAL, hLA, hL⟩ := exists_inverse hA
    rw [image_closedBall_eq hAL hLA] at hsub
    have h := abs_det_le_maxDet hq hp ((le_iff_closedBall_subset hp).2 hsub)
    rw [volume_real_image, div_le_iff₀ (maxDet_pos hq hp)]
    have hA' : 0 < |LinearMap.det A| := abs_pos.2 hA
    rw [hL, abs_inv, inv_le_iff_one_le_mul₀' hA'] at h
    calc volume.real (q.closedBall 0 1) = 1 * volume.real (q.closedBall 0 1) := (one_mul _).symm
      _ ≤ |LinearMap.det A| * maxDet q p * volume.real (q.closedBall 0 1) := by gcongr
      _ = _ := by ring

/-- **Inscribed images.** Let `K` be the unit ball of the norm `q` and `B` the unit ball of `p`.
Among the sets `A(K) ⊆ B`, where `A` is a linear map, there is one of largest volume, and its volume
is `maxDet p q · vol K`. -/
theorem isGreatest_volume_image (hq : IsDefinite q) (hp : IsDefinite p) :
    IsGreatest {v | ∃ A : 𝔼 n →ₗ[ℝ] 𝔼 n, A '' q.closedBall 0 1 ⊆ p.closedBall 0 1 ∧
      v = volume.real (A '' q.closedBall 0 1)} (maxDet p q * volume.real (q.closedBall 0 1)) := by
  have key (A : 𝔼 n →ₗ[ℝ] 𝔼 n) :
      A '' q.closedBall 0 1 ⊆ p.closedBall 0 1 ↔ p.comp A ≤ q := by
    rw [le_iff_closedBall_subset hq, image_subset_iff, Seminorm.closedBall_comp, map_zero]
  constructor
  · obtain ⟨L, hL, h1, -⟩ := exists_maxDet hp hq
    exact ⟨L, (key L).2 hL, by rw [volume_real_image, h1]⟩
  · rintro _ ⟨A, hsub, rfl⟩
    rw [volume_real_image]
    gcongr
    exact abs_det_le_maxDet hp hq ((key A).1 hsub)

/-! ### Busemann volume -/

/-- The **Busemann volume** of a norm on `ℝⁿ`: the volume of the unit cube if the measure is
normalized so that the unit ball of the norm has the volume of the Euclidean unit ball. -/
noncomputable def busemannVolume (p : Seminorm ℝ (𝔼 n)) : ℝ :=
  euclideanBallVolume n / volume.real (p.closedBall 0 1)

theorem isNormVolume_busemannVolume : IsNormVolume (busemannVolume (n := n)) where
  euclidean := by
    rw [busemannVolume, closedBall_normSeminorm_eq]
    exact div_self (euclideanBallVolume_pos n).ne'
  comp {p} hp {L} hL := by
    have h : volume.real ((p.comp L).closedBall 0 1) =
        |LinearMap.det L|⁻¹ * volume.real (p.closedBall 0 1) := by
      rw [Seminorm.closedBall_comp, map_zero, Measure.real,
        Measure.addHaar_preimage_linearMap _ hL, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, Measure.real]
    rw [busemannVolume, busemannVolume, h, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  mono {p q} hp h := by
    refine div_le_div_of_nonneg_left (euclideanBallVolume_pos n).le
      (volume_closedBall_pos (hp.mono h)) (measureReal_mono ?_ (volume_closedBall_ne_top hp))
    exact (le_iff_closedBall_subset (hp.mono h)).1 h

/-! ### Holmes–Thompson volume -/

/-- The polar set of the unit ball of `p`: the vectors `x` with `⟪x, y⟫ ≤ 1` for all `y` with
`p(y) ≤ 1`. -/
def polarBall (p : Seminorm ℝ (𝔼 n)) : Set (𝔼 n) := {x | ∀ y ∈ p.closedBall 0 1, ⟪x, y⟫ ≤ 1}

theorem mem_polarBall_iff (hp : IsDefinite p) {x : 𝔼 n} :
    x ∈ polarBall p ↔ ∀ y, ⟪x, y⟫ ≤ p y := by
  simp only [polarBall, mem_ofPred_eq, Seminorm.mem_closedBall_zero]
  refine ⟨fun h y ↦ ?_, fun h y hy ↦ (h y).trans hy⟩
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hy' := hp.pos hy
    have h1 := h ((p y)⁻¹ • y) (by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hy'.ne'])
    rwa [real_inner_smul_right, inv_mul_le_iff₀ hy', mul_one] at h1

theorem polarBall_normSeminorm : polarBall (normSeminorm ℝ (𝔼 n)) = closedBall 0 1 := by
  ext x
  rw [mem_polarBall_iff (IsDefinite.normSeminorm _), mem_closedBall_zero_iff]
  refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
  · have h1 := h x
    rw [real_inner_self_eq_norm_mul_norm] at h1
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exact h0 ▸ zero_le_one
    · exact le_of_mul_le_mul_right (h1.trans_eq (one_mul _).symm) h0
  · calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      _ ≤ 1 * ‖y‖ := by gcongr
      _ = _ := one_mul _

theorem polarBall_anti (h : p ≤ q) : polarBall p ⊆ polarBall q := fun _ hx y hy ↦
  hx y (by
    rw [Seminorm.mem_closedBall_zero] at hy ⊢
    exact (h y).trans hy)

theorem polarBall_comp (hp : IsDefinite p) {L : 𝔼 n →ₗ[ℝ] 𝔼 n} (hL : LinearMap.det L ≠ 0) :
    polarBall (p.comp L) = LinearMap.adjoint L '' polarBall p := by
  obtain ⟨B, hLB, hBL, -⟩ := exists_inverse hL
  ext x
  rw [mem_polarBall_iff (hp.comp (injective_of_det_ne_zero hL))]
  constructor
  · intro h
    refine ⟨LinearMap.adjoint B x, (mem_polarBall_iff hp).2 fun y ↦ ?_, ?_⟩
    · have h1 := h (B y)
      rwa [Seminorm.comp_apply, ← LinearMap.comp_apply L, hLB, LinearMap.id_apply,
        ← LinearMap.adjoint_inner_left] at h1
    · rw [← LinearMap.comp_apply, ← LinearMap.adjoint_comp, hBL, LinearMap.adjoint_id,
        LinearMap.id_apply]
  · rintro ⟨z, hz, rfl⟩ y
    rw [LinearMap.adjoint_inner_left]
    exact (mem_polarBall_iff hp).1 hz (L y)

theorem volume_polarBall_ne_top (hp : IsDefinite p) : volume (polarBall p) ≠ ∞ := by
  obtain ⟨c, -, C, hC, h⟩ := hp.exists_bounds
  have hsub : polarBall p ⊆ closedBall 0 C := fun x hx ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := ((mem_polarBall_iff hp).1 hx x).trans (h x).2
    rw [real_inner_self_eq_norm_mul_norm] at h1
    rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exact h0 ▸ hC.le
    · exact le_of_mul_le_mul_right h1 h0
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

/-- The **Holmes–Thompson volume** of a norm on `ℝⁿ`: the volume of the polar set of the unit ball,
divided by the volume of the Euclidean unit ball. -/
noncomputable def holmesThompsonVolume (p : Seminorm ℝ (𝔼 n)) : ℝ :=
  volume.real (polarBall p) / euclideanBallVolume n

theorem isNormVolume_holmesThompsonVolume : IsNormVolume (holmesThompsonVolume (n := n)) where
  euclidean := by
    rw [holmesThompsonVolume, polarBall_normSeminorm]
    exact div_self (euclideanBallVolume_pos n).ne'
  comp {p} hp {L} hL := by
    rw [holmesThompsonVolume, polarBall_comp hp hL, volume_real_image, LinearMap.det_adjoint,
      star_trivial, mul_div_assoc, holmesThompsonVolume]
  mono {p q} hp h := by
    refine div_le_div_of_nonneg_right ?_ (euclideanBallVolume_pos n).le
    exact measureReal_mono (polarBall_anti h) (volume_polarBall_ne_top (hp.mono h))

end TopComb.FinslerVolume
