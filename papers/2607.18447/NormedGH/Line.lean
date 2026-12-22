module

public import NormedGH.Strong
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Subsets of the real line

Theorem 9.2 and Corollary 9.3 of Ivanov, Mikhailov and Tuzhilin,
*Gromov–Hausdorff geometry of metric trees* (arXiv:2412.18888).
For a closed subset of the line at finite Gromov–Hausdorff distance `D` from the line,
the closed neighborhoods of radii `tD` trace a constant-speed geodesic for both distances.
Both statements are obtained as consequences of Theorem 1.1 of arXiv:2607.18447
(`theorem_1_1_general`), not by the tree argument of arXiv:2412.18888.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ENNReal

namespace NormedGH

/-- Theorem 9.2. The extended Gromov–Hausdorff distance from any subset of the real line
to the line equals their Hausdorff distance in the line. -/
theorem ivanov_mikhailov_tuzhilin_9_2 (X : Set ℝ) :
    correspondenceEGHDist X ℝ = hausdorffEDist X univ := by
  let f : ℝ → Fin 1 → ℝ := fun x _ ↦ x
  have hf : Isometry f := fun x y ↦ edist_pi_const x y
  have hf' : range f = univ :=
    range_eq_univ.mpr fun v ↦ ⟨v 0, funext fun i ↦ congrArg v (Subsingleton.elim 0 i)⟩
  have hX : correspondenceEGHDist X (f '' X) ≤ 0 := by
    simpa only [hausdorffEDist_self] using
      TopComb.correspondenceEGHDist_le_hausdorffEDist_image hf X (f '' X)
  have hR : correspondenceEGHDist ℝ (Fin 1 → ℝ) ≤ 0 := by
    simpa only [hf', range_id, hausdorffEDist_self] using
      TopComb.correspondenceEGHDist_le_hausdorffEDist_range hf
        (isometry_id : Isometry (id : (Fin 1 → ℝ) → Fin 1 → ℝ))
  refine le_antisymm (correspondenceEGHDist_le_hausdorffEDist_univ X) ?_
  rw [← hausdorffEDist_image (Φ := f) hf, image_univ, hf', ← theorem_1_1_general]
  calc
    _ ≤ correspondenceEGHDist (f '' X) X + correspondenceEGHDist X (Fin 1 → ℝ) :=
      correspondenceEGHDist_triangle _ _ _
    _ ≤ 0 + (correspondenceEGHDist X ℝ + 0) := by
      rw [correspondenceEGHDist_comm (f '' X) X]
      exact add_le_add hX ((correspondenceEGHDist_triangle _ ℝ _).trans
        (add_le_add le_rfl hR))
    _ = _ := by simp

section Neighborhoods

variable {V : Type*} [NormedAddCommGroup V]

/-- Closed neighborhoods growing at speed `d_GH(X,V)`. -/
def neighborhoodPath (X : Set V) (t : ℝ) : Set V :=
  cthickening (t * (correspondenceEGHDist X V).toReal) X

variable {X : Set V}

theorem neighborhoodPath_zero (hX : IsClosed X) : neighborhoodPath X 0 = X := by
  rw [neighborhoodPath, zero_mul, cthickening_zero, hX.closure_eq]

theorem neighborhoodPath_one (hEq : correspondenceEGHDist X V = hausdorffEDist X univ)
    (hD : correspondenceEGHDist X V ≠ ⊤) :
    neighborhoodPath X 1 = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  rw [neighborhoodPath, one_mul, mem_cthickening_iff, ENNReal.ofReal_toReal hD,
    hEq, hausdorffEDist_comm]
  exact infEDist_le_hausdorffEDist_of_mem (mem_univ x)

variable [NormedSpace ℝ V]

private theorem neighborhoodPath_upper (X : Set V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    hausdorffEDist (neighborhoodPath X s) (neighborhoodPath X t) ≤
      ENNReal.ofReal ((t - s) * (correspondenceEGHDist X V).toReal) := by
  let D := (correspondenceEGHDist X V).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have heq : cthickening ((t - s) * D) (neighborhoodPath X s) = neighborhoodPath X t := by
    unfold neighborhoodPath
    rw [cthickening_cthickening (mul_nonneg (sub_nonneg.mpr hst) hD) (mul_nonneg hs hD)]
    congr 1
    dsimp [D]
    ring
  apply hausdorffEDist_le_of_infEDist
  · intro x hx
    rw [← heq, infEDist_zero_of_mem (self_subset_cthickening _ hx)]
    exact bot_le
  · intro x hx
    rw [← heq] at hx
    exact mem_cthickening_iff.mp hx

private theorem neighborhoodPath_lower
    (hEq : correspondenceEGHDist X V = hausdorffEDist X univ)
    (hX : IsClosed X) (hD : correspondenceEGHDist X V ≠ ⊤)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ENNReal.ofReal ((t - s) * (correspondenceEGHDist X V).toReal) ≤
      correspondenceEGHDist (neighborhoodPath X s) (neighborhoodPath X t) := by
  let D := (correspondenceEGHDist X V).toReal
  have h : 0 ≤ D := ENNReal.toReal_nonneg
  have h₀ : correspondenceEGHDist X (neighborhoodPath X s) ≤ ENNReal.ofReal (s * D) := by
    apply (TopComb.correspondenceEGHDist_le_hausdorffEDist _ _).trans
    simpa only [neighborhoodPath_zero hX, sub_zero] using neighborhoodPath_upper X le_rfl hs
  have h₁ : correspondenceEGHDist (neighborhoodPath X t) V ≤ ENNReal.ofReal ((1 - t) * D) := by
    apply (correspondenceEGHDist_le_hausdorffEDist_univ _).trans
    simpa only [neighborhoodPath_one hEq hD] using neighborhoodPath_upper X (hs.trans hst) ht
  apply (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := (1 - t) * D))).mp
  apply (ENNReal.add_le_add_iff_left (ENNReal.ofReal_ne_top (r := s * D))).mp
  calc
    _ = correspondenceEGHDist X V := by
      rw [← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hst) h)
          (mul_nonneg (sub_nonneg.mpr ht) h),
        ← ENNReal.ofReal_add (mul_nonneg hs h) (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hst) h) (mul_nonneg (sub_nonneg.mpr ht) h))]
      change ENNReal.ofReal (s * D + ((t - s) * D + (1 - t) * D)) = _
      rw [show s * D + ((t - s) * D + (1 - t) * D) = D by ring]
      exact ENNReal.ofReal_toReal hD
    _ ≤ _ := (correspondenceEGHDist_triangle _ (neighborhoodPath X s) _).trans
      (add_le_add h₀ ((correspondenceEGHDist_triangle _ (neighborhoodPath X t) _).trans
        (add_le_add le_rfl h₁)))

/-- The two distances agree on every subinterval of the canonical geodesic.
The parameter is normalized to `[0,1]`, including the constant geodesic when `X = univ`. -/
theorem neighborhoodPath_dist
    (hEq : correspondenceEGHDist X V = hausdorffEDist X univ)
    (hX : IsClosed X) (hD : correspondenceEGHDist X V ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    correspondenceEGHDist (neighborhoodPath X s) (neighborhoodPath X t) =
        ENNReal.ofReal |s - t| * correspondenceEGHDist X V ∧
    hausdorffEDist (neighborhoodPath X s) (neighborhoodPath X t) =
        ENNReal.ofReal |s - t| * correspondenceEGHDist X V := by
  wlog hst : s ≤ t generalizing s t
  · rw [correspondenceEGHDist_comm, hausdorffEDist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have h₁ := neighborhoodPath_lower hEq hX hD hs.1 hst ht.2
  have h₂ := TopComb.correspondenceEGHDist_le_hausdorffEDist
    (neighborhoodPath X s) (neighborhoodPath X t)
  have h₃ := neighborhoodPath_upper X hs.1 hst
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  have heq : ENNReal.ofReal ((t - s) * (correspondenceEGHDist X V).toReal) =
      ENNReal.ofReal (t - s) * correspondenceEGHDist X V := by
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr hst), ENNReal.ofReal_toReal hD]
  rw [← heq]
  exact ⟨le_antisymm (h₂.trans h₃) h₁, le_antisymm h₃ (h₁.trans h₂)⟩

end Neighborhoods

/-- The canonical path from a subset of the line to the line. -/
abbrev lineGeodesic (X : Set ℝ) (t : ℝ) : Set ℝ := neighborhoodPath X t

variable {X : Set ℝ}

theorem lineGeodesic_zero (hX : IsClosed X) : lineGeodesic X 0 = X :=
  neighborhoodPath_zero hX

theorem lineGeodesic_one (hD : correspondenceEGHDist X ℝ ≠ ⊤) :
    lineGeodesic X 1 = univ :=
  neighborhoodPath_one (ivanov_mikhailov_tuzhilin_9_2 X) hD

/-- The Hausdorff and Gromov–Hausdorff distances on each subinterval of the path. -/
theorem lineGeodesic_dist (hX : IsClosed X) (hD : correspondenceEGHDist X ℝ ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    correspondenceEGHDist (lineGeodesic X s) (lineGeodesic X t) =
        ENNReal.ofReal |s - t| * correspondenceEGHDist X ℝ ∧
    hausdorffEDist (lineGeodesic X s) (lineGeodesic X t) =
        ENNReal.ofReal |s - t| * correspondenceEGHDist X ℝ :=
  neighborhoodPath_dist (ivanov_mikhailov_tuzhilin_9_2 X) hX hD hs ht

/-- Corollary 9.3. The closed neighborhoods of a nonempty closed subset `X` of the
line give a shortest curve from `X` to the line at finite Gromov–Hausdorff distance. -/
theorem ivanov_mikhailov_tuzhilin_9_3 (hne : X.Nonempty) (hX : IsClosed X)
    (hD : correspondenceEGHDist X ℝ < ⊤) :
    lineGeodesic X 0 = X ∧ lineGeodesic X 1 = univ ∧
    (∀ t, (lineGeodesic X t).Nonempty ∧ IsClosed (lineGeodesic X t)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      correspondenceEGHDist (lineGeodesic X s) (lineGeodesic X t) =
        ENNReal.ofReal |s - t| * correspondenceEGHDist X ℝ :=
  ⟨lineGeodesic_zero hX, lineGeodesic_one hD.ne,
    fun _ ↦ ⟨hne.mono (self_subset_cthickening _), isClosed_cthickening⟩,
    fun _ hs _ ht ↦ (lineGeodesic_dist hX hD.ne hs ht).1⟩

end NormedGH
