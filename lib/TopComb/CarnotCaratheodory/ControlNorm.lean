module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# The smallest control of a vector

For vectors `w i`, with `i` in a finite type, and a vector `v` of a real vector space,
`combinationNorm w v` is the infimum of the Euclidean norms of the coefficient vectors `u` with
`v = Σ uᵢ wᵢ`. It is attained if `v` is a linear combination of the vectors `w i`, and `∞`
otherwise. For vector fields `V i` on a normed space, `controlNorm V x v` is the norm of the
smallest control for the velocity vector `v` at `x`. It is the length of `v` in sub-Riemannian
geometry.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 5.4.1.
-/

@[expose] public section

open Set Filter
open scoped Topology ENNReal

namespace TopComb.CarnotCaratheodory

variable {ι : Type*} [Fintype ι]

/-! ### Linear combinations -/

section Combination

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The infimum of the Euclidean norms of the vectors `u` with `v = Σ uᵢ wᵢ`. It is `∞` if `v` is
not a linear combination of the vectors `w i`. -/
noncomputable def combinationNorm (w : ι → W) (v : W) : ℝ≥0∞ :=
  ⨅ (u : EuclideanSpace ℝ ι) (_ : ∑ i, u i • w i = v), ‖u‖ₑ

variable {w : ι → W} {v : W}

theorem combinationNorm_le {u : EuclideanSpace ℝ ι} (h : ∑ i, u i • w i = v) :
    combinationNorm w v ≤ ‖u‖ₑ :=
  iInf₂_le u h

theorem combinationNorm_lt_iff {r : ℝ≥0∞} :
    combinationNorm w v < r ↔ ∃ u : EuclideanSpace ℝ ι, ∑ i, u i • w i = v ∧ ‖u‖ₑ < r := by
  simp only [combinationNorm, iInf_lt_iff, exists_prop]

/-- The norm is finite exactly for the linear combinations of the vectors `w i`. -/
theorem combinationNorm_ne_top_iff :
    combinationNorm w v ≠ ∞ ↔ v ∈ Submodule.span ℝ (range w) := by
  rw [← lt_top_iff_ne_top, combinationNorm_lt_iff, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨u, h, _⟩ => ⟨u, h⟩, fun ⟨u, h⟩ => ⟨WithLp.toLp 2 u, h, eNorm_lt_top⟩⟩

/-- For a linear combination of the vectors `w i` there is a smallest vector of coefficients. -/
theorem exists_enorm_eq_combinationNorm (h : combinationNorm w v ≠ ∞) :
    ∃ u : EuclideanSpace ℝ ι, ∑ i, u i • w i = v ∧ ‖u‖ₑ = combinationNorm w v := by
  obtain ⟨u₀, hu₀, -⟩ := combinationNorm_lt_iff.1 (lt_top_iff_ne_top.2 h)
  -- The projection of any solution to the orthogonal complement of the kernel.
  let A : EuclideanSpace ℝ ι →ₗ[ℝ] W :=
    { toFun := fun u => ∑ i, u i • w i
      map_add' := fun u u' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun k u => by simp [mul_smul, Finset.smul_sum] }
  set K := A.ker
  have key (u : EuclideanSpace ℝ ι) : A (Kᗮ.starProjection u) = A u := by
    have h1 : u - Kᗮ.starProjection u ∈ K := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := Kᗮ) u
      rwa [Submodule.orthogonal_orthogonal] at this
    have h2 : A (u - Kᗮ.starProjection u) = 0 := h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2.symm
  have h1 : ∑ i, (Kᗮ.starProjection u₀) i • w i = v := (key u₀).trans hu₀
  refine ⟨Kᗮ.starProjection u₀, h1,
    le_antisymm (le_iInf₂ fun u hu => ?_) (combinationNorm_le h1)⟩
  have h2 : Kᗮ.starProjection u₀ = Kᗮ.starProjection u := by
    rw [← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
      Submodule.orthogonal_orthogonal]
    change A (u₀ - u) = 0
    rw [map_sub, sub_eq_zero]
    exact hu₀.trans hu.symm
  rw [h2, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (Kᗮ.norm_starProjection_apply_le u)

theorem combinationNorm_smul (w : ι → W) (k : ℝ) (v : W) :
    combinationNorm w (k • v) = ‖k‖ₑ * combinationNorm w v := by
  have h0 : combinationNorm w 0 = 0 := by
    have h1 : combinationNorm w 0 ≤ ‖(0 : EuclideanSpace ℝ ι)‖ₑ := combinationNorm_le (by simp)
    simpa using h1
  rcases eq_or_ne k 0 with rfl | hk
  · simp [h0]
  · have key (k : ℝ) (hk : k ≠ 0) (v : W) :
        combinationNorm w (k • v) ≤ ‖k‖ₑ * combinationNorm w v := by
      by_cases h : combinationNorm w v = ∞
      · rw [h, ENNReal.mul_top (by simpa using hk)]
        exact le_top
      · obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_combinationNorm h
        rw [← hu', ← eNorm_smul]
        exact combinationNorm_le (by
          simp only [PiLp.smul_apply, smul_assoc, ← Finset.smul_sum, hu])
    refine le_antisymm (key k hk v) ?_
    have h1 := key k⁻¹ (inv_ne_zero hk) (k • v)
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at h1
    calc ‖k‖ₑ * combinationNorm w v ≤ ‖k‖ₑ * (‖k⁻¹‖ₑ * combinationNorm w (k • v)) := by gcongr
      _ = combinationNorm w (k • v) := by
        rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk]
        simp

theorem combinationNorm_self_le (w : ι → W) (i : ι) : combinationNorm w (w i) ≤ 1 := by
  classical
  refine (combinationNorm_le (u := EuclideanSpace.single i 1) ?_).trans (by simp [← ofReal_norm])
  simp [ite_smul]

end Combination

/-! ### Vector fields -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear map `u ↦ Σ uᵢ Vᵢ(x)` from the controls to the velocity vectors at `x`. -/
noncomputable def controlMap (V : ι → E → E) (x : E) : EuclideanSpace ℝ ι →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (V i x)

@[simp]
theorem controlMap_apply (V : ι → E → E) (x : E) (u : EuclideanSpace ℝ ι) :
    controlMap V x u = ∑ i, u i • V i x := by
  simp [controlMap]

theorem controlMap_single [DecidableEq ι] (V : ι → E → E) (x : E) (i : ι) :
    controlMap V x (EuclideanSpace.single i 1) = V i x := by
  simp [ite_smul]

theorem range_controlMap (V : ι → E → E) (x : E) :
    (controlMap V x).range = Submodule.span ℝ (range fun i => V i x) := by
  ext v
  simp [Submodule.mem_span_range_iff_exists_fun, (WithLp.equiv 2 (ι → ℝ)).symm.exists_congr_left]

theorem continuousOn_controlMap {V : ι → E → E} {Ω : Set E} (hV : ∀ i, ContinuousOn (V i) Ω) :
    ContinuousOn (controlMap V) Ω := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ ι) E
    (EuclideanSpace.proj i)).continuous.comp_continuousOn (hV i))

/-- The norm of a control map is at most the sum of the norms of the fields. -/
theorem enorm_controlMap_apply_le (V : ι → E → E) (x : E) (u : EuclideanSpace ℝ ι) :
    ‖controlMap V x u‖ₑ ≤ (∑ i, ‖V i x‖ₑ) * ‖u‖ₑ := by
  rw [controlMap_apply, Finset.sum_mul]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eNorm_smul, mul_comm]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le u i)

/-- **The norm of the smallest control** for the velocity vector `v` at `x`: the infimum of the
Euclidean norms of the vectors `u` with `v = Σ uᵢ Vᵢ(x)`. It is `∞` if `v` is not a linear
combination of the vectors `V i x`. -/
noncomputable def controlNorm (V : ι → E → E) (x v : E) : ℝ≥0∞ :=
  combinationNorm (fun i => V i x) v

variable {V : ι → E → E} {x v : E}

theorem controlNorm_le {u : EuclideanSpace ℝ ι} (h : ∑ i, u i • V i x = v) :
    controlNorm V x v ≤ ‖u‖ₑ :=
  combinationNorm_le h

theorem controlNorm_lt_iff {r : ℝ≥0∞} :
    controlNorm V x v < r ↔ ∃ u : EuclideanSpace ℝ ι, ∑ i, u i • V i x = v ∧ ‖u‖ₑ < r :=
  combinationNorm_lt_iff

/-- The norm is finite exactly for the linear combinations of the vectors `V i x`. -/
theorem controlNorm_ne_top_iff :
    controlNorm V x v ≠ ∞ ↔ v ∈ Submodule.span ℝ (range fun i => V i x) :=
  combinationNorm_ne_top_iff

/-- For a linear combination of the vectors `V i x` there is a smallest control. -/
theorem exists_enorm_eq_controlNorm (h : controlNorm V x v ≠ ∞) :
    ∃ u : EuclideanSpace ℝ ι, ∑ i, u i • V i x = v ∧ ‖u‖ₑ = controlNorm V x v :=
  exists_enorm_eq_combinationNorm h

theorem controlNorm_smul (V : ι → E → E) (x : E) (k : ℝ) (v : E) :
    controlNorm V x (k • v) = ‖k‖ₑ * controlNorm V x v :=
  combinationNorm_smul _ k v

/-- The field `V i` has the control `eᵢ` of norm `1`. -/
theorem controlNorm_self_le (V : ι → E → E) (x : E) (i : ι) : controlNorm V x (V i x) ≤ 1 :=
  combinationNorm_self_le (fun i => V i x) i

/-- The norm of a vector is at most `Σ ‖Vᵢ(x)‖` times the norm of a control. -/
theorem enorm_le_mul_controlNorm (hv : v ∈ Submodule.span ℝ (range fun i => V i x)) :
    ‖v‖ₑ ≤ (∑ i, ‖V i x‖ₑ) * controlNorm V x v := by
  obtain ⟨u, hu, hu'⟩ := exists_enorm_eq_controlNorm (controlNorm_ne_top_iff.2 hv)
  rw [← hu', ← hu, ← controlMap_apply]
  exact enorm_controlMap_apply_le V x u

/-- If `Σ ‖Vᵢ(x)‖ ≤ C` and `C ≠ 0`, then the norm of a vector is at most `C` times the norm of a
control. -/
theorem enorm_le_mul_controlNorm_of_le {C : ℝ≥0∞} (hC : C ≠ 0) (h : ∑ i, ‖V i x‖ₑ ≤ C) (v : E) :
    ‖v‖ₑ ≤ C * controlNorm V x v := by
  by_cases hv : controlNorm V x v = ∞
  · rw [hv, ENNReal.mul_top hC]
    exact le_top
  · exact (enorm_le_mul_controlNorm (controlNorm_ne_top_iff.1 hv)).trans (by gcongr)

end TopComb.CarnotCaratheodory
