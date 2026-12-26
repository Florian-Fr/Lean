module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Approximation of the unit ball of a norm by an affine cube

An *affine cube* in an `n`-dimensional real vector space `V` is the image of the cube `[-1, 1]ⁿ`
under a linear isomorphism `ℝⁿ ≃ V`. For every norm on `V`, with closed unit ball `D`, there is an
affine cube `Q` with `(1/n) Q ⊆ D ⊆ Q` (`exists_affineCube`).

The proof takes `n` vectors of the unit ball whose determinant has maximal absolute value. They are
a basis of vectors of norm at most one whose coordinate functions have norm at most one
(`exists_basis_norm_le_one`, an Auerbach basis), and `Q` is the cube of this basis.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Lemma 5.5.19
-/

@[expose] public section

open Module Set Metric
open scoped Pointwise

namespace TopComb.MetricVolume

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Auerbach basis.** A finite-dimensional real normed space has a basis of vectors of norm at
most one such that the absolute values of the coordinates of a vector are at most its norm. -/
theorem exists_basis_norm_le_one (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x i, |b.repr x i| ≤ ‖x‖ := by
  let e := finBasis ℝ V
  let K : Set (Fin (finrank ℝ V) → V) := Set.pi univ fun _ ↦ closedBall 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have hcont : Continuous fun v : Fin (finrank ℝ V) → V ↦ |e.det v| := by
    have h (i j) : Continuous fun v : Fin (finrank ℝ V) → V ↦ e.toMatrix v i j :=
      (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)
    simp_rw [Basis.det_apply]
    exact (Continuous.matrix_det (continuous_matrix h)).abs
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn ⟨0, fun i _ ↦ by simp⟩ hcont.continuousOn
  have hpos : 0 < |e.det v| := by
    let w : Fin (finrank ℝ V) → V := fun i ↦ ‖e i‖⁻¹ • e i
    have hw : w ∈ K := fun i _ ↦ by
      simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (e.ne_zero i))]
    refine lt_of_lt_of_le ?_ (hmax hw)
    have h : e.det w = ∏ i, ‖e i‖⁻¹ := by
      simp only [w, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
    simp only [h, abs_pos]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (norm_ne_zero_iff.2 (e.ne_zero i))
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 (abs_pos.1 hpos))
  let b := Basis.mk hli hsp.ge
  have hb : ⇑b = v := Basis.coe_mk _ _
  have hunit (x : V) (hx : ‖x‖ ≤ 1) (i) : |b.repr x i| ≤ 1 := by
    have h1 : e.det (Function.update v i x) = e.det v * b.repr x i := by
      have h := congrArg (fun f ↦ f (Function.update v i x))
        (AlternatingMap.eq_smul_basis_det b e.det)
      simp only [smul_apply, smul_eq_mul, hb] at h
      rw [h]
      congr 1
      rw [← hb, Basis.det_apply, Basis.toMatrix_update, Basis.toMatrix_self, ← Matrix.cramer_apply,
        Matrix.cramer_one]
      rfl
    have h2 : |e.det (Function.update v i x)| ≤ |e.det v| := hmax fun j _ ↦ by
      by_cases hj : j = i
      · subst hj
        simpa using hx
      · simpa [Function.update_of_ne hj] using hv j (mem_univ j)
    rw [h1, abs_mul] at h2
    exact (mul_le_iff_le_one_right hpos).1 h2
  refine ⟨b, fun i ↦ by simpa [hb] using hv i (mem_univ i), fun x i ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h := hunit (‖x‖⁻¹ • x) (by simp [norm_smul, hx'.ne']) i
    rwa [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hx'),
      inv_mul_le_iff₀ hx', mul_one] at h

/-- **Approximation by an affine cube.** For the closed unit ball `D` of a norm on an
`n`-dimensional real vector space there is a linear isomorphism `L` from `ℝⁿ` such that the affine
cube `Q = L([-1, 1]ⁿ)` satisfies `(1/n) Q ⊆ D ⊆ Q` (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Lemma 5.5.19). -/
theorem exists_affineCube {n : ℕ} (hn : finrank ℝ V = n) :
    ∃ L : (Fin n → ℝ) ≃L[ℝ] V, (n : ℝ)⁻¹ • (L '' Icc (-1) 1) ⊆ closedBall 0 1 ∧
      closedBall 0 1 ⊆ L '' Icc (-1) 1 := by
  subst hn
  obtain ⟨b, hb, hcoord⟩ := exists_basis_norm_le_one V
  refine ⟨b.equivFun.symm.toContinuousLinearEquiv, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have h : ‖b.equivFun.symm a‖ ≤ finrank ℝ V := by
      rw [Basis.equivFun_symm_apply]
      calc ‖∑ i, a i • b i‖ ≤ ∑ i : Fin (finrank ℝ V), (1 : ℝ) := by
            refine norm_sum_le_of_le _ fun i _ ↦ ?_
            rw [norm_smul]
            exact (mul_le_mul (abs_le.2 ⟨ha.1 i, ha.2 i⟩) (hb i) (norm_nonneg _)
              zero_le_one).trans_eq
              (one_mul 1)
        _ = _ := by simp
    rw [mem_closedBall_zero_iff]
    calc ‖(finrank ℝ V : ℝ)⁻¹ • b.equivFun.symm a‖
        = (finrank ℝ V : ℝ)⁻¹ * ‖b.equivFun.symm a‖ := by simp [norm_smul]
      _ ≤ (finrank ℝ V : ℝ)⁻¹ * finrank ℝ V := by gcongr
      _ ≤ 1 := inv_mul_le_one
  · rw [mem_closedBall_zero_iff] at hx
    refine ⟨b.equivFun x, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, b.equivFun.symm_apply_apply x⟩
    · exact (abs_le.1 ((hcoord x i).trans hx)).1
    · exact (abs_le.1 ((hcoord x i).trans hx)).2

end TopComb.MetricVolume
