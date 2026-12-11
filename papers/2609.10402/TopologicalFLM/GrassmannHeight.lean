module

public import TopologicalFLM.GrassmannOrientation
public import TopComb.Cohomology.Projective.Detection
public import TopologicalFLM.GeometricPowers
public import TopologicalFLM.SphereProducts
public import TopComb.Cohomology.Grassmann.Height

/-! Powers of the orientation double-cover class on finite real Grassmannians,
detected by the projective spaces of planes through a fixed subspace. -/

public section
noncomputable section
namespace TopologicalFLM.Geometry
open TopComb TopComb.Geometry

open TauCeti Height.DoubleCover Postnikov

/-- An unconditional dimension estimate with coefficient 16 times the smaller
of the rank and corank. -/
theorem real_grassmannian_scaled_of_rank {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (k n : ℕ) (hk : 0 < k) (hn : k < n) {C : ℝ} (hC : 0 < C)
    (hmin : 16*(min k (n-k) : ℕ) ≤ C) (e : ContinuousMap.HomotopyEquiv K.Realization (RGr k n)) :
    Scaled C (k*(n-k)) (Fintype.card V) := by
  obtain ⟨w,hw⟩ := real_grassmannian_degree_one_powers k n hk hn
  have hN := nodes K (n := 1) (by decide) (pull_ne e (show w ≠ 0 from hw 0 (by omega)))
  have h := ConnectedCover.uniform hN (real_grassmannian_orientation_vertices K k n hk hn e)
  have hd : (↑(k*(n-k)) : ℝ) = (min k (n-k) : ℕ) * (max k (n-k) : ℕ) := by
    rw [← Nat.cast_mul, min_mul_max]
  have le := mul_le_mul_of_nonneg_right hmin (Nat.cast_nonneg (α := ℝ) (max k (n-k)))
  refine ⟨?_, (Real.exp_le_exp.mpr (Real.sqrt_le_sqrt ((div_le_div_iff₀ hC (by norm_num : (0:ℝ)<16)).2
    (by rw [hd]; linarith)))).trans h.2⟩
  calc
    _ = ((min k (n-k) : ℕ) : ℝ) * (max k (n-k) : ℕ) := hd
    _ ≤ (min k (n-k) : ℕ) * (16*Real.log (Fintype.card V : ℝ)^2) :=
      mul_le_mul_of_nonneg_left h.1 (by positivity)
    _ = ((16:ℝ)*(min k (n-k) : ℕ)) * Real.log (Fintype.card V : ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)

/-- The degree-four estimate of the paper follows from the orientation cover
whenever the smaller rank fits its explicit universal constant. -/
theorem real_grassmannian_bounded_rank {V : Type} [Fintype V] (K : AbstractSimplicialComplex V)
    (k n : ℕ) (hk : k ≤ n) (hmin : min k (n-k) ≤ 71663616000)
    (e : ContinuousMap.HomotopyEquiv K.Realization (RGr k n)) :
    Scaled (9/4*constant 4) (k*(n-k)) (Fintype.card V) := by
  have : Nonempty (RGr k n) := finiteGrassmannian.nonempty_iff_le.mpr hk
  have hc : 0 < 9/4*constant 4 := by have := constant_pos 4; positivity
  by_cases zero : k*(n-k)=0
  · rw [zero]
    exact rescale (estimate_zero K 4 e) hc (by simp)
  apply real_grassmannian_scaled_of_rank K k n (Nat.pos_of_ne_zero fun h => zero (by simp [h]))
    (by by_contra! he; exact zero (by simp [Nat.sub_eq_zero_of_le he])) hc _ e
  norm_num [constant_eq, Nat.factorial]
  exact_mod_cast (show 16*min k (n-k) ≤ 1146617856000 by omega)

end TopologicalFLM.Geometry
