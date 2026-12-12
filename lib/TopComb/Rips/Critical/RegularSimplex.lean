module

public import TopComb.Rips.Angular
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! # The centered regular simplex on a sphere -/

public section

noncomputable section
namespace TopComb.Rips
namespace RegularSimplex

open TopComb.Rips
open scoped RealInnerProductSpace

private abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
private def ones (m : ℕ) : V m := WithLp.toLp 2 (fun _ => 1)
private abbrev hyperplane (m : ℕ) := (ℝ ∙ ones m)ᗮ

private theorem inner_ones {m : ℕ} (x : V m) : ⟪ones m,x⟫ = ∑ i, x i := by
  simp [ones,PiLp.inner_apply]

private def chart (n : ℕ) : hyperplane (n+2) ≃ₗᵢ[ℝ] V (n+1) := by
  letI : Fact (Module.finrank ℝ (V (n+2)) = (n+1)+1) := ⟨by simp⟩
  have h : ones (n+2) ≠ 0 := fun e => by
    have := congrArg (fun x : V (n+2) => x 0) e
    simp [ones] at this
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (n+1) h).repr

/-- Subtract the common barycenter from each coordinate unit vector. -/
private def centered (n : ℕ) (i : Fin (n+2)) : hyperplane (n+2) :=
  ⟨EuclideanSpace.single i 1 - ((n:ℝ)+2)⁻¹ • ones (n+2), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      EuclideanSpace.inner_single_right, real_inner_smul_right, inner_ones]
    simp [ones, show (n:ℝ)+2 ≠ 0 by positivity]⟩

private theorem centered_apply (n : ℕ) (i j : Fin (n+2)) :
    (centered n i : V (n+2)) j = (if i=j then 1 else 0) - ((n:ℝ)+2)⁻¹ := by
  simp [centered, ones, PiLp.single_apply, eq_comm]

private theorem inner_centered (n : ℕ) (i j : Fin (n+2)) :
    ⟪centered n i,centered n j⟫ = (if i=j then 1 else 0) - ((n:ℝ)+2)⁻¹ := by
  change ⟪EuclideanSpace.single i 1 - _ • ones _, (centered n j : V (n+2))⟫ = _
  rw [inner_sub_left, real_inner_smul_left, EuclideanSpace.inner_single_left,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (centered n j).property]
  simp [centered_apply, eq_comm]

private theorem sum_centered (n : ℕ) : ∑ i, centered n i = 0 := by
  apply Subtype.ext
  change (∑ i, centered n i : hyperplane (n+2)).val = 0
  rw [Submodule.coe_sum]
  ext j
  change (EuclideanSpace.proj j) _ = 0
  rw [map_sum]
  change ∑ i, (centered n i : V (n+2)) j = 0
  simp [centered_apply,Finset.sum_sub_distrib, show (n:ℝ)+2 ≠ 0 by positivity]

private def radius (n : ℕ) : ℝ := Real.sqrt (1 - ((n:ℝ)+2)⁻¹)

private theorem radius_pos (n : ℕ) : 0 < radius n :=
  Real.sqrt_pos.mpr (sub_pos.mpr ((inv_lt_one₀ (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [show 0 ≤ (n:ℝ) by positivity])))

private theorem radius_sq (n : ℕ) : (radius n)^2 = 1-((n:ℝ)+2)⁻¹ :=
  Real.sq_sqrt (sub_nonneg.mpr ((inv_le_one₀ (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [show 0 ≤ (n:ℝ) by positivity])))

private theorem norm_centered (n : ℕ) (i : Fin (n+2)) : ‖centered n i‖ = radius n := by
  have h := inner_centered n i i
  rw [real_inner_self_eq_norm_sq, ite_eq_left rfl, ← radius_sq] at h
  nlinarith [radius_pos n, norm_nonneg (centered n i)]

/-- The `n+2` equally spaced unit vertices with barycenter at the origin. -/
def vertex (n : ℕ) (i : Fin (n+2)) : S n :=
  ⟨(radius n)⁻¹ • chart n (centered n i), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (radius_pos n).le),
      LinearIsometryEquiv.norm_map, norm_centered, inv_mul_cancel₀ (radius_pos n).ne'])⟩

theorem sum_vertex (n : ℕ) : ∑ i, (vertex n i).val = 0 := by
  change ∑ i, (radius n)⁻¹ • chart n (centered n i) = 0
  rw [← Finset.smul_sum, ← map_sum, sum_centered, map_zero, smul_zero]

/-- A farthest-supporting simplex vertex has nonnegative inner product with any vector. -/
theorem exists_max_inner (n : ℕ) (x : EuclideanSpace ℝ (Fin (n+1))) :
    ∃ i, 0 ≤ ⟪x,(vertex n i).val⟫ ∧ ∀ j, ⟪x,(vertex n j).val⟫ ≤ ⟪x,(vertex n i).val⟫ := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪x,(vertex n j).val⟫)
    Finset.univ_nonempty
  refine ⟨i,?_,fun j => h j (Finset.mem_univ j)⟩
  by_contra! hn
  have hneg := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (n+2))))
    Finset.univ_nonempty (fun j hj => (h j hj).trans_lt hn)
  rw [← inner_sum, sum_vertex, inner_zero_right, Finset.sum_const_zero] at hneg
  exact (lt_irrefl 0) hneg

theorem inner_vertex_ne {n : ℕ} {i j : Fin (n+2)} (h : i ≠ j) :
    ⟪(vertex n i).val,(vertex n j).val⟫ = -1 / ((n:ℝ)+1) := by
  change ⟪(radius n)⁻¹ • chart n (centered n i),(radius n)⁻¹ • chart n (centered n j)⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, (chart n).inner_map_map,
    inner_centered, ite_eq_right h, zero_sub]
  have hs := radius_sq n
  have hr := (radius_pos n).ne'
  have ha : (n:ℝ)+1 ≠ 0 := by positivity
  have hb : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hr,ha,hb] at hs ⊢
  nlinarith

/-- Common spherical edge length of the inscribed regular simplex. -/
theorem angle_vertex_ne {n : ℕ} {i j : Fin (n+2)} (h : i ≠ j) :
    θ (vertex n i) (vertex n j) = Real.arccos (-1 / ((n:ℝ)+1)) := by
  rw [angle_formula, inner_vertex_ne h]

theorem angle_vertex_le {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n+2)) :
    θ (vertex n i) (vertex n j) ≤ 2*Real.pi/3 := by
  by_cases h : i = j
  · subst j
    rw [self]
    positivity
  rw [angle_vertex_ne h]
  have angle : Real.arccos (-(1/2:ℝ)) = 2*Real.pi/3 := by
    apply Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos])
    rw [show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [← angle]
  apply Real.arccos_le_arccos
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith

private theorem recover_centered (n : ℕ) (c : hyperplane (n+2)) :
    ∑ j, (c.val j) • centered n j = c := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  ext k
  change (EuclideanSpace.proj k) _ = c.val k
  rw [map_sum]
  change ∑ j, c.val j * (centered n j : V (n+2)) k = c.val k
  have hsum := Submodule.mem_orthogonal_singleton_iff_inner_right.mp c.property
  rw [inner_ones] at hsum
  simp only [centered_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, hsum, zero_mul, sub_zero]

/-- The radial projection of the simplex facet opposite vertex `i`, described
as the unit directions in the nonnegative span of the other vertices. -/
def facet (n : ℕ) (i : Fin (n+2)) : Set (S n) :=
  {x | ∃ a : Fin (n+2) → ℝ, (∀ j, 0 ≤ a j) ∧ a i = 0 ∧ ∑ j, a j • (vertex n j).val = x.val}

/-- Each direction belongs to a radial facet, by subtracting the smallest
centered coordinate from all the coefficients. -/
theorem exists_mem_facet (n : ℕ) (x : S n) : ∃ i, x ∈ facet n i := by
  classical
  let c := (chart n).symm x.val
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => c.val j) Finset.univ_nonempty
  let t (j : Fin (n+2)) := c.val j - c.val i
  refine ⟨i,fun j => t j * radius n,fun j => mul_nonneg (sub_nonneg.mpr (hi j (Finset.mem_univ j)))
    (radius_pos n).le, by simp [t],?_⟩
  have h (j : Fin (n+2)) : (t j * radius n) • (vertex n j).val = chart n (t j • centered n j) := by
    change (t j * radius n) • ((radius n)⁻¹ • _) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (radius_pos n).ne', mul_one, map_smul]
  have hc : ∑ j, t j • centered n j = c := by
    simp only [t, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_centered, smul_zero, sub_zero,
      recover_centered]
  simp only [h, ← map_sum, hc, c, LinearIsometryEquiv.apply_symm_apply]

/-- The opposite vertex's antipode is at most `π/2` away from every point of its radial facet. -/
theorem angle_facet_center {n : ℕ} {i : Fin (n+2)} {x : S n} (hx : x ∈ facet n i) :
    θ x (-(vertex n i)) ≤ Real.pi/2 := by
  obtain ⟨a,ha,hi,hs⟩ := hx
  rw [neg_right, angle_formula]
  suffices h : Real.pi/2 ≤ Real.arccos ⟪x.val,(vertex n i).val⟫ by linarith
  apply Real.pi_div_two_le_arccos.mpr
  rw [← hs, sum_inner]
  apply Finset.sum_nonpos
  intro j _
  by_cases he : j=i
  · subst j
    simp [hi]
  · rw [real_inner_smul_left,inner_vertex_ne he]
    exact mul_nonpos_of_nonneg_of_nonpos (ha j) (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))

end RegularSimplex
end TopComb.Rips
