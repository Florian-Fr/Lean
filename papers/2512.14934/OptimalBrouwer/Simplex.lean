module

public import OptimalBrouwer.Basic

@[expose] public section

/-!
# A unit regular simplex

We center the coordinate vectors in the hyperplane perpendicular to the
all-ones vector in `ℝ^(n+1)`, scale them to unit length, and transport that
hyperplane isometrically to `ℝ^n`. This construction uses only Mathlib.
-/

noncomputable section

open Set Metric
open scoped BigOperators RealInnerProductSpace

namespace OptimalBrouwer

def simplexOnes (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun _ => 1)

@[simp] theorem simplexOnes_apply (n : ℕ) (i : Fin (n + 1)) :
    simplexOnes n i = 1 := rfl

theorem simplexOnes_ne_zero (n : ℕ) : simplexOnes n ≠ 0 := by
  intro h
  have hh := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h
  simp at hh

theorem simplexOnes_inner (n : ℕ) :
    ⟪simplexOnes n, simplexOnes n⟫ = (n : ℝ) + 1 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  simp

def simplexCentered (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single i 1 - ((n : ℝ) + 1)⁻¹ • simplexOnes n

theorem simplexCentered_inner (n : ℕ) (i j : Fin (n + 1)) :
    ⟪simplexCentered n i, simplexCentered n j⟫ =
      (if i = j then 1 else 0) - ((n : ℝ) + 1)⁻¹ := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [simplexCentered, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, simplexOnes_inner]
  simp [PiLp.single_apply, hN, eq_comm]

theorem simplexCentered_norm_sq (n : ℕ) (i : Fin (n + 1)) :
    ‖simplexCentered n i‖ ^ 2 = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [← real_inner_self_eq_norm_sq, simplexCentered_inner]
  simp only [ite_true]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem simplexCentered_dist_sq (n : ℕ) (i j : Fin (n + 1)) (hij : i ≠ j) :
    dist (simplexCentered n i) (simplexCentered n j) ^ 2 = 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, simplexCentered_norm_sq,
    simplexCentered_norm_sq, simplexCentered_inner, ite_eq_right hij]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem simplexCentered_mem (n : ℕ) (i : Fin (n + 1)) :
    simplexCentered n i ∈ (ℝ ∙ simplexOnes n)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold simplexCentered
  rw [inner_sub_right, real_inner_smul_right, simplexOnes_inner,
    EuclideanSpace.inner_single_right]
  simp [hN]

theorem sum_simplexCentered (n : ℕ) : ∑ i, simplexCentered n i = 0 := by
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  ext k
  simp [simplexCentered, Finset.sum_sub_distrib, hN]

def simplexIsometry (n : ℕ) :
    (ℝ ∙ simplexOnes n)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (OrthonormalBasis.fromOrthogonalSpanSingleton n (simplexOnes_ne_zero n)).repr

def simplexScale (n : ℕ) : ℝ := Real.sqrt (((n : ℝ) + 1) / n)

/-- Unit regular simplex vertices in dimension `n`. -/
def unitSimplexVertex (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  simplexIsometry n (simplexScale n • ⟨simplexCentered n i, simplexCentered_mem n i⟩)

theorem norm_unitSimplexVertex {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    ‖unitSimplexVertex n i‖ = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hs : ‖unitSimplexVertex n i‖ ^ 2 = 1 := by
    simp only [unitSimplexVertex, LinearIsometryEquiv.norm_map, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    change simplexScale n ^ 2 * ‖simplexCentered n i‖ ^ 2 = 1
    rw [simplexScale, Real.sq_sqrt (by positivity), simplexCentered_norm_sq]
    field_simp
  nlinarith [norm_nonneg (unitSimplexVertex n i)]

theorem sum_unitSimplexVertex (n : ℕ) : ∑ i, unitSimplexVertex n i = 0 := by
  have hsum : (∑ i, (⟨simplexCentered n i, simplexCentered_mem n i⟩ :
      (ℝ ∙ simplexOnes n)ᗮ)) = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_zero] using sum_simplexCentered n
  calc
    (∑ i, unitSimplexVertex n i) = simplexIsometry n
        (simplexScale n • ∑ i, (⟨simplexCentered n i, simplexCentered_mem n i⟩ :
          (ℝ ∙ simplexOnes n)ᗮ)) := by
      rw [Finset.smul_sum, map_sum]
      rfl
    _ = 0 := by rw [hsum, smul_zero, map_zero]

theorem dist_unitSimplexVertex {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    dist (unitSimplexVertex n i) (unitSimplexVertex n j) = R n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hs : dist (unitSimplexVertex n i) (unitSimplexVertex n j) ^ 2 = R n ^ 2 := by
    simp only [dist_eq_norm, unitSimplexVertex, ← map_sub, LinearIsometryEquiv.norm_map,
      ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    change simplexScale n ^ 2 * ‖simplexCentered n i - simplexCentered n j‖ ^ 2 = R n ^ 2
    rw [simplexScale, Real.sq_sqrt (by positivity), ← dist_eq_norm,
      simplexCentered_dist_sq n i j hij, R_sq hn]
    ring
  exact (sq_eq_sq₀ dist_nonneg (R_nonneg n)).mp hs

theorem dist_unitSimplexVertex_le {n : ℕ} (hn : 1 ≤ n) (i j : Fin (n + 1)) :
    dist (unitSimplexVertex n i) (unitSimplexVertex n j) ≤ R n := by
  by_cases hij : i = j
  · subst j
    simpa using R_nonneg n
  · exact (dist_unitSimplexVertex hn i j hij).le

/-- Existence of a centered regular simplex on the unit sphere. -/
theorem exists_unit_regular_simplex {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖v i‖ = 1) ∧ (∑ i, v i) = 0 ∧
        ∀ i j, i ≠ j → dist (v i) (v j) = R n :=
  ⟨unitSimplexVertex n, norm_unitSimplexVertex hn, sum_unitSimplexVertex n,
    dist_unitSimplexVertex hn⟩

end OptimalBrouwer
