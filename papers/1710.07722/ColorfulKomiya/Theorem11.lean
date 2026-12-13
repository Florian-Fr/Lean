module

public import ColorfulKomiya.Defs

/-!
# The colorful polytopal KKMS theorem (Theorem 1.1)

`theorem_1_1` and its version for open sets `theorem_1_1_isOpen` (the remark after the proof of
Theorem 1.1). The points `y_σ^{(j)}` lie in the cones `C_σ`, read as positive hulls
`{t • x | t ≥ 0, x ∈ σ}` (`cone`). As in the paper, each `y_σ^{(j)} = t • x` with `t > 0` is
replaced by the point `x ∈ σ` (and `y_σ^{(j)} = 0` by any point of `σ`), since `0` lies in the
convex hull of points `t_i • x_i` with `t_i > 0` iff it lies in the convex hull of the `x_i`
(`zero_mem_convexHull_range_of_smul`). The families are indexed by all nonempty faces of `P`;
the sets of the face `P` itself are empty (`hAP`), so the covering condition at `σ = P` is the
paper's `P ⊆ ⋃_{τ ≠ P} A_τ^{(j)}`. The general form `TopComb.Polytope.colorful_komiya` (or
`colorful_komiya_isOpen`) with target `0 ∈ P` then gives the result.
-/

@[expose] public section

open Set Geometry TopComb.Polytope

namespace ColorfulKomiya

/-- If every `y i` is `0` or a positive multiple of `x i`, and `0` is in the convex hull of the
`x i`, then `0` is in the convex hull of the `y i`. -/
theorem zero_mem_convexHull_range_of_smul {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module ℝ V] {x y : ι → V} (h : ∀ i, y i = 0 ∨ ∃ t > (0 : ℝ), y i = t • x i)
    (hx : (0 : V) ∈ convexHull ℝ (range x)) : (0 : V) ∈ convexHull ℝ (range y) := by
  classical
  by_cases hz : ∃ i, y i = 0
  · obtain ⟨i, hi⟩ := hz
    exact subset_convexHull ℝ _ ⟨i, hi⟩
  push Not at hz
  have h' : ∀ i, ∃ t > (0 : ℝ), y i = t • x i := fun i => (h i).resolve_left (hz i)
  choose t ht hyt using h'
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, hsum⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination s x w hw1] at hsum
  set v : ι → ℝ := fun i => w i / t i
  have hv0 : ∀ i ∈ s, 0 ≤ v i := fun i hi => div_nonneg (hw0 i hi) (ht i).le
  have hvpos : 0 < ∑ i ∈ s, v i := by
    refine Finset.sum_pos' hv0 ?_
    by_contra hneg
    push Not at hneg
    have : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos fun i hi => by
      have h1 := hneg i hi
      have h2 := ht i
      simp only [v] at h1
      by_contra h3
      push Not at h3
      exact absurd (div_pos h3 h2) (not_lt.2 h1)
    linarith
  have hc := s.centerMass_mem_convexHull hv0 hvpos (z := y) fun i _ => mem_range_self i
  have h0 : s.centerMass v y = 0 := by
    rw [Finset.centerMass]
    have : ∑ i ∈ s, v i • y i = ∑ i ∈ s, w i • x i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hyt i, smul_smul]
      congr 1
      simp only [v]
      field_simp [(ht i).ne']
    rw [this, hsum, smul_zero]
  rwa [h0] at hc

variable {k : ℕ} {P : Set (E k)}

/-- The points of the faces replacing the points of the cones. -/
theorem exists_points_of_mem_cone (y : Fin (k + 1) → Face P → E k)
    (hy : ∀ j σ, σ.1 ≠ P → y j σ ∈ cone σ.1) :
    ∃ x : Fin (k + 1) → Face P → E k, (∀ j σ, x j σ ∈ σ.1) ∧
      ∀ j σ, σ.1 ≠ P → y j σ = 0 ∨ ∃ t > (0 : ℝ), y j σ = t • x j σ := by
  have h : ∀ j (σ : Face P), ∃ z ∈ σ.1, σ.1 ≠ P → y j σ = 0 ∨ ∃ t > (0 : ℝ), y j σ = t • z := by
    intro j σ
    by_cases hσ : σ.1 = P
    · obtain ⟨z, hz⟩ := σ.2.2
      exact ⟨z, hz, fun h => absurd hσ h⟩
    · obtain ⟨t, ht, z, hz, hyz⟩ := hy j σ hσ
      refine ⟨z, hz, fun _ => ?_⟩
      rcases ht.lt_or_eq with ht | ht
      · exact Or.inr ⟨t, ht, hyz⟩
      · left
        rw [hyz, ← ht, zero_smul]
  choose x hx hxy using h
  exact ⟨x, hx, hxy⟩

/-- The final step of Theorem 1.1: from faces for the rescaled points to faces for the given
points. -/
theorem conclusion_of_points (y x : Fin (k + 1) → Face P → E k)
    (hxy : ∀ j σ, σ.1 ≠ P → y j σ = 0 ∨ ∃ t > (0 : ℝ), y j σ = t • x j σ)
    (A : Fin (k + 1) → Face P → Set (E k)) (hAP : ∀ j σ, σ.1 = P → A j σ = ∅)
    (σ : Fin (k + 1) → Face P) (h1 : (0 : E k) ∈ convexHull ℝ (range fun i => x i (σ i)))
    (h2 : (⋂ i, A i (σ i)).Nonempty) :
    (∀ i, (σ i).1 ≠ P) ∧ (0 : E k) ∈ convexHull ℝ (range fun i => y i (σ i)) ∧
      (⋂ i, A i (σ i)).Nonempty := by
  obtain ⟨z, hz⟩ := h2
  have hne : ∀ i, (σ i).1 ≠ P := fun i hi => by
    have := mem_iInter.1 hz i
    rw [hAP i (σ i) hi] at this
    exact this
  exact ⟨hne, zero_mem_convexHull_range_of_smul (fun i => hxy i (σ i) (hne i)) h1, z, hz⟩

/-- **Theorem 1.1** of arXiv:1710.07722 (the colorful polytopal KKMS theorem). Let `P ⊆ ℝ^k` be a
`k`-dimensional polytope with `0 ∈ P`. For every nonempty proper face `σ` of `P` let
`y_σ^{(1)}, …, y_σ^{(k+1)}` be points of the cone `C_σ` (read as `{t • x | t ≥ 0, x ∈ σ}`) and
`A_σ^{(1)}, …, A_σ^{(k+1)} ⊆ P` closed sets (the families are indexed by all nonempty faces, the
sets of `P` itself being empty). If `σ ⊆ ⋃_{τ ⊆ σ} A_τ^{(j)}` for every face `σ` and every `j`,
then there are proper faces `σ_1, …, σ_{k+1}` with
`0 ∈ conv {y_{σ_1}^{(1)}, …, y_{σ_{k+1}}^{(k+1)}}` and
`A_{σ_1}^{(1)} ∩ ⋯ ∩ A_{σ_{k+1}}^{(k+1)} ≠ ∅`. -/
theorem theorem_1_1 (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P = k)
    (h0 : (0 : E k) ∈ P)
    (y : Fin (k + 1) → Face P → E k) (hy : ∀ j σ, σ.1 ≠ P → y j σ ∈ cone σ.1)
    (A : Fin (k + 1) → Face P → Set (E k)) (hA : ∀ j σ, IsClosed (A j σ) ∧ A j σ ⊆ P)
    (hAP : ∀ j σ, σ.1 = P → A j σ = ∅)
    (hcov : ∀ j (σ : Face P), σ.1 ⊆ ⋃ (τ : Face P) (_ : τ.1 ⊆ σ.1), A j τ) :
    ∃ σ : Fin (k + 1) → Face P, (∀ i, (σ i).1 ≠ P) ∧
      (0 : E k) ∈ convexHull ℝ (range fun i => y i (σ i)) ∧ (⋂ i, A i (σ i)).Nonempty := by
  obtain ⟨x, hx, hxy⟩ := exists_points_of_mem_cone y hy
  obtain ⟨σ, h1, h2⟩ := colorful_komiya hP hdim.le x hx A (fun j σ => (hA j σ).1) hcov h0
  exact ⟨σ, conclusion_of_points y x hxy A hAP σ h1 h2⟩

/-- **Theorem 1.1** of arXiv:1710.07722 for open sets (the remark after its proof): the statement
of `theorem_1_1` for sets `A_σ^{(j)} ⊆ P` that are open in `P`. -/
theorem theorem_1_1_isOpen (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P = k)
    (h0 : (0 : E k) ∈ P)
    (y : Fin (k + 1) → Face P → E k) (hy : ∀ j σ, σ.1 ≠ P → y j σ ∈ cone σ.1)
    (A : Fin (k + 1) → Face P → Set (E k))
    (hA : ∀ j σ, IsOpen (((↑) : P → E k) ⁻¹' A j σ) ∧ A j σ ⊆ P)
    (hAP : ∀ j σ, σ.1 = P → A j σ = ∅)
    (hcov : ∀ j (σ : Face P), σ.1 ⊆ ⋃ (τ : Face P) (_ : τ.1 ⊆ σ.1), A j τ) :
    ∃ σ : Fin (k + 1) → Face P, (∀ i, (σ i).1 ≠ P) ∧
      (0 : E k) ∈ convexHull ℝ (range fun i => y i (σ i)) ∧ (⋂ i, A i (σ i)).Nonempty := by
  obtain ⟨x, hx, hxy⟩ := exists_points_of_mem_cone y hy
  obtain ⟨σ, h1, h2⟩ :=
    colorful_komiya_isOpen hP hdim.le x hx A (fun j σ => (hA j σ).1) hcov h0
  exact ⟨σ, conclusion_of_points y x hxy A hAP σ h1 h2⟩

end ColorfulKomiya
