module

public import TopComb.SimplicialResistance.Pseudoinverse

/-!
# The effective resistance operator

For a boundary map `d`, both expressions in Equation (34) of arXiv:2511.10749 are
orthogonal projection onto the image of the adjoint. This identifies the effective
resistance of a chain with the squared norm of its projection.
-/

@[expose] public section

noncomputable section

open LinearMap

namespace TopComb.SimplicialResistance

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  (d : E →ₗ[ℝ] F)

/-- The up Laplacian on the target of the boundary map, §3 of arXiv:2511.10749. -/
def upLaplacian : F →ₗ[ℝ] F := d ∘ₗ d.adjoint

/-- The effective resistance operator, Equation (34) of arXiv:2511.10749. -/
def resistanceOperator : E →ₗ[ℝ] E := d.adjoint ∘ₗ pseudoInverse (upLaplacian d) ∘ₗ d

/-- Proposition 6.9 of arXiv:2511.10749. The effective resistance operator is the
orthogonal projection onto the image of the adjoint of the boundary. -/
theorem resistanceOperator_eq_projection :
    resistanceOperator d = (range d.adjoint).starProjection.toLinearMap := by
  ext x
  have hx : d x ∈ range (upLaplacian d) := by
    rw [upLaplacian, range_self_comp_adjoint]
    exact mem_range_self d x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact ⟨pseudoInverse (upLaplacian d) (d x), rfl⟩
  · rw [orthogonal_range, adjoint_adjoint, mem_ker, map_sub]
    exact sub_eq_zero.mpr (apply_pseudoInverse_of_mem (upLaplacian d) hx).symm

/-- Equality of the two expressions in Equation (34) of arXiv:2511.10749. -/
theorem resistanceOperator_eq_comp :
    resistanceOperator d = d.adjoint ∘ₗ pseudoInverse d.adjoint :=
  (resistanceOperator_eq_projection d).trans (comp_pseudoInverse d.adjoint).symm

theorem isProj_resistanceOperator : IsProj (range d.adjoint) (resistanceOperator d) := by
  rw [resistanceOperator_eq_projection]
  exact ⟨Submodule.starProjection_apply_mem _, fun _ hx =>
    Submodule.starProjection_eq_self_iff.mpr hx⟩

theorem isSymmetric_resistanceOperator : (resistanceOperator d).IsSymmetric := by
  rw [resistanceOperator_eq_projection]
  exact (range d.adjoint).starProjection_isSymmetric

theorem range_resistanceOperator : range (resistanceOperator d) = range d.adjoint := by
  rw [resistanceOperator_eq_projection, Submodule.range_starProjection]

theorem ker_resistanceOperator : ker (resistanceOperator d) = ker d := by
  rw [resistanceOperator_eq_projection, Submodule.ker_starProjection, orthogonal_range,
    adjoint_adjoint]

theorem resistanceOperator_idempotent (x : E) :
    resistanceOperator d (resistanceOperator d x) = resistanceOperator d x :=
  (isProj_resistanceOperator d).map_id _ ((isProj_resistanceOperator d).map_mem x)

/-- The bilinear form of Definition 6.2 of arXiv:2511.10749 on the space of chains. -/
def form : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := innerₗ E ∘ₗ resistanceOperator d

/-- Effective resistance of a chain, Definition 6.6 of arXiv:2511.10749. -/
def resistance (x : E) : ℝ := form d x x

/-- Symmetry in Corollary 6.10 of arXiv:2511.10749. -/
theorem form_comm (x y : E) : form d x y = form d y x :=
  ((isSymmetric_resistanceOperator d) x y).trans (real_inner_comm _ _)

/-- Corollary 6.10, Equation (35) of arXiv:2511.10749. -/
theorem resistance_eq_norm_sq (x : E) : resistance d x = ‖resistanceOperator d x‖ ^ 2 := by
  change inner ℝ (resistanceOperator d x) x = _
  calc
    _ = inner ℝ (resistanceOperator d (resistanceOperator d x)) x := by
      rw [resistanceOperator_idempotent]
    _ = inner ℝ (resistanceOperator d x) (resistanceOperator d x) :=
      (isSymmetric_resistanceOperator d) _ _
    _ = _ := real_inner_self_eq_norm_sq _

theorem resistance_nonneg (x : E) : 0 ≤ resistance d x := by
  rw [resistance_eq_norm_sq]
  exact sq_nonneg _

end TopComb.SimplicialResistance
