module

public import TopComb.Rips.Critical.RegularSimplex
public import TauCeti.Analysis.InnerProductSpace.Reflection

/-! # Rotating a regular simplex to its negative

If the antipodal isometry reverses orientation, compose it with the hyperplane
reflection swapping two simplex vertices. The resulting isometry is joined to the identity. -/

public section

noncomputable section
namespace TopComb.Rips.RegularSimplex

open TopComb.Rips
open scoped RealInnerProductSpace

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

private theorem determinant_mul {n : ℕ} (e f : V n ≃ₗᵢ[ℝ] V n) :
    (LinearEquiv.det (e*f).toLinearEquiv : ℝ) =
      (LinearEquiv.det e.toLinearEquiv : ℝ) * (LinearEquiv.det f.toLinearEquiv : ℝ) := by
  simp [LinearIsometryEquiv.mul_def]

private theorem rotation_endpoint (n : ℕ) : ∃ (e : V n ≃ₗᵢ[ℝ] V n) (σ : Equiv.Perm (Fin (n+2))),
    Function.Involutive σ ∧ (LinearEquiv.det e.toLinearEquiv : ℝ) = 1 ∧
    ∀ i, e (vertex n i).val = -(vertex n (σ i)).val := by
  classical
  let N : V n ≃ₗᵢ[ℝ] V n := LinearIsometryEquiv.neg ℝ
  have hN : N*N = 1 := by ext x : 1; change -(-x) = x; rw [neg_neg]
  have hsq : (LinearEquiv.det N.toLinearEquiv : ℝ) * (LinearEquiv.det N.toLinearEquiv : ℝ) = 1 := by
    rw [← determinant_mul, hN]
    have e : (1 : V n ≃ₗᵢ[ℝ] V n).toLinearEquiv = (1 : V n ≃ₗ[ℝ] V n) := by
      ext x : 1
      rfl
    rw [e,map_one,Units.val_one]
  rcases mul_self_eq_one_iff.mp hsq with hdet | hdet
  · exact ⟨N,Equiv.refl _,fun _ => rfl,hdet,fun _ => rfl⟩
  let a : Fin (n+2) := 0
  let b : Fin (n+2) := Fin.last (n+1)
  have hab : a ≠ b := by intro he; have := congrArg Fin.val he; simp [a,b] at this
  let v := (vertex n a).val - (vertex n b).val
  have hv : v ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    have h₁ := inner_vertex_ne hab
    rw [eq, inner_self_eq_one_of_norm_eq_one (unit (vertex n b))] at h₁
    have ht : -1/((n:ℝ)+1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    linarith
  let L := (ℝ ∙ v)ᗮ.reflection
  have flip (i : Fin (n+2)) : L (vertex n i).val = (vertex n (Equiv.swap a b i)).val := by
    have first : L (vertex n a).val = (vertex n b).val :=
      Submodule.reflection_sub ((unit _).trans (unit _).symm)
    by_cases hi : i = a
    · subst i
      simpa using first
    by_cases hj : i = b
    · subst i
      rw [Equiv.swap_apply_right, ← first]
      exact Submodule.reflection_reflection _ _
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [v]
    rw [inner_sub_left, inner_vertex_ne (Ne.symm hi), inner_vertex_ne (Ne.symm hj), sub_self]
  refine ⟨N*L,Equiv.swap a b,Equiv.swap_apply_self a b,?_,fun i => congrArg Neg.neg (flip i)⟩
  rw [determinant_mul, hdet, TauCeti.linearEquiv_det_reflection_orthogonal_singleton hv]
  norm_num

/-- An interval of congruent labelled simplices whose final vertices are the negatives
of the initial vertices, with labels permuted by an involution. -/
theorem exists_rotation (n : ℕ) :
    ∃ (R : ℝ → EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)))
      (σ : Equiv.Perm (Fin (n+2))), Function.Involutive σ ∧
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (n+1)) => R p.1 p.2) ∧
      (∀ i, R 0 (vertex n i).val = (vertex n i).val) ∧
      ∀ i, R 1 (vertex n i).val = -(vertex n (σ i)).val := by
  obtain ⟨e,σ,hσ,he,hs⟩ := rotation_endpoint n
  obtain ⟨R,hR,h₀,h₁⟩ := e.exists_contDiff_path_of_det_eq_one he
  exact ⟨R,σ,hσ,hR.continuous,fun i => h₀ _,fun i => (h₁ _).trans (hs i)⟩

end TopComb.Rips.RegularSimplex
