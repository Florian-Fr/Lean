module

public import TopComb.Convex.Gale

/-!
# Chapter 5: The Gale transform

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.6, p. 108.
-/

public section

open Submodule Set TopComb.Gale

namespace LecturesOnDiscreteGeometry

/-- **The Gale transform** (p. 108). Let `a` be a sequence of `n` points in `ℝ^d` that affinely span
`ℝ^d`, and let `V ⊆ ℝ^n` be spanned by the rows of the matrix with the columns `(a_i, 1)`. A
sequence `g` in `ℝ^(n-d-1)` is a Gale transform of `a` if the rows of the matrix with the columns
`g_i` form a basis of the orthogonal complement of `V`. -/
theorem page_108_gale_transform {n d q : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d))
    (g : Fin n → EuclideanSpace ℝ (Fin q)) :
    IsGaleDual a g ↔
      LinearIndependent ℝ (fun j : Fin q => WithLp.toLp 2 fun i => g i j) ∧
        span ℝ (range fun j : Fin q => WithLp.toLp 2 fun i => g i j) =
          (span ℝ (insert (WithLp.toLp 2 fun _ => 1)
            (range fun j : Fin d => WithLp.toLp 2 fun i => a i j)) :
              Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ := by
  have h : ∀ l : EuclideanSpace ℝ (Fin n), IsAffRel a l.ofLp ↔
      l ∈ (span ℝ (insert (WithLp.toLp 2 fun _ => 1)
        (range fun j : Fin d => WithLp.toLp 2 fun i => a i j)) :
          Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ := by
    intro l
    have h1 : l ∈ (span ℝ (insert (WithLp.toLp 2 fun _ => 1)
        (range fun j : Fin d => WithLp.toLp 2 fun i => a i j)) :
          Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ ↔
        ∀ u ∈ insert (WithLp.toLp 2 fun _ => 1)
          (range fun j : Fin d => WithLp.toLp 2 fun i => a i j), inner ℝ u l = 0 := by
      rw [mem_orthogonal]
      refine ⟨fun h u hu => h u (subset_span hu), fun h u hu => ?_⟩
      induction hu using span_induction with
      | mem u hu => exact h u hu
      | zero => exact inner_zero_left _
      | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
    rw [h1, forall_mem_insert, forall_mem_range]
    refine and_congr ?_ ?_
    · simp [PiLp.inner_apply]
    · rw [PiLp.ext_iff]
      refine forall_congr' fun j => ?_
      simp [PiLp.inner_apply]
  exact and_congr_right fun _ => ⟨fun h' => Submodule.ext fun l => (h' l).trans (h l),
    fun h' l => (SetLike.ext_iff.1 h' l).trans (h l).symm⟩

end LecturesOnDiscreteGeometry
