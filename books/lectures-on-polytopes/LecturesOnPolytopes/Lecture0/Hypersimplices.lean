module

public import Mathlib.Analysis.Convex.Birkhoff
public import TopComb.MatroidGeometry.UniformMatroid

/-!
# Lecture 0: hypersimplices and the Birkhoff polytope

G. M. Ziegler, *Lectures on Polytopes*, Examples 0.11 and 0.12, pp. 19–20.
-/

public section

open Set TopComb.MatroidGeometry

namespace LecturesOnPolytopes

/-- **Example 0.11, hypersimplices** (p. 19). The convex hull of the `0/1`-vectors in `ℝ^d` with
coordinate sum `k` is the set of the vectors with coordinates between `0` and `1` and with
coordinate sum `k`. -/
theorem example_0_11 {d k : ℕ} (hk : k ≤ d) :
    convexHull ℝ {v : Fin d → ℝ | (∀ i, v i = 0 ∨ v i = 1) ∧ ∑ i, v i = k} =
      {x : Fin d → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k} := by
  classical
  have hr : k ≤ Nat.card (Fin d) := by simpa using hk
  have h := matroidPolytope_uniformMatroid (α := Fin d) (r := k) (hr := hr)
  have h2 : {x : Fin d → ℝ | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = k} =
      {x | x ∈ Icc 0 1 ∧ ∑ a, x a = (k : ℝ)} := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [h2, ← h, matroidPolytope, familyPolytope]
  congr 1
  ext v
  constructor
  · rintro ⟨hv, hsum⟩
    have hv' : setVec {i | v i = 1} = v := by
      funext i
      rcases hv i with h | h <;> simp [setVec, indicator, h]
    refine ⟨{i | v i = 1}, (isBase_uniformMatroid (hr := hr)).2 ?_, hv'⟩
    have h3 : (∑ i, v i) = (({i | v i = 1} : Set (Fin d)).ncard : ℝ) := by
      rw [← hv', ncard_eq_toFinset_card']
      simp [setVec, indicator]
    exact_mod_cast h3.symm.trans hsum
  · rintro ⟨B, hB, rfl⟩
    have hB' : B.ncard = k := (isBase_uniformMatroid (hr := hr)).1 hB
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i ∈ B <;> simp [setVec, hi]
    · rw [← hB', ncard_eq_toFinset_card']
      simp [setVec, indicator]

/-- **Example 0.12, the Birkhoff polytope** (p. 20). The convex hull of the permutation matrices is
the set of the nonnegative matrices with row sums and column sums `1`. Its vertices are the
permutation matrices, `d!` in all. -/
theorem example_0_12 (d : ℕ) :
    convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ) =
        {X : Matrix (Fin d) (Fin d) ℝ |
          (∀ i j, 0 ≤ X i j) ∧ (∀ i, ∑ k, X i k = 1) ∧ ∀ j, ∑ k, X k j = 1} ∧
      (convexHull ℝ (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ)).extremePoints ℝ =
        range (fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ) ∧
      (range fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ).ncard = d.factorial := by
  have h := doublyStochastic_eq_convexHull_permMatrix (R := ℝ) (n := Fin d)
  have hinj : Function.Injective fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ := by
    intro σ τ hστ
    ext i
    have h1 := congrFun (congrFun hστ i) (σ i)
    simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply] at h1
    by_contra hne
    simp [Fin.ext_iff, Ne.symm hne] at h1
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans h.symm ?_
    ext X
    exact mem_doublyStochastic_iff_sum
  · refine Eq.trans ?_ (extremePoints_doublyStochastic (R := ℝ) (n := Fin d))
    exact congrArg _ h.symm
  · rw [← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]

end LecturesOnPolytopes
