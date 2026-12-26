module

public import Mathlib.Data.List.GetD
public import TopComb.AlgebraicShifting.BjornerKalai

/-!
# Exterior algebraic shifting

This module collects the results on exterior algebraic shifting. Let `K` be a simplicial complex
with vertices in a finite linearly ordered set `V`, and let `k` be a field. Not all elements of `V`
need to be vertices of `K`.

* `TopComb.AlgebraicShifting.algebraicShift k K` is the exterior algebraic shifting of `K` (G.
  Kalai). It is defined by the exterior face ring of `K` and a generic basis over a field of
  rational functions (`TopComb.AlgebraicShifting.genericBasis`), and it is a special case of the
  shifting `TopComb.AlgebraicShifting.exteriorShift e f K` with respect to an arbitrary basis `f`.
* It is a shifted complex (`TopComb.AlgebraicShifting.isShifted_algebraicShift`) with the face
  numbers of `K` (`TopComb.AlgebraicShifting.faceCount_algebraicShift`), and it is monotone in `K`
  (`TopComb.AlgebraicShifting.algebraicShift_mono`).
* It has the reduced Betti numbers of `K` over `k`
  (`TopComb.AlgebraicShifting.finrank_redHom_algebraicShift`). They are the numbers of the faces
  `S` with `v ∉ S` and `S ∪ {v}` not a face, where `v` is the smallest vertex
  (`TopComb.AlgebraicShifting.finrank_redHom_eq_ncard_apexFreeFacets`).
* Shifted complexes are shellable in the nonpure sense
  (`TopComb.AlgebraicShifting.IsShifted.isNonpureShellable`) and, if they are nonempty, homotopy
  equivalent to wedges of spheres
  (`TopComb.AlgebraicShifting.IsNearCone.nonempty_homotopyEquiv_sphereWedge`,
  `TopComb.AlgebraicShifting.nonempty_homotopyEquiv_sphereWedge_algebraicShift`).
* **The theorem of Björner and Kalai** (`TopComb.AlgebraicShifting.exists_complex_iff`)
  characterizes the pairs of the sequence of face numbers and the sequence of reduced Betti numbers
  over `k` of nonempty finite simplicial complexes. It uses the theorem of
  Kruskal and Katona with the cascade formula
  (`TopComb.AlgebraicShifting.lowerShadowBound_le_card_shadow`).

## Examples

* `TopComb.AlgebraicShifting.exists_complex_acyclic_six`: over each field there is an acyclic
  complex with 6 vertices, 15 edges and 10 triangles. These are the face numbers of the
  triangulation of the projective plane with 6 vertices.
* `TopComb.AlgebraicShifting.not_exists_complex_four`: there is no complex with 4 vertices, 4 edges,
  no triangles, and the reduced Betti numbers `β_0 = 1`, `β_1 = 2`, although the numbers satisfy the
  formula of Euler and Poincaré.

## References

* A. Björner and G. Kalai, *An extended Euler–Poincaré theorem*, Acta Math. 161 (1988), 279–303.
* G. Kalai, *Algebraic shifting*, in: Computational Commutative Algebra and Combinatorics, Adv.
  Stud. Pure Math. 33 (2002), 121–163.
-/

@[expose] public section

open Module TauCeti.PreAbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopComb.AlgebraicShifting

open SetChain

/-- The cascade `5 = C(4, 3) + C(2, 2)` gives `∂_3(5) = C(4, 2) + C(2, 1) = 8`. -/
example : lowerShadowBound 3 5 = 8 := by decide

/-- **Example.** Over each field there is an acyclic complex with 6 vertices, 15 edges and 10
triangles. -/
theorem exists_complex_acyclic_six (k : Type*) [Field k] :
    ∃ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)), K ≠ ⊥ ∧
      (∀ d, K.faceCount d = [6, 15, 10].getD d 0) ∧
        ∀ d, finrank k (RedHom k (augFaces K) d) = 0 := by
  have hf : ∀ d, 3 ≤ d → [6, 15, 10].getD d 0 = 0 := fun d hd => List.getD_eq_default _ _ hd
  refine (exists_complex_iff (N := 3) (β := fun _ => 0) k hf fun _ _ => rfl).mpr
    ⟨by decide, fun d => ?_⟩
  rcases Nat.lt_or_ge d 3 with h | h
  · have h1 : ∀ d < 3, (lowerShadowBound (d + 1)
        ((alternatingTail (fun d => [6, 15, 10].getD d 0) (fun _ => 0) 3 (d + 1)).toNat + 0) : ℤ) ≤
          alternatingTail (fun d => [6, 15, 10].getD d 0) (fun _ => 0) 3 d := by decide
    exact h1 d h
  · rw [alternatingTail_eq_zero hf (fun _ _ => rfl) h,
      alternatingTail_eq_zero hf (fun _ _ => rfl) (h.trans (Nat.le_succ d))]
    simp

/-- **Example.** There is no complex with 4 vertices, 4 edges, no triangles, and the reduced Betti
numbers `β_0 = 1` and `β_1 = 2`. -/
theorem not_exists_complex_four (k : Type*) [Field k] :
    ¬ ∃ (n : ℕ) (K : PreAbstractSimplicialComplex (Fin n)), K ≠ ⊥ ∧
      (∀ d, K.faceCount d = [4, 4].getD d 0) ∧
        ∀ d, finrank k (RedHom k (augFaces K) d) = [1, 2].getD d 0 := by
  intro h
  have h1 := ((exists_complex_iff (N := 2) k (fun d hd => List.getD_eq_default _ _ hd)
    fun d hd => List.getD_eq_default _ _ hd).mp h).2 1
  exact absurd h1 (by decide)

end TopComb.AlgebraicShifting
