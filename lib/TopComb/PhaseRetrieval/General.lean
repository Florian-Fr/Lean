module

public import TopComb.PhaseRetrieval.Numbers
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Phase retrieval by `2r − 1` rank-one measurements

Families of `2r − 1` vectors in general position in `ℝ^r` (every `r` of them linearly independent)
give `2r − 1` rank-one positive semidefinite measurements `w wᵀ` that do phase retrieval on `ℝ^r`
(R. Balan, P. G. Casazza, D. Edidin, *On signal reconstruction without phase*, Appl. Comput.
Harmon. Anal. 20 (2006)). The vectors here are points of the moment curve,
`wᵢ = (1, i, i², …, i^{r−1})`: a nonzero `u` is orthogonal to at most `r − 1` of them, since
`∑ⱼ uⱼ tʲ` has at most `r − 1` roots. If `⟪wᵢ, u⟫⟪wᵢ, v⟫ = 0` for all `i`, one of the two
vectors is orthogonal to at least `r` of the `wᵢ`, so `u = 0` or `v = 0`: the family is
nonsingular. Hence `PRPSD (2r − 1) r` and `p₊(r) ≤ 2r − 1` (`pPlus_le_two_mul_sub_one`).

Open density of the phase-retrieving families is proved in `GenericTopology.lean`
(`isOpen_dense_doesPR_rankOne`, `exists_open_dense_doesPR_rankOne`).

From the formalization of arXiv:2609.26723 (`papers/2609.26723`): the odd upper bound of its
Corollary 5.1.
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix Polynomial Finset

/-- The point `(1, t, t², …, t^{r−1})` of the moment curve in `ℝ^r`. -/
def momentVector (r : ℕ) (t : ℝ) : Fin r → ℝ := fun j => t ^ (j : ℕ)

/-- A vector orthogonal to `r` distinct points of the moment curve in `ℝ^r` is zero. -/
theorem eq_zero_of_dotProduct_momentVector {r : ℕ} {u : Fin r → ℝ} (s : Finset ℝ)
    (hs : r ≤ #s) (h : ∀ t ∈ s, u ⬝ᵥ momentVector r t = 0) : u = 0 := by
  let p : ℝ[X] := ∑ j : Fin r, C (u j) * X ^ (j : ℕ)
  have heval : ∀ t, p.eval t = u ⬝ᵥ momentVector r t := by
    intro t
    simp [p, eval_finsetSum, dotProduct, momentVector]
  have hp : p = 0 := by
    by_contra hp
    refine hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
      (fun t ht => (heval t).trans (h t ht)) ?_)
    have := (natDegree_lt_iff_degree_lt hp).mpr (degree_sum_fin_lt u)
    omega
  funext j
  have hc := congrArg (fun q : ℝ[X] => q.coeff j) hp
  simp [p, Fin.val_inj] at hc
  simpa using hc

/-- **Balan–Casazza–Edidin, existence form.** The `2r − 1` rank-one forms `wᵢwᵢᵀ`,
`wᵢ = (1, i, …, i^{r−1})`, are nonsingular on `ℝ^r`. -/
theorem nonsingular_momentVector (r : ℕ) :
    Nonsingular fun i : Fin (2 * r - 1) =>
      vecMulVec (momentVector r (i : ℝ)) (momentVector r (i : ℝ)) := by
  classical
  intro u v huv
  have hprod : ∀ i : Fin (2 * r - 1),
      u ⬝ᵥ momentVector r (i : ℝ) = 0 ∨ v ⬝ᵥ momentVector r (i : ℝ) = 0 := by
    intro i
    have := huv i
    rw [dotProduct_vecMulVec_self_mulVec, dotProduct_comm (momentVector r _) v] at this
    exact mul_eq_zero.mp this
  let S := univ.filter fun i : Fin (2 * r - 1) => u ⬝ᵥ momentVector r (i : ℝ) = 0
  let T := univ.filter fun i : Fin (2 * r - 1) => v ⬝ᵥ momentVector r (i : ℝ) = 0
  have hST : S ∪ T = univ := by
    ext i; simpa [S, T] using hprod i
  have hcard : 2 * r - 1 ≤ #S + #T := by
    calc 2 * r - 1 = #(S ∪ T) := by rw [hST, card_univ, Fintype.card_fin]
      _ ≤ #S + #T := card_union_le _ _
  have hinj : Function.Injective fun i : Fin (2 * r - 1) => ((i : ℕ) : ℝ) :=
    Nat.cast_injective.comp Fin.val_injective
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Or.inl (funext fun j => j.elim0)
  by_cases hS : r ≤ #S
  · refine Or.inl (eq_zero_of_dotProduct_momentVector
      (S.image fun i : Fin (2 * r - 1) => ((i : ℕ) : ℝ))
      (by rwa [card_image_of_injective _ hinj]) ?_)
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  · refine Or.inr (eq_zero_of_dotProduct_momentVector
      (T.image fun i : Fin (2 * r - 1) => ((i : ℕ) : ℝ))
      (by rw [card_image_of_injective _ hinj]; omega) ?_)
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2

/-- `2r − 1` positive semidefinite measurements do phase retrieval on `ℝ^r`
(Balan–Casazza–Edidin). -/
theorem prpsd_two_mul_sub_one (r : ℕ) : PRPSD (2 * r - 1) r :=
  ⟨_, fun _ => vecMulVec_self_posSemidef _, (nonsingular_momentVector r).doesPR fun _ =>
    Matrix.isHermitian_iff_isSymm.mp (vecMulVec_self_posSemidef _).isHermitian⟩

/-- `p₊(r) ≤ 2r − 1` (Balan–Casazza–Edidin). -/
theorem pPlus_le_two_mul_sub_one (r : ℕ) : pPlus r ≤ 2 * r - 1 :=
  pPlus_le (prpsd_two_mul_sub_one r)

end TopComb.PhaseRetrieval
