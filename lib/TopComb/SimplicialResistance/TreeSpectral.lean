module

public import TopComb.SimplicialResistance.TreeWeights

/-!
# Rank and characteristic polynomial of the weighted up-Laplacian

The dimension of the row space of the boundary is at most the number
of rows left after deleting the faces of a tree one dimension below.
For the normalized Laplacian the characteristic polynomial records
the product of the nonzero eigenvalues in the degree of its nullity.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial TopComb.Laplacian
open TopComb.SetChain (RedHom facesFin mem_facesFin bdFace)

namespace TopComb.SimplicialResistance

/-- The first nonzero coefficient of the characteristic polynomial of
a real symmetric matrix occurs at its nullity. -/
theorem first_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsHermitian) :
    (∀ i < Fintype.card ι - A.rank, A.charpoly.coeff i = 0) ∧
    A.charpoly.coeff (Fintype.card ι - A.rank) ≠ 0 := by
  let Z := univ.filter fun i => h.eigenvalues i = 0
  let Q : ℝ[X] := ∏ i ∈ univ.filter (fun i => h.eigenvalues i ≠ 0), (X - C (h.eigenvalues i))
  have hZ : #Z + A.rank = Fintype.card ι := by
    rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype, ← Finset.card_univ]
    exact card_filter_add_card_filter_not (fun i => h.eigenvalues i = 0)
  have hQ : A.charpoly = X ^ #Z * Q := by
    rw [h.charpoly_eq, ← prod_filter_mul_prod_filter_not univ fun i => h.eigenvalues i = 0]
    congr 1
    rw [prod_congr rfl fun i hi => by
      rw [(mem_filter.mp hi).2,RCLike.ofReal_zero,C_0,sub_zero],prod_const]
  rw [show Fintype.card ι - A.rank = #Z by omega, hQ]
  constructor
  · intro i hi
    rw [coeff_X_pow_mul',ite_eq_right (not_le.mpr hi)]
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  unfold Q
  rw [eval_prod]
  exact prod_ne_zero_iff.mpr fun i hi => by simpa using (mem_filter.mp hi).2

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
  (W : FaceWeight K) {k : ℕ} {U : Finset (Finset V)}

omit [LinearOrder V] in
theorem faces_eq_facesFin (K : Set (Finset V)) (k : ℕ) :
    faces K (k+1) = facesFin K (k+1) := by
  ext t
  rw [mem_faces,mem_facesFin,← card_pos]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by rw [h.2]; exact Nat.succ_pos _⟩⟩

/-- The face sets in the two conventions agree in positive cardinalities. -/
def faceEquiv (K : Set (Finset V)) (k : ℕ) : ↥(facesFin K (k+1)) ≃ ↥(faces K (k+1)) :=
  Equiv.subtypeEquivRight fun _ => by rw [faces_eq_facesFin]

theorem incidence_rank (K : Set (Finset V)) (k : ℕ) :
    (incidence K (k+1)).rank = (laplacianMatrix K (k+1)).rank := by
  let B := fun I J : Finset (Finset V) =>
    (Matrix.of fun (s : I) (t : J) => bdFace ℝ t.val s.val)
  change (B (faces K (k+1)) (faces K (k+1+1))).rank = _
  rw [faces_eq_facesFin, faces_eq_facesFin, ← rank_self_mul_transpose]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_coe_sort (facesFin K (k+1+1)) fun t =>
    bdFace ℝ t i.val * bdFace ℝ t j.val

theorem Root.rank_le (h : Root K U k) (ht : Finite (RedHom ℤ K k)) :
    (normalizedBoundary W (k+1)).rank ≤ #(facesFin K (k+1) \ U) := by
  obtain ⟨T,hT⟩ := exists_isSpanningTree ht
  have hs : U ⊆ facesFin K (k+1) := fun _ hu => mem_facesFin.mpr (h.subset _ hu)
  have h₁ := (first_coeff (isHermitian_laplacianMatrix K (k+1))).2
  have hl : U.card ≤ Fintype.card ↥(facesFin K (k+1)) -
      (laplacianMatrix K (k+1)).rank :=
    le_of_not_gt fun hi => h₁ (coeff_charpoly_eq_zero W.isLowerSet h.subset h.independent
      (h.torsion_ne W.isLowerSet) hT hi)
  have h₂ := (laplacianMatrix K (k+1)).rank_le_card_height
  rw [Fintype.card_coe] at hl h₂
  rw [normalizedBoundary_eq,card_sdiff_of_subset hs]
  exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans
    (by rw [incidence_rank]; omega)

/-- Matrix of the weighted up-Laplacian in orthonormal coordinates
in dimension `k`. -/
def upMatrix (k : ℕ) :=
  normalizedBoundary W (k+1) * (normalizedBoundary W (k+1))ᵀ

theorem upMatrix_hermitian (k : ℕ) : (upMatrix W k).IsHermitian :=
  Matrix.ext fun i j => by
    simp only [upMatrix, conjTranspose_apply, star_trivial, Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Definition 10.15 applied to the up-Laplacian. -/
def pseudoDet (k : ℕ) : ℝ :=
  ∏ i, if (upMatrix_hermitian W k).eigenvalues i = 0 then 1
    else (upMatrix_hermitian W k).eigenvalues i

theorem Root.coeff_eq_zero (h : Root K U k) (ht : Finite (RedHom ℤ K k))
    (i : ℕ) (hi : i < U.card) : (upMatrix W k).charpoly.coeff i = 0 := by
  refine (first_coeff (upMatrix_hermitian W k)).1 _ ?_
  have hb := h.rank_le W ht
  have hs : U ⊆ facesFin K (k+1) := fun _ hu => mem_facesFin.mpr (h.subset _ hu)
  have hc := card_le_card hs
  rw [card_sdiff_of_subset hs] at hb
  rw [upMatrix,rank_self_mul_transpose,Fintype.card_coe,congrArg card (faces_eq_facesFin K k)]
  omega

/-- The same matrix indexed by the faces in the augmented convention,
with the diagonal normalization on its two sides. -/
def scaledUp (k : ℕ) : Matrix ↥(facesFin K (k+1)) ↥(facesFin K (k+1)) ℝ :=
  let D := diagonal fun s : facesFin K (k+1) => (Real.sqrt (W s.val))⁻¹
  D * upLaplacianMatrix ℝ K k W * D

theorem upMatrix_reindex (k : ℕ) :
    upMatrix W k = reindex (faceEquiv K k) (faceEquiv K k) (scaledUp W k) := by
  ext i j
  rw [upMatrix, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  unfold scaledUp
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ = (Real.sqrt (W i.val))⁻¹ *
    (∑ t ∈ facesFin K (k+2), W t * (bdFace ℝ t i.val * bdFace ℝ t j.val)) *
      (Real.sqrt (W j.val))⁻¹
  rw [← faces_eq_facesFin K (k+1), ← Finset.sum_coe_sort (faces K (k+2)),
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [transpose_apply, normalizedBoundary, of_apply, of_apply]
  have h : Real.sqrt (W t.val) ^ 2 = W t.val := Real.sq_sqrt (weight_pos W t).le
  linear_combination (Real.sqrt (W i.val))⁻¹ * (Real.sqrt (W j.val))⁻¹ *
    bdFace ℝ t.val i.val * bdFace ℝ t.val j.val * h

end TopComb.SimplicialResistance
