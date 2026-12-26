module

public import TopComb.ManifoldFaceNumbers.Manifolds
public import TopComb.Volovikov.FieldAcyclic

/-!
# The Euler characteristic and the number of vertices

Let `K` be a closed homology manifold of dimension `2 m ≥ 2` with `n` vertices. W. Kühnel
conjectured the inequality `(2m+1 choose m+1) (-1) ^ m (χ(K) - 2) ≤ binom (n - m - 2) (m + 1)`, with
equality if all sets of `m + 1` vertices are faces. I. Novik and E. Swartz (arXiv:0711.0783,
Theorem 4.4) prove it for all closed orientable homology manifolds; see
`TopComb.ManifoldFaceNumbers.EulerBound` for the general case.

* `TopComb.ManifoldFaceNumbers.IsHomologyManifold.choose_mul_eulerChar_le_of_nonneg`: the
  inequality under the condition that `β̃_{m-1} - β̃_{m-2} + β̃_{m-3} - ⋯` is not negative.
* `TopComb.ManifoldFaceNumbers.heawood_inequality`: **Heawood's inequality**
  `3 (2 - χ) ≤ binom (n - 3) 2` for all triangulations of closed surfaces.
* `TopComb.ManifoldFaceNumbers.IsSemiEulerian.choose_mul_eulerChar_eq`: equality for complexes in
  which all sets of `m + 1` vertices are faces.
* `TopComb.ManifoldFaceNumbers.three_mul_add_three_le`: a triangulation of a closed manifold of
  dimension `2 m` with `H_m(M; ℤ/2) ≠ 0` has at least `3 m + 3` vertices.

## References

* W. Kühnel, *Tight polyhedral submanifolds and tight triangulations*, Lecture Notes in Math. 1612,
  Springer, 1995.
* I. Novik, *Upper bound theorems for homology manifolds*, Israel J. Math. 108 (1998), 45–82.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.FaceRing TopComb.FaceNumbers CategoryTheory
  AlgebraicTopology Module

namespace TopComb.ManifoldFaceNumbers

section Algebra

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {k : Type*} [Field k]
  {K : PreAbstractSimplicialComplex ι} {m : ℕ}

/-- **Kühnel's inequality for the Euler characteristic** of a closed homology manifold of dimension
`2 m ≥ 2` that satisfies Poincaré duality, under the condition that the alternating sum
`b_m - b_{m-1} + b_{m-2} - ⋯` of the numbers `b_p = dim H̃_{p-1}(K; k)` is not negative. -/
theorem IsHomologyManifold.choose_mul_eulerChar_le_of_nonneg (hm : m ≠ 0)
    (h : IsHomologyManifold k K (2 * m)) (hb : HasBettiSymmetry k K (2 * m + 1)) (hne : K ≠ ⊥)
    (halt : 0 ≤ alternatingBetti k K (m + 1)) :
    ((2 * m + 1).choose (m + 1) : ℤ) * ((-1) ^ m * (K.eulerChar - 2)) ≤
      (K.faceCount 0 - m - 2).choose (m + 1) := by
  have h1 := h.isSemiEulerian.neg_one_pow_mul_eulerChar_sub hm hb hne
  have h2 : ((2 * m + 1).choose (m + 1) : ℤ) *
      Module.finrank k (homologyOfCard k (augFaces K) (m + 1)) ≤
        (K.faceCount 0 - m - 2).choose (m + 1) := by
    exact_mod_cast h.choose_mul_middle_le hm hb hne
  rw [alternatingBetti_succ] at halt
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)) h2
  rw [h1]
  linarith

/-- **Equality in Kühnel's inequality.** Let `K` be a semi-Eulerian complex of dimension `2 m` with
`n ≥ 2 m + 2` vertices in which all sets of at most `m + 1` vertices are faces. Then
`(2m+1 choose m+1) (-1) ^ m (χ(K) - 2) = binom (n - m - 2) (m + 1)`. -/
theorem IsSemiEulerian.choose_mul_eulerChar_eq {n : ℕ} (h : IsSemiEulerian K (2 * m + 1))
    (hn : 2 * m + 1 < n) (hf : ∀ j ≤ m + 1, K.augFaceCount j = n.choose j) :
    ((2 * m + 1).choose (m + 1) : ℤ) * ((-1) ^ m * (K.eulerChar - 2)) =
      (n - m - 2).choose (m + 1) := by
  have h1 := h.hNumber_sub_sub (by omega : m ≤ 2 * m + 1)
  have hD : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h3 : 2 * m + 1 - m = m + 1 := by omega
  have h4 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← h3, Nat.choose_symm (by omega)]
  rw [h3, hD, hNumber_eq_of_augFaceCount_eq hn (by omega) hf,
    hNumber_eq_of_augFaceCount_eq hn (by omega) fun j hj => hf j (by omega)] at h1
  have h5 : (n - (2 * m + 1) + (m + 1) - 1).choose (m + 1) =
      (n - m - 2).choose m + (n - m - 2).choose (m + 1) := by
    rw [show n - (2 * m + 1) + (m + 1) - 1 = n - m - 2 + 1 by omega, Nat.choose_succ_succ']
  rw [h5, show n - (2 * m + 1) + m - 1 = n - m - 2 by omega] at h1
  rw [h4]
  push_cast at h1
  linear_combination -h1

end Algebra

/-! ### Triangulated manifolds -/

section Triangulations

variable {ι : Type} [Fintype ι] [LinearOrder ι] {K : PreAbstractSimplicialComplex ι}
  {M : Type} [TopologicalSpace M] [T2Space M]

/-- **Heawood's inequality.** Let `K` be a triangulation with `n` vertices of a closed surface.
Then `3 (2 - χ(K)) ≤ binom (n - 3) 2`. For complexes in which the links of the vertices are cycles,
the equivalent inequality `n (n - 7) ≥ -6 χ` is
`TopComb.TriangulatedSurfaces.IsTriangulatedSurface.neg_six_mul_eulerChar_le`. -/
theorem heawood_inequality [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (hne : K ≠ ⊥)
    (e : Nerve.Poly K ≃ₜ M) : 3 * (2 - K.eulerChar) ≤ (K.faceCount 0 - 3).choose 2 := by
  have h := isHomologyManifold_of_chartedSpace_ringHom (d := 2) (ZMod 2) e
  have h1 := h.choose_mul_eulerChar_le_of_nonneg (m := 1) one_ne_zero
    (hasBettiSymmetry_of_charTwo h hne) hne (by
      rw [alternatingBetti_succ, alternatingBetti, Finset.sum_range_one,
        finrank_homologyOfCard_zero hne]
      simp)
  have h2 : (2 * 1 + 1).choose (1 + 1) = 3 := by decide
  rw [h2, Nat.sub_sub] at h1
  refine le_trans (le_of_eq ?_) h1
  push_cast
  ring

omit [Fintype ι] [T2Space M] in
theorem finrank_homologyOfCard_one_eq_zero [Finite ι] [PathConnectedSpace M] (k : Type) [Field k]
    (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M) :
    finrank k (homologyOfCard k (augFaces K) 1) = 0 := by
  have h1 := finrank_singularHomology_poly k hne e 0
  have h2 := (Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one k
    (TopCat.of M)).mp (inferInstanceAs (PathConnectedSpace M))
  rw [TopCat.finrank_singularCohomology] at h2
  rw [h2, ite_eq_left rfl] at h1
  exact Nat.add_eq_right.mp h1.symm

/-- **The minimal number of vertices.** Let `K` be a triangulation of a closed manifold `M` of
dimension `2 m ≥ 2` with `H_m(M; F) ≠ 0` for a field `F` of characteristic two. Then `K` has at
least `3 m + 3` vertices. The triangulations with 6 and 9 vertices of the real and the
complex projective plane show that the bound is attained for `m = 1` and `m = 2`. (For `m = 2` this
uses the theorem of W. Kühnel and T. F. Banchoff on the complex with 9 vertices, which is not proved
here.) -/
theorem three_mul_add_three_le {m : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] (F : Type)
    [Field F] [CharP F 2] (hm : m ≠ 0) (hne : K ≠ ⊥) (e : Nerve.Poly K ≃ₜ M)
    (hH : finrank F (((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).obj (TopCat.of M)) ≠ 0) : 3 * m + 3 ≤ K.faceCount 0 := by
  have h1 := choose_mul_finrank_homology_le F hm hne e
  by_contra! hlt
  have h2 : (K.faceCount 0 - m - 2).choose (m + 1) < (2 * m + 1).choose (m + 1) := by
    refine (Nat.choose_le_choose (m + 1) (show K.faceCount 0 - m - 2 ≤ 2 * m by omega)).trans_lt ?_
    rw [Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact absurd (h1.trans_lt h2) (Nat.not_lt.mpr
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hH)))

end Triangulations

end TopComb.ManifoldFaceNumbers
