module

public import TopComb.CriticalGroups.Basic
public import TopComb.Laplacian.TreeEigenvalues
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# The order of critical groups and spanning trees

Let `S` be a finite simplicial complex, and let `τ_i` be the number of its spanning trees in
dimension `i`, where a tree `T` is counted with the square of the order of the reduced integral
homology of its complex in degree `i - 1` (`treeNumber`). If there is a spanning tree in dimension
`i` whose complex has no reduced integral homology in degree `i - 1`, then the critical group in
dimension `i` has `τ_{i+1}` elements. Let `π_i` be the product of the nonzero eigenvalues of the
Laplacian `∂ ∂*` on the chains in dimension `i - 1` (`eigenvalueProduct`). The simplicial matrix
tree theorem gives `π_i |H̃_{i-2}(S)|² = τ_i τ_{i-1}`, so that the numbers `τ_i` are alternating
products of the numbers `π_j` if the reduced integral homology of `S` vanishes in low degrees.

## Main results

* `TopComb.Laplacian.card_criticalGroup`, `TopComb.Laplacian.card_criticalGroup_one`: **the order of
  the critical group.**
* `TopComb.Laplacian.finite_criticalGroup`: critical groups are finite if there are spanning trees.
* `TopComb.Laplacian.exists_isSpanningTree`: existence of spanning trees.
* `TopComb.Laplacian.eigenvalueProduct_mul`: **the simplicial matrix tree theorem** for the product
  of the nonzero eigenvalues.
* `TopComb.Laplacian.card_criticalGroup_eq_prod`: the order of the critical group as an alternating
  product.

## References

* A. M. Duval, C. J. Klivans, J. L. Martin, *Critical groups of simplicial complexes*,
  arXiv:1101.3981.
* A. M. Duval, C. J. Klivans, J. L. Martin, *Simplicial matrix-tree theorems*, arXiv:0802.2576.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)}

/-- The torsion-weighted number `τ_i` of the spanning trees of `S` in dimension `i`: a spanning tree
is counted with the square of the order of the reduced integral homology of its complex in degree
`i - 1`. The spanning trees in dimension zero are the vertices. -/
def treeNumber (S : Set (Finset α)) : ℕ → ℕ
  | 0 => #(facesFin S 1)
  | k + 1 => ∑ T ∈ spanningTrees S k, Nat.card (RedHom ℤ (skeletonWith S T k) k) ^ 2

theorem treeNumber_pos {k : ℕ} {T : Finset (Finset α)} (hT : IsSpanningTree S T k) :
    0 < treeNumber S (k + 1) := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨T, mem_spanningTrees.2 hT, ?_⟩
  have := hT.finite
  exact pow_pos Nat.card_pos 2

theorem cast_treeNumber (R : Type*) [CommRing R] (S : Set (Finset α)) (k : ℕ) :
    (treeNumber S (k + 1) : R) = ∑ T ∈ spanningTrees S k, (∏ t ∈ T, (1 : Finset α → R) t) *
      (Nat.card (RedHom ℤ (skeletonWith S T k) k) : R) ^ 2 := by
  simp [treeNumber]

/-! ### The order of the critical group -/

/-- The order of the critical group for a set `U` of faces that supports no nonzero cycle, such that
every boundary is the boundary of a chain on `U`. -/
theorem card_criticalGroup_of_relTorsion_eq_one (hS : IsLowerSet S) {k : ℕ}
    {U : Finset (Finset α)} (hU : ∀ u ∈ U, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0)
    (hc : relTorsion S U k = 1) : Nat.card (criticalGroup S (k + 1)) = treeNumber S (k + 1) := by
  obtain ⟨e⟩ := nonempty_criticalGroup_equiv_of_relTorsion_eq_one hS hU hU0 hc
  rw [Nat.card_congr e.toEquiv, ← natAbs_det_eq_card_quotient, det_reducedLaplacian ℤ hS hU hU0,
    ← cast_treeNumber, hc, Nat.cast_one, one_pow, one_mul, Int.natAbs_natCast]

/-- **Corollary 4.2 of arXiv:1101.3981** (A. M. Duval, C. J. Klivans and J. L. Martin). Suppose that
the finite complex `S` has a spanning tree in dimension `k + 1` whose complex has no reduced
integral homology in degree `k`. Then the order of the critical group in dimension `k + 1` is the
torsion-weighted number of the spanning trees in dimension `k + 2`. If there are none, both sides
are zero, that is, the critical group is infinite. -/
theorem card_criticalGroup (hS : IsLowerSet S) {k : ℕ} {U : Finset (Finset α)}
    (hU : IsSpanningTree S U k) (h : Subsingleton (RedHom ℤ (skeletonWith S U k) k)) :
    Nat.card (criticalGroup S (k + 2)) = treeNumber S (k + 2) :=
  card_criticalGroup_of_relTorsion_eq_one hS hU.subset hU.eq_zero (relTorsion_eq_one hS hU.subset h)

/-- The case of dimension zero: the order of the critical group in dimension zero of a finite
complex with a vertex is the number of the spanning trees in dimension one. -/
theorem card_criticalGroup_one (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) :
    Nat.card (criticalGroup S 1) = treeNumber S 1 :=
  card_criticalGroup_of_relTorsion_eq_one hS
    (fun u hu => by rw [mem_singleton.1 hu]; exact ⟨hv, card_singleton v⟩)
    (fun _ => eq_zero_of_singleton) (relTorsion_singleton S v)

/-- Critical groups are finite if there are spanning trees. -/
theorem finite_criticalGroup (hS : IsLowerSet S) {k : ℕ} {U T : Finset (Finset α)}
    (hU : IsSpanningTree S U k) (h : Subsingleton (RedHom ℤ (skeletonWith S U k) k))
    (hT : IsSpanningTree S T (k + 1)) : Finite (criticalGroup S (k + 2)) :=
  Nat.finite_of_card_ne_zero (card_criticalGroup hS hU h ▸ (treeNumber_pos hT).ne')

/-! ### Existence of spanning trees -/

/-- **Existence of spanning trees.** If the reduced integral homology of `S` in degree `k` is
finite, that is, the rational homology vanishes, then `S` has a spanning tree in dimension `k + 1`.
-/
theorem exists_isSpanningTree {k : ℕ} (hfin : Finite (RedHom ℤ S k)) :
    ∃ T, IsSpanningTree S T k := by
  classical
  let P : Finset (Finset α) → Prop := fun T =>
    ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ T) → bd ℤ z = 0 → z = 0
  obtain ⟨T, hT, hmax⟩ := exists_max_image ((facesFin S (k + 2)).powerset.filter P) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, fun z hz _ => Finsupp.ext fun s =>
      by_contra fun h => notMem_empty _ (hz s h)⟩⟩
  obtain ⟨hTF, hT0⟩ := mem_filter.1 hT
  have hTF' : ∀ t ∈ T, t ∈ S ∧ #t = k + 2 := fun t ht => mem_facesFin.1 (mem_powerset.1 hTF ht)
  refine ⟨T, hTF', hT0, ?_⟩
  -- a multiple of the boundary of each face is the boundary of a chain on `T`
  have h1 : ∀ t ∈ facesFin S (k + 2), ∃ n : ℤ, n ≠ 0 ∧
      n • bdFace ℤ t ∈ boundaryGroup (T : Set (Finset α)) := by
    intro t ht
    by_cases htT : t ∈ T
    · exact ⟨1, one_ne_zero, Finsupp.single t 1, Finsupp.single_mem_supported ℤ _ htT, by
        rw [one_smul]
        exact bd_single_one ℤ t⟩
    · have h2 : ¬ P (insert t T) := fun h => by
        have := hmax (insert t T) (mem_filter.2 ⟨mem_powerset.2
          (insert_subset ht (mem_powerset.1 hTF)), h⟩)
        rw [card_insert_of_notMem htT] at this
        omega
      simp only [P, not_forall] at h2
      obtain ⟨z, hz, hbd, hz0⟩ := h2
      have hzt : z t ≠ 0 := fun h => hz0 (hT0 z (fun s hs =>
        (mem_insert.1 (hz s hs)).resolve_left fun h' => hs (h' ▸ h)) hbd)
      refine ⟨-z t, neg_ne_zero.2 hzt, z - Finsupp.single t (z t), ?_, ?_⟩
      · refine (Finsupp.mem_supported ℤ _).2 fun s hs => ?_
        have hs' := Finsupp.mem_support_iff.1 hs
        have hst : s ≠ t := fun h => hs' (by rw [h, Finsupp.sub_apply, Finsupp.single_eq_same,
          sub_self])
        rw [Finsupp.sub_apply, Finsupp.single_apply, ite_eq_right hst.symm, sub_zero] at hs'
        exact (mem_insert.1 (hz s hs')).resolve_left hst
      · rw [map_sub, hbd, bd_single, zero_sub, neg_smul]
  choose! n hn0 hn using h1
  set N : ℤ := ∏ t ∈ facesFin S (k + 2), n t with hN
  have hN0 : N ≠ 0 := prod_ne_zero_iff.2 hn0
  have h2 : ∀ y ∈ boundaryGroup (faces S (k + 2)), N • y ∈ boundaryGroup (T : Set (Finset α)) := by
    rintro _ ⟨c, hc, rfl⟩
    change N • bd ℤ c ∈ _
    rw [bd_eq_sum fun t ht => mem_facesFin.2 ((supp_iff ℤ).1 hc t ht), smul_sum]
    refine sum_mem fun t ht => ?_
    obtain ⟨m, hm⟩ := dvd_prod_of_mem n ht
    rw [hN, hm, smul_smul, show n t * m * c t = (m * c t) * n t by ring, ← smul_smul]
    exact AddSubgroup.zsmul_mem _ (hn t ht) _
  set M := Nat.card (RedHom ℤ S k) with hM
  have hM0 : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hcyc : cycles ℤ (skeletonWith S T k) k = cycles ℤ S k := by
    rw [cycles, cycles, faces_skeletonWith' hTF']
  -- the homology group is finitely generated, and `N * M` annihilates it
  have hfg : Module.Finite ℤ (RedHom ℤ (skeletonWith S T k) k) := by
    have : Module.Finite ℤ (cycles ℤ (skeletonWith S T k) k) := inferInstance
    exact Module.Finite.of_surjective _ (homClass_surjective k)
  refine Module.finite_of_fg_torsion _ fun x => ?_
  obtain ⟨z, rfl⟩ := homClass_surjective (S := skeletonWith S T k) (R := ℤ) k x
  refine ⟨⟨N * M, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hN0 hM0)⟩, ?_⟩
  change (N * M) • homClass ℤ (skeletonWith S T k) k z = 0
  rw [← map_smul, homClass_eq_zero_iff, boundaries, faces_skeletonWith hTF']
  have hz : (z : Finset α →₀ ℤ) ∈ cycles ℤ S k := hcyc ▸ z.2
  have h3 : homClass ℤ S k ((M : ℤ) • ⟨z, hz⟩) = 0 := by
    rw [map_smul, natCast_zsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨c, hc, hcz⟩ := homClass_eq_zero_iff.1 h3
  obtain ⟨d, hd, hdz⟩ := h2 _ ⟨c, hc, rfl⟩
  refine ⟨d, hd, hdz.trans ?_⟩
  change N • bd ℤ c = (N * M) • (z : Finset α →₀ ℤ)
  rw [hcz, mul_smul]
  rfl

/-! ### Products of nonzero eigenvalues -/

/-- If the coefficients of the characteristic polynomial of a real symmetric matrix vanish below
degree `z`, and the coefficient in degree `z` is not zero, then up to the sign this coefficient is
the product of the nonzero eigenvalues. -/
theorem prod_nonzero_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {z : ℕ} (h₁ : ∀ i < z, A.charpoly.coeff i = 0)
    (h₂ : A.charpoly.coeff z ≠ 0) : ∏ i, (if hA.eigenvalues i = 0 then 1 else hA.eigenvalues i) =
      (-1) ^ (Fintype.card ι - z) * A.charpoly.coeff z := by
  set Z := univ.filter fun i => hA.eigenvalues i = 0
  set Q : ℝ[X] := ∏ i ∈ univ.filter (fun i => hA.eigenvalues i ≠ 0), (X - C (hA.eigenvalues i))
  have hQ : A.charpoly = X ^ #Z * Q := by
    rw [hA.charpoly_eq, ← prod_filter_mul_prod_filter_not univ fun i => hA.eigenvalues i = 0]
    congr 1
    rw [prod_congr rfl fun i hi => by
      rw [(mem_filter.1 hi).2, RCLike.ofReal_zero, C_0, sub_zero], prod_const]
  have hQ0 : Q.coeff 0 = ∏ i ∈ univ.filter (fun i => hA.eigenvalues i ≠ 0),
      -hA.eigenvalues i := by
    rw [coeff_zero_eq_eval_zero, eval_prod]
    exact prod_congr rfl fun i _ => by simp
  have hQ1 : Q.coeff 0 ≠ 0 := by
    rw [hQ0]
    exact prod_ne_zero_iff.2 fun i hi => neg_ne_zero.2 (mem_filter.1 hi).2
  have hZ : #Z = z := by
    refine le_antisymm (not_lt.1 fun h => h₂ ?_) (not_lt.1 fun h => hQ1 ?_)
    · rw [hQ, coeff_X_pow_mul', ite_eq_right (not_le.2 h)]
    · rw [← h₁ _ h, hQ, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  have hcard : #(univ.filter fun i => hA.eigenvalues i ≠ 0) = Fintype.card ι - z := by
    have := card_filter_add_card_filter_not (s := univ) fun i => hA.eigenvalues i = 0
    rw [card_univ] at this
    change #Z + _ = _ at this
    change #(univ.filter fun i => ¬ hA.eigenvalues i = 0) = _
    omega
  rw [hQ, ← hZ, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, hQ0, prod_neg, hcard, hZ,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, prod_ite, prod_const_one,
    one_mul]

/-- The matrix of the Laplacian `∂ ∂*` on the real chains on the faces with `m` vertices. -/
def laplacianMatrix (S : Set (Finset α)) (m : ℕ) : Matrix ↥(facesFin S m) ↥(facesFin S m) ℝ :=
  Matrix.of fun s s' => ∑ t ∈ facesFin S (m + 1), bdFace ℝ t (s : Finset α) * bdFace ℝ t s'

theorem isHermitian_laplacianMatrix (S : Set (Finset α)) (m : ℕ) :
    (laplacianMatrix S m).IsHermitian :=
  Matrix.ext fun s s' => by
    simp only [conjTranspose_apply, laplacianMatrix, of_apply, star_trivial]
    exact sum_congr rfl fun t _ => mul_comm _ _

/-- The product `π_i` of the nonzero eigenvalues of the Laplacian `∂ ∂*` on the chains in dimension
`i - 1`, that is, on the faces with `i` vertices. -/
def eigenvalueProduct (S : Set (Finset α)) (i : ℕ) : ℝ :=
  ∏ j, if (isHermitian_laplacianMatrix S i).eigenvalues j = 0 then 1 else
    (isHermitian_laplacianMatrix S i).eigenvalues j

theorem laplacianMatrix_eq (S : Set (Finset α)) (k : ℕ) :
    laplacianMatrix S (k + 1) = upLaplacianMatrix ℝ S k 1 := by
  ext s s'
  simp [laplacianMatrix, upLaplacianMatrix]

/-- The coefficients of the characteristic polynomial of the Laplacian vanish below the number of
the elements of a spanning tree. -/
theorem coeff_charpoly_eq_zero (hS : IsLowerSet S) {k : ℕ} {U₀ T₀ : Finset (Finset α)}
    (hU₀ : ∀ u ∈ U₀, u ∈ faces S (k + 1))
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U₀) → bd ℤ z = 0 → z = 0)
    (hc : relTorsion S U₀ k ≠ 0) (hT₀ : IsSpanningTree S T₀ k) {i : ℕ} (hi : i < #U₀) :
    (laplacianMatrix S (k + 1)).charpoly.coeff i = 0 := by
  classical
  have hsub : U₀ ⊆ facesFin S (k + 1) := fun u hu => mem_facesFin.2 (hU₀ u hu)
  have hle := card_le_card hsub
  have hcard := hT₀.card_eq hS (A := facesFin S (k + 1) \ U₀) hU₀
    (fun s => by rw [mem_sdiff, mem_facesFin]; rfl) hU0 hc
  rw [card_sdiff_of_subset hsub] at hcard
  have h1 := charpoly_coeff_eq_sum_minors (upLaplacianMatrix ℝ S k 1) (#(facesFin S (k + 1)) - i)
    (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe, show #(facesFin S (k + 1)) - (#(facesFin S (k + 1)) - i) = i by omega,
    sum_principal_minors ℝ S k 1 (m := i) (by omega)] at h1
  rw [laplacianMatrix_eq, h1, sum_eq_zero, mul_zero]
  intro U hU
  obtain ⟨hU1, hU2⟩ := mem_powersetCard.1 hU
  have hdet : (reducedLaplacian ℤ S U k 1).det = 0 := by
    set A := facesFin S (k + 1) \ U with hA
    have hAc : Fintype.card ↥A = #(facesFin S (k + 1)) - i := by
      rw [Fintype.card_coe, hA, card_sdiff_of_subset hU1, hU2]
    have e : ∀ T : {T : Finset (Finset α) // #T = Fintype.card ↥A}, ↥A ≃ T.1 := fun T =>
      Fintype.equivOfCardEq (T.2.symm.trans (Fintype.card_coe _).symm)
    rw [reducedLaplacian_eq_mul, det_mul_diagonal_mul_transpose _ _ e]
    refine sum_eq_zero fun T _ => ?_
    by_cases hT : T.1 ⊆ facesFin S (k + 2)
    · refine mul_eq_zero_of_right _ (by_contra fun h => ?_)
      have h2 := hT₀.card_le hS (fun t ht => mem_facesFin.1 (hT ht)) fun z hz hbd =>
        eq_zero_of_minor_ne_zero (e T) (fun h0 => h (by
          rw [show ((Matrix.of fun (s : ↥A) (t : Finset α) => bdFace ℤ t (s : Finset α)).submatrix
            id fun i => (e T i : Finset α)) = Matrix.of fun s i : ↥A =>
              bdFace ℤ (e T i : Finset α) (s : Finset α) from rfl,
            h0, zero_pow two_ne_zero])) hz hbd
      rw [T.2, hAc] at h2
      omega
    · obtain ⟨t, ht, htS⟩ := not_subset.1 hT
      rw [prod_eq_zero ht (ite_eq_right htS), zero_mul]
  have hmap : reducedLaplacian ℝ S U k 1 =
      (reducedLaplacian ℤ S U k 1).map (Int.castRingHom ℝ) := by
    ext s s'
    simp only [reducedLaplacian, of_apply, map_apply, Pi.one_apply, one_mul, map_sum, map_mul]
    exact sum_congr rfl fun t _ => by
      rw [bdFace_intCast ℝ, bdFace_intCast ℝ t s']
      rfl
  rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]

/-- **Theorem 4.1 of arXiv:1101.3981**, first part, in dimension at least two (A. M. Duval,
C. J. Klivans and J. L. Martin, *Simplicial matrix-tree theorems*). Suppose that the reduced
integral homology of the finite complex `S` in the degrees `k` and `k + 1` is finite. Then the
product of the nonzero eigenvalues of the Laplacian on the chains in dimension `k + 1`, multiplied
by `|H̃_k(S)|²`, is `τ_{k+2} τ_{k+1}`. -/
theorem eigenvalueProduct_mul (hS : IsLowerSet S) {k : ℕ} (h₁ : Finite (RedHom ℤ S k))
    (h₂ : Finite (RedHom ℤ S (k + 1))) :
    eigenvalueProduct S (k + 2) * (Nat.card (RedHom ℤ S k) : ℝ) ^ 2 =
      treeNumber S (k + 2) * treeNumber S (k + 1) := by
  classical
  obtain ⟨U₀, hU₀⟩ := exists_isSpanningTree h₁
  obtain ⟨T₀, hT₀⟩ := exists_isSpanningTree h₂
  have hle : #U₀ ≤ #(facesFin S (k + 1 + 1)) :=
    card_le_card fun u hu => mem_facesFin.2 (hU₀.subset u hu)
  have hc : relTorsion S U₀ (k + 1) ≠ 0 := fun h => by
    have := hU₀.finite
    have h3 := relTorsion_mul_card hS hU₀.subset
    rw [h, zero_mul] at h3
    exact Nat.card_pos.ne h3
  have key := card_sq_mul_coeff_charpoly ℝ hS hU₀ (r := #(facesFin S (k + 1 + 1)) - #U₀)
    (by omega) 1
  rw [← cast_treeNumber, ← laplacianMatrix_eq] at key
  have hτ : (∑ U ∈ spanningTrees S k, (Nat.card (RedHom ℤ (skeletonWith S U k) k) : ℝ) ^ 2) =
      treeNumber S (k + 1) := by simp [treeNumber]
  rw [hτ] at key
  have h3 : (treeNumber S (k + 1) : ℝ) * treeNumber S (k + 1 + 1) ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.2 (treeNumber_pos hU₀).ne') (Nat.cast_ne_zero.2 (treeNumber_pos hT₀).ne')
  have h4 : (laplacianMatrix S (k + 1 + 1)).charpoly.coeff #U₀ ≠ 0 := fun h => h3 (by
    rw [← key, h, mul_zero, mul_zero])
  have h5 := prod_nonzero_eigenvalues (isHermitian_laplacianMatrix S (k + 1 + 1))
    (fun i hi => coeff_charpoly_eq_zero hS hU₀.subset hU₀.eq_zero hc hT₀ hi) h4
  rw [Fintype.card_coe] at h5
  rw [eigenvalueProduct, h5, mul_comm, key, mul_comm]

/-- The case of dimension one: the product of the nonzero eigenvalues of the Laplacian on the
vertices of a finite complex with finite reduced integral homology in degree zero is `τ_1 τ_0`,
where `τ_0` is the number of the vertices. -/
theorem eigenvalueProduct_one (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S)
    (h : Finite (RedHom ℤ S 0)) :
    eigenvalueProduct S 1 = treeNumber S 1 * treeNumber S 0 := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_isSpanningTree h
  have hU : ∀ w : α, {w} ∈ S → ∀ u ∈ ({{w}} : Finset (Finset α)), u ∈ faces S (0 + 1) :=
    fun w hw u hu => by rw [mem_singleton.1 hu]; exact ⟨hw, card_singleton w⟩
  have hv' : ({v} : Finset α) ∈ facesFin S 1 := mem_facesFin.2 ⟨hv, card_singleton v⟩
  have hpos : 0 < #(facesFin S 1) := card_pos.2 ⟨_, hv'⟩
  change 0 < #(facesFin S (0 + 1)) at hpos
  have h1 := charpoly_coeff_eq_sum_minors (upLaplacianMatrix ℝ S 0 1) (#(facesFin S (0 + 1)) - 1)
    (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe, show #(facesFin S (0 + 1)) - (#(facesFin S (0 + 1)) - 1) = 1 by omega,
    sum_principal_minors ℝ S 0 1 (m := 1) (by omega), ← laplacianMatrix_eq] at h1
  have h2 : ∑ U ∈ (facesFin S (0 + 1)).powersetCard 1, (reducedLaplacian ℝ S U 0 1).det =
      treeNumber S 0 * treeNumber S 1 := by
    have h3 : ∀ U ∈ (facesFin S (0 + 1)).powersetCard 1,
        (reducedLaplacian ℝ S U 0 1).det = treeNumber S 1 := by
      intro U hU'
      obtain ⟨hU1, hU2⟩ := mem_powersetCard.1 hU'
      obtain ⟨s, rfl⟩ := card_eq_one.1 hU2
      obtain ⟨hs, hsc⟩ := mem_facesFin.1 (hU1 (mem_singleton_self s))
      obtain ⟨w, rfl⟩ := card_eq_one.1 hsc
      rw [det_reducedLaplacian ℝ hS (hU w hs) (fun _ => eq_zero_of_singleton),
        relTorsion_singleton, ← cast_treeNumber, Nat.cast_one, one_pow, one_mul]
    rw [sum_congr rfl h3, sum_const, card_powersetCard, Nat.choose_one_right, nsmul_eq_mul]
    rfl
  rw [h2] at h1
  have h4 : (laplacianMatrix S (0 + 1)).charpoly.coeff 1 ≠ 0 := by
    rw [h1]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero ?_ ?_)
    · exact Nat.cast_ne_zero.2 hpos.ne'
    · exact Nat.cast_ne_zero.2 (treeNumber_pos hT₀).ne'
  have h5 := prod_nonzero_eigenvalues (isHermitian_laplacianMatrix S (0 + 1)) (fun i hi =>
    coeff_charpoly_eq_zero hS (hU v hv) (fun _ => eq_zero_of_singleton)
      (by rw [relTorsion_singleton]; exact one_ne_zero) hT₀ (by rwa [card_singleton])) h4
  rw [Fintype.card_coe] at h5
  rw [show eigenvalueProduct S 1 = eigenvalueProduct S (0 + 1) from rfl, eigenvalueProduct, h5, h1,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_comm]

/-- The case of dimension zero: the only eigenvalue of the Laplacian on the empty face is the number
`τ_0` of the vertices. -/
theorem eigenvalueProduct_zero (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) :
    eigenvalueProduct S 0 = treeNumber S 0 := by
  classical
  have h0 : facesFin S 0 = {∅} := by
    ext s
    rw [mem_facesFin, card_eq_zero, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hS (empty_subset _) hv, h⟩⟩
  have hc : Fintype.card ↥(facesFin S 0) = 1 := by rw [Fintype.card_coe, h0, card_singleton]
  let i₀ : ↥(facesFin S 0) := ⟨∅, by rw [h0]; exact mem_singleton_self _⟩
  have : Unique ↥(facesFin S 0) := ⟨⟨i₀⟩, fun a => Fintype.card_le_one_iff.1 hc.le _ _⟩
  have hdet : (laplacianMatrix S 0).det = treeNumber S 0 := by
    rw [det_unique]
    change ∑ t ∈ facesFin S (0 + 1), bdFace ℝ t _ * bdFace ℝ t _ = (#(facesFin S 1) : ℝ)
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨w, rfl⟩ := card_eq_one.1 (mem_facesFin.1 ht).2
    have hd : ((default : ↥(facesFin S 0)) : Finset α) = ∅ :=
      card_eq_zero.1 (mem_facesFin.1 (default : ↥(facesFin S 0)).2).2
    rw [hd, bdFace, sum_singleton]
    simp [sgn, pos, filter_singleton]
  have hpos : 0 < #(facesFin S 1) := card_pos.2 ⟨_, mem_facesFin.2 ⟨hv, card_singleton v⟩⟩
  have h1 : (laplacianMatrix S 0).charpoly.coeff 0 = -treeNumber S 0 := by
    have := det_eq_sign_charpoly_coeff (laplacianMatrix S 0)
    rw [hc, pow_one, hdet] at this
    linarith
  have h2 := prod_nonzero_eigenvalues (isHermitian_laplacianMatrix S 0) (z := 0)
    (fun i hi => (Nat.not_lt_zero i hi).elim) (by
      rw [h1]
      exact neg_ne_zero.2 (Nat.cast_ne_zero.2 hpos.ne'))
  rw [eigenvalueProduct, h2, h1, hc, Nat.sub_zero, pow_one, neg_one_mul, neg_neg]

/-! ### Alternating products -/

/-- The torsion-weighted number of the spanning trees in dimension `i` as an alternating product of
the numbers `π_0, …, π_i`, if the reduced integral homology of `S` vanishes in the degrees below
`i - 1` and is finite in degree `i - 1`. -/
theorem treeNumber_eq_prod (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) (i : ℕ)
    (h₁ : ∀ j, j + 1 < i → Subsingleton (RedHom ℤ S j))
    (h₂ : ∀ j, j + 1 = i → Finite (RedHom ℤ S j)) :
    (treeNumber S i : ℝ) = ∏ j ∈ range (i + 1), eigenvalueProduct S j ^ ((-1 : ℤ) ^ (i - j)) := by
  induction i with
  | zero => simp [eigenvalueProduct_zero hS hv]
  | succ i ih =>
    have hih := ih (fun j hj => h₁ j (by omega)) fun j hj => by
      have := h₁ j (by omega)
      infer_instance
    have hpos : (treeNumber S i : ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.2 ?_
      cases i with
      | zero => exact (card_pos.2 ⟨_, mem_facesFin.2 ⟨hv, card_singleton v⟩⟩).ne'
      | succ i =>
        have := h₁ i (by omega)
        obtain ⟨T, hT⟩ := exists_isSpanningTree (S := S) (k := i) inferInstance
        exact (treeNumber_pos hT).ne'
    have hstep : eigenvalueProduct S (i + 1) = treeNumber S (i + 1) * treeNumber S i := by
      cases i with
      | zero => exact eigenvalueProduct_one hS hv (h₂ 0 rfl)
      | succ i =>
        have := h₁ i (by omega)
        have h3 := eigenvalueProduct_mul hS (k := i) inferInstance (h₂ (i + 1) rfl)
        rwa [Nat.card_of_subsingleton (0 : RedHom ℤ S i), Nat.cast_one, one_pow, mul_one] at h3
    rw [prod_range_succ, Nat.sub_self, pow_zero, zpow_one, hstep]
    have h4 : ∏ j ∈ range (i + 1), eigenvalueProduct S j ^ ((-1 : ℤ) ^ (i + 1 - j)) =
        (treeNumber S i : ℝ)⁻¹ := by
      rw [hih, ← prod_inv_distrib]
      refine prod_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (mem_range_succ_iff.1 hj), pow_succ, mul_neg_one, _root_.zpow_neg]
    rw [h4]
    field_simp

/-- **Corollary 4.4 of arXiv:1101.3981** (A. M. Duval, C. J. Klivans and J. L. Martin). Suppose that
the finite complex `S` has a vertex and a spanning tree in dimension `k + 1` whose complex has no
reduced integral homology in degree `k`, and that the reduced integral homology of `S` vanishes in
the degrees at most `k` and is finite in degree `k + 1`. Then the order of the critical group in
dimension `i = k + 1` is the alternating product of the numbers `π_0, …, π_{i+1}`. -/
theorem card_criticalGroup_eq_prod (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S) {k : ℕ}
    {U : Finset (Finset α)} (hU : IsSpanningTree S U k)
    (h : Subsingleton (RedHom ℤ (skeletonWith S U k) k))
    (h₁ : ∀ j ≤ k, Subsingleton (RedHom ℤ S j)) (h₂ : Finite (RedHom ℤ S (k + 1))) :
    (Nat.card (criticalGroup S (k + 2)) : ℝ) =
      ∏ j ∈ range (k + 3), eigenvalueProduct S j ^ ((-1 : ℤ) ^ (k + 2 - j)) := by
  rw [card_criticalGroup hS hU h]
  exact treeNumber_eq_prod hS hv (k + 2) (fun j hj => h₁ j (by omega)) fun j hj => by
    obtain rfl : j = k + 1 := by omega
    exact h₂

/-- The case of dimension zero: the order of the critical group in dimension zero of a finite
complex with finite reduced integral homology in degree zero is `π_1 / π_0`. -/
theorem card_criticalGroup_one_eq_div (hS : IsLowerSet S) {v : α} (hv : {v} ∈ S)
    (h : Finite (RedHom ℤ S 0)) :
    (Nat.card (criticalGroup S 1) : ℝ) = eigenvalueProduct S 1 / eigenvalueProduct S 0 := by
  have hpos : 0 < #(facesFin S 1) := card_pos.2 ⟨_, mem_facesFin.2 ⟨hv, card_singleton v⟩⟩
  rw [card_criticalGroup_one hS hv, eigenvalueProduct_one hS hv h, eigenvalueProduct_zero hS hv,
    mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.2 hpos.ne'

end TopComb.Laplacian
