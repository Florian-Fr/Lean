module

public import TopComb.Laplacian.MatrixTree
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The characteristic polynomial of the Laplacian and spanning trees

Let `S` be a finite complex, `L` the matrix of the up-Laplacian on its faces with `k + 2` vertices,
with weights `x t` of the faces `t` with `k + 3` vertices (`upLaplacianMatrix`), and let `r` be the
number of rows of the reduced Laplacians, that is, the number of faces with `k + 2` vertices minus
the number of elements of a spanning tree in dimension `k + 1`. Then

`|H̃_k(S)|² e_r(L) = (∑_U |H̃_k(Δ_U)|²) (∑_T (∏_{t ∈ T} x t) |H̃_{k+1}(Δ_T)|²)`

(`card_sq_mul_coeff_charpoly`), where `U` and `T` range over the spanning trees of `S` in the
dimensions `k + 1` and `k + 2`, and `e_r(L)` is the elementary symmetric function of the
eigenvalues, that is, the coefficient of the characteristic polynomial up to the sign. The rank of
`L` is at most `r`. For real weights `x t ≥ 0` the matrix `L` is positive semidefinite, so that
`e_r(L)` is the product of its nonzero eigenvalues if the rank is `r`, and `0` otherwise.

This is the first part of the simplicial matrix tree theorem in A. Duval, C. Klivans, J. Martin,
*Simplicial matrix-tree theorems* (arXiv:0802.2576).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α]

/-- The matrix of the up-Laplacian on the faces with `k + 1` vertices, with the weights `x t` of the
faces with `k + 2` vertices: the matrix `D · diag(x) · Dᵀ` for the matrix `D` of the boundary
operator. -/
def upLaplacianMatrix (R : Type*) [CommRing R] (S : Set (Finset α)) (k : ℕ) (x : Finset α → R) :
    Matrix ↥(facesFin S (k + 1)) ↥(facesFin S (k + 1)) R :=
  Matrix.of fun s s' => ∑ t ∈ facesFin S (k + 2),
    x t * (bdFace R t (s : Finset α) * bdFace R t (s' : Finset α))

/-- A set `U` of faces with `k + 2` vertices without nonzero cycles has at most as many elements as
a spanning tree `T` in dimension `k + 1`. In particular two spanning trees have the same number of
elements. -/
theorem IsSpanningTree.card_le {S : Set (Finset α)} (hS : IsLowerSet S) {k : ℕ}
    {T U : Finset (Finset α)} (hT : IsSpanningTree S T k) (hU : ∀ u ∈ U, u ∈ S ∧ #u = k + 2)
    (hU0 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0) : #U ≤ #T := by
  classical
  have := hT.finite
  set n := Nat.card (RedHom ℤ (skeletonWith S T k) k) with hn
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  -- a multiple of the boundary of each element of `U` is a boundary of a chain on `T`
  have h1 : ∀ u : U, ∃ c : Finset α →₀ ℤ, (∀ s, c s ≠ 0 → s ∈ T) ∧
      bd ℤ c = (n : ℤ) • bdFace ℤ (u : Finset α) := by
    intro u
    have h2 : bdFace ℤ (u : Finset α) ∈ cycles ℤ (skeletonWith S T k) k := by
      rw [← bd_single_one]
      have h3 : bd ℤ (Finsupp.single (u : Finset α) 1) ∈ cycles ℤ S k :=
        bd_mem_cycles (fun s hs t ht => hS ht hs) ((supp_iff ℤ).2 fun s hs => by
          rw [Finsupp.single_apply] at hs
          obtain rfl : (u : Finset α) = s := by by_contra h; exact hs (ite_eq_right h)
          exact hU _ u.2)
      refine ⟨?_, h3.2⟩
      rw [faces_skeletonWith' hT.subset]
      exact h3.1
    have h3 : homClass ℤ (skeletonWith S T k) k ((n : ℤ) • ⟨_, h2⟩) = 0 := by
      rw [map_smul, natCast_zsmul]
      exact card_nsmul_eq_zero'
    obtain ⟨c, hc, hcb⟩ := homClass_eq_zero_iff.1 h3
    rw [faces_skeletonWith hT.subset] at hc
    exact ⟨c, fun s hs => (Finsupp.mem_supported ℤ c).1 hc (Finsupp.mem_support_iff.2 hs), hcb⟩
  choose c hcT hcb using h1
  let Φ : (U → ℤ) →ₗ[ℤ] (T → ℤ) := (rowMap T).toIntLinearMap ∘ₗ Fintype.linearCombination ℤ c
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h2 : ∑ u, y u • c u = 0 := by
      ext s
      by_cases hs : s ∈ T
      · exact congrFun hy ⟨s, hs⟩
      · rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Finsupp.smul_apply, show c u s = 0 by by_contra h; exact hs (hcT u s h), smul_zero]
    have h3 : (n : ℤ) • bd ℤ (∑ u : U, y u • Finsupp.single (u : Finset α) (1 : ℤ)) = 0 := by
      have h4 := congrArg (bd ℤ) h2
      rw [map_sum, map_zero] at h4
      rw [map_sum, Finset.smul_sum, ← h4]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, map_smul, bd_single_one, hcb, smul_comm]
    have h4 := hU0 _ (fun s hs => ?_) ((smul_eq_zero.1 h3).resolve_left hn0)
    · funext u
      have h5 := DFunLike.congr_fun h4 (u : Finset α)
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single u] at h5
      · simpa using h5
      · intro v _ hv
        rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right fun h => hv (Subtype.ext h),
          smul_zero]
      · simp
    · by_contra h
      refine hs ?_
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
      rintro rfl
      exact h i.2
  have h2 := LinearMap.finrank_le_finrank_of_injective hΦ
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe] at h2

/-- If a set `U` of faces with as many elements as a set `U₀` without nonzero cycles carries a
nonzero cycle, then the reduced Laplacian of `U` has determinant zero. -/
theorem det_reducedLaplacian_eq_zero (R : Type*) [CommRing R] {S : Set (Finset α)}
    (hS : IsLowerSet S) {k : ℕ} {U U₀ : Finset (Finset α)}
    (hU : U ⊆ facesFin S (k + 1)) (hU₀ : U₀ ⊆ facesFin S (k + 1)) (hcard : #U = #U₀)
    (h₀ : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U₀) → bd ℤ z = 0 → z = 0)
    {z : Finset α →₀ ℤ} (hz : ∀ s, z s ≠ 0 → s ∈ U) (hbd : bd ℤ z = 0) (hz0 : z ≠ 0)
    (x : Finset α → R) : (reducedLaplacian R S U k x).det = 0 := by
  classical
  set F := facesFin S (k + 1) with hF
  have e : ∀ T : {T : Finset (Finset α) // #T = Fintype.card ↥(F \ U)}, ↥(F \ U) ≃ T.1 := fun T =>
    Fintype.equivOfCardEq (by rw [Fintype.card_coe T.1, T.2])
  rw [reducedLaplacian_eq_mul, det_mul_diagonal_mul_transpose _ _ e]
  refine Finset.sum_eq_zero fun T _ => ?_
  by_cases hT : T.1 ⊆ facesFin S (k + 2)
  swap
  · obtain ⟨t, ht, ht'⟩ := Finset.not_subset.1 hT
    rw [Finset.prod_eq_zero ht (ite_eq_right ht'), zero_mul]
  set M := Matrix.of fun s i : ↥(F \ U) => bdFace ℤ (e T i : Finset α) (s : Finset α) with hM
  have h1 : ((Matrix.of fun (s : ↥(F \ U)) (t : Finset α) => bdFace R t (s : Finset α)).submatrix
      id fun i => (e T i : Finset α)).det = ((M.det : ℤ) : R) := by
    rw [Int.cast_det]
    congr 1
    ext s i
    exact bdFace_intCast R _ _
  suffices h : M.det = 0 by rw [h1, h, Int.cast_zero, zero_pow two_ne_zero, mul_zero]
  by_contra hdet
  -- the boundaries of `T`, the cycle `z` and the elements of `U₀` are independent
  let B : (T.1 → ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) := Fintype.linearCombination ℤ fun t => bdFace ℤ t
  let E : (U₀ → ℤ) →ₗ[ℤ] (Finset α →₀ ℤ) :=
    Fintype.linearCombination ℤ fun u => Finsupp.single (u : Finset α) 1
  let res : (Finset α →₀ ℤ) →ₗ[ℤ] (F → ℤ) := (rowMap F).toIntLinearMap
  have hB : ∀ y, B y = ∑ t, y t • bdFace ℤ (t : Finset α) := fun y => rfl
  have hE : ∀ y, E y = ∑ u, y u • Finsupp.single (u : Finset α) (1 : ℤ) := fun y => rfl
  have hBbd : ∀ y, bd ℤ (B y) = 0 := fun y => by
    rw [hB, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, bd_bdFace, smul_zero]
  have hEapp : ∀ (y : U₀ → ℤ) (u : U₀), E y u = y u := fun y u => by
    rw [hE, Finsupp.finsetSum_apply, Finset.sum_eq_single u]
    · simp
    · intro v _ hv
      rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right fun h => hv (Subtype.ext h),
        smul_zero]
    · simp
  have hEsupp : ∀ (y : U₀ → ℤ) (s : Finset α), E y s ≠ 0 → s ∈ U₀ := fun y s hs => by
    by_contra h
    refine hs ?_
    rw [hE, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, Finsupp.single_apply, ite_eq_right, smul_zero]
    rintro rfl
    exact h i.2
  have hBsupp : ∀ (y : T.1 → ℤ) (s : Finset α), B y s ≠ 0 → s ∈ F := fun y s hs => by
    rw [hB, Finsupp.finsetSum_apply] at hs
    obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    rw [Finsupp.smul_apply, bdFace_apply] at ht
    obtain ⟨v, hv, hvs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul ht)
    have h2 : (t : Finset α).erase v = s := by
      by_contra h; exact hvs (ite_eq_right h)
    obtain ⟨h3, h4⟩ := mem_facesFin.1 (hT t.2)
    refine mem_facesFin.2 ⟨h2 ▸ hS (Finset.erase_subset _ _) h3, ?_⟩
    rw [← h2, Finset.card_erase_of_mem hv, h4]
    rfl
  let Φ : ((T.1 → ℤ) × ℤ × (U₀ → ℤ)) →ₗ[ℤ] (F → ℤ) :=
    res ∘ₗ B.coprod ((LinearMap.toSpanSingleton ℤ _ z).coprod E)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, c, w⟩ h
    have h2 : B y + (c • z + E w) = 0 := by
      ext s
      by_cases hs : s ∈ F
      · exact congrFun h ⟨s, hs⟩
      · have h3 : B y s = 0 := by by_contra h; exact hs (hBsupp y s h)
        have h4 : z s = 0 := by by_contra h; exact hs (hU (hz s h))
        have h5 : E w s = 0 := by by_contra h; exact hs (hU₀ (hEsupp w s h))
        simp [h3, h4, h5]
    have h3 : E w = 0 := by
      refine h₀ _ (hEsupp w) ?_
      have h4 := congrArg (bd ℤ) h2
      rw [map_add, map_add, map_smul, hbd, hBbd, smul_zero, zero_add, zero_add, map_zero] at h4
      exact h4
    have hw : w = 0 := funext fun u => by rw [← hEapp w u, h3]; rfl
    rw [h3, add_zero] at h2
    have hy : y = 0 := by
      have h4 : M *ᵥ (fun i => y (e T i)) = 0 := by
        funext s
        have h5 := DFunLike.congr_fun h2 (s : Finset α)
        have h6 : z (s : Finset α) = 0 := by
          by_contra h; exact (Finset.mem_sdiff.1 s.2).2 (hz _ h)
        rw [Finsupp.add_apply, Finsupp.smul_apply, h6, smul_zero, add_zero, hB,
          Finsupp.finsetSum_apply] at h5
        refine Eq.trans (Fintype.sum_equiv (e T) _ _ fun i => ?_) h5
        rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
        rfl
      have h5 := eq_zero_of_mulVec_eq_zero hdet h4
      funext t
      have h6 := congrFun h5 ((e T).symm t)
      simpa using h6
    rw [hy, map_zero, zero_add] at h2
    have hc : c = 0 := (smul_eq_zero.1 h2).resolve_right hz0
    rw [hy, hc, hw]
    rfl
  have h2 := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
  have h5 := Fintype.card_coe U₀
  have h6 := Fintype.card_coe F
  have h4 := T.2
  have h7 := Fintype.card_coe (F \ U)
  have h8 := Finset.card_sdiff_of_subset hU
  have h3 := Finset.card_le_card hU
  omega

/-- The principal minors of the up-Laplacian are the determinants of the reduced Laplacians. -/
theorem sum_principal_minors (R : Type*) [CommRing R] (S : Set (Finset α)) (k : ℕ)
    (x : Finset α → R) {m r : ℕ} (hr : m + r = #(facesFin S (k + 1))) :
    ∑ s ∈ (univ : Finset ↥(facesFin S (k + 1))).powersetCard r,
      ((upLaplacianMatrix R S k x).submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det =
    ∑ U ∈ (facesFin S (k + 1)).powersetCard m, (reducedLaplacian R S U k x).det := by
  classical
  set F := facesFin S (k + 1) with hF
  have hF' := congrArg Finset.card hF
  have hval : ∀ s : Finset ↥F, s.map (Function.Embedding.subtype _) ⊆ F := fun s a ha => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2
  refine Finset.sum_bij (fun s _ => F \ s.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro s hs
    refine Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset (hval s), Finset.card_map, (Finset.mem_powersetCard.1 hs).2]
    omega
  · intro s _ s' _ h
    have h1 : F \ (F \ s.map (Function.Embedding.subtype _)) =
        F \ (F \ s'.map (Function.Embedding.subtype _)) := congrArg (F \ ·) h
    rw [Finset.sdiff_sdiff_eq_self (hval s), Finset.sdiff_sdiff_eq_self (hval s')] at h1
    exact Finset.map_injective _ h1
  · intro U hU
    obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.1 hU
    have h1 : ((F \ U).subtype (· ∈ F)).map (Function.Embedding.subtype _) = F \ U := by
      rw [Finset.subtype_map, Finset.filter_eq_self]
      exact fun a ha => (Finset.mem_sdiff.1 ha).1
    refine ⟨(F \ U).subtype (· ∈ F), Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [← Finset.card_map (Function.Embedding.subtype _), h1, Finset.card_sdiff_of_subset hU1]
      omega
    · rw [h1, Finset.sdiff_sdiff_eq_self hU1]
  · intro s _
    have h1 : ∀ a : ↥F,
        (a : Finset α) ∈ F \ (F \ s.map (Function.Embedding.subtype _)) ↔ a ∈ s := by
      intro a
      rw [Finset.sdiff_sdiff_eq_self (hval s), Finset.mem_map]
      constructor
      · rintro ⟨b, hb, hba⟩
        rwa [← Subtype.ext hba]
      · exact fun ha => ⟨a, ha, rfl⟩
    let ε : s ≃ ↥(F \ (F \ s.map (Function.Embedding.subtype _))) :=
      { toFun := fun a => ⟨a.1.1, (h1 a.1).2 a.2⟩
        invFun := fun a => ⟨⟨a.1, (Finset.mem_sdiff.1 a.2).1⟩, (h1 _).1 a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Matrix.det_submatrix_equiv_self ε]
    rfl

/-- **The simplicial matrix tree theorem for the characteristic polynomial** (Duval, Klivans,
Martin): let `S` have a spanning tree `U₀` in dimension `k + 1`. Up to the sign `(-1) ^ r`, where
`r + #U₀` is the number of faces with `k + 2` vertices, the coefficient of degree `#U₀` of the
characteristic polynomial of the up-Laplacian on these faces, multiplied by `|H̃_k(S)|²`, is the
product of `∑_U |H̃_k(Δ_U)|²` and `∑_T (∏_{t ∈ T} x t) |H̃_{k+1}(Δ_T)|²` over the spanning trees `U`
and `T` in the dimensions `k + 1` and `k + 2`. -/
theorem card_sq_mul_coeff_charpoly (R : Type*) [CommRing R] {S : Set (Finset α)}
    (hS : IsLowerSet S) {k r : ℕ} {U₀ : Finset (Finset α)} (hU₀ : IsSpanningTree S U₀ k)
    (hr : #U₀ + r = #(facesFin S (k + 1 + 1))) (x : Finset α → R) :
    (Nat.card (RedHom ℤ S k) : R) ^ 2 *
        ((-1) ^ r * (upLaplacianMatrix R S (k + 1) x).charpoly.coeff #U₀) =
      (∑ U ∈ spanningTrees S k, (Nat.card (RedHom ℤ (skeletonWith S U k) k) : R) ^ 2) *
        ∑ T ∈ spanningTrees S (k + 1),
          (∏ t ∈ T, x t) * (Nat.card (RedHom ℤ (skeletonWith S T (k + 1)) (k + 1)) : R) ^ 2 := by
  classical
  have h1 := Matrix.charpoly_coeff_eq_sum_minors (upLaplacianMatrix R S (k + 1) x) r
    (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe, show #(facesFin S (k + 1 + 1)) - r = #U₀ by omega,
    sum_principal_minors R S (k + 1) x (m := #U₀) hr] at h1
  have h2 : (-1 : R) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  rw [h1, ← mul_assoc ((-1 : R) ^ r), h2, one_mul, Finset.mul_sum, Finset.sum_mul]
  have hU₀' : U₀ ⊆ facesFin S (k + 1 + 1) := fun u hu => mem_facesFin.2 (hU₀.subset u hu)
  -- the trees are among the sets with `#U₀` elements
  have htree : ∀ U ∈ spanningTrees S k, U ∈ (facesFin S (k + 1 + 1)).powersetCard #U₀ := by
    intro U hU
    rw [mem_spanningTrees] at hU
    refine Finset.mem_powersetCard.2 ⟨fun u hu => mem_facesFin.2 (hU.subset u hu), ?_⟩
    exact (hU.card_le hS hU₀.subset hU₀.eq_zero).antisymm' (hU₀.card_le hS hU.subset hU.eq_zero)
  symm
  refine (Finset.sum_congr rfl fun U hU => ?_).trans (Finset.sum_subset htree fun U hU hU' => ?_)
  · rw [mem_spanningTrees] at hU
    exact (simplicial_matrix_tree R hS hU.subset hU.eq_zero x).symm
  · obtain ⟨hU1, hU2⟩ := Finset.mem_powersetCard.1 hU
    have hU3 : ∀ u ∈ U, u ∈ S ∧ #u = k + 2 := fun u hu => mem_facesFin.1 (hU1 hu)
    by_cases h3 : ∀ z : Finset α →₀ ℤ, (∀ s, z s ≠ 0 → s ∈ U) → bd ℤ z = 0 → z = 0
    · have h4 : Nat.card (RedHom ℤ (skeletonWith S U k) k) = 0 := by
        by_contra h
        exact hU' (mem_spanningTrees.2 ⟨hU3, h3, Nat.finite_of_card_ne_zero h⟩)
      rw [simplicial_matrix_tree R hS hU3 h3, h4, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]
    · push Not at h3
      obtain ⟨z, hz, hbd, hz0⟩ := h3
      rw [det_reducedLaplacian_eq_zero R hS hU1 hU₀' hU2 hU₀.eq_zero hz hbd hz0, mul_zero]

end TopComb.Laplacian
