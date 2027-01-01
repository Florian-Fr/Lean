module

public import TopComb.SimplicialResistance.TreeSpectral

/-!
# The weighted simplicial matrix-tree formula

Theorem 10.23 of arXiv:2511.10749v2. A principal minor of the normalized
Laplacian is the corresponding reduced determinant divided by the product
of the weights of the retained rows. Complementing the row sets gives the
lower tree weights.
-/

@[expose] public section

noncomputable section

open Finset Matrix TopComb.Laplacian
open TopComb.SetChain (RedHom facesFin mem_facesFin)

namespace TopComb.SimplicialResistance

variable {V : Type*} [Fintype V] [LinearOrder V] {K : Set (Finset V)}
  (W : FaceWeight K) {k : ℕ} {U : Finset (Finset V)}

/-- Product of the weights of the faces of dimension `k`. -/
def faceProduct (k : ℕ) : ℝ := ∏ s ∈ facesFin K (k+1), W s

omit [LinearOrder V] in
theorem faceProduct_pos (k : ℕ) : 0 < faceProduct W k :=
  prod_pos fun _ hs => W.pos (mem_facesFin.mp hs).1

/-- Delete the rows and columns indexed by `U` and normalize the remaining ones. -/
def scaledReduced (k : ℕ) (U : Finset (Finset V)) :=
  let D := diagonal fun s : ↥(facesFin K (k+1) \ U) => (Real.sqrt (W s.val))⁻¹
  D * reducedLaplacian ℝ K U k W * D

theorem det_scaledReduced (hu : U ⊆ facesFin K (k+1)) :
    faceProduct W k * (scaledReduced W k U).det =
      (∏ s ∈ U, W s) * (reducedLaplacian ℝ K U k W).det := by
  let A := facesFin K (k+1) \ U
  have hp : 0 < ∏ s ∈ A, W s :=
    prod_pos fun _ hs => W.pos (mem_facesFin.mp (mem_sdiff.mp hs).1).1
  have h : (∏ i : A, (Real.sqrt (W i.val))⁻¹) ^ 2 = (∏ s ∈ A, W s)⁻¹ := by
    rw [prod_inv_distrib,inv_pow,← prod_pow,← Finset.prod_coe_sort A]
    congr 1
    exact prod_congr rfl fun i _ => Real.sq_sqrt
      (W.pos (mem_facesFin.mp (mem_sdiff.mp i.property).1).1).le
  have ha : faceProduct W k = (∏ s ∈ A, W s) * ∏ s ∈ U, W s := (prod_sdiff hu).symm
  unfold scaledReduced
  rw [det_mul,det_mul,det_diagonal,ha]
  change _ * ((_ * _) * _) = _
  calc
    _ = (∏ s ∈ U, W s) * (reducedLaplacian ℝ K U k W).det *
        ((∏ s ∈ A, W s) * (∏ i : A, (Real.sqrt (W i.val))⁻¹) ^ 2) := by ring
    _ = _ := by rw [h,mul_inv_cancel₀ hp.ne',mul_one]

/-- Principal minors of order `r` correspond to omitted sets of size `m`. -/
theorem sum_scaled_minors {m r : ℕ} (hr : m + r = #(facesFin K (k+1))) :
    faceProduct W k * (∑ s ∈ (univ : Finset ↥(facesFin K (k+1))).powersetCard r,
      ((scaledUp W k).submatrix (Subtype.val : s → _) Subtype.val).det) =
      ∑ U ∈ (facesFin K (k+1)).powersetCard m,
        (∏ t ∈ U, W t) * (reducedLaplacian ℝ K U k W).det := by
  classical
  set F := facesFin K (k+1) with hF
  have hcard := congrArg card hF
  have hs (s : Finset ↥F) : s.map (Function.Embedding.subtype _) ⊆ F := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact y.property
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun s _ => F \ s.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro s h
    refine mem_powersetCard.mpr ⟨sdiff_subset,?_⟩
    rw [card_sdiff_of_subset (hs s), card_map, (mem_powersetCard.mp h).2]
    omega
  · intro s _ t _ he
    have he' := congrArg (F \ ·) he
    rw [Finset.sdiff_sdiff_eq_self (hs s), Finset.sdiff_sdiff_eq_self (hs t)] at he'
    exact map_injective _ he'
  · intro A ha
    obtain ⟨hsub,he⟩ := mem_powersetCard.mp ha
    have hmap : ((F \ A).subtype (· ∈ F)).map (Function.Embedding.subtype _) = F \ A := by
      rw [subtype_map,filter_eq_self]
      exact fun _ h => (mem_sdiff.mp h).1
    refine ⟨(F \ A).subtype (· ∈ F), mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · rw [← card_map (Function.Embedding.subtype _),hmap,card_sdiff_of_subset hsub]
      omega
    rw [hmap,Finset.sdiff_sdiff_eq_self hsub]
  · intro s _
    let A := F \ s.map (Function.Embedding.subtype _)
    have hm (a : F) : a.val ∈ F \ A ↔ a ∈ s := by
      unfold A
      rw [Finset.sdiff_sdiff_eq_self (hs s),mem_map]
      exact ⟨fun ⟨_,h,e⟩ => Subtype.ext e ▸ h, fun h => ⟨a,h,rfl⟩⟩
    let e : s ≃ ↥(facesFin K (k+1) \ A) :=
      { toFun := fun a => ⟨a.val.val,(hm a.val).mpr a.property⟩
        invFun := fun a => ⟨⟨a.val,(mem_sdiff.mp a.property).1⟩,(hm _).mp a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hm' : (scaledUp W k).submatrix (Subtype.val : s → _) Subtype.val =
        (scaledReduced W k A).submatrix e e := by
      ext i j
      unfold scaledUp scaledReduced
      rw [submatrix_apply, submatrix_apply, mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul]
      rfl
    rw [hm',det_submatrix_equiv_self]
    exact det_scaledReduced W (show A ⊆ facesFin K (k+1) from sdiff_subset)

theorem Root.coeff_tree (h : Root K U k) :
    (lowerOrder K k : ℝ) ^ 2 * faceProduct W k *
      ((-1) ^ (Fintype.card ↥(faces K (k+1)) - #U) * (upMatrix W k).charpoly.coeff #U) =
      weightedTrees W k * weightedTrees W (k+1) := by
  let r := #(facesFin K (k+1)) - #U
  have hu : U ⊆ facesFin K (k+1) := fun _ ha => mem_facesFin.mpr (h.subset _ ha)
  have hr : #U + r = #(facesFin K (k+1)) := Nat.add_sub_of_le (card_le_card hu)
  have hm := Matrix.charpoly_coeff_eq_sum_minors (scaledUp W k) r
    (by rw [Fintype.card_coe]; omega)
  rw [Fintype.card_coe, show #(facesFin K (k+1)) - r = #U by omega] at hm
  have hone : (-1 : ℝ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  rw [upMatrix_reindex, Matrix.charpoly_reindex, Fintype.card_coe,
    congrArg card (faces_eq_facesFin K k),hm,← mul_assoc ((-1 : ℝ) ^ r),hone,one_mul,
    mul_assoc, sum_scaled_minors W hr, h.sum_reduced W]

/-- **Theorem 10.23.** For `d = k+1`, the pseudo-determinant of the up-Laplacian
in degree `k` is the weighted tree product divided by the squared order of the
lower integral homology group and the product of the weights in degree `k`. -/
theorem weighted_matrix_tree (k : ℕ) (hl : LowerFinite K k) (ht : Finite (RedHom ℤ K k)) :
    pseudoDet W k = weightedTrees W (k+1) * weightedTrees W k /
      ((lowerOrder K k : ℝ) ^ 2 * faceProduct W k) := by
  obtain ⟨U,h⟩ := hl.exists_root
  have hc := h.coeff_tree W
  have hp := mul_pos (hl.trees_pos W) (weightedTrees_pos W ht)
  have hn : (upMatrix W k).charpoly.coeff U.card ≠ 0 := fun he => hp.ne' (by
    rw [← hc,he,mul_zero,mul_zero])
  have hd := mul_pos (pow_pos (Nat.cast_pos.mpr hl.pos) 2) (faceProduct_pos W k)
  rw [pseudoDet, prod_nonzero_eigenvalues (upMatrix_hermitian W k) (h.coeff_eq_zero W ht) hn,
    eq_div_iff hd.ne',mul_comm, hc, mul_comm]

end TopComb.SimplicialResistance
