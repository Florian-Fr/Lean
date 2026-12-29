module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matrix rigidity

The rigidity function of a matrix `M` over a field: `matrixRigidity M r` is the least number of
entries of `M` that have to be changed to obtain a matrix of rank at most `r`. The notion is due to
L. Valiant; the definition follows Z. Dvir and B. Edelman, arXiv:1708.01646.

## Main results

* `TopComb.matrixRigidity_le_iff`: `matrixRigidity M r ≤ k` if and only if some matrix of rank at
  most `r` differs from `M` in at most `k` entries;
* `TopComb.exists_finset_card_eq_finrank`: for a subspace `W` of `K^ι` there are `dim W`
  coordinates at which the values of an element of `W` can be prescribed;
* `TopComb.exists_mem_card_repr_ne_le`: every vector `v` of a space `V` with a basis becomes an
  element of a subspace `W` after a change of at most `dim V - dim W` coordinates;
* `TopComb.matrixRigidity_le_sub_mul_sub`: `matrixRigidity M r ≤ (m - r) (n - r)` for a matrix with
  `m` rows and `n` columns, and `TopComb.matrixRigidity_le_sub_sq` for square matrices.
-/

@[expose] public section

open Finset Module

namespace TopComb

/-! ### Values of the elements of a subspace -/

section Subspace

variable {K ι : Type*} [Field K] [Fintype ι]

/-- For a subspace `W` of `K^ι` there is a set of `dim W` coordinates such that arbitrary values at
these coordinates are attained by an element of `W`. -/
theorem exists_finset_card_eq_finrank (W : Submodule K (ι → K)) :
    ∃ S : Finset ι, #S = finrank K W ∧ ∀ v : ι → K, ∃ w ∈ W, ∀ i ∈ S, w i = v i := by
  classical
  let c : ι → Dual K W := fun i => (LinearMap.proj i).comp W.subtype
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K c
  have hκ : Fintype κ := @Fintype.ofFinite κ (Finite.of_injective a ha)
  have htop : Submodule.span K (Set.range c) = ⊤ := by
    have h : (Submodule.span K (Set.range c)).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun w hw => Subtype.ext (funext fun i => ?_)
      exact (Submodule.mem_dualCoannihilator w).1 hw (c i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range c)), h,
      Submodule.dualAnnihilator_bot]
  have hcard : Fintype.card κ = finrank K W := by
    rw [← finrank_span_eq_card hli, hspan, htop, finrank_top, Subspace.dual_finrank_eq]
  let R : W →ₗ[K] κ → K := (LinearMap.funLeft K K a).comp W.subtype
  have hinj : Function.Injective R := by
    refine (injective_iff_map_eq_zero R).2 fun w hw => ?_
    have h : w ∈ (Submodule.span K (Set.range (c ∘ a))).dualCoannihilator := by
      refine (Submodule.mem_dualCoannihilator w).2 fun φ hφ => ?_
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun t x _ hx => by simp [hx]) hφ
      rintro _ ⟨k, rfl⟩
      exact congrFun hw k
    rwa [hspan, htop, Submodule.dualCoannihilator_top, Submodule.mem_bot] at h
  have hsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hcard])).1 hinj
  refine ⟨univ.image a, by rw [card_image_of_injective _ ha, card_univ, hcard], fun v => ?_⟩
  obtain ⟨w, hw⟩ := hsurj (v ∘ a)
  refine ⟨w, w.2, fun i hi => ?_⟩
  obtain ⟨k, -, rfl⟩ := mem_image.1 hi
  exact congrFun hw k

/-- Every vector of `K^ι` becomes an element of a subspace `W` after a change of at most
`|ι| - dim W` coordinates. -/
theorem exists_mem_hammingDist_le [DecidableEq K] (W : Submodule K (ι → K)) (v : ι → K) :
    ∃ w ∈ W, hammingDist v w ≤ Fintype.card ι - finrank K W := by
  classical
  obtain ⟨S, hS, h⟩ := exists_finset_card_eq_finrank W
  obtain ⟨w, hw, hwv⟩ := h v
  refine ⟨w, hw, ?_⟩
  rw [← hS, ← card_compl]
  refine card_le_card fun i hi => mem_compl.2 fun hiS => ?_
  exact (mem_filter.1 hi).2 (hwv i hiS).symm

/-- Claim 2.3 of arXiv:1708.01646: if `W` is a subspace of a finite-dimensional space `V` with a
basis `b`, then every `v ∈ V` becomes an element of `W` after a change of at most `dim V - dim W`
of its coordinates in the basis `b`. -/
theorem exists_mem_card_repr_ne_le [DecidableEq K] {V : Type*} [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (W : Submodule K V) (v : V) :
    ∃ w ∈ W, #{i | b.repr v i ≠ b.repr w i} ≤ finrank K V - finrank K W := by
  obtain ⟨_, ⟨w, hw, rfl⟩, h⟩ :=
    exists_mem_hammingDist_le (W.map (b.equivFun : V →ₗ[K] ι → K)) (b.equivFun v)
  refine ⟨w, hw, ?_⟩
  rw [finrank_eq_card_basis b]
  rwa [LinearEquiv.finrank_map_eq b.equivFun W] at h

end Subspace

/-! ### The rigidity function -/

section Rigidity

variable {K m n : Type*} [Field K] [DecidableEq K] [Fintype m] [Fintype n]

/-- The rank-`r` rigidity of a matrix `M` over a field: the least Hamming distance, that is, the
least number of different entries, of `M` and a matrix of rank at most `r`. Definition 1.1 of
arXiv:1708.01646. -/
noncomputable def matrixRigidity (M : Matrix m n K) (r : ℕ) : ℕ :=
  sInf {k | ∃ L : Matrix m n K,
    L.rank ≤ r ∧ hammingDist (Function.uncurry M) (Function.uncurry L) = k}

/-- The minimum in the definition of the rigidity is attained. -/
theorem exists_hammingDist_eq_matrixRigidity (M : Matrix m n K) (r : ℕ) :
    ∃ L : Matrix m n K, L.rank ≤ r ∧
      hammingDist (Function.uncurry M) (Function.uncurry L) = matrixRigidity M r :=
  Nat.sInf_mem (s := {k | ∃ L : Matrix m n K,
    L.rank ≤ r ∧ hammingDist (Function.uncurry M) (Function.uncurry L) = k}) ⟨_, 0, by simp, rfl⟩

/-- The rigidity is at most the distance to any matrix of rank at most `r`. -/
theorem matrixRigidity_le_hammingDist (M : Matrix m n K) {L : Matrix m n K} {r : ℕ}
    (h : L.rank ≤ r) :
    matrixRigidity M r ≤ hammingDist (Function.uncurry M) (Function.uncurry L) :=
  Nat.sInf_le ⟨L, h, rfl⟩

/-- `matrixRigidity M r ≤ k` if and only if some matrix of rank at most `r` differs from `M` in at
most `k` entries. -/
theorem matrixRigidity_le_iff {M : Matrix m n K} {r k : ℕ} :
    matrixRigidity M r ≤ k ↔ ∃ L : Matrix m n K,
      L.rank ≤ r ∧ hammingDist (Function.uncurry M) (Function.uncurry L) ≤ k := by
  refine ⟨fun h => ?_, fun ⟨L, hL, h⟩ => (matrixRigidity_le_hammingDist M hL).trans h⟩
  obtain ⟨L, hL, h'⟩ := exists_hammingDist_eq_matrixRigidity M r
  exact ⟨L, hL, h'.trans_le h⟩

/-- The rigidity decreases with the rank. -/
theorem matrixRigidity_antitone (M : Matrix m n K) : Antitone (matrixRigidity M) := by
  intro r s hrs
  obtain ⟨L, hL, h⟩ := exists_hammingDist_eq_matrixRigidity M r
  exact (matrixRigidity_le_hammingDist M (hL.trans hrs)).trans_eq h

/-- The rigidity vanishes if and only if the rank of the matrix is at most `r`. -/
theorem matrixRigidity_eq_zero_iff {M : Matrix m n K} {r : ℕ} :
    matrixRigidity M r = 0 ↔ M.rank ≤ r := by
  rw [← Nat.le_zero, matrixRigidity_le_iff]
  refine ⟨fun ⟨L, hL, h⟩ => ?_, fun h => ⟨M, h, by simp⟩⟩
  have hML : M = L := Function.uncurry_injective (hammingDist_eq_zero.1 (Nat.le_zero.1 h))
  exact hML ▸ hL

omit [Field K] in
/-- The Hamming distance of two matrices is the sum of the distances of their rows. -/
theorem hammingDist_uncurry (M L : Matrix m n K) :
    hammingDist (Function.uncurry M) (Function.uncurry L) = ∑ i, hammingDist (M i) (L i) := by
  rw [hammingDist, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => (card_filter _ _).symm

/-- A matrix with `m` rows and `n` columns has rank-`r` rigidity at most `(m - r) (n - r)`. -/
theorem matrixRigidity_le_sub_mul_sub (M : Matrix m n K) (r : ℕ) :
    matrixRigidity M r ≤ (Fintype.card m - r) * (Fintype.card n - r) := by
  classical
  rcases le_total M.rank r with hr | hr
  · rw [matrixRigidity_eq_zero_iff.2 hr]
    exact Nat.zero_le _
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K M.row
  have hκ : Fintype κ := @Fintype.ofFinite κ (Finite.of_injective a ha)
  have hcard : Fintype.card κ = M.rank := by
    rw [← finrank_span_eq_card hli, hspan, M.rank_eq_finrank_span_row]
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset κ)) (n := r)
    (by rwa [card_univ, hcard])
  let W : Submodule K (n → K) := Submodule.span K (Set.range fun k : T => M.row (a k))
  have hW : finrank K W = r := by
    have h := finrank_span_eq_card (hli.comp (Subtype.val : T → κ) Subtype.val_injective)
    rwa [Fintype.card_coe, hT] at h
  choose w hw hwd using fun i => exists_mem_hammingDist_le W (M i)
  let L : Matrix m n K := fun i => if i ∈ T.image a then M i else w i
  have hL : L.rank ≤ r := by
    rw [L.rank_eq_finrank_span_row, ← hW]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ T.image a
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
      have : L.row (a k) = M.row (a k) := ite_eq_left hi
      rw [this]
      exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    · have : L.row i = w i := ite_eq_right hi
      rw [this]
      exact hw i
  refine (matrixRigidity_le_hammingDist M hL).trans ?_
  rw [hammingDist_uncurry, ← sum_compl_add_sum (T.image a),
    sum_eq_zero (s := T.image a) (fun i hi => ?_), add_zero]
  swap
  · have : L i = M i := ite_eq_left hi
    rw [this, hammingDist_self]
  refine (sum_le_card_nsmul _ _ (Fintype.card n - r) fun i hi => ?_).trans_eq ?_
  · have : L i = w i := ite_eq_right (mem_compl.1 hi)
    rw [this, ← hW]
    exact hwd i
  · rw [smul_eq_mul, card_compl, card_image_of_injective _ ha, hT]

/-- The bound `R_M(r) ≤ (N - r)²` for a matrix with `N` rows and columns, stated in the introduction
of arXiv:1708.01646. -/
theorem matrixRigidity_le_sub_sq (M : Matrix n n K) (r : ℕ) :
    matrixRigidity M r ≤ (Fintype.card n - r) ^ 2 :=
  (matrixRigidity_le_sub_mul_sub M r).trans_eq (sq _).symm

end Rigidity

end TopComb
