module

public import TopComb.TolerantTverberg.Dimension.BaseSign
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Preparations for the sign of an `r`-fold point of prisms: columns and one block

* `exists_colEnum`: the order of the column labels of `TopComb.localSign`, in terms of positions in
  the faces, depends only on the numbers of vertices of the faces.
* `orderEmbOfFin_erase`: the increasing enumeration of `A ∖ {w}`.
* `blockMat t p`: for a set of `t + 2` vertices and the vertex `w` at position `p`, the coordinates
  of the edge directions of `A ∖ {w}` and of `bary A - bary (A ∖ {w})` in terms of the edge
  directions of `A`. `det_blockMat`: its determinant is `(-1)^p` times that for `p = 0`.
-/

@[expose] public section

noncomputable section

open Finset TopComb Matrix

namespace TopComb.TolerantTverberg.Dimension

variable {r N d : ℕ}

/-! ### Enumerations -/

/-- A finite set with an injective map to a linear order has an enumeration in increasing
order. -/
theorem exists_strictMono_enum {S α : Type*} [Fintype S] [LinearOrder α] (g : S → α)
    (hg : Function.Injective g) {m : ℕ} (hm : Fintype.card S = m) :
    ∃ ρ : Fin m ≃ S, StrictMono (g ∘ ρ) := by
  let : LinearOrder S := LinearOrder.lift' g hg
  exact ⟨(Fintype.orderIsoFinOfCardEq S hm).toEquiv, fun i j hij =>
    (Fintype.orderIsoFinOfCardEq S hm).strictMono hij⟩

/-- The positions of the columns: `(i, j)` for the edge of the face `i` with the vertex at position
`j + 1`, and the numbers `k < m` for the columns in the last block. -/
abbrev ColPos (r t m : ℕ) := (Fin r × Fin t) ⊕ Fin m

/-- The column label at a position, where `a i` enumerates the face `i`. -/
def posLabel {t m : ℕ} (a : Fin r → Fin (t + 1) → Fin (N + 1)) : ColPos r t m → ColIdx r :=
  Sum.elim (fun c => toLex ((c.1 : WithTop (Fin r)), ((a c.1 c.2.succ : Fin (N + 1)) : ℕ)))
    fun k => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))

theorem posLabel_lt_iff {t m : ℕ} {a : Fin r → Fin (t + 1) → Fin (N + 1)}
    (ha : ∀ i, StrictMono (a i)) (c c' : ColPos r t m) :
    posLabel a c < posLabel a c' ↔
      posLabel (N := t) (fun _ : Fin r => id) c < posLabel (N := t) (fun _ : Fin r => id) c' := by
  rcases c with ⟨i, j⟩ | k <;> rcases c' with ⟨i', j'⟩ | k'
  · simp only [posLabel, Sum.elim_inl, Prod.Lex.toLex_lt_toLex, WithTop.coe_lt_coe, WithTop.coe_inj]
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    subst h
    rw [← Fin.lt_def, ← Fin.lt_def, (ha i).lt_iff_lt]
    rfl
  · simp [posLabel, Prod.Lex.toLex_lt_toLex]
  · simp [posLabel, Prod.Lex.toLex_lt_toLex]
  · simp [posLabel, Prod.Lex.toLex_lt_toLex]

theorem posLabel_id_injective {t m : ℕ} :
    Function.Injective (posLabel (N := t) (m := m) fun _ : Fin r => id) := by
  rintro (⟨i, j⟩ | k) (⟨i', j'⟩ | k') h
  · simp only [posLabel, Sum.elim_inl, toLex_inj, Prod.mk.injEq, WithTop.coe_inj, id, Fin.val_inj,
      Fin.succ_inj] at h
    simp [h.1, h.2]
  · simp [posLabel] at h
  · simp [posLabel] at h
  · simp only [posLabel, Sum.elim_inr, toLex_inj, Prod.mk.injEq, true_and, Fin.val_inj] at h
    rw [h]

/-- **The order of the columns.** There is an enumeration of the positions, depending only on the
numbers `r`, `t`, `m`, that is the increasing enumeration of the labels for all faces. -/
theorem exists_colEnum (r t m n : ℕ) (h : r * t + m = n) :
    ∃ ρ : Fin n ≃ ColPos r t m, ∀ (N : ℕ) (a : Fin r → Fin (t + 1) → Fin (N + 1)),
      (∀ i, StrictMono (a i)) → ∀ (S : Finset (ColIdx r)) (hS : #S = n),
        (∀ c : ColPos r t m, posLabel a c ∈ S) → ∀ b, S.orderEmbOfFin hS b = posLabel a (ρ b) := by
  obtain ⟨ρ, hρ⟩ := exists_strictMono_enum (posLabel (N := t) (m := m) fun _ : Fin r => id)
    posLabel_id_injective (m := n) (by simp [h])
  refine ⟨ρ, fun N a ha S hS hmem b => ?_⟩
  exact (congrFun (orderEmbOfFin_unique hS (f := fun b => posLabel a (ρ b)) (fun b => hmem _)
    fun b b' hbb => (posLabel_lt_iff ha _ _).2 (hρ hbb)) b).symm

theorem minV_eq {t : ℕ} {A : Finset (Fin (N + 1))} (hA : #A = t + 1) :
    minV A = A.orderEmbOfFin hA 0 := by
  have hne : A.Nonempty := card_pos.1 (by omega)
  rw [minV, dite_eq_left hne]
  exact (orderEmbOfFin_zero hA (Nat.succ_pos t)).symm

theorem exists_orderEmbOfFin_eq {t : ℕ} {A : Finset (Fin (N + 1))} (hA : #A = t)
    {v : Fin (N + 1)} (hv : v ∈ A) : ∃ j, A.orderEmbOfFin hA j = v := by
  rwa [← mem_coe, ← range_orderEmbOfFin A hA] at hv

/-- The vertex `a j` for `j ≠ 0` is not the least vertex. -/
theorem orderEmbOfFin_succ_mem {t : ℕ} {A : Finset (Fin (N + 1))} (hA : #A = t + 1) (j : Fin t) :
    A.orderEmbOfFin hA j.succ ∈ A.erase (minV A) := by
  rw [mem_erase, minV_eq hA]
  exact ⟨fun h => (Fin.succ_ne_zero j) ((A.orderEmbOfFin hA).injective h),
    orderEmbOfFin_mem _ _ _⟩

/-- The increasing enumeration of `A` without the vertex at position `p`. -/
theorem orderEmbOfFin_erase {t : ℕ} {A : Finset (Fin (N + 1))} (hA : #A = t + 1) (p : Fin (t + 1))
    (hU : #(A.erase (A.orderEmbOfFin hA p)) = t) (j : Fin t) :
    (A.erase (A.orderEmbOfFin hA p)).orderEmbOfFin hU j = A.orderEmbOfFin hA (p.succAbove j) := by
  refine (congrFun (orderEmbOfFin_unique hU
    (f := fun j => A.orderEmbOfFin hA (p.succAbove j)) (fun j => ?_) fun j j' h => ?_) j).symm
  · exact mem_erase.2 ⟨fun h => p.succAbove_ne j ((A.orderEmbOfFin hA).injective h),
      orderEmbOfFin_mem _ _ _⟩
  · exact (A.orderEmbOfFin hA).strictMono (Fin.strictMono_succAbove p h)

/-- The number of elements of `A` before the one at position `p` is `p`. -/
theorem card_filter_lt_orderEmbOfFin {t : ℕ} {A : Finset (Fin (N + 1))} (hA : #A = t) (p : Fin t) :
    #{v ∈ A | v < A.orderEmbOfFin hA p} = p := by
  have h : ({v ∈ A | v < A.orderEmbOfFin hA p} : Finset _) =
      (Iio p).map (A.orderEmbOfFin hA).toEmbedding := by
    ext v
    simp only [mem_filter, mem_map, mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hv, hlt⟩
      obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq hA hv
      exact ⟨j, (A.orderEmbOfFin hA).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (A.orderEmbOfFin hA).lt_iff_lt.2 hj⟩
  rw [h, card_map, Fin.card_Iio]

/-! ### One block -/

/-- The coordinates of the vectors of `blockMat` and of the barycenter of `A ∖ {w}`, in the first
column, on all vertices of `A`. -/
def fullBlock (t : ℕ) (p : Fin (t + 2)) : Matrix (Fin (t + 2)) (Fin (t + 2)) ℝ :=
  Matrix.of fun i => Fin.cons (if i = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹)
    (Fin.snoc (fun j : Fin t => (if i = p.succAbove j.succ then (1 : ℝ) else 0) -
        if i = p.succAbove 0 then 1 else 0)
      (((t + 2 : ℕ) : ℝ)⁻¹ - if i = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹))

/-- The coordinates of the edge directions of `A ∖ {w}` and of `bary A - bary (A ∖ {w})` on the
vertices of `A` at the positions `1, …, t + 1`, where `w` has position `p` in `A`. -/
def blockMat (t : ℕ) (p : Fin (t + 2)) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  (fullBlock t p).submatrix Fin.succ Fin.succ

theorem blockMat_castSucc (t : ℕ) (p : Fin (t + 2)) (i : Fin (t + 1)) (j : Fin t) :
    blockMat t p i j.castSucc = (if i.succ = p.succAbove j.succ then (1 : ℝ) else 0) -
      if i.succ = p.succAbove 0 then 1 else 0 := by
  simp only [blockMat, fullBlock, submatrix_apply, of_apply, Fin.cons_succ]
  exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

theorem blockMat_last (t : ℕ) (p : Fin (t + 2)) (i : Fin (t + 1)) :
    blockMat t p i (Fin.last t) =
      ((t + 2 : ℕ) : ℝ)⁻¹ - if i.succ = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [blockMat, fullBlock, submatrix_apply, of_apply, Fin.cons_succ]
  exact Fin.snoc_last (α := fun _ => ℝ) _ _

theorem sum_fullBlock_zero (t : ℕ) (p : Fin (t + 2)) : ∑ i, fullBlock t p i 0 = 1 := by
  simp only [fullBlock, of_apply, Fin.cons_zero]
  rw [Fin.sum_univ_succAbove _ p]
  simp only [ite_true, Fin.succAbove_ne, ite_false, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, zero_add]
  exact mul_inv_cancel₀ (by positivity)

theorem sum_fullBlock_succ (t : ℕ) (p : Fin (t + 2)) (j : Fin (t + 1)) :
    ∑ i, fullBlock t p i j.succ = 0 := by
  simp only [fullBlock, of_apply, Fin.cons_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have h : ∀ i, (Fin.snoc (fun j : Fin t => (if i = p.succAbove j.succ then (1 : ℝ) else 0) -
        if i = p.succAbove 0 then 1 else 0)
        (((t + 2 : ℕ) : ℝ)⁻¹ - if i = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹) :
          Fin (t + 1) → ℝ) (Fin.last t) =
        ((t + 2 : ℕ) : ℝ)⁻¹ - if i = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹ := fun i =>
      Fin.snoc_last (α := fun _ => ℝ) _ _
    simp only [h]
    rw [sum_sub_distrib]
    have h1 := sum_fullBlock_zero t p
    simp only [fullBlock, of_apply, Fin.cons_zero] at h1
    rw [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (by positivity),
      sub_self]
  · have h : ∀ i, (Fin.snoc (fun j : Fin t => (if i = p.succAbove j.succ then (1 : ℝ) else 0) -
        if i = p.succAbove 0 then 1 else 0)
        (((t + 2 : ℕ) : ℝ)⁻¹ - if i = p then 0 else ((t + 1 : ℕ) : ℝ)⁻¹) :
          Fin (t + 1) → ℝ) j.castSucc = (if i = p.succAbove j.succ then (1 : ℝ) else 0) -
        if i = p.succAbove 0 then 1 else 0 := fun i =>
      Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
    simp only [h]
    rw [sum_sub_distrib]
    simp

/-- The first column can be split off. -/
theorem det_fullBlock (t : ℕ) (p : Fin (t + 2)) : (fullBlock t p).det = (blockMat t p).det := by
  have h1 := det_updateRow_sum (fullBlock t p) 0 fun _ => 1
  rw [one_smul] at h1
  have h2 : (fullBlock t p).updateRow 0 (∑ k, (1 : ℝ) • fullBlock t p k) =
      (fullBlock t p).updateRow 0 (Pi.single 0 1) := by
    congr 1
    funext c
    refine (Finset.sum_apply c _ _).trans ?_
    simp only [one_smul]
    refine Fin.cases ?_ (fun j => ?_) c
    · rw [sum_fullBlock_zero, Pi.single_eq_same]
    · rw [sum_fullBlock_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  rw [← h1, h2, det_succ_row_zero, Fin.sum_univ_succ, sum_eq_zero fun j _ => ?_, add_zero]
  · rw [updateRow_self, Pi.single_eq_same]
    simp only [Fin.val_zero, pow_zero, one_mul, blockMat]
    congr 1
  · rw [updateRow_self, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    ring

theorem fullBlock_eq_submatrix (t : ℕ) (p : Fin (t + 2)) :
    fullBlock t p = (fullBlock t 0).submatrix p.cycleRange id := by
  have h0 : ∀ i, p.cycleRange i = 0 ↔ i = p := fun i => by
    rw [← Equiv.eq_symm_apply, Fin.cycleRange_symm_zero]
  have hs : ∀ i j, p.cycleRange i = Fin.succ j ↔ i = p.succAbove j := fun i j => by
    rw [← Equiv.eq_symm_apply, Fin.cycleRange_symm_succ]
  ext i c
  simp only [fullBlock, submatrix_apply, of_apply, id, Fin.succAbove_zero, h0, hs]

/-- The determinant of a block is `(-1)^p` times that for `p = 0`. -/
theorem det_blockMat (t : ℕ) (p : Fin (t + 2)) :
    (blockMat t p).det = (-1) ^ (p : ℕ) * (blockMat t 0).det := by
  rw [← det_fullBlock, fullBlock_eq_submatrix, det_permute, Fin.sign_cycleRange, det_fullBlock]
  simp

theorem det_blockMat_zero_ne_zero (t : ℕ) : (blockMat t 0).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hM⟩ := exists_mulVec_eq_zero_iff.2 h
  apply hc
  set β : ℝ := ((t + 1 : ℕ) : ℝ)⁻¹ - ((t + 2 : ℕ) : ℝ)⁻¹ with hβ
  have hβ0 : 0 < β := sub_pos.2 (inv_strictAnti₀ (by positivity) (by push_cast; linarith))
  have hrow : ∀ i : Fin (t + 1), ∑ j : Fin t,
      ((if i = j.succ then (1 : ℝ) else 0) - if i = 0 then 1 else 0) * c j.castSucc -
        β * c (Fin.last t) = 0 := fun i => by
    have := congrFun hM i
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [Fin.sum_univ_castSucc, blockMat_last] at this
    simp only [blockMat_castSucc, Fin.succAbove_zero, Fin.succ_ne_zero, ite_false,
      Fin.succ_inj] at this
    refine Eq.trans ?_ this
    rw [hβ]
    ring
  have hj : ∀ j : Fin t, c j.castSucc = β * c (Fin.last t) := fun j => by
    have := hrow j.succ
    simp only [Fin.succ_inj, Fin.succ_ne_zero, ite_false, sub_zero, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true] at this
    linarith
  have hl : c (Fin.last t) = 0 := by
    have := hrow 0
    simp only [(Fin.succ_ne_zero _).symm, ite_false, ite_true, zero_sub, neg_mul, one_mul, hj,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have h1 : ((t : ℝ) + 1) * β * c (Fin.last t) = 0 := by linarith
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  funext j
  refine Fin.lastCases hl (fun j => ?_) j
  rw [hj, hl, mul_zero]
  rfl

end TopComb.TolerantTverberg.Dimension
