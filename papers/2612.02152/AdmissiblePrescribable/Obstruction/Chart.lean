module

public import AdmissiblePrescribable.PL.Intersection
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# The intersection matrix as a Jacobian

For `r = m + 1` factors, the intersection matrix `interMatrix f σ x` of `PL/Intersection.lean` has
the `prodDim σ` edge columns first and the `d` diagonal columns `(e_k, …, e_k)` last. Subtracting
the last row block from the others clears the diagonal columns except for an identity block. So
(`det_interMatrix`)

`det (interMatrix f σ x) = det (jacMat f σ x)`,

where `jacMat` is the `md × md` matrix of the derivatives of
`x ↦ (f xᵢ - f x_m)_{i < m}` along the edge directions, in the order of `colSet`. There is no extra
sign. This is the Jacobian of the target map of the degree argument in an edge-vector chart of the
cell.
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace Obstruction

variable {N m d : ℕ}

/-! ### The column labels: edges first, diagonal last -/

/-- The edge labels `(j, v)`, `v ∈ σⱼ \ {min σⱼ}`, of `colSet`. -/
def edgeSet (σ : Fin (m + 1) → Finset (Fin (N + 1))) : Finset (ColIdx (m + 1)) :=
  univ.biUnion fun j : Fin (m + 1) =>
    ((σ j).erase (minV (σ j))).image fun v : Fin (N + 1) => toLex ((j : WithTop (Fin (m + 1))), (v : ℕ))

/-- The diagonal labels `(⊤, k)`, `k < d`. -/
def diagSet (m d : ℕ) : Finset (ColIdx (m + 1)) :=
  (univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ))

theorem colSet_eq_union (σ : Fin (m + 1) → Finset (Fin (N + 1))) :
    colSet d σ = edgeSet σ ∪ diagSet m d := rfl

theorem disjoint_edgeSet_diagSet (σ : Fin (m + 1) → Finset (Fin (N + 1))) :
    Disjoint (edgeSet σ) (diagSet m d) := by
  rw [disjoint_left]
  simp only [edgeSet, diagSet, mem_biUnion, mem_image, mem_univ, true_and]
  rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
  simp at hk

theorem card_diagSet : #(diagSet m d) = d := by
  rw [diagSet, card_image_of_injective _ (fun k k' h => by simpa [Fin.val_inj] using h)]
  simp

theorem card_edgeSet (σ : Fin (m + 1) → Finset (Fin (N + 1))) : #(edgeSet σ) = prodDim σ := by
  have h := card_colSet (d := 0) σ
  rw [colSet_eq_union, card_union_of_disjoint (disjoint_edgeSet_diagSet σ), card_diagSet] at h
  omega

theorem mem_edgeSet {σ : Fin (m + 1) → Finset (Fin (N + 1))} {c : ColIdx (m + 1)} :
    c ∈ edgeSet σ ↔ ∃ j : Fin (m + 1), ∃ v ∈ (σ j).erase (minV (σ j)),
      c = toLex ((j : WithTop (Fin (m + 1))), (v : ℕ)) := by
  simp only [edgeSet, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨j, v, hv, rfl⟩; exact ⟨j, v, hv, rfl⟩
  · rintro ⟨j, v, hv, rfl⟩; exact ⟨j, v, hv, rfl⟩

/-- `orderEmbOfFin` only depends on the value of the index. -/
theorem orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s : Finset α} {k k' : ℕ} (h : #s = k)
    (h' : #s = k') (i : Fin k) (j : Fin k') (hij : (i : ℕ) = j) :
    s.orderEmbOfFin h i = s.orderEmbOfFin h' j := by
  obtain rfl : k = k' := h.symm.trans h'
  obtain rfl : i = j := Fin.ext hij
  rfl

/-- The sorted column labels: first the edges, then the diagonal. -/
theorem colSet_orderEmbOfFin (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    (h : #(colSet d σ) = m * d + d) (hE : #(edgeSet σ) = m * d) :
    (colSet d σ).orderEmbOfFin h = Fin.append ((edgeSet σ).orderEmbOfFin hE)
      (fun k : Fin d => toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ))) := by
  symm
  refine orderEmbOfFin_unique h (fun i => ?_) ?_
  · induction i using Fin.addCases with
    | left q =>
      rw [Fin.append_left, colSet_eq_union]
      exact mem_union_left _ (orderEmbOfFin_mem _ _ _)
    | right k =>
      rw [Fin.append_right, colSet_eq_union]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ k))
  · intro i j hij
    induction i using Fin.addCases with
    | left q =>
      induction j using Fin.addCases with
      | left q' =>
        rw [Fin.append_left, Fin.append_left, OrderEmbedding.lt_iff_lt]
        rw [Fin.lt_def] at hij ⊢
        simpa using hij
      | right k =>
        rw [Fin.append_left, Fin.append_right]
        obtain ⟨j, v, _, hc⟩ := mem_edgeSet.1 (orderEmbOfFin_mem (edgeSet σ) hE q)
        rw [hc, Prod.Lex.toLex_lt_toLex]
        exact Or.inl (WithTop.coe_lt_top j)
    | right k =>
      induction j using Fin.addCases with
      | left q' =>
        exfalso
        rw [Fin.lt_def] at hij
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hij
        omega
      | right k' =>
        rw [Fin.append_right, Fin.append_right, Prod.Lex.toLex_lt_toLex]
        refine Or.inr ⟨rfl, ?_⟩
        rw [Fin.lt_def] at hij
        simpa using hij

/-! ### Row and column bookkeeping -/

theorem card_eq (m d : ℕ) : (m + 1) * d = m * d + d := by ring

/-- The index equivalence `(i, k) ↦ dk + i`, split at `md`: the last block `i = m` goes right. -/
def blockEquiv (m d : ℕ) : Fin (m + 1) × Fin d ≃ Fin (m * d) ⊕ Fin d :=
  (finProdFinEquiv.trans (finCongr (card_eq m d))).trans finSumFinEquiv.symm

/-- The first `m` row blocks, as `(i, k)` with `i < m`. -/
def rowOf (p : Fin (m * d)) : Fin (m + 1) × Fin d :=
  ((finProdFinEquiv.symm p).1.castSucc, (finProdFinEquiv.symm p).2)

theorem blockEquiv_symm_inl (p : Fin (m * d)) : (blockEquiv m d).symm (Sum.inl p) = rowOf p := by
  rw [Equiv.symm_apply_eq]
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  simp only [blockEquiv, rowOf, Equiv.symm_apply_apply, Equiv.trans_apply]
  rw [eq_comm, Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv]

theorem blockEquiv_symm_inr (k : Fin d) : (blockEquiv m d).symm (Sum.inr k) = (Fin.last m, k) := by
  rw [Equiv.symm_apply_eq]
  simp only [blockEquiv, Equiv.trans_apply]
  rw [eq_comm, Equiv.symm_apply_eq]
  ext
  simp [finProdFinEquiv, add_comm, mul_comm]

theorem finProdFinEquiv_blockEquiv_symm (z : Fin (m * d) ⊕ Fin d) :
    finProdFinEquiv ((blockEquiv m d).symm z) = finCongr (card_eq m d).symm (finSumFinEquiv z) := by
  simp only [blockEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rfl

/-! ### The Jacobian matrix -/

/-- The `md × md` matrix of the derivatives of `x ↦ (f xᵢ - f x_m)_{i < m}` along the edge
directions (the columns of `colSet` that are not diagonal, in increasing order). -/
def jacMat (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin (m + 1) → Finset (Fin (N + 1)))
    (x : Fin (m + 1) → Fin (N + 1) → ℝ) (hE : #(edgeSet σ) = m * d) :
    Matrix (Fin (m * d)) (Fin (m * d)) ℝ :=
  Matrix.of fun p q =>
    colVec f σ x ((edgeSet σ).orderEmbOfFin hE q) (rowOf p) -
      colVec f σ x ((edgeSet σ).orderEmbOfFin hE q) (Fin.last m, (rowOf p).2)

/-- **The intersection determinant is the Jacobian determinant**, with no sign. -/
theorem det_interMatrix (f : (Fin (N + 1) → ℝ) → Fin d → ℝ)
    (σ : Fin (m + 1) → Finset (Fin (N + 1))) (x : Fin (m + 1) → Fin (N + 1) → ℝ)
    (h : #(colSet d σ) = (m + 1) * d) (hE : #(edgeSet σ) = m * d) :
    (interMatrix f σ x h).det = (jacMat f σ x hE).det := by
  have h' : #(colSet d σ) = m * d + d := h.trans (card_eq m d)
  have hcol : ∀ z : Fin (m * d) ⊕ Fin d,
      (colSet d σ).orderEmbOfFin h (finProdFinEquiv ((blockEquiv m d).symm z)) =
        Sum.elim ((edgeSet σ).orderEmbOfFin hE)
          (fun k : Fin d => toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ))) z := by
    intro z
    rw [finProdFinEquiv_blockEquiv_symm,
      orderEmbOfFin_congr h h' _ (finSumFinEquiv z) (by simp), colSet_orderEmbOfFin σ h' hE]
    cases z <;> simp
  rw [← det_reindex_self (blockEquiv m d)]
  set M := reindex (blockEquiv m d) (blockEquiv m d) (interMatrix f σ x h) with hM
  have hent : ∀ z w, M z w = colVec f σ x (Sum.elim ((edgeSet σ).orderEmbOfFin hE)
      (fun k : Fin d => toLex ((⊤ : WithTop (Fin (m + 1))), (k : ℕ))) w)
      ((blockEquiv m d).symm z) := by
    intro z w
    rw [hM, reindex_apply, submatrix_apply, interMatrix, of_apply, hcol]
  have h22 : M.toBlocks₂₂ = 1 := by
    refine Matrix.ext fun k k' => ?_
    simp only [toBlocks₂₂, of_apply, hent, blockEquiv_symm_inr, Sum.elim_inr]
    simp only [colVec, ofLex_toLex, ite_eq_left, Fin.val_inj]
    rfl
  rw [← fromBlocks_toBlocks M, h22, det_fromBlocks_one₂₂]
  congr 1
  ext p q
  simp only [Matrix.sub_apply, Matrix.mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, of_apply,
    hent, blockEquiv_symm_inl, blockEquiv_symm_inr, Sum.elim_inl, Sum.elim_inr, jacMat]
  congr 1
  rw [Finset.sum_eq_single (rowOf p).2]
  · simp [colVec]
  · intro k _ hk
    simp [colVec, Fin.val_inj, Ne.symm hk]
  · simp

end Obstruction

end AdmissiblePrescribable
