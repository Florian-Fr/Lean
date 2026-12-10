module

public import AdmissiblePrescribable.PLTop.Design
public import AdmissiblePrescribable.PLTop.Crossing

@[expose] public section

/-!
# The crossing matrix of the finger homotopy

This file contains the crossing-matrix computations of steps 6 and 7 of the finger-crossing proof
of [paper, Lemma 5.1] (the steps are listed in `PLTop/Finger.lean`).

At the crossing of the finger homotopy (time `5/8`, tip point `y`) the columns of the crossing
matrix `crossMatrix` are explicit. For a design `D` (`PLTop/Design.lean`), a block `k₀` and a
vector `w ∈ ℝ^d`, `exVec D k₀ w c` is the column with label `c`:
* for an edge label `(j, v)`, the vector that is `b j v` in block `j` and `0` elsewhere;
* for a diagonal label `(⊤, k)`, the vector `(e_k, …, e_k)`;
* for the time label `timeIdx r d`, the vector that is `w` in block `k₀` and `0` elsewhere.

`exMatrix` is the matrix with these columns, in the column order of `crossMatrix`.

* `det_exMatrix_ne_zero` (transversality): if `γ k₀ w ≠ 0`, the matrix is invertible. Applying
  `∑ₖ γₖ` to a linear relation among the columns kills every column except the time column
  (`Design.eq_zero_of_crossing`).
* `det_exMatrix_flip`: negating one edge vector (`Design.flip`) negates the determinant, so both
  crossing signs occur.
* `det_exMatrix_smul`: scaling `w` scales the determinant.
* `crossSign_eq_of_crossVec`: if the crossing columns of a homotopy are the explicit ones, its
  crossing sign is the sign of `det (exMatrix …)`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r N d : ℕ} {μ : Fin r → Finset (Fin (N + 1))}

/-! ### The labels of the crossing matrix -/

/-- The labels of the crossing matrix: the time label, the edge labels `(j, v)` with
`v ∈ edges (μ j)`, and the diagonal labels `(⊤, k)` with `k < d`. -/
theorem mem_crossColSet {c : ColIdx r} :
    c ∈ crossColSet d μ ↔ c = timeIdx r d ∨
      (∃ j : Fin r, ∃ v ∈ edges (μ j), c = toLex ((j : WithTop (Fin r)), (v : ℕ))) ∨
      ∃ k : Fin d, c = toLex ((⊤ : WithTop (Fin r)), (k : ℕ)) := by
  rw [crossColSet, mem_insert, mem_colSet]

/-- An edge label is a label of the crossing matrix. -/
theorem edge_mem_crossColSet {j : Fin r} {v : Fin (N + 1)} (hv : v ∈ edges (μ j)) :
    toLex ((j : WithTop (Fin r)), (v : ℕ)) ∈ crossColSet d μ :=
  mem_crossColSet.2 (Or.inr (Or.inl ⟨j, v, hv, rfl⟩))

/-- The time label is a label of the crossing matrix. -/
theorem timeIdx_mem_crossColSet : timeIdx r d ∈ crossColSet d μ :=
  mem_insert_self _ _

/-- A sum over the labels of the crossing matrix: the time label, the edge labels, and the
diagonal labels. -/
theorem sum_crossColSet {M : Type*} [AddCommMonoid M] (μ : Fin r → Finset (Fin (N + 1)))
    (F : ColIdx r → M) :
    ∑ c ∈ crossColSet d μ, F c = F (timeIdx r d) +
      (∑ j, ∑ v ∈ edges (μ j), F (toLex ((j : WithTop (Fin r)), (v : ℕ))) +
        ∑ k : Fin d, F (toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))) := by
  have hdisj : Disjoint (univ.biUnion fun j : Fin r =>
      (edges (μ j)).image fun v : Fin (N + 1) => toLex ((j : WithTop (Fin r)), (v : ℕ)))
      ((univ : Finset (Fin d)).image fun k : Fin d => toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) := by
    rw [disjoint_left]
    simp only [mem_biUnion, mem_image, mem_univ, true_and]
    rintro _ ⟨j, v, _, rfl⟩ ⟨k, hk⟩
    simp at hk
  have hpd : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fun j =>
      (edges (μ j)).image fun v : Fin (N + 1) => toLex ((j : WithTop (Fin r)), (v : ℕ)) := by
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]
    simp only [mem_image]
    rintro _ ⟨v, _, rfl⟩ ⟨w, _, h⟩
    simp only [toLex_inj, Prod.mk.injEq, WithTop.coe_inj] at h
    exact hij h.1.symm
  rw [crossColSet, sum_insert (timeIdx_notMem_colSet μ), colSet, sum_union hdisj,
    sum_biUnion hpd, sum_image fun k _ k' _ h => by simpa [Fin.val_inj] using h]
  congr 2
  refine sum_congr rfl fun j _ => ?_
  rw [sum_image fun v _ w _ h => by simpa [Fin.val_inj] using h]

/-- The label of the `b`-th column of the crossing matrix. -/
abbrev crossLabel (h : #(crossColSet d μ) = r * d) (b : Fin r × Fin d) : ColIdx r :=
  (crossColSet d μ).orderEmbOfFin h (finProdFinEquiv b)

/-- Every column label lies in `crossColSet`. -/
theorem crossLabel_mem (h : #(crossColSet d μ) = r * d) (b : Fin r × Fin d) :
    crossLabel h b ∈ crossColSet d μ :=
  orderEmbOfFin_mem _ h _

/-- Distinct columns have distinct labels. -/
theorem crossLabel_injective (h : #(crossColSet d μ) = r * d) :
    Function.Injective (crossLabel h) :=
  ((crossColSet d μ).orderEmbOfFin h).injective.comp finProdFinEquiv.injective

/-- Every element of `crossColSet` is the label of a column. -/
theorem exists_crossLabel_eq (h : #(crossColSet d μ) = r * d) {c : ColIdx r}
    (hc : c ∈ crossColSet d μ) : ∃ b, crossLabel h b = c := by
  rw [← mem_coe, ← range_orderEmbOfFin _ h] at hc
  obtain ⟨i, rfl⟩ := hc
  exact ⟨finProdFinEquiv.symm i, by simp only [crossLabel, Equiv.apply_symm_apply]⟩

/-- Exactly one column has a given label of the crossing matrix. -/
theorem prod_crossLabel_ite (h : #(crossColSet d μ) = r * d) {c : ColIdx r}
    (hc : c ∈ crossColSet d μ) (x : ℝ) :
    ∏ b : Fin r × Fin d, (if crossLabel h b = c then x else 1) = x := by
  obtain ⟨b₀, rfl⟩ := exists_crossLabel_eq h hc
  simp [(crossLabel_injective h).eq_iff]

/-- A sum over the columns of the crossing matrix, as a sum over their labels. -/
theorem sum_crossLabel {M : Type*} [AddCommMonoid M] (h : #(crossColSet d μ) = r * d)
    (F : ColIdx r → M) : ∑ b : Fin r × Fin d, F (crossLabel h b) = ∑ c ∈ crossColSet d μ, F c := by
  conv_rhs => rw [← map_orderEmbOfFin_univ _ h, sum_map]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl

/-! ### The explicit columns -/

/-- The explicit columns of the crossing matrix of the finger homotopy. -/
def exVec (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ) (c : ColIdx r) :
    Fin r × Fin d → ℝ := fun a =>
  if c = timeIdx r d then (if a.1 = k₀ then w a.2 else 0)
  else if (ofLex c).1 = ⊤ then (if (a.2 : ℕ) = (ofLex c).2 then 1 else 0)
  else if (ofLex c).1 = (a.1 : WithTop (Fin r)) then
    D.bmap a.1 (vertVec (ofLex c).2 - vertVec (minV (μ a.1) : ℕ)) a.2
  else 0

/-- The matrix with the explicit columns, in the column order of `crossMatrix`. -/
def exMatrix (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ)
    (h : #(crossColSet d μ) = r * d) : Matrix (Fin r × Fin d) (Fin r × Fin d) ℝ :=
  Matrix.of fun a b => exVec D k₀ w ((crossColSet d μ).orderEmbOfFin h (finProdFinEquiv b)) a

/-- The time column is `w` in block `k₀`. -/
theorem exVec_time (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ) (a : Fin r × Fin d) :
    exVec D k₀ w (timeIdx r d) a = if a.1 = k₀ then w a.2 else 0 := by
  simp [exVec]

/-- The diagonal column `(⊤, k)` is `(e_k, …, e_k)`. -/
theorem exVec_top (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ) (k : Fin d)
    (a : Fin r × Fin d) :
    exVec D k₀ w (toLex ((⊤ : WithTop (Fin r)), (k : ℕ))) a = if a.2 = k then 1 else 0 := by
  have hk : toLex ((⊤ : WithTop (Fin r)), (k : ℕ)) ≠ timeIdx r d := by
    simp only [timeIdx, ne_eq, toLex_inj, Prod.mk.injEq, true_and]
    exact Nat.ne_of_lt k.isLt
  simp [exVec, hk, Fin.val_inj]

/-- The edge column `(j, v)` is `b j v` in block `j`. -/
theorem exVec_edge (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ) {j : Fin r}
    {v : Fin (N + 1)} (hv : v ∈ edges (μ j)) (a : Fin r × Fin d) :
    exVec D k₀ w (toLex ((j : WithTop (Fin r)), (v : ℕ))) a =
      if a.1 = j then D.b j v a.2 else 0 := by
  have hj : toLex ((j : WithTop (Fin r)), (v : ℕ)) ≠ timeIdx r d := by simp [timeIdx]
  by_cases ha : a.1 = j
  · subst ha
    simp [exVec, hj, D.bmap_edge _ hv]
  · simp [exVec, hj, ha, Ne.symm ha]

/-! ### Transversality -/

/-- The crossing columns are independent. -/
theorem det_exMatrix_ne_zero (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ)
    (hw : D.γ k₀ w ≠ 0) (h : #(crossColSet d μ) = r * d) : (exMatrix D k₀ w h).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨x, hx0, hx⟩
  apply hx0
  -- the coefficients, indexed by labels
  let x' : ColIdx r → ℝ := fun c => if hc : c ∈ crossColSet d μ then
    x (finProdFinEquiv.symm (((crossColSet d μ).orderIsoOfFin h).symm ⟨c, hc⟩)) else 0
  have hxx' : ∀ b, x' (crossLabel h b) = x b := by
    intro b
    simp only [x', crossLabel_mem h b, dite_true]
    congr 1
    rw [Equiv.symm_apply_eq, OrderIso.symm_apply_eq]
    exact Subtype.ext (coe_orderIsoOfFin_apply _ _ _).symm
  -- the relation, as a sum over labels
  have hrel : ∀ a, ∑ c ∈ crossColSet d μ, x' c * exVec D k₀ w c a = 0 := by
    intro a
    rw [← sum_crossLabel h]
    have := congrFun hx a
    simp only [Matrix.mulVec, dotProduct, exMatrix, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    exact sum_congr rfl fun b _ => by rw [hxx', mul_comm]
  -- the relation, block by block
  have heq : ∀ i, ∑ v ∈ edges (μ i), x' (toLex ((i : WithTop (Fin r)), (v : ℕ))) • D.b i v +
      (fun k : Fin d => x' (toLex ((⊤ : WithTop (Fin r)), (k : ℕ)))) +
      (if i = k₀ then x' (timeIdx r d) • w else 0) = 0 := by
    intro i
    funext k
    have := hrel (i, k)
    rw [sum_crossColSet, exVec_time,
      sum_eq_single_of_mem i (mem_univ i) fun j _ hji => sum_eq_zero fun v hv => by
        rw [exVec_edge D k₀ w hv, ite_eq_right (Ne.symm hji), mul_zero],
      sum_congr rfl fun v hv => by rw [exVec_edge D k₀ w hv]] at this
    simp only [exVec_top, ite_true, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ] at this
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hi : i = k₀
    · simp only [hi, ite_true, Pi.smul_apply, smul_eq_mul] at this ⊢
      linear_combination this
    · simp only [hi, ite_false, Pi.zero_apply] at this ⊢
      linear_combination this
  obtain ⟨hτ, hζ, he⟩ :=
    D.eq_zero_of_crossing (fun j v => x' (toLex ((j : WithTop (Fin r)), (v : ℕ)))) _ _ k₀ w hw heq
  funext b
  rw [Pi.zero_apply, ← hxx']
  rcases mem_crossColSet.1 (crossLabel_mem h b) with hc | ⟨j, v, hv, hc⟩ | ⟨k, hc⟩ <;> rw [hc]
  · exact hτ
  · exact he j v hv
  · exact congrFun hζ k

/-! ### Column operations -/

/-- Scaling the time column. -/
theorem det_exMatrix_smul (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ)
    (h : #(crossColSet d μ) = r * d) (c : ℝ) :
    (exMatrix D k₀ (c • w) h).det = c * (exMatrix D k₀ w h).det := by
  have hM : exMatrix D k₀ (c • w) h = exMatrix D k₀ w h *
      Matrix.diagonal fun b => if crossLabel h b = timeIdx r d then c else 1 := by
    ext a b
    rw [Matrix.mul_diagonal]
    simp only [exMatrix, Matrix.of_apply, exVec]
    by_cases hb : crossLabel h b = timeIdx r d
    · simp only [crossLabel] at hb
      simp only [hb, ite_true, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [crossLabel] at hb
      simp [hb]
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, prod_crossLabel_ite h timeIdx_mem_crossColSet,
    mul_comm]

/-- Negating one edge vector negates the determinant. -/
theorem det_exMatrix_flip (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ)
    (h : #(crossColSet d μ) = r * d) {k₁ : Fin r} {v₁ : Fin (N + 1)} (hv : v₁ ∈ edges (μ k₁)) :
    (exMatrix (D.flip k₁ v₁) k₀ w h).det = -(exMatrix D k₀ w h).det := by
  have hcol : ∀ c ∈ crossColSet d μ, ∀ a, exVec (D.flip k₁ v₁) k₀ w c a =
      exVec D k₀ w c a * (if c = toLex ((k₁ : WithTop (Fin r)), (v₁ : ℕ)) then -1 else 1) := by
    intro c hc a
    rcases mem_crossColSet.1 hc with rfl | ⟨j, v, hvj, rfl⟩ | ⟨k, rfl⟩
    · have : timeIdx r d ≠ toLex ((k₁ : WithTop (Fin r)), (v₁ : ℕ)) := by simp [timeIdx]
      simp only [exVec_time, this, ite_false, mul_one]
    · rw [exVec_edge _ k₀ w hvj, exVec_edge _ k₀ w hvj]
      by_cases hjv : j = k₁ ∧ v = v₁
      · obtain ⟨rfl, rfl⟩ := hjv
        rw [D.flip_b_self]
        by_cases ha : a.1 = j <;> simp [ha]
      · have hne : toLex ((j : WithTop (Fin r)), (v : ℕ)) ≠
            toLex ((k₁ : WithTop (Fin r)), (v₁ : ℕ)) := by
          simp only [ne_eq, toLex_inj, Prod.mk.injEq, WithTop.coe_inj, Fin.val_inj]
          exact hjv
        rw [D.flip_b_of_ne (not_and_or.1 hjv)]
        simp [hne]
    · simp [exVec_top]
  have hM : exMatrix (D.flip k₁ v₁) k₀ w h = exMatrix D k₀ w h * Matrix.diagonal fun b =>
      if crossLabel h b = toLex ((k₁ : WithTop (Fin r)), (v₁ : ℕ)) then -1 else 1 := by
    ext a b
    rw [Matrix.mul_diagonal]
    exact hcol _ (crossLabel_mem h b) a
  rw [hM, Matrix.det_mul, Matrix.det_diagonal,
    prod_crossLabel_ite h (edge_mem_crossColSet hv), mul_neg_one]

/-! ### The crossing sign -/

/-- If the crossing columns of `H` at `p` are the explicit ones, the crossing sign is the sign of
`det (exMatrix …)`. -/
theorem crossSign_eq_of_crossVec {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {p : ℝ × (Fin r → Fin (N + 1) → ℝ)} (D : Design r N d μ) (k₀ : Fin r) (w : Fin d → ℝ)
    (h : #(crossColSet d μ) = r * d)
    (hH : ∀ c ∈ crossColSet d μ, crossVec H μ p c = exVec D k₀ w c) :
    crossSign H μ p = ((SignType.sign (exMatrix D k₀ w h).det : SignType) : ℤ) := by
  have hM : crossMatrix H μ p h = exMatrix D k₀ w h := by
    ext a b
    simp only [crossMatrix, exMatrix, Matrix.of_apply]
    rw [hH _ (orderEmbOfFin_mem _ h _)]
  simp only [crossSign, h, dite_true, hM]

end AdmissiblePrescribable

end
