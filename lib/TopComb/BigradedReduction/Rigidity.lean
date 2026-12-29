module

public import TopComb.BigradedReduction.Comparison

/-!
# Rigidity for incomparable basis grades

Proposition 16 of arXiv:2612.05934. The equal-grade blocks of a comparison suffice to
locate a matching index in another presentation. Incomparability makes this assignment
injective. Minimality of the other presentation makes it surjective. This gives rigidity
without invoking a uniqueness theorem for minimal resolutions.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Classical

namespace TopComb.BigradedReduction

universe u

variable {K : Type u} [Field K] {I J I' J' : Type}

/-- Distinct basis elements have incomparable grades. -/
def Incomparable (a : I → Grade) : Prop := ∀ i j, a i ≤ a j → i = j

variable {a : I → Grade} {b : I' → Grade}

theorem Incomparable.transport (ha : Incomparable a) (e : I ≃ I')
    (he : ∀ i, b (e i) = a i) : Incomparable b := by
  intro i' j'
  obtain ⟨i, rfl⟩ := e.surjective i'
  obtain ⟨j, rfl⟩ := e.surjective j'
  rw [he, he]
  exact fun h ↦ congrArg e (ha _ _ h)

theorem BlockId.eq_one {A : Matrix I I K} (h : BlockId a A) (ha : Incomparable a)
    (hA : Graded a a A) : A = 1 := by
  ext i j
  rw [Matrix.one_apply]
  by_cases he : i = j
  · exact h i j (congrArg a he)
  · rw [ite_eq_right he]
    exact hA j i fun hij ↦ he (ha i j hij)

section Matching

variable [Fintype I'] {X : Matrix I' I K} {Y : Matrix I I' K}

/-- A nonzero diagonal entry of a round trip passes through an index of the same grade. -/
theorem BlockId.intermediate (h : BlockId a (Y * X)) (hX : Graded b a X)
    (hY : Graded a b Y) (i : I) :
    ∃ k, b k = a i ∧ X k i ≠ 0 ∧ Y i k ≠ 0 := by
  have hne : (Y * X) i i ≠ 0 := by simp [h i i rfl]
  rw [Matrix.mul_apply] at hne
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hy, hx⟩ := mul_ne_zero_iff.mp hk
  exact ⟨k, le_antisymm (hX.le hx) (hY.le hy), hx, hy⟩

variable [Fintype I]

theorem BlockId.card_le (h : BlockId a (Y * X)) (ha : Incomparable a) (hX : Graded b a X)
    (hY : Graded a b Y) : Fintype.card I ≤ Fintype.card I' := by
  choose f hf _ _ using h.intermediate hX hY
  apply Fintype.card_le_of_injective f
  intro i j hij
  exact ha i j (by rw [← hf, hij, hf])

/-- Grade matching follows either from minimality on the return path or from the rank
bound. The latter form allows arbitrary presentations of minimum rank. -/
theorem BlockId.matching (h : BlockId a (Y * X)) (ha : Incomparable a) (hX : Graded b a X)
    (hY : Graded a b Y) (h' : BlockId b (X * Y) ∨ Fintype.card I' ≤ Fintype.card I) :
    ∃ e : I ≃ I', (∀ i, b (e i) = a i) ∧ ∀ i, X (e i) i ≠ 0 := by
  choose f hf hx hy using h.intermediate hX hY
  have hinj : Function.Injective f := fun i j hij ↦ ha i j (by rw [← hf, hij, hf])
  have hbij : Function.Bijective f := by
    rcases h' with h' | h'
    · refine ⟨hinj, fun k ↦ ?_⟩
      obtain ⟨i, hi, _, hk⟩ := h'.intermediate hY hX k
      refine ⟨i, ?_⟩
      by_contra hne
      have he := h' k (f i) (hi.symm.trans (hf i).symm)
      rw [Matrix.mul_apply, ite_eq_right (Ne.symm hne),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
      · exact mul_ne_zero hk (hy i) he
      · intro j _ hj
        exact mul_eq_zero_of_right _ (hY (f i) j fun hji ↦ hj (ha _ _ (hji.trans_eq (hf i))))
    · exact (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) h'⟩
  exact ⟨Equiv.ofBijective f hbij, hf, hx⟩

end Matching

namespace Boundary

variable [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  {P : Boundary K I J} {Q : Boundary K I' J'} {V : Persistence K}

/-- A minimal presentation with incomparable basis grades has the smallest possible
numbers of generators and relations among all presentations of the same module. -/
theorem Presentation.ranks_le (p : P.Presentation V) (q : Q.Presentation V)
    (hP : P.Minimal)
    (hi : Incomparable P.row) (hj : Incomparable P.rel) :
    Fintype.card I ≤ Fintype.card I' ∧ Fintype.card J ≤ Fintype.card J' := by
  obtain ⟨X⟩ := p.exists_comparison q
  obtain ⟨Y⟩ := q.exists_comparison p
  have h := X.gen_blockId Y hP
  have h' := X.syz_blockId Y hP (h.eq_one hi (Y.gen_graded.mul X.gen_graded))
  exact ⟨h.card_le hi X.gen_graded Y.gen_graded, h'.card_le hj X.syz_graded Y.syz_graded⟩

/-- Matching the grades and rescaling the rows and columns by nonzero field elements. -/
structure Rescaling (P : Boundary K I J) (Q : Boundary K I' J') where
  /-- Matching of generators by grade. -/
  rows : I ≃ I'
  /-- Matching of relations by grade. -/
  cols : J ≃ J'
  row_eq (i : I) : Q.row (rows i) = P.row i
  col_eq (j : J) : Q.rel (cols j) = P.rel j
  /-- Nonzero factors on the rows. -/
  r : I → K
  /-- Nonzero factors on the columns. -/
  c : J → K
  r_ne (i : I) : r i ≠ 0
  c_ne (j : J) : c j ≠ 0
  entry (i : I) (j : J) : Q.mat (rows i) (cols j) = r i * P.mat i j * c j

omit [Fintype I'] in
private theorem scale_square {p : P.Presentation V} {q : Q.Presentation V}
    (X : Comparison p q) (hi : Incomparable P.row) (hj : Incomparable P.rel)
    (r : I ≃ I') (c : J ≃ J') (hr : ∀ i, Q.row (r i) = P.row i)
    (hc : ∀ j, Q.rel (c j) = P.rel j) (i : I) (j : J) :
    X.gen (r i) i * P.mat i j = Q.mat (r i) (c j) * X.syz (c j) j := by
  have he := congrArg (fun M : Matrix I' J K ↦ M (r i) j) X.square
  change (X.gen * P.mat) (r i) j = (Q.mat * X.syz) (r i) j at he
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (c j) (Finset.mem_univ _)] at he
  · exact he
  · intro k _ hk
    obtain ⟨l, rfl⟩ := c.surjective k
    apply mul_eq_zero_of_right
    exact X.syz_graded j _ fun h ↦ hk (congrArg c (hj _ _ ((hc l).symm.trans_le h)))
  · intro k _ hk
    apply mul_eq_zero_of_left
    exact X.gen_graded k _ fun h ↦ hk (hi _ _ ((hr i).symm.trans_le h)).symm

/-- Proposition 16 of arXiv:2612.05934. It suffices for the second presentation to
satisfy the rank bounds, or equivalently here to have no trivial pairs or redundant
columns. -/
theorem Presentation.rigidity (p : P.Presentation V) (q : Q.Presentation V)
    (hP : P.Minimal) (hi : Incomparable P.row)
    (hj : Incomparable P.rel)
    (hQ : Q.Minimal ∨ (Fintype.card I' ≤ Fintype.card I ∧ Fintype.card J' ≤ Fintype.card J)) :
    Nonempty (P.Rescaling Q) := by
  obtain ⟨X⟩ := p.exists_comparison q
  obtain ⟨Y⟩ := q.exists_comparison p
  have h := X.gen_blockId Y hP
  obtain ⟨r, hr, hr'⟩ := h.matching hi X.gen_graded Y.gen_graded
    (hQ.imp (fun h ↦ Y.gen_blockId X h) And.left)
  have h' := X.syz_blockId Y hP (h.eq_one hi (Y.gen_graded.mul X.gen_graded))
  obtain ⟨c, hc, hc'⟩ := h'.matching hj X.syz_graded Y.syz_graded
    (hQ.imp (fun h ↦ Y.syz_blockId X h ((Y.gen_blockId X h).eq_one
      (hi.transport r hr) (X.gen_graded.mul Y.gen_graded))) And.right)
  refine ⟨⟨r, c, hr, hc, fun i ↦ X.gen (r i) i, fun j ↦ (X.syz (c j) j)⁻¹, hr',
    fun j ↦ inv_ne_zero (hc' j), ?_⟩⟩
  intro i j
  rw [scale_square X hi hj r c hr hc, mul_inv_cancel_right₀ (hc' j)]

/-- Proposition 16 of arXiv:2612.05934 over a field with two elements. Matching
grades identifies the two matrices entry by entry. -/
theorem Presentation.rigidity_of_card_two [Fintype K] (hK : Fintype.card K = 2)
    (p : P.Presentation V) (q : Q.Presentation V) (hP : P.Minimal) (hQ : Q.Minimal)
    (hi : Incomparable P.row) (hj : Incomparable P.rel) :
    ∃ (r : I ≃ I') (c : J ≃ J'), (∀ i, Q.row (r i) = P.row i) ∧
      (∀ j, Q.rel (c j) = P.rel j) ∧ ∀ i j, Q.mat (r i) (c j) = P.mat i j := by
  have h : ({0, 1} : Finset K) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hK, Finset.card_pair zero_ne_one]
  have hone (x : K) (hx : x ≠ 0) : x = 1 := by
    have hx' : x ∈ ({0, 1} : Finset K) := h.symm ▸ Finset.mem_univ x
    simpa [hx] using hx'
  obtain ⟨s⟩ := p.rigidity q hP hi hj (.inl hQ)
  refine ⟨s.rows, s.cols, s.row_eq, s.col_eq, fun i j ↦ ?_⟩
  rw [s.entry, hone _ (s.r_ne i), hone _ (s.c_ne j), one_mul, mul_one]

end Boundary

end TopComb.BigradedReduction
