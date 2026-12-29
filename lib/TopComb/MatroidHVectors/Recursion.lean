module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.HVector
public import TopComb.Examples.MatroidComplex

/-!
# Deletion, contraction and the `h`-numbers of a matroid

The `h`-numbers of a matroid of rank `d` are those of its independence complex
`TopComb.matroidComplex M`, in Lean `(matroidComplex M).hNumber d k`. They satisfy a recursion for
the deletion and the contraction of an element, which proves the following inequalities.

* `TopComb.MatroidHVectors.hPolynomial_eq_delete_add_contract`: `h(M) = h(M ＼ e) + X h(M ／ e)`
  for every element `e` that is not a loop, where both sides use the rank of `M`;
* `TopComb.MatroidHVectors.hPolynomial_eq_contract_of_isColoop`: `h(M) = h(M ／ e)` for a coloop
  `e`;
* `TopComb.MatroidHVectors.hNumber_nonneg`: the `h`-numbers of a matroid are nonnegative;
* `TopComb.MatroidHVectors.one_le_hNumber`: they are positive up to the rank if there are no
  coloops;
* `TopComb.MatroidHVectors.sum_neg_one_pow_mul_hNumber_nonneg`: if there are no coloops, then
  `h_s - h_{s-1} + h_{s-2} - ⋯ ± h_0 ≥ 0` for every `s` up to the rank. This is the inequality of
  J. I. Brown and C. J. Colbourn for `α = 1`, which is quoted in J. DeLoera, Y. Kemper and S. Klee,
  *h-vectors of small matroid complexes* (arXiv:1106.2576), Theorem 1.2.

## Main proof

For the last inequality let `e` be an element that is not a loop. If the deletion of `e` creates no
coloop, the recursion suffices. If it creates a coloop `c`, then the independent sets of
`M ＼ e ／ c` and `M ／ e ＼ c` agree, and `h(M) = (1 + X) h(M ＼ e ／ c) + X² h(M ／ {e, c})`, where the
last term is absent if `c` is a loop of `M ／ e`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex Matroid Polynomial

namespace TopComb.MatroidHVectors

variable {α : Type*} {M : Matroid α} {d k s : ℕ} {e c : α}

/-! ### The `h`-polynomial -/

/-- The independent sets of a finite matroid. -/
noncomputable def indepFinset (M : Matroid α) [M.Finite] : Finset (Finset α) :=
  Set.Finite.toFinset (s := {I : Finset α | M.Indep I})
    ((M.ground_finite.finite_subsets.preimage Finset.coe_injective.injOn).subset
      fun _ hI => Indep.subset_ground hI)

@[simp]
theorem mem_indepFinset [M.Finite] {I : Finset α} : I ∈ indepFinset M ↔ M.Indep I :=
  Set.Finite.mem_toFinset _

theorem card_le_of_indep (hd : M.eRank = d) {I : Finset α} (hI : M.Indep I) : #I ≤ d := by
  have h := hI.encard_le_eRank
  rw [hd, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- The `h`-polynomial is a sum over the independent sets. The parameter `d` need not be the
rank. -/
theorem hPolynomial_eq_sum_indepFinset [M.Finite] (h : ∀ I : Finset α, M.Indep I → #I ≤ d) :
    (matroidComplex M).hPolynomial d = ∑ I ∈ indepFinset M, X ^ #I * (1 - X) ^ (d - #I) := by
  refine hPolynomial_eq_sum_augFaces (fun σ => ?_) fun σ hσ => h σ hσ.2
  rw [mem_indepFinset, mem_matroidComplex]
  constructor
  · intro hσ
    rcases σ.eq_empty_or_nonempty with h | h
    · exact .inl h
    · exact .inr ⟨h, hσ⟩
  · rintro (rfl | h)
    · simp
    · exact h.2

/-- Matroids with the same independent sets have the same complex. -/
theorem matroidComplex_congr {N : Matroid α} (h : ∀ I : Finset α, M.Indep I ↔ N.Indep I) :
    matroidComplex M = matroidComplex N :=
  SetLike.ext fun σ => by rw [mem_matroidComplex, mem_matroidComplex, h σ]

/-- Raising the parameter by one multiplies the `h`-polynomial by `1 - X`. -/
theorem hPolynomial_succ [M.Finite] (h : ∀ I : Finset α, M.Indep I → #I ≤ d) :
    (matroidComplex M).hPolynomial (d + 1) = (1 - X) * (matroidComplex M).hPolynomial d := by
  rw [hPolynomial_eq_sum_indepFinset h,
    hPolynomial_eq_sum_indepFinset fun I hI => (h I hI).trans d.le_succ, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  rw [Nat.succ_sub (h I (mem_indepFinset.mp hI)), pow_succ]
  ring

/-- **Deletion and contraction** for the `h`-polynomial. -/
theorem hPolynomial_eq_delete_add_contract [M.Finite] (he : M.IsNonloop e)
    (hd : M.eRank = (d + 1 : ℕ)) :
    (matroidComplex M).hPolynomial (d + 1) = (matroidComplex (M ＼ {e})).hPolynomial (d + 1) +
      X * (matroidComplex (M ／ {e})).hPolynomial d := by
  classical
  have h := fun I : Finset α => card_le_of_indep (I := I) hd
  rw [hPolynomial_eq_sum_indepFinset h, hPolynomial_eq_sum_indepFinset fun I hI => h I hI.of_delete,
    hPolynomial_eq_sum_indepFinset (M := M ／ {e}) (d := d), mul_sum,
    ← sum_filter_not_add_sum_filter (indepFinset M) (e ∈ ·)]
  · congr 1
    · refine sum_congr (Finset.ext fun I => ?_) fun _ _ => rfl
      rw [mem_filter, mem_indepFinset, mem_indepFinset, deleteElem_indep_iff, mem_coe]
    · refine sum_bij' (fun I _ => I.erase e) (fun I _ => insert e I) (fun I hI => ?_)
        (fun I hI => ?_) (fun I hI => ?_) (fun I hI => ?_) fun I hI => ?_
      · rw [mem_filter, mem_indepFinset] at hI
        rw [mem_indepFinset, he.contractElem_indep_iff, mem_coe, ← coe_insert, insert_erase hI.2]
        exact ⟨notMem_erase e I, hI.1⟩
      · rw [mem_indepFinset, he.contractElem_indep_iff, ← coe_insert] at hI
        rw [mem_filter, mem_indepFinset]
        exact ⟨hI.2, mem_insert_self e I⟩
      · exact insert_erase (mem_filter.mp hI).2
      · rw [mem_indepFinset, he.contractElem_indep_iff] at hI
        exact erase_insert hI.1
      · have := card_erase_add_one (mem_filter.mp hI).2
        rw [← this, pow_succ, Nat.add_sub_add_right]
        ring
  · intro I hI
    rw [he.contractElem_indep_iff, ← coe_insert, mem_coe] at hI
    have := h _ hI.2
    rw [card_insert_of_notMem hI.1] at this
    omega

/-! ### Ranks -/

/-- The contraction of an element that is not a loop lowers the rank by one. -/
theorem eRank_contract_singleton (he : M.IsNonloop e) (hd : M.eRank = (d + 1 : ℕ)) :
    (M ／ {e}).eRank = d := by
  obtain ⟨B, hB, heB⟩ := he.exists_mem_isBase
  have h : (M ／ {e}).IsBase (B \ {e}) := by
    rw [he.indep.contract_isBase_iff, Set.sdiff_union_of_subset (by simpa using heB)]
    exact ⟨hB, Set.disjoint_sdiff_left⟩
  have h1 := Set.encard_sdiff_singleton_add_one heB
  rw [hB.encard_eq_eRank, hd, h.encard_eq_eRank, Nat.cast_add, Nat.cast_one] at h1
  exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h1

/-- The deletion of an element that is not a coloop preserves the rank. -/
theorem eRank_delete_singleton (he : ¬ M.IsColoop e) : (M ＼ {e}).eRank = M.eRank := by
  rw [isColoop_iff_forall_mem_isBase] at he
  push Not at he
  obtain ⟨B, hB, heB⟩ := he
  have h : (M ＼ {e}).IsBase B := by
    rw [delete_isBase_iff]
    exact hB.isBasis_ground.isBasis_subset
      (Set.subset_sdiff_singleton hB.subset_ground heB) Set.sdiff_subset
  rw [← h.encard_eq_eRank, hB.encard_eq_eRank]

/-- A matroid of positive rank has an element that is not a loop. -/
theorem exists_isNonloop_of_eRank (hd : M.eRank = (d + 1 : ℕ)) : ∃ e, M.IsNonloop e := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  have : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have := hB.encard_eq_eRank
    rw [hd, Set.encard_empty] at this
    exact absurd this.symm (by exact_mod_cast d.succ_ne_zero)
  exact this.imp fun e he => hB.indep.isNonloop_of_mem he

/-- The contraction of a coloop preserves the `h`-polynomial. -/
theorem hPolynomial_eq_contract_of_isColoop [M.Finite] (he : M.IsColoop e)
    (hd : M.eRank = (d + 1 : ℕ)) :
    (matroidComplex M).hPolynomial (d + 1) = (matroidComplex (M ／ {e})).hPolynomial d := by
  have h := eRank_contract_singleton he.isNonloop hd
  rw [hPolynomial_eq_delete_add_contract he.isNonloop hd,
    ← contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr he),
    hPolynomial_succ fun I => card_le_of_indep h]
  ring

/-- The `h`-polynomial for the parameter `0` is `1`. -/
theorem hPolynomial_zero (K : PreAbstractSimplicialComplex α) : K.hPolynomial 0 = 1 := by
  simp [hPolynomial_def]

/-! ### Inequalities -/

/-- **The `h`-numbers of a finite matroid are nonnegative.** -/
theorem hNumber_nonneg [hM : M.Finite] (hd : M.eRank = d) (k : ℕ) :
    0 ≤ (matroidComplex M).hNumber d k := by
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M d k with
  | _ n ih =>
    cases d with
    | zero =>
      rw [hNumber_def, hPolynomial_zero, coeff_one]
      split_ifs <;> simp
    | succ d =>
      obtain ⟨e, he⟩ := exists_isNonloop_of_eRank hd
      have hlt : (M.E \ {e}).ncard < n := hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he.mem_ground
        M.ground_finite
      have h := fun k => ih _ hlt (M := M ／ {e}) (eRank_contract_singleton he hd) k rfl
      by_cases hc : M.IsColoop e
      · rw [hNumber_def, hPolynomial_eq_contract_of_isColoop hc hd, coeff_hPolynomial]
        exact h k
      · rw [hNumber_def, hPolynomial_eq_delete_add_contract he hd, coeff_add,
          coeff_hPolynomial]
        refine add_nonneg (ih _ hlt (M := M ＼ {e}) ((eRank_delete_singleton hc).trans hd) k rfl) ?_
        cases k with
        | zero => simp
        | succ k => rw [coeff_X_mul, coeff_hPolynomial]; exact h k

/-- The `h`-numbers of a finite matroid without coloops are positive up to its rank. -/
theorem one_le_hNumber [M.Finite] (hd : M.eRank = d) (hc : ∀ e, ¬ M.IsColoop e) (hk : k ≤ d) :
    1 ≤ (matroidComplex M).hNumber d k := by
  induction k generalizing M d with
  | zero => rw [hNumber_zero]
  | succ k ih =>
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    obtain ⟨e, he⟩ := exists_isNonloop_of_eRank hd
    rw [hNumber_def, hPolynomial_eq_delete_add_contract he hd, coeff_add, coeff_X_mul]
    have h1 := hNumber_nonneg ((eRank_delete_singleton (hc e)).trans hd) (k + 1)
    have h2 := ih (eRank_contract_singleton he hd)
      (fun f hf => hc f (contract_isColoop_iff.mp hf).1) (Nat.le_of_succ_le_succ hk)
    rw [hNumber_def] at h1 h2
    omega

/-- The alternating sum `a_s - a_{s-1} + ⋯ ± a_0` of the coefficients of a polynomial. -/
noncomputable def alternatingCoeff (p : ℤ[X]) (s : ℕ) : ℤ :=
  ∑ i ∈ range (s + 1), (-1) ^ (s - i) * p.coeff i

theorem alternatingCoeff_zero (p : ℤ[X]) : alternatingCoeff p 0 = p.coeff 0 := by
  simp [alternatingCoeff]

theorem alternatingCoeff_succ (p : ℤ[X]) (s : ℕ) :
    alternatingCoeff p (s + 1) = p.coeff (s + 1) - alternatingCoeff p s := by
  rw [alternatingCoeff, sum_range_succ, Nat.sub_self, pow_zero, one_mul, alternatingCoeff,
    add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (mem_range.mp hi)), pow_succ]
  ring

theorem alternatingCoeff_add (p q : ℤ[X]) (s : ℕ) :
    alternatingCoeff (p + q) s = alternatingCoeff p s + alternatingCoeff q s := by
  simp only [alternatingCoeff, coeff_add, mul_add, sum_add_distrib]

theorem alternatingCoeff_X_mul (p : ℤ[X]) (s : ℕ) :
    alternatingCoeff (X * p) (s + 1) = alternatingCoeff p s := by
  induction s with
  | zero => simp [alternatingCoeff_succ, alternatingCoeff_zero]
  | succ s ih => rw [alternatingCoeff_succ, ih, coeff_X_mul, alternatingCoeff_succ p]

theorem alternatingCoeff_one_add_X_mul (p : ℤ[X]) (s : ℕ) :
    alternatingCoeff ((1 + X) * p) s = p.coeff s := by
  cases s with
  | zero => simp [alternatingCoeff_zero]
  | succ s => rw [add_mul, one_mul, alternatingCoeff_add, alternatingCoeff_X_mul,
      alternatingCoeff_succ, sub_add_cancel]

/-- If the deletion of `e` makes the element `c` a coloop, then `e` and `c` can be exchanged in
independent sets. -/
theorem indep_insert_iff_of_isColoop_delete (hc : ¬ M.IsColoop c) (h : (M ＼ {e}).IsColoop c)
    {I : Set α} (heI : e ∉ I) (hcI : c ∉ I) :
    M.Indep (insert e I) ↔ M.Indep (insert c I) := by
  rw [delete_isColoop_iff] at h
  obtain ⟨h1, hcE, hce⟩ := h
  rw [Set.mem_singleton_iff] at hce
  have key : ∀ a b, a ∈ M.E → b ∉ M.closure ((M.E \ {a}) \ {b}) → b ∈ M.E → a ≠ b →
      ∀ I : Set α, b ∉ I → a ∉ I → M.Indep (insert a I) → M.Indep (insert b I) := by
    intro a b ha hb hbE hab I hbI haI hI
    obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
    by_cases hbB : b ∈ B
    · exact hB.indep.subset (Set.insert_subset hbB ((Set.subset_insert a I).trans hIB))
    · have hB' : M.Indep (B \ {a}) := hB.indep.subset Set.sdiff_subset
      have hss : B \ {a} ⊆ (M.E \ {a}) \ {b} := fun x hx =>
        ⟨⟨hB.subset_ground hx.1, hx.2⟩, fun h => hbB (h ▸ hx.1)⟩
      have h2 : M.Indep (insert b (B \ {a})) :=
        (hB'.insert_indep_iff).mpr (.inl ⟨hbE, fun h => hb (M.closure_subset_closure hss h)⟩)
      refine h2.subset (Set.insert_subset_insert fun x hx => ⟨hIB (.inr hx), ?_⟩)
      rintro rfl
      exact haI hx
  by_cases heE : e ∈ M.E
  · refine ⟨key e c heE h1 hcE (Ne.symm hce) I hcI heI,
      key c e hcE (fun h2 => ?_) heE hce I heI hcI⟩
    have h3 : (M.E \ {c}) \ {e} = (M.E \ {e}) \ {c} := by
      rw [Set.sdiff_sdiff, Set.sdiff_sdiff, Set.union_comm]
    rw [isColoop_iff_notMem_closure_compl hcE, not_not] at hc
    refine h1 (M.closure_subset_closure_of_subset_closure (fun x hx => ?_) hc)
    by_cases hxe : x = e
    · rwa [hxe, ← h3]
    · exact M.mem_closure_of_mem' ⟨⟨hx.1, hxe⟩, hx.2⟩ hx.1
  · refine (hc ?_).elim
    rw [isColoop_iff_notMem_closure_compl hcE]
    rwa [Set.sdiff_singleton_eq_self heE] at h1

/-- The alternating sums of the `h`-numbers of a finite matroid without coloops are nonnegative. -/
theorem alternatingCoeff_hPolynomial_nonneg [hM : M.Finite] (hd : M.eRank = d)
    (hc : ∀ e, ¬ M.IsColoop e) (hs : s ≤ d) :
    0 ≤ alternatingCoeff ((matroidComplex M).hPolynomial d) s := by
  generalize hn : M.E.ncard = n
  induction n using Nat.strong_induction_on generalizing M d s with
  | _ n ih =>
    cases s with
    | zero => rw [alternatingCoeff_zero, ← hNumber_def, hNumber_zero]; exact zero_le_one
    | succ s =>
      obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨e, he⟩ := exists_isNonloop_of_eRank hd
      have hlt : (M.E \ {e}).ncard < n := hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he.mem_ground
        M.ground_finite
      have hr := eRank_contract_singleton he hd
      have hr' := (eRank_delete_singleton (hc e)).trans hd
      have hcc : ∀ f, ¬ (M ／ {e}).IsColoop f := fun f hf => hc f (contract_isColoop_iff.mp hf).1
      by_cases h : ∃ c, (M ＼ {e}).IsColoop c
      · obtain ⟨c, h⟩ := h
        have hce : c ≠ e := fun h1 => h.mem_ground.2 (by simpa using h1)
        have hq := hPolynomial_eq_contract_of_isColoop h hr'
        have hq0 := hNumber_nonneg (eRank_contract_singleton h.isNonloop hr') (s + 1)
        have hEq : matroidComplex (M ＼ {e} ／ {c}) = matroidComplex (M ／ {e} ＼ {c}) := by
          refine matroidComplex_congr fun I => ?_
          rw [h.isNonloop.contractElem_indep_iff, deleteElem_indep_iff, deleteElem_indep_iff,
            he.contractElem_indep_iff, Set.mem_insert_iff]
          by_cases heI : e ∈ (I : Set α)
          · simp [heI]
          by_cases hcI : c ∈ (I : Set α)
          · simp [hcI]
          simp only [heI, hcI, not_false_eq_true, true_and, and_true, or_false, Ne.symm hce]
          exact (indep_insert_iff_of_isColoop_delete (hc c) h heI hcI).symm
        rw [hPolynomial_eq_delete_add_contract he hd, hq]
        have hcE : c ∈ (M ／ {e}).E := h.mem_ground
        by_cases hl : (M ／ {e}).IsNonloop c
        · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := by
            refine ⟨d - 1, ?_⟩
            have := card_le_of_indep hr (I := {c}) (by simpa using hl)
            rw [card_singleton] at this
            omega
          rw [hPolynomial_eq_delete_add_contract hl hr, ← hEq]
          have hp : ∀ p q : ℤ[X], p + X * (p + X * q) = (1 + X) * p + X * (X * q) :=
            fun p q => by ring
          rw [hp, alternatingCoeff_add, alternatingCoeff_one_add_X_mul, alternatingCoeff_X_mul]
          refine add_nonneg (by rwa [coeff_hPolynomial]) ?_
          cases s with
          | zero => simp [alternatingCoeff_zero]
          | succ s =>
            rw [alternatingCoeff_X_mul]
            refine ih _ ?_ (eRank_contract_singleton hl hr)
              (fun f hf => hcc f (contract_isColoop_iff.mp hf).1) (by omega) rfl
            exact (Set.ncard_le_ncard Set.sdiff_subset (M ／ {e}).ground_finite).trans_lt hlt
        · have hEq' : matroidComplex (M ／ {e}) = matroidComplex (M ／ {e} ＼ {c}) :=
            matroidComplex_congr fun I => by
              rw [deleteElem_indep_iff]
              exact ⟨fun h1 => ⟨h1, fun h2 => hl (h1.isNonloop_of_mem h2)⟩, fun h1 => h1.1⟩
          have hp : ∀ p : ℤ[X], p + X * p = (1 + X) * p := fun p => by ring
          rw [hEq', ← hEq, hp, alternatingCoeff_one_add_X_mul,
            coeff_hPolynomial]
          exact hq0
      · push Not at h
        rw [hPolynomial_eq_delete_add_contract he hd, alternatingCoeff_add, alternatingCoeff_X_mul]
        exact add_nonneg (ih _ hlt hr' h hs rfl)
          (ih _ hlt hr hcc (Nat.le_of_succ_le_succ hs) rfl)

/-- **The inequality of Brown and Colbourn** for `α = 1`: for a finite matroid of rank `d` without
coloops, `h_s - h_{s-1} + h_{s-2} - ⋯ ± h_0 ≥ 0` for every `s ≤ d`. -/
theorem sum_neg_one_pow_mul_hNumber_nonneg [M.Finite] (hd : M.eRank = d)
    (hc : ∀ e, ¬ M.IsColoop e) (hs : s ≤ d) :
    0 ≤ ∑ i ∈ range (s + 1), (-1) ^ (s - i) * (matroidComplex M).hNumber d i := by
  simpa only [alternatingCoeff, coeff_hPolynomial] using
    alternatingCoeff_hPolynomial_nonneg hd hc hs

end TopComb.MatroidHVectors
