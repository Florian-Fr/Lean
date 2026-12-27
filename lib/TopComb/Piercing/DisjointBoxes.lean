module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Pairings of points in the plane with disjoint boxes

For points `u`, `v` of the plane, `Set.uIcc u v` is the smallest closed axis-parallel rectangle that
contains `u` and `v`, the *box* of `u` and `v`.

* `TopComb.Piercing.IsDisjointPairing z τ`: the involution `τ` groups the labels of the points `z i`
  into pairs, and the boxes of different pairs are disjoint.
* `TopComb.Piercing.card_isDisjointPairing_le`: `n` labeled points have at most `3 ^ n` such
  pairings. In the order of the first coordinates every point is the start of its pair, or an end
  whose start is not above it, or an end whose start is above it. These symbols determine the
  pairing: the start that belongs to an end is the nearest free one in the given direction, since
  otherwise two boxes intersect.
* `TopComb.Piercing.card_perm_disjoint_boxes_le`: at most `9 ^ s * (2 ^ s * s!)` of the permutations
  of `2 s` labeled points put them into `s` consecutive pairs with disjoint boxes.

## References

* S. Zerbib, *A linear bound for piercing axis-parallel rectangles*, arXiv:2612.25000, the lemma on
  random samples.
-/

noncomputable section

open Finset Equiv
open scoped Nat

namespace TopComb.Piercing

variable {I : Type*}

/-- The point with the first coordinate of `e` and the second coordinate of `b` lies in the box of
`a` and `e` and in the box of `b` and `c`, if the first coordinate of `e` lies between those of `b`
and `c` and the second coordinate of `b` between those of `a` and `e`. -/
theorem not_disjoint_uIcc {a b c e : ℝ × ℝ} (h1 : b.1 ≤ e.1) (h2 : e.1 ≤ c.1)
    (h3 : a.2 ≤ b.2 ∧ b.2 ≤ e.2 ∨ e.2 ≤ b.2 ∧ b.2 ≤ a.2) :
    ¬Disjoint (Set.uIcc e a) (Set.uIcc b c) := by
  refine Set.not_disjoint_iff.2 ⟨(e.1, b.2), ?_, ?_⟩
  · rw [Set.uIcc_prod_eq]
    exact ⟨Set.left_mem_uIcc, Set.mem_uIcc.2 h3.symm⟩
  · rw [Set.uIcc_prod_eq]
    exact ⟨Set.mem_uIcc.2 (Or.inl ⟨h1, h2⟩), Set.left_mem_uIcc⟩

/-- The involution `τ` without fixed points groups the labels `i` of the points `z i` into pairs
such that the boxes of different pairs are disjoint. -/
structure IsDisjointPairing (z : I → ℝ × ℝ) (τ : Perm I) : Prop where
  ne : ∀ i, τ i ≠ i
  apply_apply : ∀ i, τ (τ i) = i
  disjoint : ∀ i j, j ≠ i → j ≠ τ i →
    Disjoint (Set.uIcc (z i) (z (τ i))) (Set.uIcc (z j) (z (τ j)))

section LinearOrder

variable [LinearOrder I] {z : I → ℝ × ℝ} {τ τ' : Perm I}

/-- The symbol of a point: `0` for the start of a pair, `1` for an end whose start is not above it,
`2` for an end whose start is above it. -/
def pairingSymbol (z : I → ℝ × ℝ) (τ : Perm I) (i : I) : Fin 3 :=
  if i < τ i then 0 else if (z (τ i)).2 ≤ (z i).2 then 1 else 2

theorem pairingSymbol_eq_zero {i : I} : pairingSymbol z τ i = 0 ↔ i < τ i := by
  unfold pairingSymbol
  split_ifs <;> simp_all

theorem pairingSymbol_eq_one {i : I} (h : ¬i < τ i) :
    pairingSymbol z τ i = 1 ↔ (z (τ i)).2 ≤ (z i).2 := by
  unfold pairingSymbol
  split_ifs <;> simp_all

/-- If `τ` and `τ'` have the same symbols and agree at the ends before `e`, then the start of `e`
in `τ'` is still free at `e` in `τ`. -/
theorem IsDisjointPairing.lt_apply_of_ne (hτ : IsDisjointPairing z τ)
    (hτ' : IsDisjointPairing z τ') (hc : ∀ i, pairingSymbol z τ i = pairingSymbol z τ' i) {e : I}
    (ih : ∀ f < e, τ f < f → τ' f = τ f) (he : τ' e < e) (hne : τ' e ≠ τ e) :
    e < τ (τ' e) := by
  have h1 : τ' e < τ (τ' e) := by
    rw [← pairingSymbol_eq_zero (z := z), hc, pairingSymbol_eq_zero, hτ'.apply_apply]
    exact he
  by_contra! h
  rcases h.lt_or_eq with h | h
  · have h2 := ih _ h (by rwa [hτ.apply_apply])
    rw [hτ.apply_apply] at h2
    have h3 := congrArg τ' h2
    rw [hτ'.apply_apply, hτ'.apply_apply] at h3
    exact h.ne h3
  · apply hne
    rw [← h, hτ.apply_apply, h]

/-- Two pairings with disjoint boxes and the same symbols agree at the ends. -/
theorem IsDisjointPairing.apply_eq_of_lt [Finite I] (hz : Monotone fun i => (z i).1)
    (hτ : IsDisjointPairing z τ) (hτ' : IsDisjointPairing z τ')
    (hc : ∀ i, pairingSymbol z τ i = pairingSymbol z τ' i) (e : I) :
    τ e < e → τ' e = τ e := by
  have : WellFoundedLT I := Finite.to_wellFoundedLT
  induction e using WellFoundedLT.induction with
  | ind e ih =>
  have hlt (i : I) : τ i < i ↔ τ' i < i := by
    rw [← not_iff_not, not_lt, not_lt, (hτ.ne i).symm.le_iff_lt, (hτ'.ne i).symm.le_iff_lt,
      ← pairingSymbol_eq_zero (z := z), hc, pairingSymbol_eq_zero]
  intro he
  have he' := (hlt e).1 he
  by_contra hne
  have h1 := hτ.lt_apply_of_ne hτ' hc ih he' hne
  have h2 := hτ'.lt_apply_of_ne hτ (fun i => (hc i).symm)
    (fun f hf hf' => (ih f hf ((hlt f).2 hf')).symm) he (Ne.symm hne)
  have h3 := hτ.disjoint e (τ' e) he'.ne hne
  have h4 := hτ'.disjoint e (τ e) he.ne (Ne.symm hne)
  have h5 : (z (τ e)).2 ≤ (z e).2 ↔ (z (τ' e)).2 ≤ (z e).2 := by
    rw [← pairingSymbol_eq_one he.not_gt, hc, pairingSymbol_eq_one he'.not_gt]
  have h6 (h : (z (τ e)).2 ≤ (z (τ' e)).2 ∧ (z (τ' e)).2 ≤ (z e).2 ∨
      (z e).2 ≤ (z (τ' e)).2 ∧ (z (τ' e)).2 ≤ (z (τ e)).2) : False :=
    not_disjoint_uIcc (hz he'.le) (hz h1.le) h h3
  have h7 (h : (z (τ' e)).2 ≤ (z (τ e)).2 ∧ (z (τ e)).2 ≤ (z e).2 ∨
      (z e).2 ≤ (z (τ e)).2 ∧ (z (τ e)).2 ≤ (z (τ' e)).2) : False :=
    not_disjoint_uIcc (hz he.le) (hz h2.le) h h4
  rcases le_total (z (τ e)).2 (z (τ' e)).2 with h | h
  · by_cases h8 : (z (τ' e)).2 ≤ (z e).2
    · exact h6 (Or.inl ⟨h, h8⟩)
    · exact h7 (Or.inr ⟨(not_le.1 (h5.not.2 h8)).le, h⟩)
  · by_cases h8 : (z (τ e)).2 ≤ (z e).2
    · exact h7 (Or.inl ⟨h, h8⟩)
    · exact h6 (Or.inr ⟨(not_le.1 (h5.not.1 h8)).le, h⟩)

/-- A pairing with disjoint boxes is determined by its symbols. -/
theorem IsDisjointPairing.ext_symbol [Finite I] (hz : Monotone fun i => (z i).1)
    (hτ : IsDisjointPairing z τ) (hτ' : IsDisjointPairing z τ')
    (hc : pairingSymbol z τ = pairingSymbol z τ') : τ = τ' := by
  ext i
  have h := hτ.apply_eq_of_lt hz hτ' (congrFun hc)
  rcases (hτ.ne i).lt_or_gt with hi | hi
  · exact (h i hi).symm
  · have h1 := h (τ i) (by rwa [hτ.apply_apply])
    rw [hτ.apply_apply] at h1
    rw [← h1, hτ'.apply_apply, h1]

end LinearOrder

open scoped Classical in
/-- **Few pairings with disjoint boxes**: `n` labeled points in the plane have at most `3 ^ n`
pairings such that the boxes of different pairs are disjoint. -/
theorem card_isDisjointPairing_le [Fintype I] [DecidableEq I] (z : I → ℝ × ℝ) :
    #{τ : Perm I | IsDisjointPairing z τ} ≤ 3 ^ Fintype.card I := by
  let key : I → ℝ ×ₗ Fin (Fintype.card I) := fun i => toLex ((z i).1, Fintype.equivFin I i)
  have hkey : Function.Injective key := fun i j h =>
    (Fintype.equivFin I).injective (congrArg (fun p => (ofLex p).2) h)
  let _ : LinearOrder I := LinearOrder.lift' key hkey
  have hz : Monotone fun i => (z i).1 := fun i j h => by
    rcases (Prod.Lex.le_iff.1 (show key i ≤ key j from h)) with h | h
    · exact h.le
    · exact h.1.le
  have h1 : Fintype.card (I → Fin 3) = 3 ^ Fintype.card I := by simp
  rw [← h1, ← card_univ]
  refine card_le_card_of_injOn (pairingSymbol z) (fun _ _ => mem_univ _) fun τ hτ τ' hτ' h => ?_
  exact (mem_filter.1 hτ).2.ext_symbol hz (mem_filter.1 hτ').2 h

/-! ### Permutations -/

section Perm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The centralizer of the exchange of the two copies of `κ` in `κ ⊕ κ` has `2 ^ s * s!` elements,
`s = |κ|`. -/
theorem card_centralizer_sumComm : Nat.card (Subgroup.centralizer {sumComm κ κ}) =
    2 ^ Fintype.card κ * (Fintype.card κ)! := by
  set f : Perm (κ ⊕ κ) := sumComm κ κ with hf
  have h2 : f ^ 2 = 1 := by
    ext x
    simp [sq, hf]
  have h3 := Perm.cycleType_of_pow_prime_eq_one h2
  have hs : f.support = univ := by
    ext x
    rcases x with x | x <;> simp [hf]
  have h4 := f.sum_cycleType
  rw [h3, Multiset.sum_replicate, hs, card_univ, Fintype.card_sum, smul_eq_mul] at h4
  have h5 : f.cycleType.card = Fintype.card κ := by omega
  rw [h5] at h3
  rw [Perm.nat_card_centralizer, h3, Multiset.sum_replicate, Multiset.prod_replicate,
    Fintype.card_sum, smul_eq_mul, mul_two, Nat.sub_self, Nat.factorial_zero, one_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
  · simp [h]
  · rw [Multiset.toFinset_replicate, ite_eq_right h.ne', prod_singleton,
      Multiset.count_replicate_self]

open scoped Classical in
/-- **Few arrangements into pairs with disjoint boxes.** For `2 s` labeled points in the plane at
most `9 ^ s * (2 ^ s * s!)` permutations group them into `s` pairs with pairwise disjoint boxes. -/
theorem card_perm_disjoint_boxes_le (d : κ ⊕ κ → ℝ × ℝ) :
    #{σ : Perm (κ ⊕ κ) | Pairwise fun i j =>
        Disjoint (Set.uIcc (d (σ (.inl i))) (d (σ (.inr i))))
          (Set.uIcc (d (σ (.inl j))) (d (σ (.inr j))))} ≤
      9 ^ Fintype.card κ * (2 ^ Fintype.card κ * (Fintype.card κ)!) := by
  set f : Perm (κ ⊕ κ) := sumComm κ κ with hf
  set S : Finset (Perm (κ ⊕ κ)) := {σ | Pairwise fun i j =>
        Disjoint (Set.uIcc (d (σ (.inl i))) (d (σ (.inr i))))
          (Set.uIcc (d (σ (.inl j))) (d (σ (.inr j))))} with hS
  have h1 : #(S.image fun σ => σ * f * σ⁻¹) ≤ 9 ^ Fintype.card κ := by
    have h2 := card_isDisjointPairing_le d
    rw [Fintype.card_sum, ← two_mul, pow_mul] at h2
    refine (card_le_card fun τ hτ => ?_).trans h2
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hτ
    replace hσ := (mem_filter.1 hσ).2
    have hinv (x : κ ⊕ κ) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x
    rw [mem_filter]
    -- the box of the pair of `x`
    have h3 (x : κ ⊕ κ) : Set.uIcc (d (σ x)) (d (σ (f x))) =
        Set.uIcc (d (σ (.inl (x.elim id id)))) (d (σ (.inr (x.elim id id)))) := by
      rcases x with x | x
      · rfl
      · exact Set.uIcc_comm _ _
    refine ⟨mem_univ _, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · obtain ⟨x, rfl⟩ := σ.surjective i
      rcases x with x | x <;> simp [hf]
    · obtain ⟨x, rfl⟩ := σ.surjective i
      rcases x with x | x <;> simp [hf]
    · obtain ⟨x, rfl⟩ := σ.surjective i
      obtain ⟨y, rfl⟩ := σ.surjective j
      simp only [Perm.mul_apply, hinv, σ.injective.ne_iff]
      intro hxy hxy'
      rw [h3, h3]
      refine hσ ?_
      rcases x with x | x <;> rcases y with y | y <;> simp_all [eq_comm]
  refine (card_le_mul_card_image S (2 ^ Fintype.card κ * (Fintype.card κ)!) fun τ hτ => ?_).trans
    ((Nat.mul_le_mul_left _ h1).trans_eq (mul_comm _ _))
  obtain ⟨σ₀, -, rfl⟩ := mem_image.1 hτ
  rw [← card_centralizer_sumComm, Nat.card_eq_fintype_card, ← card_univ]
  refine card_le_card_of_injOn (fun σ => if h : σ₀⁻¹ * σ ∈ Subgroup.centralizer {sumComm κ κ}
    then ⟨_, h⟩ else 1) (fun _ _ => mem_univ _) ?_
  have h4 {σ : Perm (κ ⊕ κ)} (hσ : σ ∈ ({σ ∈ S | σ * f * σ⁻¹ = σ₀ * f * σ₀⁻¹} : Finset _)) :
      σ₀⁻¹ * σ ∈ Subgroup.centralizer {sumComm κ κ} := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← hf]
    have h5 := (mem_filter.1 hσ).2
    calc σ₀⁻¹ * σ * f = σ₀⁻¹ * (σ * f * σ⁻¹) * σ := by group
      _ = f * (σ₀⁻¹ * σ) := by rw [h5]; group
  intro σ hσ σ' hσ' h
  simp only [dite_eq_left (h4 hσ), dite_eq_left (h4 hσ')] at h
  exact mul_left_cancel (Subtype.ext_iff.1 h)

end Perm

end TopComb.Piercing
