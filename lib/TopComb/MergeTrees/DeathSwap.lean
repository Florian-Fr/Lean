module

public import TopComb.MergeTrees.RealizationNumber
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exchanging two consecutive deaths

## Barcodes

L. Kanari, A. Garin, K. Hess, *From trees to barcodes and back again*, arXiv:2010.11620 ([KGH]),
Proposition 3.5. Let `B` be a strict barcode and let `B'` be obtained by exchanging the deaths of
two finite bars `p` and `q` whose deaths are consecutive in the death order, `d_q < d_p` (in the
notation of [KGH], `p = i_k` and `q = i_{k+1}`, the bars listed by decreasing death). Only the index
of the later-born of the two bars changes:

* `index_of_isDeathSwap_of_lt` and `realizationNumber_of_isDeathSwap_of_lt`: if `p < q`, the index
  of `q` drops by one and `TRN(B') = TRN(B) (index_q(B) - 1) / index_q(B)` ([KGH] Proposition
  3.5 (1)).
* `index_of_isDeathSwap_of_gt` and `realizationNumber_of_isDeathSwap_of_gt`: if `q < p`, the index
  of `p` grows by one, the index of `q` does not change, and
  `TRN(B') = TRN(B) (index_p(B) + 1) / index_p(B)`. [KGH] Proposition 3.5 (2) names the bar
  `i_{k+1} = q` here; its proof ("switching the roles of `B` and `B'`" in (1)) gives the bar
  `i_k = p`. For births `0, 1, 2, 3` and deaths `∞, 4, 6, 5`, exchanging the deaths of the bars
  `3` and `1` changes the indices from `(1, 1, 2)` to `(1, 1, 3)` and `TRN` from `2` to `3`.
* `index_of_isDeathSwap_of_ne`: the indices of all other bars are unchanged.

## The realization number along the left weak order

J. Curry, J. DeSha, A. Garin, K. Hess, L. Kanari, B. Mallery, *From trees to barcodes and back
again II*, arXiv:2107.11212 ([CDGHKM]), Section 3.3. Left multiplication by an elementary
transposition `τ_a = (a, a + 1)` exchanges the values `a` and `a + 1` of a permutation `σ`; if `a`
comes before `a + 1` in `σ`, it adds one inversion, raises the entry of the left inversion vector at
the position `v = σ⁻¹(a + 1)` by one and leaves the other entries unchanged
(`leftInv_swap_mul_self`, `leftInv_swap_mul_of_ne`). Hence

* `permRealization_swap_mul`: `R(τ_a σ) = R(σ) (l_v(σ) + 1) / l_v(σ)` (the formula in the proof of
  [CDGHKM] Lemma 3.12, with the position `v` in place of `i + 1`), and
* `permRealization_lt_of_leftWeakLT`: [CDGHKM] Lemma 3.12 for the left weak order `LeftWeakLT`:
  `σ < σ'` if `σ' = τ_{a_k} ⋯ τ_{a_1} σ` where each factor adds one inversion. The length of a
  permutation is its number of inversions (`inversions`).

Definition 3.10 of [CDGHKM] asks for `ℓ(σ) < ℓ(σ')` and some word with `σ' = τ_{a_k} ⋯ τ_{a_1} σ`;
since the elementary transpositions generate `S_n`, this is the comparison of lengths, for which
the strict increase of `R` fails in `S_4`: `exists_inversions_lt_of_permRealization_eq` gives
`σ = [1 4 2 3]`, `σ' = [2 3 4 1] = τ_3 τ_1 τ_2 σ` with lengths `2 < 3` and `R(σ) = R(σ') = 4`.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace TopComb.MergeTrees

namespace StrictBarcode

variable {n : ℕ}

/-- `B'` is obtained from `B` by exchanging the deaths of the finite bars `p.succ` and `q.succ`,
whose deaths `d_q < d_p` are consecutive in the death order of `B`. -/
structure IsDeathSwap (B B' : StrictBarcode n) (p q : Fin n) : Prop where
  birth_eq : B'.birth = B.birth
  death_p : B'.death p = B.death q
  death_q : B'.death q = B.death p
  death_other : ∀ j, j ≠ p → j ≠ q → B'.death j = B.death j
  death_lt : B.death q < B.death p
  adjacent : ∀ j, ¬ (B.death q < B.death j ∧ B.death j < B.death p)

variable {B B' : StrictBarcode n} {p q : Fin n}

namespace IsDeathSwap

variable (h : IsDeathSwap B B' p q)
include h

lemma ne : p ≠ q := fun he => by have := h.death_lt; rw [he] at this; exact lt_irrefl _ this

lemma deathTop_eq (m : Fin (n + 1)) :
    B'.deathTop m = B.deathTop (swap p.succ q.succ m) := by
  induction m using Fin.cases with
  | zero =>
    rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero p).symm (Fin.succ_ne_zero q).symm]; rfl
  | succ j =>
    by_cases hp : j = p
    · subst hp; rw [swap_apply_left]; exact congrArg _ h.death_p
    · by_cases hq : j = q
      · subst hq; rw [swap_apply_right]; exact congrArg _ h.death_q
      · rw [swap_apply_of_ne_of_ne (fun e => hp (Fin.succ_injective _ e))
          (fun e => hq (Fin.succ_injective _ e))]
        exact congrArg _ (h.death_other j hp hq)

/-- No other death lies between the two exchanged deaths. -/
lemma lt_iff {m : Fin (n + 1)} (hp : m ≠ p.succ) (hq : m ≠ q.succ) :
    B.deathTop m < B.deathTop p.succ ↔ B.deathTop m < B.deathTop q.succ := by
  induction m using Fin.cases with
  | zero => simp
  | succ j =>
    have hjp : j ≠ p := fun e => hp (e ▸ rfl)
    have hjq : j ≠ q := fun e => hq (e ▸ rfl)
    simp only [deathTop_succ, WithTop.coe_lt_coe]
    have h1 : B.death j ≠ B.death p := B.injective_death.ne hjp
    have h2 : B.death j ≠ B.death q := B.injective_death.ne hjq
    have h3 := h.adjacent j
    constructor
    · intro hl; by_contra hg
      exact h3 ⟨lt_of_le_of_ne (le_of_not_gt hg) h2.symm, hl⟩
    · intro hl; exact hl.trans h.death_lt

lemma gt_iff {m : Fin (n + 1)} (hp : m ≠ p.succ) (hq : m ≠ q.succ) :
    B.deathTop p.succ < B.deathTop m ↔ B.deathTop q.succ < B.deathTop m := by
  have hm : B.deathTop m ≠ B.deathTop p.succ := B.deathTop_injective.ne hp
  constructor
  · exact (WithTop.coe_lt_coe.2 h.death_lt : B.deathTop q.succ < B.deathTop p.succ).trans
  · intro hl; by_contra hg
    exact lt_asymm ((h.lt_iff hp hq).1 (lt_of_le_of_ne (le_of_not_gt hg) hm)) hl

lemma index_eq (k : Fin (n + 1)) : B'.index k =
    #{m | B.birth m < B.birth k ∧ B.deathTop (swap p.succ q.succ k) <
      B.deathTop (swap p.succ q.succ m)} := by
  rw [index_eq_card, h.birth_eq]; simp only [h.deathTop_eq]

lemma succ_ne : p.succ ≠ q.succ := fun e => h.ne (Fin.succ_injective _ e)

/-- The indices of the bars other than `p` and `q` do not change. -/
theorem index_of_isDeathSwap_of_ne {k : Fin (n + 1)} (hp : k ≠ p.succ) (hq : k ≠ q.succ) :
    B'.index k = B.index k := by
  rw [h.index_eq, index_eq_card, swap_apply_of_ne_of_ne hp hq]
  congr 1; ext m
  simp only [mem_filter, mem_univ, true_and]
  refine and_congr_right fun _ => ?_
  by_cases hmp : m = p.succ
  · subst hmp; rw [swap_apply_left]; exact (h.lt_iff hp hq).symm
  · by_cases hmq : m = q.succ
    · subst hmq; rw [swap_apply_right]; exact h.lt_iff hp hq
    · rw [swap_apply_of_ne_of_ne hmp hmq]

/-- [KGH] Proposition 3.5 (1), indices: if `p < q`, the index of `q` drops by one and the index
of `p` does not change. -/
theorem index_of_isDeathSwap_of_lt (hpq : p < q) :
    B'.index q.succ + 1 = B.index q.succ ∧ B'.index p.succ = B.index p.succ := by
  have hPQ : B.birth p.succ < B.birth q.succ := B.strictMono_birth (Fin.succ_lt_succ_iff.2 hpq)
  have hd : B.deathTop q.succ < B.deathTop p.succ := WithTop.coe_lt_coe.2 h.death_lt
  constructor
  · rw [h.index_eq, swap_apply_right, index_eq_card]
    have hmem : p.succ ∈ ({m | B.birth m < B.birth q.succ ∧ B.deathTop q.succ < B.deathTop m} :
        Finset (Fin (n + 1))) := mem_filter.2 ⟨mem_univ _, hPQ, hd⟩
    rw [← card_erase_add_one hmem]
    congr 2; ext m
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hmp : m = p.succ
    · subst hmp; rw [swap_apply_left]
      exact iff_of_false (fun h' => lt_asymm hd h'.2) (fun h' => h'.1 rfl)
    · by_cases hmq : m = q.succ
      · subst hmq
        exact iff_of_false (fun h' => lt_irrefl _ h'.1) (fun h' => lt_irrefl _ h'.2.1)
      · rw [swap_apply_of_ne_of_ne hmp hmq, h.gt_iff hmp hmq]
        exact ⟨fun h' => ⟨hmp, h'⟩, fun h' => h'.2⟩
  · rw [h.index_eq, swap_apply_left, index_eq_card]
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and]
    by_cases hmp : m = p.succ
    · subst hmp; exact iff_of_false (fun h' => lt_irrefl _ h'.1) (fun h' => lt_irrefl _ h'.1)
    · by_cases hmq : m = q.succ
      · subst hmq; exact iff_of_false (fun h' => lt_asymm hPQ h'.1) (fun h' => lt_asymm hPQ h'.1)
      · rw [swap_apply_of_ne_of_ne hmp hmq, h.gt_iff hmp hmq]

/-- [KGH] Proposition 3.5 (2), indices, with the bar `p = i_k`: if `q < p`, the index of `p`
grows by one and the index of `q` does not change. -/
theorem index_of_isDeathSwap_of_gt (hqp : q < p) :
    B'.index p.succ = B.index p.succ + 1 ∧ B'.index q.succ = B.index q.succ := by
  have hQP : B.birth q.succ < B.birth p.succ := B.strictMono_birth (Fin.succ_lt_succ_iff.2 hqp)
  have hd : B.deathTop q.succ < B.deathTop p.succ := WithTop.coe_lt_coe.2 h.death_lt
  constructor
  · rw [h.index_eq, swap_apply_left, index_eq_card]
    have hnmem : q.succ ∉ ({m | B.birth m < B.birth p.succ ∧ B.deathTop p.succ < B.deathTop m} :
        Finset (Fin (n + 1))) := fun hm => lt_asymm hd (mem_filter.1 hm).2.2
    rw [← card_insert_of_notMem hnmem]
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hmp : m = p.succ
    · subst hmp
      exact iff_of_false (fun h' => lt_irrefl _ h'.1)
        (fun h' => h'.elim (fun e => h.succ_ne e) (fun h' => lt_irrefl _ h'.1))
    · by_cases hmq : m = q.succ
      · subst hmq; rw [swap_apply_right]; exact iff_of_true ⟨hQP, hd⟩ (Or.inl rfl)
      · rw [swap_apply_of_ne_of_ne hmp hmq, ← h.gt_iff hmp hmq]
        exact ⟨Or.inr, fun h' => h'.resolve_left hmq⟩
  · rw [h.index_eq, swap_apply_right, index_eq_card]
    congr 1; ext m
    simp only [mem_filter, mem_univ, true_and]
    by_cases hmp : m = p.succ
    · subst hmp; exact iff_of_false (fun h' => lt_asymm hQP h'.1) (fun h' => lt_asymm hQP h'.1)
    · by_cases hmq : m = q.succ
      · subst hmq; exact iff_of_false (fun h' => lt_irrefl _ h'.1) (fun h' => lt_irrefl _ h'.1)
      · rw [swap_apply_of_ne_of_ne hmp hmq, h.gt_iff hmp hmq]

omit h in
lemma realizationNumber_mul (r : Fin n) (hr : ∀ i, i ≠ r → B'.index i.succ = B.index i.succ) :
    realizationNumber B' * B.index r.succ = realizationNumber B * B'.index r.succ := by
  rw [realizationNumber_eq_prod_index, realizationNumber_eq_prod_index,
    ← prod_erase_mul _ _ (mem_univ r), ← prod_erase_mul _ _ (mem_univ r),
    prod_congr rfl fun i hi => hr i (ne_of_mem_erase hi)]
  ring

/-- [KGH] Proposition 3.5 (1): if `p < q`,
`TRN(B') = TRN(B) (index_q(B) - 1) / index_q(B)`. -/
theorem realizationNumber_of_isDeathSwap_of_lt (hpq : p < q) :
    (realizationNumber B' : ℚ) =
      realizationNumber B * ((B.index q.succ : ℚ) - 1) / B.index q.succ := by
  obtain ⟨h1, h2⟩ := h.index_of_isDeathSwap_of_lt hpq
  have hm := realizationNumber_mul (B := B) (B' := B') q fun i hi => by
    by_cases hip : i = p
    · rw [hip]; exact h2
    · exact h.index_of_isDeathSwap_of_ne (fun e => hip (Fin.succ_injective _ e))
        (fun e => hi (Fin.succ_injective _ e))
  have hpos : (B.index q.succ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_div_iff hpos, ← h1]
  push_cast
  rw [add_sub_cancel_right]
  rw [← h1] at hm
  exact_mod_cast hm

/-- [KGH] Proposition 3.5 (2), with the bar `p = i_k`: if `q < p`,
`TRN(B') = TRN(B) (index_p(B) + 1) / index_p(B)`. -/
theorem realizationNumber_of_isDeathSwap_of_gt (hqp : q < p) :
    (realizationNumber B' : ℚ) =
      realizationNumber B * ((B.index p.succ : ℚ) + 1) / B.index p.succ := by
  obtain ⟨h1, h2⟩ := h.index_of_isDeathSwap_of_gt hqp
  have hm := realizationNumber_mul (B := B) (B' := B') p fun i hi => by
    by_cases hiq : i = q
    · rw [hiq]; exact h2
    · exact h.index_of_isDeathSwap_of_ne (fun e => hi (Fin.succ_injective _ e))
        (fun e => hiq (Fin.succ_injective _ e))
  have hpos : (B.index p.succ : ℚ) ≠ 0 := by
    rw [index_eq_card]
    have h0 : (0 : Fin (n + 1)) ∈ ({m | B.birth m < B.birth p.succ ∧
        B.deathTop p.succ < B.deathTop m} : Finset (Fin (n + 1))) :=
      mem_filter.2 ⟨mem_univ _, B.strictMono_birth (Fin.succ_pos p), WithTop.coe_lt_top _⟩
    exact_mod_cast (card_pos.2 ⟨0, h0⟩).ne'
  rw [eq_div_iff hpos]
  rw [h1] at hm
  exact_mod_cast hm

end IsDeathSwap

end StrictBarcode

/-! ### The left weak order on permutations -/

variable {n : ℕ}

/-- The number of inversions of a permutation, its length in the elementary transpositions. -/
def inversions (σ : Perm (Fin n)) : ℕ := #{x : Fin n × Fin n | x.1 < x.2 ∧ σ x.2 < σ x.1}

section AdjacentSwap

variable {a a' : Fin n}

/-- Exchanging two adjacent values keeps every other comparison. -/
lemma swap_lt_swap_iff (ha : (a : ℕ) + 1 = a') {x y : Fin n} (h1 : ¬ (x = a ∧ y = a'))
    (h2 : ¬ (x = a' ∧ y = a)) : swap a a' x < swap a a' y ↔ x < y := by
  have hne : (a' : ℕ) ≠ a := by omega
  have key : ∀ z : Fin n, ((swap a a' z : Fin n) : ℕ) =
      if (z : ℕ) = a then (a' : ℕ) else if (z : ℕ) = a' then (a : ℕ) else z := by
    intro z
    by_cases hz : z = a
    · subst hz; simp
    · by_cases hz' : z = a'
      · subst hz'; simp [hne]
      · rw [swap_apply_of_ne_of_ne hz hz']
        simp [Fin.val_ne_of_ne hz, Fin.val_ne_of_ne hz']
  rw [Fin.lt_def, Fin.lt_def, key, key]
  simp only [Fin.ext_iff] at h1 h2
  split_ifs <;> omega

lemma swap_le_swap_iff (ha : (a : ℕ) + 1 = a') {x y : Fin n} (h1 : ¬ (x = a ∧ y = a'))
    (h2 : ¬ (x = a' ∧ y = a)) : swap a a' x ≤ swap a a' y ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, swap_lt_swap_iff ha (fun h => h2 ⟨h.2, h.1⟩) (fun h => h1 ⟨h.2, h.1⟩)]

variable {σ : Perm (Fin n)}

/-- The entries of the left inversion vector away from `σ⁻¹(a + 1)` are unchanged. -/
lemma leftInv_swap_mul_of_ne (ha : (a : ℕ) + 1 = a') (hu : σ.symm a < σ.symm a') {i : Fin n}
    (hi : i ≠ σ.symm a') : leftInv (swap a a' * σ) i = leftInv σ i := by
  unfold leftInv; congr 1; ext j
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, Perm.mul_apply]
  refine and_congr_right fun hj => swap_le_swap_iff ha (fun h => ?_) (fun h => ?_)
  · have hi' : i = σ.symm a := by rw [← h.1, symm_apply_apply]
    have hj' : j = σ.symm a' := by rw [← h.2, symm_apply_apply]
    rw [hi', hj'] at hj
    exact absurd hj (not_le.2 hu)
  · exact hi (by rw [← h.1, symm_apply_apply])

/-- The entry at `σ⁻¹(a + 1)` grows by one. -/
lemma leftInv_swap_mul_self (ha : (a : ℕ) + 1 = a') (hu : σ.symm a < σ.symm a') :
    leftInv (swap a a' * σ) (σ.symm a') = leftInv σ (σ.symm a') + 1 := by
  have hne : a ≠ a' := fun e => by rw [← e] at ha; omega
  unfold leftInv
  have hnot : σ.symm a ∉ ({j | j ≤ σ.symm a' ∧ σ (σ.symm a') ≤ σ j} : Finset (Fin n)) := by
    rw [mem_filter]; rintro ⟨-, -, h⟩
    rw [apply_symm_apply, apply_symm_apply, Fin.le_def] at h; omega
  rw [← card_insert_of_notMem hnot]
  congr 1; ext j
  rw [mem_filter, mem_insert, mem_filter]
  simp only [mem_univ, true_and, Perm.mul_apply, apply_symm_apply, swap_apply_right]
  by_cases hj : j = σ.symm a
  · subst hj
    simp only [apply_symm_apply, swap_apply_left, true_or, iff_true]
    exact ⟨hu.le, by rw [Fin.le_def]; omega⟩
  · have hj' : σ j ≠ a := fun e => hj (by rw [← e, symm_apply_apply])
    have key := swap_le_swap_iff ha (x := a') (y := σ j) (fun h => hne.symm h.1)
      (fun h => hj' h.2)
    rw [swap_apply_right] at key
    rw [key]
    exact ⟨Or.inr, fun h => h.resolve_left hj⟩

/-- [CDGHKM] proof of Lemma 3.12: `R(τ_a σ) l_v(σ) = R(σ) (l_v(σ) + 1)` for `v = σ⁻¹(a + 1)`. -/
theorem permRealization_swap_mul (ha : (a : ℕ) + 1 = a') (hu : σ.symm a < σ.symm a') :
    permRealization (swap a a' * σ) * leftInv σ (σ.symm a') =
      permRealization σ * (leftInv σ (σ.symm a') + 1) := by
  unfold permRealization
  rw [← prod_erase_mul _ _ (mem_univ (σ.symm a')), ← prod_erase_mul _ _ (mem_univ (σ.symm a')),
    leftInv_swap_mul_self ha hu,
    prod_congr rfl fun i hi => leftInv_swap_mul_of_ne ha hu (ne_of_mem_erase hi)]
  ring

theorem permRealization_lt_swap_mul (ha : (a : ℕ) + 1 = a') (hu : σ.symm a < σ.symm a') :
    permRealization σ < permRealization (swap a a' * σ) := by
  have h := permRealization_swap_mul ha hu
  have h1 := one_le_leftInv σ (σ.symm a')
  have h2 := permRealization_pos σ
  nlinarith

/-- Exchanging the values `a` and `a + 1`, where `a` comes first, adds one inversion. -/
theorem inversions_swap_mul (ha : (a : ℕ) + 1 = a') (hu : σ.symm a < σ.symm a') :
    inversions (swap a a' * σ) = inversions σ + 1 := by
  unfold inversions
  have hnot : (σ.symm a, σ.symm a') ∉ ({x | x.1 < x.2 ∧ σ x.2 < σ x.1} :
      Finset (Fin n × Fin n)) := by
    rw [mem_filter]; rintro ⟨-, -, h⟩
    rw [apply_symm_apply, apply_symm_apply, Fin.lt_def] at h; omega
  rw [← card_insert_of_notMem hnot]
  congr 1; ext ⟨i, j⟩
  rw [mem_filter, mem_insert, mem_filter]
  simp only [mem_univ, true_and, Prod.mk.injEq, Perm.mul_apply]
  by_cases hij : i = σ.symm a ∧ j = σ.symm a'
  · obtain ⟨rfl, rfl⟩ := hij
    simp only [apply_symm_apply, swap_apply_left, swap_apply_right, and_self, true_or,
      iff_true]
    exact ⟨hu, by rw [Fin.lt_def]; omega⟩
  · rw [or_iff_right hij]
    refine and_congr_right fun hlt => swap_lt_swap_iff ha (fun h => ?_) (fun h => hij ?_)
    · have hi : i = σ.symm a' := by rw [← h.2, symm_apply_apply]
      have hj : j = σ.symm a := by rw [← h.1, symm_apply_apply]
      rw [hi, hj] at hlt
      exact absurd hlt (not_lt.2 hu.le)
    · exact ⟨by rw [← h.2, symm_apply_apply], by rw [← h.1, symm_apply_apply]⟩

end AdjacentSwap

/-- `σ'` covers `σ` in the left weak order: `σ' = τ_a σ` for an elementary transposition
`τ_a = (a, a + 1)`, and `σ'` has one more inversion. -/
def LeftWeakCovBy (σ σ' : Perm (Fin n)) : Prop :=
  ∃ a a' : Fin n, (a : ℕ) + 1 = a' ∧ σ' = swap a a' * σ ∧ inversions σ' = inversions σ + 1

/-- The left weak order ([CDGHKM] Definition 3.10 in the reading with reduced words): `σ < σ'`
if `σ' = τ_{a_k} ⋯ τ_{a_1} σ` and each factor adds one inversion. -/
def LeftWeakLT : Perm (Fin n) → Perm (Fin n) → Prop := Relation.TransGen LeftWeakCovBy

lemma symm_lt_of_leftWeakCovBy {σ : Perm (Fin n)} {a a' : Fin n} (ha : (a : ℕ) + 1 = a')
    (h : inversions (swap a a' * σ) = inversions σ + 1) : σ.symm a < σ.symm a' := by
  have hne : σ.symm a ≠ σ.symm a' := fun e => by
    have := σ.symm.injective e; rw [this] at ha; omega
  refine lt_of_not_ge fun hge => ?_
  have hlt : (swap a a' * σ).symm a < (swap a a' * σ).symm a' := by
    have e1 : (swap a a' * σ).symm a = σ.symm a' :=
      (symm_apply_eq _).2 (by simp [Perm.mul_apply])
    have e2 : (swap a a' * σ).symm a' = σ.symm a :=
      (symm_apply_eq _).2 (by simp [Perm.mul_apply])
    rw [e1, e2]; exact lt_of_le_of_ne hge (Ne.symm hne)
  have := inversions_swap_mul ha hlt
  rw [← mul_assoc, swap_mul_self, one_mul] at this
  omega

/-- [CDGHKM] Lemma 3.12 for the left weak order: the realization number increases strictly. -/
theorem permRealization_lt_of_leftWeakLT {σ σ' : Perm (Fin n)} (h : LeftWeakLT σ σ') :
    permRealization σ < permRealization σ' := by
  induction h with
  | single h =>
    obtain ⟨a, a', ha, rfl, hinv⟩ := h
    exact permRealization_lt_swap_mul ha (symm_lt_of_leftWeakCovBy ha hinv)
  | tail _ h ih =>
    obtain ⟨a, a', ha, rfl, hinv⟩ := h
    exact ih.trans (permRealization_lt_swap_mul ha (symm_lt_of_leftWeakCovBy ha hinv))

/-- The comparison of lengths of [CDGHKM] Definition 3.10 as printed does not make `R` increase:
in `S_4`, `σ = [1 4 2 3]` and `σ' = [2 3 4 1] = τ_3 τ_1 τ_2 σ` have `2` and `3` inversions and
`R(σ) = R(σ') = 4`. -/
theorem exists_inversions_lt_of_permRealization_eq :
    ∃ σ σ' : Perm (Fin 4), σ' = swap 2 3 * swap 0 1 * swap 1 2 * σ ∧
      inversions σ < inversions σ' ∧ permRealization σ = permRealization σ' :=
  ⟨swap 1 3 * swap 3 2, swap 0 1 * swap 1 2 * swap 2 3, by decide, by decide, by decide⟩

end TopComb.MergeTrees
