module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrices without a given permutation matrix

A matrix of zeros and ones is given by the finite set `M ⊆ ℕ × ℕ` of the positions of its ones. It
contains the permutation matrix of `σ : Equiv.Perm (Fin k)` if it has rows `r 0 < … < r (k - 1)` and
columns `s 0 < … < s (k - 1)` with a one at the position `(r u, s (σ u))` for every `u`. A matrix
with `n` rows and `n` columns that does not contain the permutation matrix has at most `c n` ones,
where `c` depends only on `k`. This was a conjecture of Z. Füredi and P. Hajnal.

The proof is that of A. Marcus and G. Tardos. Divide the matrix into square blocks of side `k ^ 2`.
The blocks that contain a one form a smaller matrix, which does not contain the permutation matrix
either. In each column of blocks there are at most `(k - 1) C(k ^ 2, k)` blocks with ones in `k` or
more columns, since `k` blocks with ones in the same `k` columns give the permutation matrix. The
same holds for rows. All other blocks have at most `(k - 1) ^ 2` ones.

## Main definitions

* `TopComb.ContainsPermutationMatrix σ M`: the matrix `M` contains the permutation matrix of `σ`.
* `TopComb.blockContraction b M`: the matrix of the nonzero blocks of side `b`.

## Main results

* `TopComb.card_le_of_not_containsPermutationMatrix`: **the theorem of Marcus and Tardos** with the
  constant `2 k ^ 4 C(k ^ 2, k)`.

## References

* A. Marcus, G. Tardos, *Excluded permutation matrices and the Stanley–Wilf conjecture*,
  J. Combin. Theory Ser. A 107 (2004), 153–160.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Section 7.3.
-/

@[expose] public section

open Finset

namespace TopComb

variable {k : ℕ} {σ : Equiv.Perm (Fin k)} {M : Finset (ℕ × ℕ)}

/-- **The matrix `M` contains the permutation matrix of `σ`**: there are rows `r 0 < … < r (k - 1)`
and columns `s 0 < … < s (k - 1)` with ones at the positions `(r u, s (σ u))`. A matrix is given by
the set of the positions of its ones. -/
def ContainsPermutationMatrix (σ : Equiv.Perm (Fin k)) (M : Finset (ℕ × ℕ)) : Prop :=
  ∃ r s : Fin k → ℕ, StrictMono r ∧ StrictMono s ∧ ∀ u, (r u, s (σ u)) ∈ M

/-- The matrix of the blocks of side `b` that contain a one. -/
def blockContraction (b : ℕ) (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  M.image fun p => (p.1 / b, p.2 / b)

namespace ContainsPermutationMatrix

theorem mono {N : Finset (ℕ × ℕ)} (h : ContainsPermutationMatrix σ M) (hMN : M ⊆ N) :
    ContainsPermutationMatrix σ N :=
  let ⟨r, s, hr, hs, h⟩ := h
  ⟨r, s, hr, hs, fun u => hMN (h u)⟩

/-- Transposition. -/
theorem of_swap (h : ContainsPermutationMatrix σ.symm (M.image Prod.swap)) :
    ContainsPermutationMatrix σ M := by
  obtain ⟨r, s, hr, hs, h⟩ := h
  refine ⟨s, r, hs, hr, fun u => ?_⟩
  obtain ⟨p, hp, h1⟩ := mem_image.1 (h (σ u))
  rw [Equiv.symm_apply_apply] at h1
  rwa [show (s u, r (σ u)) = p by rw [← Prod.swap_swap p, h1]; rfl]

/-- If the matrix of the nonzero blocks contains a permutation matrix, so does the matrix. -/
theorem of_blockContraction {b : ℕ} (h : ContainsPermutationMatrix σ (blockContraction b M)) :
    ContainsPermutationMatrix σ M := by
  obtain ⟨r, s, hr, hs, h⟩ := h
  choose p hp h1 using fun u => mem_image.1 (h u)
  have h2 : ∀ u, (p u).1 / b = r u := fun u => congrArg Prod.fst (h1 u)
  have h3 : ∀ v, (p (σ.symm v)).2 / b = s v := fun v => by
    simpa using congrArg Prod.snd (h1 (σ.symm v))
  refine ⟨fun u => (p u).1, fun v => (p (σ.symm v)).2, fun u v huv => ?_, fun u v huv => ?_,
    fun u => by simpa using hp u⟩
  · exact Nat.lt_of_div_lt_div (c := b) (by simpa only [h2] using hr huv)
  · exact Nat.lt_of_div_lt_div (c := b) (by simpa only [h3] using hs huv)

end ContainsPermutationMatrix

/-- The ones of `M` in the block `p`. -/
private def blockPart (b : ℕ) (M : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  M.filter fun x => (x.1 / b, x.2 / b) = p

private theorem mem_blockPart {b : ℕ} {p x : ℕ × ℕ} :
    x ∈ blockPart b M p ↔ x ∈ M ∧ x.1 / b = p.1 ∧ x.2 / b = p.2 := by
  rw [blockPart, mem_filter, Prod.ext_iff]

private theorem mem_Ico_of_div {b x j : ℕ} (hb : 0 < b) (h : x / b = j) :
    x ∈ Ico (j * b) (j * b + b) := by
  rw [mem_Ico, ← h]
  exact ⟨Nat.div_mul_le_self x b, Nat.lt_div_mul_add hb⟩

/-- In a column of blocks, few blocks have ones in `k` columns. -/
private theorem card_wide_column {b : ℕ} (hb : 0 < b) (hM : ¬ContainsPermutationMatrix σ M)
    (j : ℕ) (W : Finset ℕ) (hW : ∀ i ∈ W, k ≤ #((blockPart b M (i, j)).image Prod.snd)) :
    #W ≤ (k - 1) * b.choose k := by
  by_contra hcon
  choose! K hK1 hK2 using fun i (hi : i ∈ W) => exists_subset_card_eq (hW i hi)
  have h1 : ∀ i ∈ W, K i ∈ powersetCard k (Ico (j * b) (j * b + b)) := by
    refine fun i hi => mem_powersetCard.2 ⟨fun x hx => ?_, hK2 i hi⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (hK1 i hi hx)
    exact mem_Ico_of_div hb (mem_blockPart.1 hp).2.2
  obtain ⟨L, hL, h2⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to h1 (n := k - 1) (by
    rw [card_powersetCard, Nat.card_Ico, Nat.add_sub_cancel_left, mul_comm]
    exact not_le.1 hcon)
  have h3 : k ≤ #{i ∈ W | K i = L} := by omega
  let e := orderEmbOfCardLe _ h3
  have he : ∀ u, e u ∈ W ∧ K (e u) = L := fun u =>
    mem_filter.1 (orderEmbOfCardLe_mem _ h3 u)
  let s := L.orderEmbOfFin (mem_powersetCard.1 hL).2
  have h4 : ∀ u, ∃ p ∈ blockPart b M (e u, j), p.2 = s (σ u) := fun u => by
    refine mem_image.1 (hK1 _ (he u).1 ?_)
    rw [(he u).2]
    exact orderEmbOfFin_mem _ _ _
  choose p hp h5 using h4
  refine hM ⟨fun u => (p u).1, s, fun u v huv => ?_, s.strictMono, fun u => ?_⟩
  · refine Nat.lt_of_div_lt_div (c := b) ?_
    rw [(mem_blockPart.1 (hp u)).2.1, (mem_blockPart.1 (hp v)).2.1]
    exact e.strictMono huv
  · rw [← h5]
    exact (mem_blockPart.1 (hp u)).1

/-- Few blocks have ones in `k` columns. -/
private theorem card_wide {b m : ℕ} (hb : 0 < b) (hM : ¬ContainsPermutationMatrix σ M)
    (W : Finset (ℕ × ℕ)) (hm : ∀ p ∈ W, p.2 < m)
    (hW : ∀ p ∈ W, k ≤ #((blockPart b M p).image Prod.snd)) :
    #W ≤ (k - 1) * b.choose k * m := by
  have h := card_le_mul_card_image_of_maps_to (s := W) (t := range m) (f := Prod.snd)
    (fun p hp => mem_coe.2 (mem_range.2 (hm p hp))) ((k - 1) * b.choose k) fun j _ => by
      rw [← card_image_of_injOn (f := Prod.fst)]
      · refine card_wide_column hb hM j _ fun i hi => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hi
        obtain ⟨hpW, rfl⟩ := mem_filter.1 hp
        exact hW p hpW
      · intro p hp q hq h
        exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
  rwa [card_range] at h

/-- The number of ones in terms of the matrix of the nonzero blocks. -/
private theorem card_le_blockContraction {b m : ℕ} (hb : 0 < b)
    (hM : ¬ContainsPermutationMatrix σ M) (hm : ∀ p ∈ M, p.1 < b * m ∧ p.2 < b * m) :
    #M ≤ (k - 1) ^ 2 * #(blockContraction b M) + 2 * ((k - 1) * b.choose k * m) * b ^ 2 := by
  classical
  set N := blockContraction b M with hN
  have hlt : ∀ p ∈ N, p.1 < m ∧ p.2 < m := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact ⟨Nat.div_lt_of_lt_mul (hm x hx).1, Nat.div_lt_of_lt_mul (hm x hx).2⟩
  let W := N.filter fun p => k ≤ #((blockPart b M p).image Prod.snd)
  let T := N.filter fun p => k ≤ #((blockPart b M p).image Prod.fst)
  have hW : #W ≤ (k - 1) * b.choose k * m := card_wide hb hM W
    (fun p hp => (hlt p (mem_filter.1 hp).1).2) fun p hp => (mem_filter.1 hp).2
  have hT : #T ≤ (k - 1) * b.choose k * m := by
    rw [← card_image_of_injective T Prod.swap_injective]
    refine card_wide hb (fun h => hM h.of_swap) (T.image Prod.swap) ?_ ?_
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      exact (hlt q (mem_filter.1 hq).1).1
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      refine (mem_filter.1 hq).2.trans (card_le_card fun x hx => ?_)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      obtain ⟨h1, h2, h3⟩ := mem_blockPart.1 hy
      exact mem_image.2 ⟨y.swap, mem_blockPart.2 ⟨mem_image_of_mem _ h1, h3, h2⟩, rfl⟩
  have h1 : #M = ∑ p ∈ N, #(blockPart b M p) := card_eq_sum_card_image _ M
  have h2 : ∀ p ∈ N, #(blockPart b M p) ≤
      (k - 1) ^ 2 + ((if p ∈ W then b ^ 2 else 0) + if p ∈ T then b ^ 2 else 0) := by
    intro p hp
    have h3 : #(blockPart b M p) ≤ b ^ 2 := by
      have h4 : blockPart b M p ⊆
          Ico (p.1 * b) (p.1 * b + b) ×ˢ Ico (p.2 * b) (p.2 * b + b) := fun x hx =>
        mem_product.2 ⟨mem_Ico_of_div hb (mem_blockPart.1 hx).2.1,
          mem_Ico_of_div hb (mem_blockPart.1 hx).2.2⟩
      refine (card_le_card h4).trans_eq ?_
      rw [card_product, Nat.card_Ico, Nat.card_Ico, Nat.add_sub_cancel_left,
        Nat.add_sub_cancel_left, sq]
    by_cases hw : p ∈ W
    · rw [ite_eq_left hw]
      omega
    by_cases ht : p ∈ T
    · rw [ite_eq_left ht]
      omega
    have h5 : #((blockPart b M p).image Prod.snd) ≤ k - 1 := by
      by_contra h
      exact hw (mem_filter.2 ⟨hp, by omega⟩)
    have h6 : #((blockPart b M p).image Prod.fst) ≤ k - 1 := by
      by_contra h
      exact ht (mem_filter.2 ⟨hp, by omega⟩)
    refine le_trans ?_ (Nat.le_add_right _ _)
    calc #(blockPart b M p)
        ≤ #((blockPart b M p).image Prod.fst ×ˢ (blockPart b M p).image Prod.snd) :=
          card_le_card fun x hx => mem_product.2 ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
      _ ≤ (k - 1) ^ 2 := by
          rw [card_product, sq]
          exact Nat.mul_le_mul h6 h5
  have h3 : ∀ S ⊆ N, (∑ p ∈ N, if p ∈ S then b ^ 2 else 0) = #S * b ^ 2 := fun S hS => by
    rw [sum_ite_mem, inter_eq_right.2 hS, sum_const, smul_eq_mul]
  calc #M ≤ _ := h1.trans_le (sum_le_sum h2)
    _ = (k - 1) ^ 2 * #N + (#W + #T) * b ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, h3 W (filter_subset _ _), h3 T (filter_subset _ _),
        sum_const, smul_eq_mul]
      ring
    _ ≤ _ := by
      refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
      omega

/-- **The theorem of Marcus and Tardos** (the conjecture of Füredi and Hajnal). A matrix of zeros
and ones with `n` rows and `n` columns that does not contain the permutation matrix of a permutation
of `k` elements has at most `2 k ^ 4 C(k ^ 2, k) n` ones. -/
theorem card_le_of_not_containsPermutationMatrix (hM : ¬ContainsPermutationMatrix σ M) {n : ℕ}
    (hn : M ⊆ range n ×ˢ range n) : #M ≤ 2 * k ^ 4 * (k ^ 2).choose k * n := by
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa using hn
  rcases Nat.lt_or_ge k 2 with hk | hk
  · -- a permutation of at most one element is contained in every nonzero matrix
    have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 (by omega)
    rcases M.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · exact absurd ⟨fun _ => p.1, fun _ => p.2, Subsingleton.strictMono _,
        Subsingleton.strictMono _, fun _ => hp⟩ hM
  set b := k ^ 2 with hb
  have hb0 : 4 ≤ b := by nlinarith
  set m := n / b with hm
  have hbm : b * m ≤ n := Nat.mul_div_le n b
  have hbm' : n < b * m + b := by
    have := Nat.lt_div_mul_add (a := n) (b := b) (by omega)
    rwa [mul_comm] at this
  have hmn : m < n := Nat.div_lt_self hn0 (by omega)
  let M₁ := M.filter fun p => p.1 < b * m ∧ p.2 < b * m
  have hM₁ : ¬ContainsPermutationMatrix σ M₁ := fun h => hM (h.mono (filter_subset _ _))
  -- the ones outside the blocks
  have h1 : #(M.filter fun p => ¬(p.1 < b * m ∧ p.2 < b * m)) ≤ 2 * b * n := by
    have h2 : (M.filter fun p => ¬(p.1 < b * m ∧ p.2 < b * m)) ⊆
        Ico (b * m) n ×ˢ range n ∪ range n ×ˢ Ico (b * m) n := by
      intro p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      have h5 := mem_product.1 (hn h3)
      simp only [mem_range] at h5
      simp only [mem_union, mem_product, mem_Ico, mem_range]
      omega
    refine (card_le_card h2).trans ((card_union_le _ _).trans ?_)
    rw [card_product, card_product, Nat.card_Ico, card_range]
    have h3 : n - b * m ≤ b := by omega
    nlinarith
  have h2 := card_le_blockContraction (by omega : 0 < b) hM₁ (m := m) fun p hp =>
    (mem_filter.1 hp).2
  have h3 : #(blockContraction b M₁) ≤ 2 * k ^ 4 * b.choose k * m := by
    refine ih m hmn (fun h => hM₁ h.of_blockContraction) fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    have h4 := (mem_filter.1 hx).2
    exact mem_product.2 ⟨mem_range.2 (show x.1 / b < m from Nat.div_lt_of_lt_mul h4.1),
      mem_range.2 (show x.2 / b < m from Nat.div_lt_of_lt_mul h4.2)⟩
  have h4 : 1 ≤ b.choose k := Nat.choose_pos (by nlinarith)
  rw [← card_filter_add_card_filter_not (s := M) fun p => p.1 < b * m ∧ p.2 < b * m]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  set C := b.choose (j + 1)
  calc _ ≤ j ^ 2 * (2 * (j + 1) ^ 4 * C * m) + 2 * (j * C * m) * b ^ 2 + 2 * b * n :=
        Nat.add_le_add (h2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _)) h1
    _ = 2 * b * (j ^ 2 + j) * C * (b * m) + 2 * b * n := by rw [hb]; ring
    _ ≤ 2 * b * (j ^ 2 + j) * C * n + 2 * b * n * C :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hbm) (Nat.le_mul_of_pos_right _ h4)
    _ = 2 * b * (j ^ 2 + j + 1) * C * n := by ring
    _ ≤ 2 * b * b * C * n := by
        gcongr
        rw [hb]
        nlinarith
    _ = _ := by rw [hb]; ring

end TopComb
