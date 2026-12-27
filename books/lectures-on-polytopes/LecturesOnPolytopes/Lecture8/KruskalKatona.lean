module

public import Mathlib.Algebra.BigOperators.Fin
public import TopComb.AlgebraicShifting.KruskalKatona

/-!
# Lecture 8: the reverse lexicographic order and shadows

G. M. Ziegler, *Lectures on Polytopes*, Section 8.5, pp. 261–263.

The reverse lexicographic order on finite sets of natural numbers is the colexicographic order
`Finset.Colex`. The set `colexSegment k m` consists of the first `m` sets with `k` elements in this
order, and `∂ 𝒜` is the shadow of a family `𝒜`: the sets that arise from the elements of `𝒜` by
deletion of one element. In the binomial expansion of `n` the numbers `a 0 < a 1 < ⋯ < a (k - 1)`
are counted from `0`, so that `a i` belongs to the binomial coefficient `binom (a i) (i + 1)`.
-/

public section

open Finset TopComb.AlgebraicShifting
open scoped FinsetFamily

namespace LecturesOnPolytopes

/-- **The reverse lexicographic order** (p. 261). For finite sets `G` and `H` of natural numbers one
has `G < H` in this order if and only if the largest element of the symmetric difference exists and
belongs to `H`. -/
theorem page_261_order (G H : Finset ℕ) :
    toColex G < toColex H ↔ ∃ a ∈ H, a ∉ G ∧ ∀ b ∈ G, b ∉ H → b < a :=
  Colex.toColex_lt_toColex_iff_exists_forall_lt

/-- **The enumeration of the `k`-sets** (p. 261). For `k ≥ 1` the first `m` sets with `k` elements
in the reverse lexicographic order form a set of `m` elements, which contains with a set all smaller
sets with `k` elements. -/
theorem page_261_segment {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (colexSegment k m).card = m ∧ (∀ G ∈ colexSegment k m, G.card = k) ∧
      ∀ G ∈ colexSegment k m, ∀ H : Finset ℕ, H.card = k → toColex H < toColex G →
        H ∈ colexSegment k m :=
  have h := isInitSeg_colexSegment k m
  ⟨card_colexSegment fun h => by omega, fun _ hG => h.1 hG, fun _ hG _ hH hlt => h.2 hG ⟨hlt, hH⟩⟩

private theorem val_le_apply {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) (i : Fin k) :
    (i : ℕ) ≤ a i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact (ih (by omega)).trans_lt (ha (Fin.mk_lt_mk.2 (Nat.lt_succ_self i)))

/-- A sum of binomial coefficients as in the binomial expansion is smaller than the next one. -/
private theorem sum_choose_lt {k t : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) (ht : ∀ i, a i < t)
    (hk : k ≤ t) : ∑ i, (a i).choose (i + 1) < t.choose k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h1 := ih (t := a (Fin.last k)) (a := a ∘ Fin.castSucc)
      (ha.comp Fin.strictMono_castSucc) (fun i => ha i.castSucc_lt_last) ?_
    · rw [Fin.sum_univ_castSucc]
      have h2 : (a (Fin.last k) + 1).choose (k + 1) ≤ t.choose (k + 1) :=
        Nat.choose_le_choose _ (ht _)
      rw [Nat.choose_succ_succ'] at h2
      simp only [Function.comp_apply] at h1
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
    · exact val_le_apply ha (Fin.last k)

/-- The largest `t` with `binom t (r + 1) ≤ m`. -/
private theorem cascadeTop_eq_of_le_of_lt {r m t : ℕ} (h1 : t.choose (r + 1) ≤ m)
    (h2 : m < (t + 1).choose (r + 1)) : cascadeTop r m = t := by
  have h3 := choose_cascadeTop_le r m
  have h4 := lt_choose_cascadeTop_add_one r m
  rcases lt_trichotomy (cascadeTop r m) t with h | h | h
  · have := Nat.choose_le_choose (r + 1) (show cascadeTop r m + 1 ≤ t from h)
    omega
  · exact h
  · have := Nat.choose_le_choose (r + 1) (show t + 1 ≤ cascadeTop r m from h)
    omega

private theorem cascadeTop_choose {r t : ℕ} (h : r ≤ t) : cascadeTop r (t.choose (r + 1)) = t := by
  refine cascadeTop_eq_of_le_of_lt le_rfl ?_
  have := Nat.choose_pos h
  rw [Nat.choose_succ_succ']
  omega

private theorem lowerShadowBound_choose {r t : ℕ} (h : r < t) :
    lowerShadowBound (r + 1) (t.choose (r + 1)) = t.choose r := by
  rw [lowerShadowBound_succ (Nat.choose_pos h).ne', cascadeTop_choose h.le, Nat.sub_self,
    lowerShadowBound_zero_right, add_zero]

/-- The recursion for the numbers `∂_k`. -/
private theorem lowerShadowBound_add {r t x : ℕ} (ht : r ≤ t) (hx : 1 ≤ x) (hx' : x ≤ t.choose r) :
    lowerShadowBound (r + 1) (t.choose (r + 1) + x) = t.choose r + lowerShadowBound r x := by
  rcases hx'.lt_or_eq with h | rfl
  · rw [lowerShadowBound_succ (by omega), cascadeTop_eq_of_le_of_lt (t := t) (by omega)
      (by rw [Nat.choose_succ_succ']; omega), Nat.add_sub_cancel_left]
  · have h : t.choose (r + 1) + t.choose r = (t + 1).choose (r + 1) := by
      rw [Nat.choose_succ_succ', add_comm]
    rw [h, lowerShadowBound_choose (by omega)]
    cases r with
    | zero => simp [lowerShadowBound]
    | succ s => rw [lowerShadowBound_choose ht, Nat.choose_succ_succ', add_comm]

private theorem lowerShadowBound_sum_choose {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) :
    lowerShadowBound k (∑ i, (a i).choose (i + 1) + 1) = ∑ i, (a i).choose i := by
  induction k with
  | zero => simp [lowerShadowBound]
  | succ k ih =>
    have ha' : StrictMono fun i : Fin k => a i.castSucc := ha.comp Fin.strictMono_castSucc
    have h1 := sum_choose_lt ha' (fun i => ha i.castSucc_lt_last) (val_le_apply ha (Fin.last k))
    have h2 := ih ha'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
    have h3 := lowerShadowBound_add (r := k) (val_le_apply ha (Fin.last k))
      (Nat.le_add_left 1 _) (Nat.succ_le_of_lt h1)
    rw [add_comm _ ((a (Fin.last k)).choose (k + 1)), add_assoc, h3, h2, add_comm]

private theorem exists_expansion (k : ℕ) (n : ℕ) (h : k = 0 → n = 0) :
    ∃ a : Fin k → ℕ, StrictMono a ∧ ∑ i, (a i).choose (i + 1) = n := by
  induction k generalizing n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp [h rfl]⟩
  | succ k ih =>
    have h1 := sub_choose_cascadeTop_lt k n
    have h2 := choose_cascadeTop_le k n
    obtain ⟨a, ha, hsum⟩ := ih (n - (cascadeTop k n).choose (k + 1)) (by rintro rfl; simpa using h1)
    have h3 : ∀ i, a i < cascadeTop k n := by
      intro i
      cases k with
      | zero => exact i.elim0
      | succ k =>
        refine (ha.monotone (Fin.le_last i)).trans_lt (not_le.1 fun h4 => ?_)
        have h5 := Nat.choose_le_choose (k + 1) h4
        have h6 : (a (Fin.last k)).choose (k + 1) ≤ ∑ i, (a i).choose (i + 1) :=
          single_le_sum (f := fun i : Fin (k + 1) => (a i).choose (i + 1))
            (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last k))
        omega
    refine ⟨Fin.snoc (α := fun _ => ℕ) a (cascadeTop k n), fun i j hij => ?_, ?_⟩
    · induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i => simpa using h3 i
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.2 (Fin.le_last _))
        | cast i => simpa using ha (Fin.castSucc_lt_castSucc_iff.1 hij)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      omega

private theorem expansion_unique {k : ℕ} {a b : Fin k → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (h : ∑ i, (a i).choose (i + 1) = ∑ i, (b i).choose (i + 1)) : a = b := by
  induction k with
  | zero => exact funext fun i => i.elim0
  | succ k ih =>
    have ha' : StrictMono fun i : Fin k => a i.castSucc := ha.comp Fin.strictMono_castSucc
    have hb' : StrictMono fun i : Fin k => b i.castSucc := hb.comp Fin.strictMono_castSucc
    have h1 := sum_choose_lt ha' (fun i => ha i.castSucc_lt_last) (val_le_apply ha (Fin.last k))
    have h2 := sum_choose_lt hb' (fun i => hb i.castSucc_lt_last) (val_le_apply hb (Fin.last k))
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    simp only [Fin.val_castSucc, Fin.val_last] at h h1 h2
    have hlast : a (Fin.last k) = b (Fin.last k) := by
      rw [← cascadeTop_eq_of_le_of_lt (r := k) (t := a (Fin.last k)) (Nat.le_add_left _ _)
        (by rw [Nat.choose_succ_succ']; exact Nat.add_lt_add_right h1 _), h]
      exact cascadeTop_eq_of_le_of_lt (Nat.le_add_left _ _)
        (by rw [Nat.choose_succ_succ']; exact Nat.add_lt_add_right h2 _)
    have hrest := congrFun (ih ha' hb' (by rw [hlast] at h; exact Nat.add_right_cancel h))
    funext i
    induction i using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hrest i

/-- **The binomial expansion** (p. 262). For `k ≥ 1` every natural number `n` has a unique
representation `n = binom (a_k) k + ⋯ + binom (a_1) 1` with `a_k > ⋯ > a_1 ≥ 0`. -/
theorem page_262_expansion {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃! a : Fin k → ℕ, StrictMono a ∧ ∑ i, (a i).choose (i + 1) = n :=
  have ⟨a, ha, hsum⟩ := exists_expansion k n (by omega)
  ⟨a, ⟨ha, hsum⟩, fun _ ⟨hb, h⟩ => expansion_unique hb ha (h.trans hsum.symm)⟩

/-- **The number of the shadows** (p. 262). Let `n = binom (a_k) k + ⋯ + binom (a_1) 1` be the
binomial expansion of `n`. The number of the `(k - 1)`-sets that are contained in one of the first
`n + 1` sets with `k` elements is `∂_k(n + 1) = binom (a_k) (k - 1) + ⋯ + binom (a_1) 0`, and these
sets are an initial segment of the reverse lexicographic order. The number `∂_k(n + 1)` is
`lowerShadowBound k (n + 1)` in the library. -/
theorem page_262_shadow {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℕ} (ha : StrictMono a) :
    (∂ (colexSegment k (∑ i, (a i).choose (i + 1) + 1))).card = ∑ i, (a i).choose i ∧
      ∂ (colexSegment k (∑ i, (a i).choose (i + 1) + 1)) =
        colexSegment (k - 1) (∑ i, (a i).choose i) ∧
      lowerShadowBound k (∑ i, (a i).choose (i + 1) + 1) = ∑ i, (a i).choose i := by
  have h1 := (card_shadow_colexSegment k _).trans (lowerShadowBound_sum_choose ha)
  refine ⟨h1, ?_, lowerShadowBound_sum_choose ha⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h2 : (colexSegment r (∑ i, (a i).choose i)).card = ∑ i, (a i).choose i := by
    refine card_colexSegment ?_
    rintro rfl
    simp
  have h3 := isInitSeg_shadow_colexSegment r (∑ i, (a i).choose (i + 1) + 1)
  have h4 := isInitSeg_colexSegment r (∑ i, (a i).choose i)
  exact (h3.subset_of_card_le h4 (h1.trans h2.symm).le).antisymm
    (h4.subset_of_card_le h3 (h2.trans h1.symm).le)

end LecturesOnPolytopes
