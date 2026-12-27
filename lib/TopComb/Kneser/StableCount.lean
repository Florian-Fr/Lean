module

public import TopComb.Kneser.Stable
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# The number of stable sets

The `s`-stable `k`-subsets of the cycle `ℤ/n` are counted: for `n ≥ s k` their number is
`(n / k) * C(n - (s - 1) k - 1, k - 1)`.

* `StableKneser.stableSets s n k`: the `s`-stable `k`-subsets of `Fin n` as a finite set.
* `StableKneser.isStable_iff`: stability in terms of the order of `Fin n`.
* `StableKneser.card_pathSets`: an interval with `M` integers has `C(M - (s - 1) r, r + 1)` subsets
  with `r + 1` elements that differ pairwise by at least `s`.
* `StableKneser.mul_card_stableSets`: the number of `s`-stable `k`-sets, without division.
* `StableKneser.mul_card_stableSets_three`: Proposition 4.3 of arXiv:2607.12912, the case `s = 3`.

A stable set contains at most one of the first `s - 1` elements of the cycle. If it contains one of
them, the other elements are a set with gaps at least `s` in an interval of length `n - 2 s + 1`; if
it contains none, it is an arbitrary set with gaps at least `s` in an interval of length
`n - s + 1`.
-/

@[expose] public section

open Finset

namespace TopComb.StableKneser

instance decidableIsStable (n s : ℕ) (σ : Finset (Fin n)) : Decidable (IsStable s σ) :=
  inferInstanceAs (Decidable (∀ i ∈ σ, ∀ j ∈ σ, i ≠ j → s ≤ (j.val + n - i.val) % n))

/-- The `s`-stable `k`-element subsets of `Fin n`. -/
def stableSets (s n k : ℕ) : Finset (Finset (Fin n)) :=
  (powersetCard k univ).filter fun σ => IsStable s σ

@[simp] theorem mem_stableSets {s n k : ℕ} {σ : Finset (Fin n)} :
    σ ∈ stableSets s n k ↔ σ.card = k ∧ IsStable s σ := by
  simp [stableSets]

theorem coe_stableSets (s n k : ℕ) :
    (stableSets s n k : Set (Finset (Fin n))) = {σ | σ ∈ kSets n k ∧ IsStable s σ} := by
  ext σ
  simp

/-- A set is `s`-stable if and only if for any two elements `i < j` both arcs between them have
length at least `s`. -/
theorem isStable_iff {s n : ℕ} {σ : Finset (Fin n)} : IsStable s σ ↔
    ∀ i ∈ σ, ∀ j ∈ σ, i < j → i.val + s ≤ j.val ∧ j.val + s ≤ n + i.val := by
  have h1 {i j : Fin n} (h : i < j) : (j.val + n - i.val) % n = j.val - i.val := by
    have := Fin.lt_def.1 h
    rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have h2 {i j : Fin n} (h : i < j) : (i.val + n - j.val) % n = i.val + n - j.val := by
    have := Fin.lt_def.1 h
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h i hi j hj hij
    have h3 := h i hi j hj hij.ne
    have h4 := h j hj i hi hij.ne'
    rw [h1 hij] at h3
    rw [h2 hij] at h4
    have := Fin.lt_def.1 hij
    omega
  · intro h i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := h i hi j hj hlt
      rw [h1 hlt]
      omega
    · have := h j hj i hi hlt
      rw [h2 hlt]
      omega

/-! ### Sets with large gaps in an interval -/

/-- The `r`-element subsets of the interval `[a, a + M)` whose elements differ pairwise by at least
`s`. -/
def pathSets (s a M r : ℕ) : Finset (Finset ℕ) :=
  (powersetCard r (Ico a (a + M))).filter fun B => ∀ i ∈ B, ∀ j ∈ B, i < j → i + s ≤ j

theorem mem_pathSets {s a M r : ℕ} {B : Finset ℕ} : B ∈ pathSets s a M r ↔
    ((∀ i ∈ B, a ≤ i ∧ i < a + M) ∧ B.card = r) ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → i + s ≤ j := by
  simp [pathSets, mem_powersetCard, subset_iff]

theorem card_pathSets_zero (s a M : ℕ) : (pathSets s a M 0).card = 1 := by
  simp [pathSets, filter_singleton]

/-- The sets with `r + 1` elements in an interval either miss its last point or arise from a set
with `r` elements in a shorter interval. -/
theorem card_pathSets_succ (t a M r : ℕ) : (pathSets (t + 1) a (M + 1) (r + 1)).card =
    (pathSets (t + 1) a M (r + 1)).card + (pathSets (t + 1) a (M - t) r).card := by
  rw [← card_filter_add_card_filter_not (s := pathSets (t + 1) a (M + 1) (r + 1))
    (fun B => a + M ∉ B)]
  congr 1
  · congr 1
    ext B
    simp only [mem_filter, mem_pathSets]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨fun i hi => ⟨(h1 i hi).1, ?_⟩, h2⟩, h3⟩
      have h5 := (h1 i hi).2
      have h6 : i ≠ a + M := fun h => h4 (h ▸ hi)
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨fun i hi => ⟨(h1 i hi).1, by have := (h1 i hi).2; omega⟩, h2⟩, h3⟩,
        fun h => lt_irrefl _ (h1 _ h).2⟩
  · refine card_nbij' (fun B => B.erase (a + M)) (fun B => insert (a + M) B) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [mem_coe, mem_filter, mem_pathSets, not_not] at hB ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hB
      refine ⟨⟨fun i hi => ?_, by rw [card_erase_of_mem h4, h2]; rfl⟩, fun i hi j hj =>
        h3 i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)⟩
      obtain ⟨h5, h6⟩ := mem_erase.1 hi
      have h7 := h1 i h6
      have h8 := h3 i h6 _ h4 (by omega)
      omega
    · intro B hB
      simp only [mem_coe, mem_filter, mem_pathSets, not_not] at hB ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hB
      have h4 : a + M ∉ B := fun h => by have := h1 _ h; omega
      refine ⟨⟨⟨fun i hi => ?_, by rw [card_insert_of_notMem h4, h2]⟩, fun i hi j hj hij => ?_⟩,
        mem_insert_self _ _⟩
      · rcases mem_insert.1 hi with rfl | hi
        · omega
        · have := h1 i hi
          omega
      · rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
        · omega
        · have := h1 j hj
          omega
        · have := h1 i hi
          omega
        · exact h3 i hi j hj hij
    · intro B hB
      exact insert_erase (not_not.1 (mem_filter.1 hB).2)
    · intro B hB
      refine erase_insert fun h => ?_
      have := (mem_pathSets.1 hB).1.1 _ h
      omega

/-- **Sets with large gaps in an interval**: an interval with `M` integers has
`C(M - (s - 1) r, r + 1)` subsets with `r + 1` elements that differ pairwise by at least `s`. Here
`s = t + 1`. -/
theorem card_pathSets (t a M r : ℕ) :
    (pathSets (t + 1) a M (r + 1)).card = (M - t * r).choose (r + 1) := by
  induction M using Nat.strong_induction_on generalizing r with
  | _ M ih =>
    rcases M with _ | M
    · rw [Nat.zero_sub, Nat.choose_zero_succ, card_eq_zero, pathSets]
      simp
    rw [card_pathSets_succ, ih M (Nat.lt_succ_self M)]
    rcases r with _ | r
    · rw [card_pathSets_zero]
      simp
    rw [ih (M - t) (by omega), Nat.sub_sub, show t + t * r = t * (r + 1) by ring]
    rcases le_or_gt (t * (r + 1)) M with h | h
    · rw [Nat.succ_sub h, Nat.choose_succ_succ' _ (r + 1), add_comm]
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h]
      simp

/-! ### Stable sets on the cycle -/

/-- The stable `k`-sets as sets of natural numbers below `n`. -/
private def cycleSets (s n k : ℕ) : Finset (Finset ℕ) :=
  (powersetCard k (range n)).filter fun B =>
    ∀ i ∈ B, ∀ j ∈ B, i < j → i + s ≤ j ∧ j + s ≤ n + i

private theorem mem_cycleSets {s n k : ℕ} {B : Finset ℕ} : B ∈ cycleSets s n k ↔
    ((∀ i ∈ B, i < n) ∧ B.card = k) ∧
      ∀ i ∈ B, ∀ j ∈ B, i < j → i + s ≤ j ∧ j + s ≤ n + i := by
  simp [cycleSets, mem_powersetCard, subset_iff]

private theorem card_stableSets_eq (s n k : ℕ) :
    (stableSets s n k).card = (cycleSets s n k).card := by
  refine card_bij (fun σ _ => σ.map Fin.valEmbedding) (fun σ hσ => ?_)
    (fun σ _ τ _ h => map_injective _ h) fun B hB => ?_
  · obtain ⟨h1, h2⟩ := mem_stableSets.1 hσ
    rw [isStable_iff] at h2
    refine mem_cycleSets.2 ⟨⟨fun i hi => ?_, by rw [card_map, h1]⟩, fun i hi j hj hij => ?_⟩
    · obtain ⟨x, -, rfl⟩ := mem_map.1 hi
      exact x.isLt
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hi
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hj
      exact h2 x hx y hy hij
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cycleSets.1 hB
    have h4 : (univ.filter fun x : Fin n => x.val ∈ B).map Fin.valEmbedding = B := by
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
      exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hi => ⟨⟨i, h1 i hi⟩, hi, rfl⟩⟩
    refine ⟨univ.filter fun x : Fin n => x.val ∈ B, mem_stableSets.2 ⟨?_, ?_⟩, h4⟩
    · rw [← card_map Fin.valEmbedding, h4, h2]
    · exact isStable_iff.2 fun i hi j hj hij => h3 i (mem_filter.1 hi).2 j (mem_filter.1 hj).2 hij

/-- The stable sets that contain a given one of the first `s - 1` elements. -/
private theorem card_cycleSets_mem {t n r i : ℕ} (hi : i < t) (hn : t + 1 ≤ n) :
    ((cycleSets (t + 1) n (r + 1)).filter fun B => i ∈ B).card =
      (pathSets (t + 1) (i + (t + 1)) (n + 1 - 2 * (t + 1)) r).card := by
  refine card_nbij' (fun B => B.erase i) (fun B => insert i B) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, mem_filter, mem_cycleSets, mem_pathSets] at hB ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hB
    refine ⟨⟨fun j hj => ?_, by rw [card_erase_of_mem h4, h2]; rfl⟩, fun j hj l hl hjl =>
      (h3 j (mem_of_mem_erase hj) l (mem_of_mem_erase hl) hjl).1⟩
    obtain ⟨h5, h6⟩ := mem_erase.1 hj
    rcases lt_or_gt_of_ne h5 with h7 | h7
    · have := h3 j h6 i h4 h7
      omega
    · have := h3 i h4 j h6 h7
      omega
  · intro B hB
    simp only [mem_coe, mem_filter, mem_cycleSets, mem_pathSets] at hB ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hB
    have h4 : i ∉ B := fun h => by have := h1 _ h; omega
    refine ⟨⟨⟨fun j hj => ?_, by rw [card_insert_of_notMem h4, h2]⟩, fun j hj l hl hjl => ?_⟩,
      mem_insert_self _ _⟩
    · rcases mem_insert.1 hj with rfl | hj
      · omega
      · have := h1 j hj
        omega
    · rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hl with rfl | hl'
      · omega
      · have := h1 l hl'
        omega
      · have := h1 j hj'
        omega
      · have := h1 j hj'
        have := h1 l hl'
        have := h3 j hj' l hl' hjl
        omega
  · intro B hB
    exact insert_erase (mem_filter.1 hB).2
  · intro B hB
    refine erase_insert fun h => ?_
    have := (mem_pathSets.1 hB).1.1 _ h
    omega

/-- The stable sets without any of the first `s - 1` elements. -/
private theorem card_cycleSets_disjoint {t n r : ℕ} (hn : t + 1 ≤ n) :
    ((cycleSets (t + 1) n (r + 1)).filter fun B => (B ∩ range t).card = 0).card =
      (pathSets (t + 1) t (n - t) (r + 1)).card := by
  congr 1
  ext B
  simp only [mem_filter, mem_cycleSets, mem_pathSets, card_eq_zero]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨fun i hi => ⟨?_, by have := h1 i hi; omega⟩, h2⟩, fun i hi j hj hij =>
      (h3 i hi j hj hij).1⟩
    by_contra! h
    have h5 : i ∈ B ∩ range t := mem_inter.2 ⟨hi, mem_range.2 h⟩
    rw [h4] at h5
    exact notMem_empty i h5
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨⟨fun i hi => by have := h1 i hi; omega, h2⟩, fun i hi j hj hij =>
      ⟨h3 i hi j hj hij, by have := h1 i hi; have := h1 j hj; omega⟩⟩, ?_⟩
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨h5, h6⟩ := mem_inter.1 hi
    have := h1 i h5
    have := mem_range.1 h6
    omega

/-- **The number of stable sets**: for `s ≥ 1`, `k ≥ 1` and `n ≥ s k` there are
`(n / k) * C(n - (s - 1) k - 1, k - 1)` sets in `[n]` that have `k` elements and are `s`-stable. -/
theorem mul_card_stableSets {s n k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : s * k ≤ n) :
    k * (stableSets s n k).card = n * (n - (s - 1) * k - 1).choose (k - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hn1 : t * (r + 1) + r + 1 ≤ n := by
    rw [add_mul, one_mul] at hn
    omega
  have hn2 : t + 1 ≤ n := by
    have : t * 1 ≤ t * (r + 1) := Nat.mul_le_mul_left t (by omega)
    omega
  have hcard : (cycleSets (t + 1) n (r + 1)).card =
      ∑ i ∈ range t, ((cycleSets (t + 1) n (r + 1)).filter fun B => i ∈ B).card +
        ((cycleSets (t + 1) n (r + 1)).filter fun B => (B ∩ range t).card = 0).card := by
    have h1 : ∑ i ∈ range t, ((cycleSets (t + 1) n (r + 1)).filter fun B => i ∈ B).card =
        ∑ B ∈ cycleSets (t + 1) n (r + 1), (B ∩ range t).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun B _ => ?_
      rw [← card_filter, inter_comm, ← filter_mem_eq_inter]
    rw [h1, card_filter, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun B hB => ?_
    have h2 : (B ∩ range t).card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => ?_
      obtain ⟨h3, h4⟩ := mem_inter.1 hi
      obtain ⟨h5, h6⟩ := mem_inter.1 hj
      have h7 := (mem_cycleSets.1 hB).2
      rw [mem_range] at h4 h6
      by_contra hij
      rcases lt_or_gt_of_ne hij with h | h
      · have := h7 i h3 j h5 h
        omega
      · have := h7 j h5 i h3 h
        omega
    split_ifs <;> omega
  have hpath : (pathSets (t + 1) t (n - t) (r + 1)).card = (n - t * (r + 1)).choose (r + 1) := by
    rw [card_pathSets, Nat.sub_sub, show t + t * r = t * (r + 1) by ring]
  have hmem : ∀ i ∈ range t, ((cycleSets (t + 1) n (r + 1)).filter fun B => i ∈ B).card =
      (n - t * (r + 1) - 1).choose r := by
    intro i hi
    rw [card_cycleSets_mem (mem_range.1 hi) hn2]
    rcases r with _ | r
    · rw [card_pathSets_zero, Nat.choose_zero_right]
    · rw [card_pathSets]
      congr 1
      have h1 : t * (r + 1 + 1) = t * r + t + t := by ring
      omega
  obtain ⟨N, hN⟩ : ∃ N, n - t * (r + 1) = N + 1 := ⟨n - t * (r + 1) - 1, by omega⟩
  rw [card_stableSets_eq, hcard, card_cycleSets_disjoint hn2, hpath, sum_congr rfl hmem, sum_const,
    card_range, smul_eq_mul, Nat.add_sub_cancel, Nat.add_sub_cancel, hN, Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq N r
  have h2 : n = N + 1 + t * (r + 1) := by omega
  rw [mul_add, mul_comm (r + 1) ((N + 1).choose (r + 1)), ← h1, h2]
  ring

/-- **The number of `3`-stable sets** (Proposition 4.3 of arXiv:2607.12912; J. Talbot, and
M. Estrugo and A. Pastine): for `k ≥ 1` and `n ≥ 3k` there are `(n / k) * C(n - 2k - 1, k - 1)`
subsets of `[n]` with `k` elements that are `3`-stable. -/
theorem mul_card_stableSets_three {n k : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n) :
    k * (stableSets 3 n k).card = n * (n - 2 * k - 1).choose (k - 1) :=
  mul_card_stableSets (by decide) hk hn

end TopComb.StableKneser
