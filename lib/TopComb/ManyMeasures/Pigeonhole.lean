module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith

/-!
# A pigeonhole principle for numbers in the unit interval

Finite combinatorics for the partition theorems of P. V. M. Blagojević, N. Palić, P. Soberón,
G. M. Ziegler, *Cutting a part from many measures*, arXiv:1710.05118.

* `le_card_filter_pos_of_lt_sum`: if real numbers `x j ≤ 1` have a sum greater than `r - 1`, then at
  least `r` of them are positive;
* `le_card_filter_le_of_le_sum`: **the quantitative form**: if `m` real numbers `x j ≤ 1` have a sum
  of at least `r - 1 + ε (m - r + 1)`, then at least `r` of them are at least `ε`;
* `exists_disjoint_subsets_card_eq`: disjoint subsets with prescribed numbers of elements;
* `sum_le_card_filter_of_disjoint`: numbers of elements in disjoint sets add up;
* `exists_fin_sum_eq_balanced`: a natural number `c` is the sum of `d` natural numbers that differ
  from `c / d` by less than `1`.
-/

@[expose] public section

open Finset

namespace TopComb.ManyMeasures

variable {α κ : Type*}

/-- If real numbers `x j ≤ 1` have a sum greater than `r - 1`, then at least `r` of them are
positive. -/
theorem le_card_filter_pos_of_lt_sum {s : Finset α} {x : α → ℝ} (hx : ∀ j ∈ s, x j ≤ 1) {r : ℕ}
    (h : (r : ℝ) - 1 < ∑ j ∈ s, x j) : r ≤ #{j ∈ s | 0 < x j} := by
  have h₁ : ∑ j ∈ s with 0 < x j, x j ≤ #{j ∈ s | 0 < x j} := by
    simpa using sum_le_card_nsmul _ x 1 fun j hj => hx j (mem_filter.1 hj).1
  have h₂ : ∑ j ∈ s with ¬ 0 < x j, x j ≤ 0 :=
    sum_nonpos fun j hj => not_lt.1 (mem_filter.1 hj).2
  rw [← sum_filter_add_sum_filter_not s (fun j => 0 < x j)] at h
  have h₃ : (r : ℝ) < #{j ∈ s | 0 < x j} + 1 := by linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h₃)

/-- **A quantitative pigeonhole principle** (the claim in the proof of Theorem 1.9 of
arXiv:1710.05118): if `m` real numbers `x j ≤ 1` have a sum of at least `r - 1 + ε (m - r + 1)`,
where `r ≤ m` and `ε ≤ 1`, then at least `r` of them are at least `ε`. -/
theorem le_card_filter_le_of_le_sum {s : Finset α} {x : α → ℝ} (hx : ∀ j ∈ s, x j ≤ 1) {r : ℕ}
    (hr : r ≤ #s) {ε : ℝ} (hε : ε ≤ 1) (h : (r : ℝ) - 1 + ε * (#s - r + 1) ≤ ∑ j ∈ s, x j) :
    r ≤ #{j ∈ s | ε ≤ x j} := by
  by_contra! hlt
  have h₁ : ∑ j ∈ s with ε ≤ x j, x j ≤ #{j ∈ s | ε ≤ x j} := by
    simpa using sum_le_card_nsmul _ x 1 fun j hj => hx j (mem_filter.1 hj).1
  have hc := card_filter_add_card_filter_not (s := s) (fun j => ε ≤ x j)
  have hne : ({j ∈ s | ¬ ε ≤ x j} : Finset α).Nonempty := card_pos.1 (by lia)
  have h₂ : ∑ j ∈ s with ¬ ε ≤ x j, x j < #{j ∈ s | ¬ ε ≤ x j} * ε := by
    simpa using sum_lt_sum_of_nonempty hne fun j hj => not_le.1 (mem_filter.1 hj).2
  rw [← sum_filter_add_sum_filter_not s (fun j => ε ≤ x j)] at h
  have hc' : (#{j ∈ s | ε ≤ x j} : ℝ) + #{j ∈ s | ¬ ε ≤ x j} = #s := by exact_mod_cast hc
  have hlt' : (#{j ∈ s | ε ≤ x j} : ℝ) + 1 ≤ r := by exact_mod_cast hlt
  nlinarith [mul_nonneg (sub_nonneg.2 hlt') (sub_nonneg.2 hε)]

/-- A finite set `t` has disjoint subsets with prescribed numbers `m k` of elements if the sum of
these numbers is at most the number of elements of `t`. -/
theorem exists_disjoint_subsets_card_eq [Fintype κ] {t : Finset α} {m : κ → ℕ}
    (h : ∑ k, m k ≤ #t) :
    ∃ I : κ → Finset α, (∀ k, I k ⊆ t) ∧ Pairwise (fun k l => Disjoint (I k) (I l)) ∧
      ∀ k, #(I k) = m k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Σ k, Fin (m k)) (β := t)
    (by simpa using h)
  refine ⟨fun k => univ.map ⟨fun x => (e ⟨k, x⟩ : α), fun x y hxy => ?_⟩, fun k => ?_,
    fun k l hkl => ?_, fun k => by simp⟩
  · simpa using e.injective (Subtype.ext hxy)
  · intro a ha
    obtain ⟨x, -, rfl⟩ := mem_map.1 ha
    exact (e _).2
  · refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨x, -, rfl⟩ := mem_map.1 ha
    obtain ⟨y, -, hy⟩ := mem_map.1 hb
    exact hkl (congrArg Sigma.fst (e.injective (Subtype.ext hy))).symm

/-- If the disjoint sets `I k` contain at least `r k` elements with the property `p`, then there
are at least `∑ k, r k` elements with this property. -/
theorem sum_le_card_filter_of_disjoint [Fintype α] [Fintype κ] {I : κ → Finset α}
    (hI : Pairwise fun k l => Disjoint (I k) (I l)) {p : α → Prop} [DecidablePred p] {r : κ → ℕ}
    (h : ∀ k, r k ≤ #{j ∈ I k | p j}) : ∑ k, r k ≤ #{j | p j} := by
  classical
  calc ∑ k, r k ≤ ∑ k, #{j ∈ I k | p j} := sum_le_sum fun k _ => h k
    _ = #(univ.biUnion fun k => {j ∈ I k | p j}) := (card_biUnion fun k _ l _ hkl =>
        (hI hkl).mono (filter_subset _ _) (filter_subset _ _)).symm
    _ ≤ #{j | p j} := card_le_card fun j hj => by
        obtain ⟨k, -, hk⟩ := mem_biUnion.1 hj
        exact mem_filter.2 ⟨mem_univ j, (mem_filter.1 hk).2⟩

/-- A natural number `c` is the sum of `d ≥ 1` natural numbers `r k`, each equal to `⌊c / d⌋` or
`⌈c / d⌉`. The upper bound `r k ≤ ⌈c / d⌉` is stated as `r k * d < c + d`. -/
theorem exists_fin_sum_eq_balanced {d : ℕ} (hd : 1 ≤ d) (c : ℕ) :
    ∃ r : Fin d → ℕ, ∑ k, r k = c ∧ ∀ k, c / d ≤ r k ∧ r k * d < c + d := by
  have hmod : c % d < d := Nat.mod_lt _ hd
  have hdm : d * (c / d) + c % d = c := Nat.div_add_mod c d
  refine ⟨fun k => c / d + if (k : ℕ) < c % d then 1 else 0, ?_,
    fun k => ⟨Nat.le_add_right _ _, ?_⟩⟩
  · rw [sum_add_distrib, ← card_filter, Fin.card_filter_val_lt]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    lia
  · dsimp only
    split_ifs with hk
    · nlinarith
    · rw [add_zero, mul_comm]
      lia

end TopComb.ManyMeasures
