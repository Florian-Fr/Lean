module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Families of finite sets with an exchange property

A family `𝓕` of subsets of a finite set is atomic if it contains the empty set and all sets with one
element. This file proves lower bounds for the number and for the size of the members of atomic
families with exchange properties for pairs of disjoint members. Such families were used by
K. Adiprasito, S. Avvakumov and R. Karasev for triangulations of projective spaces with few
vertices. The results are due to P. Frankl, J. Pach and D. Pálvölgyi (arXiv:2103.14358).

* `TopComb.exists_mem_card_eq_of_weakExchange`: if the ground set has more than `k (k - 1) / 2`
  elements, then there is a member with `k` elements.
* `TopComb.exists_mem_card_eq_round_sqrt`: there is a member with `⌊√(2n)⌉` elements.
* `TopComb.exp_le_card_of_weakExchange`: there are at least `exp ((2√2 / e) √n - 2)` members.
* `TopComb.pow_le_card_mul_pow_of_strongExchange` and
  `TopComb.eventually_rpow_le_card_of_strongExchange`: with the stronger exchange property there are
  at least `n ^ ((1/√2 - ε) √n)` members.
-/

@[expose] public section

open Finset Filter

namespace TopComb

variable {α : Type*} [DecidableEq α] {𝓕 : Finset (Finset α)}

/-- An atomic family of sets contains the empty set and all sets with one element. -/
structure IsAtomicFamily (𝓕 : Finset (Finset α)) : Prop where
  empty_mem : ∅ ∈ 𝓕
  singleton_mem : ∀ a, {a} ∈ 𝓕

/-- For two disjoint nonempty members of the same size there is a member with one more element that
is contained in their union. -/
def HasWeakExchange (𝓕 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A.Nonempty → Disjoint A B → #A = #B → ∃ C ∈ 𝓕, C ⊆ A ∪ B ∧ #C = #A + 1

/-- For two disjoint nonempty members, an element of one of them can be added to the other one. -/
def HasExchange (𝓕 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A.Nonempty → B.Nonempty → Disjoint A B →
    (∃ a ∈ A, insert a B ∈ 𝓕) ∨ ∃ b ∈ B, insert b A ∈ 𝓕

/-- The exchange property of Adiprasito, Avvakumov and Karasev: for two disjoint nonempty members,
an element can be moved from one of them to the other one, where it is added, and replaced by an
element of the other one. -/
def HasSwapExchange (𝓕 : Finset (Finset α)) : Prop :=
  ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A.Nonempty → B.Nonempty → Disjoint A B →
    ∃ a ∈ A, ∃ b ∈ B, (insert a B ∈ 𝓕 ∧ insert b (A.erase a) ∈ 𝓕) ∨
      (insert b A ∈ 𝓕 ∧ insert a (B.erase b) ∈ 𝓕)

/-- The exchange property such that, moreover, an element of the larger one of two disjoint members
of different sizes can be added to the smaller one. -/
def HasStrongExchange (𝓕 : Finset (Finset α)) : Prop :=
  HasExchange 𝓕 ∧ ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, Disjoint A B → #A < #B → ∃ b ∈ B, insert b A ∈ 𝓕

theorem HasSwapExchange.hasExchange (h : HasSwapExchange 𝓕) : HasExchange 𝓕 :=
  fun A hA B hB hA' hB' hAB => by
    obtain ⟨a, ha, b, hb, h | h⟩ := h A hA B hB hA' hB' hAB
    · exact Or.inl ⟨a, ha, h.1⟩
    · exact Or.inr ⟨b, hb, h.1⟩

theorem HasExchange.hasWeakExchange (h : HasExchange 𝓕) : HasWeakExchange 𝓕 :=
  fun A hA B hB hA' hAB hc => by
    have hB' : B.Nonempty := card_pos.mp (hc ▸ card_pos.mpr hA')
    rcases h A hA B hB hA' hB' hAB with ⟨a, ha, h⟩ | ⟨b, hb, h⟩
    · exact ⟨_, h, insert_subset (mem_union_left _ ha) subset_union_right,
        by rw [card_insert_of_notMem (disjoint_left.mp hAB ha), hc]⟩
    · exact ⟨_, h, insert_subset (mem_union_right _ hb) subset_union_left,
        card_insert_of_notMem (disjoint_right.mp hAB hb)⟩

/-- **Members of a given size**, Lemma 2.1 of P. Frankl, J. Pach and D. Pálvölgyi, *Exchange
properties of finite set-systems* (2021), arXiv:2103.14358, for a subset `S` of the ground set: if
`S` has more than `k (k - 1) / 2` elements, `k ≥ 1`, then there is a member with `k` elements that
is contained in `S`. -/
theorem exists_mem_card_eq_of_weakExchange (h𝓕 : IsAtomicFamily 𝓕) (h : HasWeakExchange 𝓕) {k : ℕ}
    (hk : 1 ≤ k) {S : Finset α} (hS : k.choose 2 < #S) : ∃ F ∈ 𝓕, F ⊆ S ∧ #F = k := by
  induction k, hk using Nat.le_induction generalizing S with
  | base =>
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hS)
    exact ⟨{a}, h𝓕.singleton_mem a, singleton_subset_iff.mpr ha, card_singleton a⟩
  | succ k hk ih =>
    have h1 : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    obtain ⟨A, hA, hAS, hAc⟩ := ih (S := S) (by omega)
    obtain ⟨B, hB, hBS, hBc⟩ := ih (S := S \ A) (by
      have := card_sdiff_add_card_eq_card hAS
      omega)
    obtain ⟨C, hC, hCS, hCc⟩ := h A hA B hB (card_pos.mp (by omega))
      (disjoint_left.mpr fun x hx hxB => (mem_sdiff.mp (hBS hxB)).2 hx) (hAc.trans hBc.symm)
    exact ⟨C, hC, hCS.trans (union_subset hAS (hBS.trans sdiff_subset)), by rw [hCc, hAc]⟩

section Counting

variable [Fintype α]

/-- A form of the theorem of Katona, Nemetz and Simonovits: if every set with `m` elements contains
a member of `𝓖`, and the members of `𝓖` have `k` elements, then `𝓖` has at least
`C(n, k) / C(m, k)` members. -/
theorem choose_le_card_mul_choose {𝓖 : Finset (Finset α)} {k m : ℕ} (h𝓖 : ∀ F ∈ 𝓖, #F = k)
    (hkm : k ≤ m) (hm : m ≤ Fintype.card α) (h : ∀ S : Finset α, #S = m → ∃ F ∈ 𝓖, F ⊆ S) :
    (Fintype.card α).choose k ≤ #𝓖 * m.choose k := by
  have h1 : ∀ F ∈ 𝓖, #{S ∈ powersetCard m univ | F ⊆ S} ≤ (Fintype.card α - k).choose (m - k) := by
    intro F hF
    have h2 : #(powersetCard (m - k) (univ \ F)) = (Fintype.card α - k).choose (m - k) := by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ F), card_univ, h𝓖 F hF]
    rw [← h2]
    refine card_le_card_of_injOn (fun S => S \ F) (fun S hS => ?_) fun S hS T hT hST => ?_
    · obtain ⟨hS1, hS2⟩ := mem_filter.mp hS
      refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ S) subset_rfl, ?_⟩
      rw [card_sdiff_of_subset hS2, (mem_powersetCard.mp hS1).2, h𝓖 F hF]
    · rw [← sdiff_union_of_subset (mem_filter.mp hS).2,
        ← sdiff_union_of_subset (mem_filter.mp hT).2]
      exact congrArg (· ∪ F) hST
  have h3 : (Fintype.card α).choose m ≤ #𝓖 * (Fintype.card α - k).choose (m - k) := by
    rw [← card_univ, ← card_powersetCard]
    calc #(powersetCard m (univ : Finset α))
        ≤ #(𝓖.biUnion fun F => {S ∈ powersetCard m univ | F ⊆ S}) := card_le_card fun S hS => by
          obtain ⟨F, hF, hFS⟩ := h S (mem_powersetCard.mp hS).2
          exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨hS, hFS⟩⟩
      _ ≤ _ := card_biUnion_le_card_mul _ _ _ (by simpa only [card_univ] using h1)
  have h4 : 0 < (Fintype.card α - k).choose (m - k) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ h4
  rw [← Nat.choose_mul hkm, mul_right_comm]
  exact Nat.mul_le_mul_right _ h3

omit [DecidableEq α] [Fintype α] in
private theorem pow_mul_choose_le {n m : ℕ} (hmn : m ≤ n) (k : ℕ) :
    n ^ k * m.choose k ≤ m ^ k * n.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine Nat.le_of_mul_le_mul_right ?_ k.succ_pos
    have h1 : n * (m - k) ≤ m * (n - k) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_comm n m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right k hmn) _
    calc n ^ (k + 1) * m.choose (k + 1) * (k + 1)
        = n ^ k * m.choose k * (n * (m - k)) := by
          rw [mul_assoc, Nat.choose_succ_right_eq]
          ring
      _ ≤ m ^ k * n.choose k * (m * (n - k)) := Nat.mul_le_mul ih h1
      _ = m ^ (k + 1) * n.choose (k + 1) * (k + 1) := by
          rw [mul_assoc _ _ (k + 1), Nat.choose_succ_right_eq]
          ring

/-- A bound for the number of the members with `k` elements: `(n / (k (k - 1) / 2 + 1)) ^ k`. -/
theorem pow_le_card_mul_pow_of_weakExchange (h𝓕 : IsAtomicFamily 𝓕) (h : HasWeakExchange 𝓕) {k : ℕ}
    (hk : 1 ≤ k) (hkn : k.choose 2 < Fintype.card α) :
    Fintype.card α ^ k ≤ #{F ∈ 𝓕 | #F = k} * (k.choose 2 + 1) ^ k := by
  have hkm : k ≤ k.choose 2 + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    omega
  have h1 := choose_le_card_mul_choose (𝓖 := {F ∈ 𝓕 | #F = k}) (fun F hF => (mem_filter.mp hF).2)
    hkm hkn fun S hS => by
      obtain ⟨F, hF, hFS, hFc⟩ := exists_mem_card_eq_of_weakExchange h𝓕 h hk (S := S) (by omega)
      exact ⟨F, mem_filter.mpr ⟨hF, hFc⟩, hFS⟩
  have h2 : 0 < (k.choose 2 + 1).choose k := Nat.choose_pos hkm
  refine Nat.le_of_mul_le_mul_right ?_ h2
  calc Fintype.card α ^ k * (k.choose 2 + 1).choose k
      ≤ (k.choose 2 + 1) ^ k * (Fintype.card α).choose k := pow_mul_choose_le hkn k
    _ ≤ (k.choose 2 + 1) ^ k * (#{F ∈ 𝓕 | #F = k} * (k.choose 2 + 1).choose k) :=
        Nat.mul_le_mul_left _ h1
    _ = _ := by ring

private theorem choose_two_le (k : ℕ) : 2 * (k.choose 2 : ℝ) = k * (k - 1) := by
  rw [Nat.cast_choose_two]
  ring

/-- **The rank of a family with the exchange property**, Theorem 1 (ii) of P. Frankl, J. Pach and
D. Pálvölgyi (2021), arXiv:2103.14358: there is a member whose number of elements is the integer
closest to `√(2n)`, where `n ≥ 1` is the size of the ground set. -/
theorem exists_mem_card_eq_round_sqrt [Nonempty α] (h𝓕 : IsAtomicFamily 𝓕)
    (h : HasWeakExchange 𝓕) : ∃ F ∈ 𝓕, (#F : ℤ) = round √(2 * Fintype.card α) := by
  have hn : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs : 1 ≤ √(2 * Fintype.card α) := Real.one_le_sqrt.mpr (by linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Fintype.card α by linarith)
  have h1 : 1 ≤ round √(2 * Fintype.card α) := by
    rw [round_eq, Int.le_floor]
    push_cast
    linarith
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans h1)
  have hk1 : 1 ≤ k := by omega
  have h2 : (k : ℝ) ≤ √(2 * Fintype.card α) + 1 / 2 := by
    have h3 := abs_le.mp (abs_sub_round √(2 * Fintype.card α))
    rw [hk, Int.cast_natCast] at h3
    linarith [h3.1]
  have h4 : k.choose 2 < Fintype.card α := by
    have h5 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h6 : (k.choose 2 : ℝ) < Fintype.card α := by nlinarith [choose_two_le k]
    exact_mod_cast h6
  obtain ⟨F, hF, -, hFc⟩ := exists_mem_card_eq_of_weakExchange h𝓕 h hk1 (S := univ)
    (by rwa [card_univ])
  exact ⟨F, hF, by rw [hFc, hk]⟩

/-- **The number of members of a family with the exchange property.** An atomic family of subsets of
a set with `n` elements such that for any two disjoint nonempty members of the same size there is a
member with one more element in their union has at least `exp ((2√2 / e) √n - 2)` members. This
gives Theorem 1 (i) of P. Frankl, J. Pach and D. Pálvölgyi, *Exchange properties of finite
set-systems* (2021), arXiv:2103.14358, where the constant is `2 exp (-1/√2)`; see
`TopComb.exp_le_card_of_weakExchange'`. -/
theorem exp_le_card_of_weakExchange (h𝓕 : IsAtomicFamily 𝓕) (h : HasWeakExchange 𝓕) :
    Real.exp (2 * √2 / Real.exp 1 * √(Fintype.card α) - 2) ≤ #𝓕 := by
  have hE := Real.exp_pos 1
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, u = √2 / Real.exp 1 * √(Fintype.card α) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu2 : u ^ 2 * Real.exp 1 ^ 2 = 2 * Fintype.card α := by
    rw [hu, mul_pow, div_pow, h22, Real.sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [show 2 * √2 / Real.exp 1 * √(Fintype.card α) - 2 = 2 * (u - 1) by rw [hu]; ring]
  have hpos : (1 : ℝ) ≤ #𝓕 := by exact_mod_cast card_pos.mpr ⟨∅, h𝓕.empty_mem⟩
  rcases lt_or_ge u 1 with hu1 | hu1
  · exact (Real.exp_le_one_iff.mpr (by linarith)).trans hpos
  rcases lt_or_ge u 2 with hu3 | hu3
  · -- The sets with one element suffice.
    have h3 : (Fintype.card α : ℝ) ≤ #𝓕 := by
      have : #(univ.map ⟨fun a : α => ({a} : Finset α), singleton_injective⟩) ≤ #𝓕 :=
        card_le_card fun F hF => by
          obtain ⟨a, -, rfl⟩ := mem_map.mp hF
          exact h𝓕.singleton_mem a
      rw [card_map, card_univ] at this
      exact_mod_cast this
    refine le_trans ?_ h3
    have h4 : √2 * Real.exp (u - 1) ≤ u * Real.exp 1 := by
      rcases lt_or_ge u √2 with hu4 | hu4
      · have h6 : √2 ≤ Real.exp (2 - √2) := by
          have := Real.add_one_le_exp (2 - √2)
          nlinarith
        calc √2 * Real.exp (u - 1) ≤ Real.exp (2 - √2) * Real.exp (√2 - 1) :=
              mul_le_mul h6 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
                (Real.exp_pos _).le
          _ = Real.exp 1 := by rw [← Real.exp_add]; ring_nf
          _ ≤ u * Real.exp 1 := le_mul_of_one_le_left hE.le hu1
      · exact mul_le_mul hu4 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hu0
    have h5 : 2 * Real.exp (2 * (u - 1)) ≤ 2 * Fintype.card α := by
      have h7 := pow_le_pow_left₀ (by positivity) h4 2
      rwa [mul_pow, mul_pow, h22, hu2, sq (Real.exp (u - 1)), ← Real.exp_add, ← two_mul] at h7
    linarith
  -- Members with `⌊u⌋` elements.
  have hk : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have hk2 : 2 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu3)
  have hk2' : (2 : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast hk2
  have h3 : (((⌊u⌋₊.choose 2 + 1 : ℕ) : ℝ)) * Real.exp 1 ^ 2 ≤ Fintype.card α := by
    have h4 : 2 * ((⌊u⌋₊.choose 2 + 1 : ℕ) : ℝ) ≤ u ^ 2 := by
      push_cast
      nlinarith [choose_two_le ⌊u⌋₊]
    nlinarith [sq_nonneg (Real.exp 1)]
  have h4 : ⌊u⌋₊.choose 2 < Fintype.card α := by
    have h5 : (1 : ℝ) ≤ Real.exp 1 ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
    have h6 : ((⌊u⌋₊.choose 2 + 1 : ℕ) : ℝ) ≤ Fintype.card α :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) h5).trans h3
    exact_mod_cast h6
  have h5 := pow_le_card_mul_pow_of_weakExchange h𝓕 h (by omega : 1 ≤ ⌊u⌋₊) h4
  have h6 : ((Fintype.card α : ℝ)) ^ ⌊u⌋₊ ≤ #𝓕 * ((⌊u⌋₊.choose 2 + 1 : ℕ) : ℝ) ^ ⌊u⌋₊ := by
    have h9 := h5.trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
    exact_mod_cast h9
  have h7 := pow_le_pow_left₀ (by positivity) h3 ⌊u⌋₊
  rw [mul_pow, mul_comm] at h7
  have h8 := le_of_mul_le_mul_right (h7.trans h6) (by positivity)
  refine le_trans ?_ h8
  rw [← pow_mul, ← Real.exp_nat_mul, mul_one]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith [Nat.lt_floor_add_one u]

/-- **Theorem 1 (i) of Frankl, Pach and Pálvölgyi** (arXiv:2103.14358) with the printed constant: an
atomic family of subsets of a set with `n` elements with the exchange property has at least
`exp (2 exp (-1/√2) √n - 2)` members. -/
theorem exp_le_card_of_weakExchange' (h𝓕 : IsAtomicFamily 𝓕) (h : HasWeakExchange 𝓕) :
    Real.exp (2 * Real.exp (-(1 / √2)) * √(Fintype.card α) - 2) ≤ #𝓕 := by
  refine le_trans (Real.exp_le_exp.mpr ?_) (exp_le_card_of_weakExchange h𝓕 h)
  refine sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) 2
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h1 := Real.add_one_le_exp (1 / √2 - 1)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [le_div_iff₀ (Real.exp_pos 1), ← Real.exp_add]
  have h3 : 1 / √2 * Real.exp (-(1 / √2) + 1) ≤ 1 := by
    calc 1 / √2 * Real.exp (-(1 / √2) + 1)
        ≤ Real.exp (1 / √2 - 1) * Real.exp (-(1 / √2) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ h2, one_mul] at h3

/-- **The number of members with the stronger exchange property**, a finite form of Theorem 2 of
P. Frankl, J. Pach and D. Pálvölgyi (2021), arXiv:2103.14358: for every `t` there are at least
`((n - t (t + 1) / 2) / t) ^ t` members. -/
theorem pow_le_card_mul_pow_of_strongExchange (h𝓕 : IsAtomicFamily 𝓕) (h : HasStrongExchange 𝓕)
    (t : ℕ) : (Fintype.card α - (t + 1).choose 2) ^ t ≤ #𝓕 * t ^ t := by
  have hchoose : (t + 1).choose 2 = t + t.choose 2 := by
    rw [Nat.choose_succ_succ' t 1, Nat.choose_one_right]
  -- Every member with fewer than `t` elements has many extensions.
  have hext : ∀ A ∈ 𝓕, #A < t →
      Fintype.card α - (t + 1).choose 2 ≤ #{y ∈ Aᶜ | insert y A ∈ 𝓕} := by
    intro A hA hAt
    have h1 : #{y ∈ Aᶜ | ¬ insert y A ∈ 𝓕} ≤ t.choose 2 := by
      by_contra! hcon
      obtain ⟨B, hB, hBS, hBc⟩ :=
        exists_mem_card_eq_of_weakExchange h𝓕 h.1.hasWeakExchange (by omega : 1 ≤ t) hcon
      obtain ⟨b, hb, hbA⟩ := h.2 A hA B hB
        (disjoint_right.mpr fun x hx => mem_compl.mp (mem_filter.mp (hBS hx)).1) (by omega)
      exact (mem_filter.mp (hBS hb)).2 hbA
    have h2 := card_filter_add_card_filter_not (s := Aᶜ) (fun y => insert y A ∈ 𝓕)
    rw [card_compl] at h2
    omega
  have hstep : ∀ l < t, #{F ∈ 𝓕 | #F = l} * (Fintype.card α - (t + 1).choose 2) ≤
      #{F ∈ 𝓕 | #F = l + 1} * (l + 1) := by
    intro l hl
    refine card_mul_le_card_mul (fun A F => A ⊆ F) (fun A hA => ?_) fun F hF => ?_
    · obtain ⟨hA, hAc⟩ := mem_filter.mp hA
      refine (hext A hA (by omega)).trans ?_
      refine card_le_card_of_injOn (fun y => insert y A) (fun y hy => ?_) fun y hy z hz hyz => ?_
      · obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hy2, ?_⟩, subset_insert _ _⟩
        rw [card_insert_of_notMem (mem_compl.mp hy1), hAc]
      · have h1 : y ∈ insert z A := by
          rw [← show insert y A = insert z A from hyz]
          exact mem_insert_self _ _
        exact (mem_insert.mp h1).resolve_right (mem_compl.mp (mem_filter.mp hy).1)
    · obtain ⟨-, hFc⟩ := mem_filter.mp hF
      calc _ ≤ #(powersetCard l F) := card_le_card fun A hA => by
            obtain ⟨hA, hAF⟩ := mem_filter.mp hA
            exact mem_powersetCard.mpr ⟨hAF, (mem_filter.mp hA).2⟩
        _ = l + 1 := by rw [card_powersetCard, hFc, Nat.choose_succ_self_right]
  have hind : ∀ l ≤ t, (Fintype.card α - (t + 1).choose 2) ^ l ≤ #{F ∈ 𝓕 | #F = l} * t ^ l := by
    intro l
    induction l with
    | zero =>
      intro _
      rw [pow_zero, pow_zero, mul_one]
      exact card_pos.mpr ⟨∅, mem_filter.mpr ⟨h𝓕.empty_mem, card_empty⟩⟩
    | succ l ih =>
      intro hl
      calc (Fintype.card α - (t + 1).choose 2) ^ (l + 1)
          ≤ #{F ∈ 𝓕 | #F = l} * t ^ l * (Fintype.card α - (t + 1).choose 2) :=
            Nat.mul_le_mul_right _ (ih (by omega))
        _ = #{F ∈ 𝓕 | #F = l} * (Fintype.card α - (t + 1).choose 2) * t ^ l := by ring
        _ ≤ #{F ∈ 𝓕 | #F = l + 1} * (l + 1) * t ^ l := Nat.mul_le_mul_right _ (hstep l (by omega))
        _ ≤ #{F ∈ 𝓕 | #F = l + 1} * t * t ^ l :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
        _ = _ := by ring
  exact (hind t le_rfl).trans (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))

end Counting

/-- The number of the elements that can be added is at least `δ n`. -/
private theorem mul_le_sub_choose {δ : ℝ} {n t : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hn : 4 / δ ≤ √n) (ht : (t : ℝ) ≤ (1 - δ) * √2 * √n) :
    δ * n ≤ ((n - (t + 1).choose 2 : ℕ) : ℝ) := by
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : √(2 : ℝ) ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hδs : 4 ≤ √(n : ℝ) * δ := (div_le_iff₀ hδ0).mp hn
  have hs0 := Real.sqrt_nonneg (n : ℝ)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 : (t : ℝ) ^ 2 ≤ 2 * (1 - δ) ^ 2 * n := by
    refine (pow_le_pow_left₀ ht0 ht 2).trans_eq ?_
    rw [mul_pow, mul_pow, h22, hsq]
    ring
  have h2 : (t : ℝ) ≤ 2 * δ * (1 - δ) * n := by
    have h3 : 0 ≤ (1 - δ) * √n := mul_nonneg (by linarith) hs0
    calc (t : ℝ) ≤ √2 * ((1 - δ) * √n) := by linarith
      _ ≤ 2 * δ * √n * ((1 - δ) * √n) := mul_le_mul_of_nonneg_right (by linarith) h3
      _ = 2 * δ * (1 - δ) * √n ^ 2 := by ring
      _ = _ := by rw [hsq]
  have h3 : 2 * ((t + 1).choose 2 : ℝ) = t ^ 2 + t := by
    rw [choose_two_le]
    push_cast
    ring
  have h4 : ((t + 1).choose 2 : ℝ) ≤ (1 - δ) * n := by
    have h5 : 2 * (1 - δ) ^ 2 * (n : ℝ) + 2 * δ * (1 - δ) * n = 2 * ((1 - δ) * n) := by ring
    linarith
  have h5 : 0 ≤ δ * (n : ℝ) := mul_nonneg hδ0.le (Nat.cast_nonneg n)
  have h6 : (t + 1).choose 2 ≤ n := by
    have : ((t + 1).choose 2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [Nat.cast_sub h6]
  linarith

/-- Comparison of the exponents. -/
private theorem exponent_le {ε δ s : ℝ} {t : ℕ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hδ : 6 * δ ≤ ε)
    (hs0 : 0 ≤ s) (hs : 1 ≤ s * ε) (ht : (1 - δ) * √2 * s < t + 1) :
    (1 / √2 - ε) * s ≤ (1 / 2 - δ) * t := by
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : √(2 : ℝ) ≤ 3 / 2 := by nlinarith
  have h6 : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff h2.ne' two_ne_zero, one_mul, ← sq, h22]
  have h7 : (1 / 2 - δ) * ((1 - δ) * √2 * s - 1) ≤ (1 / 2 - δ) * t :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine le_trans ?_ h7
  have h3 : 0 ≤ s * δ := mul_nonneg hs0 hδ0.le
  have h8 : √2 * (s * δ) ≤ 3 / 2 * (s * δ) := mul_le_mul_of_nonneg_right h2' h3
  have h9 : 0 ≤ √2 * s * δ ^ 2 := by positivity
  have h10 : s * (6 * δ) ≤ s * ε := mul_le_mul_of_nonneg_left hδ hs0
  rw [h6]
  have h11 : (1 / 2 - δ) * ((1 - δ) * √2 * s - 1) =
      √2 / 2 * s - 3 / 2 * (√2 * (s * δ)) + √2 * s * δ ^ 2 - (1 / 2 - δ) := by ring
  rw [h11]
  linarith

/-- **The number of members with the stronger exchange property**, Theorem 2 of P. Frankl, J. Pach
and D. Pálvölgyi, *Exchange properties of finite set-systems* (2021), arXiv:2103.14358, where the
printed bound is `n ^ ((1/2 + o(1)) √n)`: for every `ε > 0` and all sufficiently large `n` an atomic
family of subsets of `{0, …, n - 1}` such that an element of the larger one of two disjoint members
can be added to the smaller one, and an element of one of two disjoint nonempty members of the same
size can be added to the other one, has at least `n ^ ((1/√2 - ε) √n)` members. -/
theorem eventually_rpow_le_card_of_strongExchange {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ 𝓕 : Finset (Finset (Fin n)), IsAtomicFamily 𝓕 → HasStrongExchange 𝓕 →
      (n : ℝ) ^ ((1 / √2 - ε) * √n) ≤ #𝓕 := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ ≤ 1 / 4 ∧ 6 * δ ≤ ε :=
    ⟨min (1 / 4) (ε / 6), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (ε / 6)]⟩
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (4 / δ), hs.eventually_ge_atTop (1 / ε),
    hp.eventually_ge_atTop (√2 / δ), eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4 𝓕 h𝓕 h
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn4
  have hsn : 16 ≤ √(n : ℝ) := by
    refine le_trans ?_ hn1
    rw [le_div_iff₀ hδ0]
    linarith
  have h2'' : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.mpr one_le_two
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - δ) * √2 * √n := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by
    have h1 : 3 / 4 * 1 * 16 ≤ v := by
      rw [hv]
      exact mul_le_mul (mul_le_mul (by linarith) h2'' zero_le_one (by linarith)) hsn (by norm_num)
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    linarith
  have htv : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (zero_le_one.trans hv1)
  have hvt : v < ⌊v⌋₊ + 1 := Nat.lt_floor_add_one v
  have ht1 : 1 ≤ ⌊v⌋₊ := Nat.le_floor (by exact_mod_cast hv1)
  have hvn : v ≤ √2 * √n := by
    rw [hv, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hd := mul_le_sub_choose hδ0 hδ1 hn1 (htv.trans_eq hv)
  have h3 := pow_le_card_mul_pow_of_strongExchange h𝓕 h ⌊v⌋₊
  rw [Fintype.card_fin] at h3
  have ht0 : (0 : ℝ) < ⌊v⌋₊ := by exact_mod_cast ht1
  -- Every factor is at least `n ^ (1/2 - δ)`.
  have hfac : (n : ℝ) ^ (1 / 2 - δ) * ⌊v⌋₊ ≤ δ * n := by
    have h4 : (n : ℝ) ^ (1 / 2 - δ) * (n : ℝ) ^ δ = √n := by
      rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.sqrt_eq_rpow]
    have h5 : √2 ≤ δ * (n : ℝ) ^ δ := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ0).mp hn3
    have h6 : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 2 - δ) := by positivity
    calc (n : ℝ) ^ (1 / 2 - δ) * ⌊v⌋₊ ≤ (n : ℝ) ^ (1 / 2 - δ) * (δ * (n : ℝ) ^ δ * √n) :=
          mul_le_mul_of_nonneg_left ((htv.trans hvn).trans
            (mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _))) h6
      _ = δ * ((n : ℝ) ^ (1 / 2 - δ) * (n : ℝ) ^ δ) * √n := by ring
      _ = δ * √n ^ 2 := by rw [h4]; ring
      _ = δ * n := by rw [hsq]
  have h4 : ((n : ℝ) ^ (1 / 2 - δ)) ^ ⌊v⌋₊ ≤ #𝓕 := by
    have h5 : ((n : ℝ) ^ (1 / 2 - δ) * ⌊v⌋₊) ^ ⌊v⌋₊ ≤ #𝓕 * (⌊v⌋₊ : ℝ) ^ ⌊v⌋₊ :=
      (pow_le_pow_left₀ (by positivity) (hfac.trans hd) _).trans (by exact_mod_cast h3)
    rw [mul_pow] at h5
    exact le_of_mul_le_mul_right h5 (by positivity)
  refine le_trans ?_ h4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hn0 ?_
  exact exponent_le hδ0 hδ1 hδ (Real.sqrt_nonneg _) ((div_le_iff₀ hε).mp hn2) (hv ▸ hvt)

end TopComb
