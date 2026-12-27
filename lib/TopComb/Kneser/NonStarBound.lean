module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Intersecting families without a common point

An intersecting family of `k`-sets in an `n`-element set whose members have no common point is much
smaller than the family of all `k`-sets through one point. This module proves the bound
`|F| ≤ (k + 1) n ^ (k - 2) / (k - 2)!` for `k ≥ 3` and `n ≥ k³`
(`StableKneser.factorial_mul_card_le`), which has the order of magnitude of the bound of Hilton and
Milner and is used for the chromatic number of `3`-stable Kneser graphs (arXiv:2607.12912).

The proof counts the members of `F` that contain two or three given points. If no two points meet
all members, every member is found by three branching steps, each along a member that misses the
points chosen before; this gives at most `k³` triples. If every member contains `x` or `y`, let
`H_x` and `H_y` be the members that contain only `x`, or only `y`. If each of these two families has
a further common point, all members contain one of three given pairs. Otherwise, say, `H_y` has no
further common point; then two branching steps along members of `H_y` bound `H_x`, and one branching
step along a member of `H_x` bounds `H_y`.
-/

@[expose] public section

open Finset Nat

namespace TopComb.StableKneser

variable {α : Type*} [DecidableEq α]

/-- **A branching step**: if every member of `G` meets `B`, and for each `b ∈ B` the members of `G`
through `b` satisfy a bound, then `G` satisfies `|B|` times this bound. -/
theorem mul_card_le_of_branch {G : Finset (Finset α)} {B : Finset α} {f M : ℕ}
    (h : ∀ A ∈ G, ∃ b ∈ B, b ∈ A) (hM : ∀ b ∈ B, f * (G.filter fun A => b ∈ A).card ≤ M) :
    f * G.card ≤ B.card * M := by
  have h1 : G ⊆ B.biUnion fun b => G.filter fun A => b ∈ A := fun A hA => by
    obtain ⟨b, hb, hbA⟩ := h A hA
    exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hA, hbA⟩⟩
  calc f * G.card ≤ f * ∑ b ∈ B, (G.filter fun A => b ∈ A).card :=
        Nat.mul_le_mul_left f ((card_le_card h1).trans card_biUnion_le)
    _ = ∑ b ∈ B, f * (G.filter fun A => b ∈ A).card := mul_sum _ _ _
    _ ≤ B.card * M := (sum_le_card_nsmul _ _ _ hM).trans_eq (nsmul_eq_mul _ _)

variable [Fintype α] {F G : Finset (Finset α)} {k : ℕ}

/-- The members of a family of `k`-sets that contain a given set `S` of `t` points: their number is
at most `n ^ (k - t) / (k - t)!`. -/
theorem factorial_mul_card_superset_le (hF : ∀ A ∈ F, A.card = k) (S : Finset α)
    (hG : ∀ A ∈ G, A ∈ F ∧ S ⊆ A) :
    (k - S.card)! * G.card ≤ Fintype.card α ^ (k - S.card) := by
  have h1 : G.card ≤ (powersetCard (k - S.card) (univ : Finset α)).card := by
    refine card_le_card_of_injOn (fun A => A \ S) (fun A hA => ?_) fun A hA B hB h => ?_
    · refine mem_powersetCard.2 ⟨subset_univ _, ?_⟩
      rw [card_sdiff_of_subset (hG A hA).2, hF A (hG A hA).1]
    · rw [← sdiff_union_of_subset (hG A hA).2, ← sdiff_union_of_subset (hG B hB).2]
      exact congrArg (· ∪ S) h
  rw [card_powersetCard, card_univ] at h1
  calc (k - S.card)! * G.card ≤ (k - S.card)! * (Fintype.card α).choose (k - S.card) :=
        Nat.mul_le_mul_left _ h1
    _ = (Fintype.card α).descFactorial (k - S.card) :=
        (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ Fintype.card α ^ (k - S.card) := Nat.descFactorial_le_pow _ _

/-- The members through two given points. -/
theorem factorial_mul_card_pair_le (hF : ∀ A ∈ F, A.card = k) {x y : α} (hxy : x ≠ y)
    (hG : ∀ A ∈ G, A ∈ F ∧ x ∈ A ∧ y ∈ A) :
    (k - 2)! * G.card ≤ Fintype.card α ^ (k - 2) := by
  have h1 := factorial_mul_card_superset_le (G := G) hF {x, y} fun A hA => ⟨(hG A hA).1, by
    simp [insert_subset_iff, (hG A hA).2]⟩
  rwa [card_pair hxy] at h1

/-- The members through three given points, in the unit for two points. -/
theorem factorial_mul_card_triple_le (hk : 3 ≤ k) (hF : ∀ A ∈ F, A.card = k) {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hG : ∀ A ∈ G, A ∈ F ∧ x ∈ A ∧ y ∈ A ∧ z ∈ A) :
    (k - 2)! * G.card ≤ (k - 2) * Fintype.card α ^ (k - 3) := by
  have h1 := factorial_mul_card_superset_le (G := G) hF {x, y, z} fun A hA => ⟨(hG A hA).1, by
    simp [insert_subset_iff, (hG A hA).2]⟩
  rw [card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩] at h1
  rw [show k - 2 = k - 3 + 1 by omega, Nat.factorial_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ h1

/-- The case that every two points are missed by some member: three branching steps. -/
theorem factorial_mul_card_le_of_no_cover (hk : 3 ≤ k) (hF : ∀ A ∈ F, A.card = k)
    (hint : (F : Set (Finset α)).Intersecting) (h : ∀ x y, ∃ B ∈ F, x ∉ B ∧ y ∉ B) :
    (k - 2)! * F.card ≤ k * (k * (k * ((k - 2) * Fintype.card α ^ (k - 3)))) := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨B, hB⟩
  · simp
  have hmeet {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) : ∃ b ∈ B, b ∈ A := by
    obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 (hint hA hB)
    exact ⟨b, hb', hb⟩
  refine (mul_card_le_of_branch (fun A hA => hmeet hA hB) fun x _ => ?_).trans_eq
    (by rw [hF B hB])
  obtain ⟨B₁, hB₁, hx, -⟩ := h x x
  refine (mul_card_le_of_branch (fun A hA => hmeet (mem_filter.1 hA).1 hB₁)
    fun y hy => ?_).trans_eq (by rw [hF B₁ hB₁])
  obtain ⟨B₂, hB₂, hx', hy'⟩ := h x y
  refine (mul_card_le_of_branch (fun A hA => hmeet (mem_filter.1 (mem_filter.1 hA).1).1 hB₂)
    fun z hz => ?_).trans_eq (by rw [hF B₂ hB₂])
  refine factorial_mul_card_triple_le hk hF (x := x) (y := y) (z := z) (fun h => hx (h ▸ hy))
    (fun h => hx' (h ▸ hz)) (fun h => hy' (h ▸ hz)) fun A hA => ?_
  simp only [mem_filter] at hA
  exact ⟨hA.1.1.1, hA.1.1.2, hA.1.2, hA.2⟩

/-- Let `x` and `y` be points such that the members with `y` and without `x` have no common point
apart from `y`, and let some member contain `x` and not `y`. Then the members that contain exactly
one of `x` and `y` are at most `k` units. -/
theorem factorial_mul_card_add_card_le (hk : 3 ≤ k) (hF : ∀ A ∈ F, A.card = k)
    (hint : (F : Set (Finset α)).Intersecting) (hn : k ^ 3 ≤ Fintype.card α) {x y : α}
    (hx : ∃ A ∈ F, x ∈ A ∧ y ∉ A)
    (hy : ∀ w, w ≠ y → ∃ B ∈ F, (y ∈ B ∧ x ∉ B) ∧ w ∉ B) :
    (k - 2)! * (F.filter fun A => x ∈ A ∧ y ∉ A).card +
      (k - 2)! * (F.filter fun A => y ∈ A ∧ x ∉ A).card ≤ k * Fintype.card α ^ (k - 2) := by
  obtain ⟨A₀, hA₀, hxA, hyA⟩ := hx
  have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
  -- a member with `x` and a member with `y` meet in a further point
  have hmeet {A B : Finset α} (hA : A ∈ F) (hxA : x ∈ A) (hyA : y ∉ A) (hB : B ∈ F) (hyB : y ∈ B)
      (hxB : x ∉ B) : ∃ b, b ∈ A.erase x ∧ b ∈ B.erase y := by
    obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 (hint hA hB)
    exact ⟨b, mem_erase.2 ⟨fun h => hxB (h ▸ hb'), hb⟩, mem_erase.2 ⟨fun h => hyA (h ▸ hb), hb'⟩⟩
  have h1 : (k - 2)! * (F.filter fun A => y ∈ A ∧ x ∉ A).card ≤
      (k - 1) * Fintype.card α ^ (k - 2) := by
    refine (mul_card_le_of_branch (B := A₀.erase x) (fun B hB => ?_) fun a ha => ?_).trans_eq
      (by rw [card_erase_of_mem hxA, hF A₀ hA₀])
    · obtain ⟨hB, hyB, hxB⟩ := mem_filter.1 hB
      obtain ⟨b, hb, hb'⟩ := hmeet hA₀ hxA hyA hB hyB hxB
      exact ⟨b, hb, mem_of_mem_erase hb'⟩
    · refine factorial_mul_card_pair_le hF (x := y) (y := a)
        (fun h => hyA (h ▸ mem_of_mem_erase ha)) fun B hB => ?_
      simp only [mem_filter] at hB
      exact ⟨hB.1.1, hB.1.2.1, hB.2⟩
  have h2 : (k - 2)! * (F.filter fun A => x ∈ A ∧ y ∉ A).card ≤
      (k - 1) * ((k - 1) * ((k - 2) * Fintype.card α ^ (k - 3))) := by
    obtain ⟨B₁, hB₁, ⟨hyB₁, hxB₁⟩, -⟩ := hy x hxy
    refine (mul_card_le_of_branch (B := B₁.erase y) (fun A hA => ?_) fun b hb => ?_).trans_eq
      (by rw [card_erase_of_mem hyB₁, hF B₁ hB₁])
    · obtain ⟨hA, hxA, hyA⟩ := mem_filter.1 hA
      obtain ⟨b, hb, hb'⟩ := hmeet hA hxA hyA hB₁ hyB₁ hxB₁
      exact ⟨b, hb', mem_of_mem_erase hb⟩
    obtain ⟨hby, hbB₁⟩ := mem_erase.1 hb
    obtain ⟨B₂, hB₂, ⟨hyB₂, hxB₂⟩, hbB₂⟩ := hy b hby
    refine (mul_card_le_of_branch (B := B₂.erase y) (fun A hA => ?_) fun c hc => ?_).trans_eq
      (by rw [card_erase_of_mem hyB₂, hF B₂ hB₂])
    · obtain ⟨hA, hxA, hyA⟩ := mem_filter.1 (mem_filter.1 hA).1
      obtain ⟨c, hc, hc'⟩ := hmeet hA hxA hyA hB₂ hyB₂ hxB₂
      exact ⟨c, hc', mem_of_mem_erase hc⟩
    have hcB₂ := mem_of_mem_erase hc
    refine factorial_mul_card_triple_le hk hF (x := x) (y := b) (z := c) (fun h => hxB₁ (h ▸ hbB₁))
      (fun h => hxB₂ (h ▸ hcB₂)) (fun h => hbB₂ (h ▸ hcB₂)) fun A hA => ?_
    simp only [mem_filter] at hA
    exact ⟨hA.1.1.1, hA.1.1.2.1, hA.1.2, hA.2⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
  simp only [show l + 3 - 1 = l + 2 by omega, show l + 3 - 2 = l + 1 by omega,
    Nat.add_sub_cancel] at *
  have h3 : (l + 2) * ((l + 2) * ((l + 1) * Fintype.card α ^ l)) ≤ Fintype.card α ^ (l + 1) := by
    rw [pow_succ, mul_comm (Fintype.card α ^ l), ← mul_assoc, ← mul_assoc]
    refine Nat.mul_le_mul_right _ (le_trans ?_ hn)
    nlinarith
  have h4 : (l + 3) * Fintype.card α ^ (l + 1) =
      Fintype.card α ^ (l + 1) + (l + 2) * Fintype.card α ^ (l + 1) := by ring
  omega

/-- **Intersecting families without a common point.** Let `F` be an intersecting family of `k`-sets
in a set with `n` elements, `k ≥ 3` and `n ≥ k³`, such that no point lies in all members. Then
`|F| ≤ (k + 1) n ^ (k - 2) / (k - 2)!`. This is the estimate behind Theorem 1.5 of
arXiv:2607.12912. -/
theorem factorial_mul_card_le (hk : 3 ≤ k) (hF : ∀ A ∈ F, A.card = k)
    (hint : (F : Set (Finset α)).Intersecting) (hn : k ^ 3 ≤ Fintype.card α)
    (hstar : ∀ x, ∃ A ∈ F, x ∉ A) :
    (k - 2)! * F.card ≤ (k + 1) * Fintype.card α ^ (k - 2) := by
  by_cases hcov : ∀ x y, ∃ B ∈ F, x ∉ B ∧ y ∉ B
  · refine (factorial_mul_card_le_of_no_cover hk hF hint hcov).trans ?_
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
    simp only [show l + 3 - 2 = l + 1 by omega, Nat.add_sub_cancel]
    calc (l + 3) * ((l + 3) * ((l + 3) * ((l + 1) * Fintype.card α ^ l)))
        = (l + 3) ^ 3 * ((l + 1) * Fintype.card α ^ l) := by ring
      _ ≤ Fintype.card α * ((l + 3 + 1) * Fintype.card α ^ l) :=
          Nat.mul_le_mul hn (Nat.mul_le_mul_right _ (by omega))
      _ = (l + 3 + 1) * Fintype.card α ^ (l + 1) := by ring
  push Not at hcov
  obtain ⟨x, y, hcov⟩ := hcov
  obtain ⟨A, hA, hyA⟩ := hstar y
  obtain ⟨B, hB, hxB⟩ := hstar x
  have hxA : x ∈ A := by
    by_contra h
    exact hyA (hcov A hA h)
  have hyB : y ∈ B := hcov B hB hxB
  have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
  have hsplit : F.card = (F.filter fun A => x ∈ A ∧ y ∈ A).card +
      ((F.filter fun A => x ∈ A ∧ y ∉ A).card + (F.filter fun A => y ∈ A ∧ x ∉ A).card) := by
    rw [← card_filter_add_card_filter_not (s := F) (fun A => x ∈ A),
      ← card_filter_add_card_filter_not (s := F.filter fun A => x ∈ A) (fun A => y ∈ A),
      filter_filter, filter_filter, add_assoc]
    congr 3
    refine filter_congr fun A hA => ⟨fun h => ⟨hcov A hA h, h⟩, fun h => h.2⟩
  have h0 : (k - 2)! * (F.filter fun A => x ∈ A ∧ y ∈ A).card ≤ Fintype.card α ^ (k - 2) :=
    factorial_mul_card_pair_le hF hxy fun A hA => mem_filter.1 hA
  have key : (k - 2)! * (F.filter fun A => x ∈ A ∧ y ∉ A).card +
      (k - 2)! * (F.filter fun A => y ∈ A ∧ x ∉ A).card ≤ k * Fintype.card α ^ (k - 2) := by
    by_cases h1 : ∀ w, w ≠ y → ∃ B ∈ F, (y ∈ B ∧ x ∉ B) ∧ w ∉ B
    · exact factorial_mul_card_add_card_le hk hF hint hn ⟨A, hA, hxA, hyA⟩ h1
    by_cases h2 : ∀ w, w ≠ x → ∃ B ∈ F, (x ∈ B ∧ y ∉ B) ∧ w ∉ B
    · rw [add_comm]
      exact factorial_mul_card_add_card_le hk hF hint hn ⟨B, hB, hyB, hxB⟩ h2
    push Not at h1 h2
    obtain ⟨w, hw, h1⟩ := h1
    obtain ⟨z, hz, h2⟩ := h2
    have h3 : (k - 2)! * (F.filter fun A => x ∈ A ∧ y ∉ A).card ≤ Fintype.card α ^ (k - 2) :=
      factorial_mul_card_pair_le hF hz.symm fun A hA => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hA
        exact ⟨h3, h4.1, h2 A h3 h4⟩
    have h4 : (k - 2)! * (F.filter fun A => y ∈ A ∧ x ∉ A).card ≤ Fintype.card α ^ (k - 2) :=
      factorial_mul_card_pair_le hF hw.symm fun A hA => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hA
        exact ⟨h3, h4.1, h1 A h3 h4⟩
    have h5 : 2 * Fintype.card α ^ (k - 2) ≤ k * Fintype.card α ^ (k - 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [hsplit, mul_add, mul_add, add_mul, one_mul]
  omega

end TopComb.StableKneser
