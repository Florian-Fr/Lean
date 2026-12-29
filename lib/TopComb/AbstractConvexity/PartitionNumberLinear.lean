module

public import TopComb.AbstractConvexity.FractionalHelly
public import TopComb.AbstractConvexity.SelectionLemma

/-!
# Partition numbers of convexity spaces grow linearly

Let `C` be a convexity space with Radon number at most `r`. There is a constant `c`, which depends
only on `r`, such that for every `k ≥ 1` any `c k` points can be divided into `k` parts whose hulls
have a common point. This is the theorem of D. Pálvölgyi, *Radon numbers grow linearly*,
arXiv:1912.02239:

* `TopComb.AbstractConvexity.exists_partitionBound_mul`: for families of points, which may coincide;
* `TopComb.AbstractConvexity.exists_partitionNumber_le_mul`: for the partition numbers;
* `TopComb.AbstractConvexity.exists_radonNumber_le_mul`: for sets of points.

By the selection lemma for convexity spaces, which rests on the fractional Helly theorem of
A. F. Holmsen and D.-G. Lee, some point lies in the hulls of a fixed fraction of the sets of `a` of
the points, where `a` depends only on `r`. Among so many sets there are `k` disjoint ones if the
number of points is at least a constant times `k` (`TopComb.exists_pairwiseDisjoint_of_lt_card`).
-/

@[expose] public section

open Finset
open TopComb.Piercing
open scoped Function

namespace TopComb

/-- **Disjoint members of a uniform family**: a family of more than `k a C(n - 1, a - 1)` sets with
`a ≥ 1` elements in a set of `n` elements has `k + 1` pairwise disjoint members. -/
theorem exists_pairwiseDisjoint_of_lt_card {ι : Type*} [Fintype ι] [DecidableEq ι] {a k : ℕ}
    (ha : 0 < a) (H : Finset (Finset ι)) (hH : ∀ S ∈ H, #S = a)
    (hc : k * a * (Fintype.card ι - 1).choose (a - 1) < #H) :
    ∃ P : Fin (k + 1) → Finset ι, (∀ j, P j ∈ H) ∧ Pairwise (Disjoint on P) := by
  classical
  -- a subfamily of pairwise disjoint sets that is as large as possible
  obtain ⟨M, hM, hmax⟩ := exists_max_image
    (H.powerset.filter fun M : Finset (Finset ι) =>
      (M : Set (Finset ι)).PairwiseDisjoint id) card
    ⟨∅, by simp⟩
  obtain ⟨hMH, hMd⟩ := mem_filter.1 hM
  rw [mem_powerset] at hMH
  have hk : k + 1 ≤ #M := by
    by_contra! hlt
    refine absurd hc (not_lt.2 ?_)
    -- every member of the family meets the union of `M`
    have hsub : H ⊆ (M.biUnion id).biUnion fun u => {S ∈ H | u ∈ S} := by
      intro S hS
      by_contra hnot
      have hdis : ∀ T ∈ M, Disjoint S T := fun T hT => disjoint_left.2 fun u huS huT =>
        hnot (mem_biUnion.2 ⟨u, mem_biUnion.2 ⟨T, hT, huT⟩, mem_filter.2 ⟨hS, huS⟩⟩)
      have hSM : S ∉ M := fun h => by
        have := hdis S h
        rw [disjoint_self, bot_eq_empty] at this
        rw [← hH S hS, this] at ha
        simp at ha
      have := hmax (insert S M) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hS hMH), by
        rw [coe_insert]
        exact hMd.insert fun T hT _ => hdis T hT⟩)
      rw [card_insert_of_notMem hSM] at this
      omega
    have hu : ∀ u, #{S ∈ H | u ∈ S} ≤ (Fintype.card ι - 1).choose (a - 1) := fun u => by
      rw [← card_univ, ← card_erase_of_mem (mem_univ u), ← card_powersetCard]
      refine card_le_card_of_injOn (fun S => S.erase u) (fun S hS => ?_) fun S hS T hT h => ?_
      · obtain ⟨hS, huS⟩ := mem_filter.1 hS
        refine mem_powersetCard.2 ⟨erase_subset_erase _ (subset_univ _), ?_⟩
        rw [card_erase_of_mem huS, hH S hS]
      · rw [← insert_erase (mem_filter.1 hS).2, ← insert_erase (mem_filter.1 hT).2]
        exact congrArg (insert u) h
    calc #H ≤ #(M.biUnion id) * (Fintype.card ι - 1).choose (a - 1) :=
          (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun u _ => hu u)
      _ ≤ (#M * a) * (Fintype.card ι - 1).choose (a - 1) := Nat.mul_le_mul_right _
          (card_biUnion_le_card_mul _ _ _ fun S hS => (hH S (hMH hS)).le)
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨M', hM', hcard⟩ := exists_subset_card_eq hk
  let e := M'.equivFinOfCardEq hcard
  refine ⟨fun j => e.symm j, fun j => hMH (hM' (e.symm j).2), fun i j hij => ?_⟩
  exact hMd (hM' (e.symm i).2) (hM' (e.symm j).2) fun h =>
    hij (e.symm.injective (Subtype.ext h))

namespace AbstractConvexity

universe u

/-- **Radon numbers grow linearly** (Theorem 1 of D. Pálvölgyi, arXiv:1912.02239, for families of
points): for every `r` there is a constant `c` such that in every convexity space with Radon number
at most `r` and for every `k ≥ 1` the members of every family of `c k` points, which may coincide,
can be divided into `k` parts whose hulls have a common point. -/
theorem exists_partitionBound_mul (r : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ {X : Type u} {C : Convex.ClosureSpace X}, C.radonNumber 2 ≤ r →
      ∀ k, 0 < k → PartitionBound C k (c * k) := by
  classical
  -- it suffices to treat `r ≥ 2`
  set R := max r 2 with hR
  set m := colorfulHellyNumber R with hm
  have hm0 : 0 < m := colorfulHellyNumber_pos (le_max_right _ _)
  set a := R ^ Nat.clog 2 m with ha
  have ha0 : 0 < a := pow_pos (two_pos.trans_le (le_max_right _ _)) _
  have hma : (0 : ℝ) < 1 / ((m * a : ℕ) : ℝ) ^ (m * a) := by
    have : 0 < m * a := Nat.mul_pos hm0 ha0
    positivity
  obtain ⟨β, hβ, hF⟩ := exists_hasFractionalHelly_of_radonNumber_le.{u} (r := R) (m := m) le_rfl hma
  set β' := min β (1 / (m * a).choose a) with hβ'
  have hβ'0 : 0 < β' := lt_min hβ (by
    have : 0 < (m * a).choose a := Nat.choose_pos (Nat.le_mul_of_pos_left a hm0)
    positivity)
  refine ⟨⌈a ^ 2 / β'⌉₊ + a, by omega, fun {X C} hr k hk => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (⌈a ^ 2 / β'⌉₊ + a) * k := ⟨_, rfl⟩
  rw [← hn]
  intro x
  have hrR : C.radonNumber 2 ≤ R := hr.trans (by exact_mod_cast le_max_left _ _)
  have hsel : HasSelection C.sets a β' :=
    (partitionBound_pow_clog hrR hm0).hasSelection hm0 (hF hrR)
  have han : a ≤ n := hn ▸ (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hk)
  obtain ⟨z, hz⟩ := hsel x han
  let H : Finset (Finset (Fin n)) := {S | #S = a ∧ ∀ A ∈ C.sets, (∀ i ∈ S, x i ∈ A) → z ∈ A}
  have hzH : β' * n.choose a ≤ #H := by
    refine hz.trans_eq ?_
    rw [← Set.ncard_coe_finset]
    simp [H]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk
  obtain ⟨P, hPH, hPd⟩ := exists_pairwiseDisjoint_of_lt_card (k := k) ha0 H
    (fun S hS => (mem_filter.1 hS).2.1) (by
      rw [Fintype.card_fin]
      have h1 : (n : ℝ) * (n - 1).choose (a - 1) = n.choose a * a := by
        obtain ⟨n', hn'⟩ := Nat.exists_eq_add_one.2 (ha0.trans_le han)
        obtain ⟨a', ha'⟩ := Nat.exists_eq_add_one.2 ha0
        rw [hn', ha']
        exact_mod_cast Nat.add_one_mul_choose_eq n' a'
      have h2 : (0 : ℝ) < (n - 1).choose (a - 1) := by
        exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right han 1)
      have h3 : (a : ℝ) ^ 2 * k < β' * n := by
        have h4 : (a : ℝ) ^ 2 ≤ β' * ⌈a ^ 2 / β'⌉₊ := by
          rw [← div_le_iff₀' hβ'0]
          exact Nat.le_ceil _
        have h5 : (0 : ℝ) < a := by exact_mod_cast ha0
        have h6 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        rw [hn]
        push_cast
        nlinarith [mul_pos hβ'0 h5, mul_nonneg (mul_pos hβ'0 h5).le h6,
          mul_le_mul_of_nonneg_right h4 h6, pow_pos h5 2]
      have h7 : (0 : ℝ) < a := by exact_mod_cast ha0
      have h8 : (k * a * (n - 1).choose (a - 1) : ℝ) < #H := by
        refine lt_of_lt_of_le (lt_of_mul_lt_mul_right ?_ h7.le) hzH
        calc (k * a * (n - 1).choose (a - 1) : ℝ) * a
            = a ^ 2 * k * (n - 1).choose (a - 1) := by ring
          _ < β' * n * (n - 1).choose (a - 1) := mul_lt_mul_of_pos_right h3 h2
          _ = _ := by rw [mul_assoc, h1, mul_assoc]
      exact_mod_cast h8)
  refine ⟨fun i => if hi : ∃ j, i ∈ P j then hi.choose else 0, z, Set.mem_iInter.2 fun j => ?_⟩
  refine (mem_filter.1 (hPH j)).2.2 _ (C.hull_mem _) fun i hi => C.subset_hull _
    (Set.mem_image_of_mem x ?_)
  have hi' : ∃ j, i ∈ P j := ⟨j, hi⟩
  simp only [Set.mem_preimage, dite_eq_left hi', Set.mem_singleton_iff]
  by_contra hne
  exact disjoint_left.1 (hPd hne) hi'.choose_spec hi

/-- **Radon numbers grow linearly** (Theorem 1 of D. Pálvölgyi, arXiv:1912.02239), in terms of the
partition numbers: there is a function `c` such that `r_k ≤ c(r) k` for all `k ≥ 1` in every
convexity space with Radon number at most `r`. The points of the families may coincide. -/
theorem exists_partitionNumber_le_mul :
    ∃ c : ℕ → ℕ, ∀ {X : Type u} (C : Convex.ClosureSpace X) (r : ℕ), C.radonNumber 2 ≤ r →
      ∀ k, 0 < k → partitionNumber C k ≤ (c r * k : ℕ) := by
  choose c _ hc using exists_partitionBound_mul.{u}
  exact ⟨c, fun C r hr k hk => (partitionNumber_le_iff hk).2 (hc r hr k hk)⟩

/-- **Radon numbers grow linearly** (Theorem 1 of D. Pálvölgyi, arXiv:1912.02239), for sets of
points: there is a function `c` such that in every convexity space with Radon number at most `r` and
for every `k ≥ 1` any set of at least `c(r) k` points can be divided into `k` parts whose hulls have
a common point. -/
theorem exists_radonNumber_le_mul :
    ∃ c : ℕ → ℕ, ∀ {X : Type u} (C : Convex.ClosureSpace X) (r : ℕ), C.radonNumber 2 ≤ r →
      ∀ k, 0 < k → C.radonNumber k ≤ (c r * k : ℕ) := by
  obtain ⟨c, hc⟩ := exists_partitionNumber_le_mul.{u}
  exact ⟨c, fun C r hr k hk => (radonNumber_le_partitionNumber hk).trans (hc C r hr k hk)⟩

end AbstractConvexity

end TopComb
