module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Families of 2-intervals with large piercing number

A 2-interval is the union of two closed intervals of the real line. By theorems of G. Tardos and
T. Kaiser, `2k` points suffice to pierce a finite family of 2-intervals with one component in
`(0, 1)` and one component in `(1, 2)`, if there are no `k + 1` pairwise disjoint members, and `3k`
points suffice for all finite families of 2-intervals without `k + 1` pairwise disjoint members.
This file contains families which show that both numbers are best possible.

* `TopComb.exists_separated_twoIntervals`: for every `k` there is a family of `3k` separated
  2-intervals with at most `k` pairwise disjoint members that is not pierced by fewer than `2k`
  points.
* `TopComb.exists_twoIntervals`: for every `k` there is a family of 2-intervals with at most `k`
  pairwise disjoint members that is not pierced by fewer than `3k` points.

Both families consist of `k` disjoint copies of a family of pairwise intersecting 2-intervals.
-/

@[expose] public section

open Finset

namespace TopComb

/-- The union of `k` families `G j` of pairwise intersecting sets, such that at least `m` points are
necessary to pierce `G j` and the members of `G j` are contained in disjoint sets `D j`. -/
private theorem exists_of_blocks {ι : Type*} [Fintype ι] [Nonempty ι] {k m : ℕ}
    (G : Fin k → ι → Set ℝ) (D : Fin k → Set ℝ) (hGD : ∀ j i, G j i ⊆ D j)
    (hD : ∀ j j' x, x ∈ D j → x ∈ D j' → j = j') (hint : ∀ j i i', (G j i ∩ G j i').Nonempty)
    (hm : ∀ (j) (S : Finset ℝ), (∀ i, ∃ s ∈ S, s ∈ G j i) → m ≤ #S) :
    ∃ F : Finset (Set ℝ), (∀ h ∈ F, ∃ j i, h = G j i) ∧ #F ≤ k * Fintype.card ι ∧
      (∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → #M ≤ k) ∧
      (∃ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id ∧ #M = k) ∧
      ∀ S : Finset ℝ, (∀ h ∈ F, ∃ s ∈ S, s ∈ h) → m * k ≤ #S := by
  classical
  have hdisj : ∀ {j j'}, j ≠ j' → ∀ i i', Disjoint (G j i) (G j' i') := fun hjj i i' =>
    Set.disjoint_left.mpr fun x hx hx' => hjj (hD _ _ x (hGD _ i hx) (hGD _ i' hx'))
  refine ⟨univ.image fun q : Fin k × ι => G q.1 q.2, fun h hh => ?_, ?_, fun M hM hMd => ?_, ?_,
    fun S hS => ?_⟩
  · obtain ⟨q, -, rfl⟩ := mem_image.mp hh
    exact ⟨q.1, q.2, rfl⟩
  · exact card_image_le.trans_eq (by rw [card_univ, Fintype.card_prod, Fintype.card_fin])
  · have h1 : ∀ h ∈ M, ∃ q : Fin k × ι, G q.1 q.2 = h := fun h hh => by
      obtain ⟨q, -, hq⟩ := mem_image.mp (hM hh)
      exact ⟨q, hq⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · exact (card_eq_zero.mpr (eq_empty_of_forall_notMem fun h hh => (h1 h hh).choose.1.elim0)).le
    have : NeZero k := ⟨hk.ne'⟩
    choose! q hq using h1
    refine (card_le_card_of_injOn (t := (univ : Finset (Fin k))) (fun h => (q h).1)
      (fun _ _ => mem_coe.mpr (mem_univ _)) fun h hh h' hh' hhh => ?_).trans_eq (by simp)
    by_contra hne
    obtain ⟨x, hx, hx'⟩ := hint (q h).1 (q h).2 (q h').2
    simp only at hhh
    rw [hq h hh] at hx
    rw [hhh, hq h' hh'] at hx'
    exact Set.disjoint_left.mp (hMd hh hh' hne) hx hx'
  · let i₀ : ι := Classical.arbitrary ι
    have hinj : Function.Injective fun j => G j i₀ := fun j j' hjj => by
      by_contra hne
      obtain ⟨x, hx, -⟩ := hint j i₀ i₀
      have hx' : x ∈ G j' i₀ := by rwa [← show G j i₀ = G j' i₀ from hjj]
      exact Set.disjoint_left.mp (hdisj hne i₀ i₀) hx hx'
    refine ⟨univ.image fun j => G j i₀, fun h hh => ?_, fun h hh h' hh' hne => ?_, ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨(j, i₀), mem_univ _, rfl⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hh)
      obtain ⟨j', -, rfl⟩ := mem_image.mp (mem_coe.mp hh')
      exact hdisj (fun h : j = j' => hne (by rw [h])) i₀ i₀
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  · have h1 : ∀ j, m ≤ #{s ∈ S | s ∈ D j} := fun j => hm j _ fun i => by
      obtain ⟨s, hs, hsi⟩ := hS _ (mem_image.mpr ⟨(j, i), mem_univ _, rfl⟩)
      exact ⟨s, mem_filter.mpr ⟨hs, hGD j i hsi⟩, hsi⟩
    calc m * k = ∑ _j : Fin k, m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm]
      _ ≤ ∑ j, #{s ∈ S | s ∈ D j} := sum_le_sum fun j _ => h1 j
      _ = #(univ.biUnion fun j => {s ∈ S | s ∈ D j}) := (card_biUnion fun j _ j' _ hjj =>
          disjoint_left.mpr fun x hx hx' =>
            hjj (hD j j' x (mem_filter.mp hx).2 (mem_filter.mp hx').2)).symm
      _ ≤ #S := card_le_card (biUnion_subset.mpr fun j _ => filter_subset _ _)

/-- **Tardos's theorem on 2-intervals is best possible**, the lower bound `f(2, k) ≥ 2k` of
Theorem 1.2 of G. Tardos, *Transversals of 2-intervals, a topological approach* (1995). For every
`k` there is a family of at most `3k` sets of the form `[a, b] ∪ [c, d]` with `[a, b] ⊆ (0, 1)` and
`[c, d] ⊆ (1, 2)`, such that the maximal number of pairwise disjoint members is `k`, and every set
of points that meets all members has at least `2k` elements. -/
theorem exists_separated_twoIntervals (k : ℕ) :
    ∃ F : Finset (Set ℝ), (∀ h ∈ F, ∃ a b c d : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < c ∧ c ≤ d ∧ d < 2 ∧
        h = Set.Icc a b ∪ Set.Icc c d) ∧ #F ≤ k * 3 ∧
      (∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → #M ≤ k) ∧
      (∃ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id ∧ #M = k) ∧
      ∀ S : Finset ℝ, (∀ h ∈ F, ∃ s ∈ S, s ∈ h) → 2 * k ≤ #S := by
  -- The points `a j < b j` in the interval `(0, 1)`.
  let a : Fin k → ℝ := fun j => (2 * j + 1) / (2 * k + 2)
  let b : Fin k → ℝ := fun j => (2 * j + 2) / (2 * k + 2)
  have hk : (0 : ℝ) < 2 * k + 2 := by positivity
  have ha0 : ∀ j, 0 < a j := fun j => by simp only [a]; positivity
  have hab : ∀ j, a j < b j := fun j => div_lt_div_of_pos_right (by linarith) hk
  have hba : ∀ j j' : Fin k, j < j' → b j < a j' := fun j j' h => by
    have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    exact div_lt_div_of_pos_right (by linarith) hk
  have hb1 : ∀ j, b j < 1 := fun j => by
    have h1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
    exact (div_lt_one hk).mpr (by linarith)
  let G : Fin k → Fin 3 → Set ℝ := fun j =>
    ![Set.Icc (a j) (a j) ∪ Set.Icc (1 + a j) (1 + a j),
      Set.Icc (a j) (a j) ∪ Set.Icc (1 + b j) (1 + b j),
      Set.Icc (b j) (b j) ∪ Set.Icc (1 + a j) (1 + b j)]
  let D : Fin k → Set ℝ := fun j => Set.Icc (a j) (b j) ∪ Set.Icc (1 + a j) (1 + b j)
  have hlt : ∀ j j' : Fin k, j < j' → ∀ x, x ∈ D j → x ∈ D j' → False := by
    intro j j' h x hx hx'
    have h1 := hba j j' h
    have h2 := hb1 j
    have h3 := hb1 j'
    have h4 := ha0 j
    have h5 := ha0 j'
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hx' with ⟨hx3, hx4⟩ | ⟨hx3, hx4⟩ <;> linarith
  have hGD : ∀ j i, G j i ⊆ D j := fun j i => by
    have h5 := (hab j).le
    have h6 : 1 + a j ≤ 1 + b j := by linarith
    fin_cases i
    · exact Set.union_subset_union (Set.Icc_subset_Icc le_rfl h5) (Set.Icc_subset_Icc le_rfl h6)
    · exact Set.union_subset_union (Set.Icc_subset_Icc le_rfl h5) (Set.Icc_subset_Icc h6 le_rfl)
    · exact Set.union_subset_union (Set.Icc_subset_Icc h5 le_rfl) subset_rfl
  have hD : ∀ j j' x, x ∈ D j → x ∈ D j' → j = j' := fun j j' x hx hx' => by
    rcases lt_trichotomy j j' with h | h | h
    · exact (hlt j j' h x hx hx').elim
    · exact h
    · exact (hlt j' j h x hx' hx).elim
  have hint : ∀ j i i', (G j i ∩ G j i').Nonempty := fun j i i' => by
    have h5 := (hab j).le
    have h6 : 1 + a j ≤ 1 + b j := by linarith
    have hA : ∀ x : ℝ, x ∈ Set.Icc x x := fun x => ⟨le_rfl, le_rfl⟩
    have h01 : a j ∈ G j 0 ∩ G j 1 := ⟨Or.inl (hA _), Or.inl (hA _)⟩
    have h02 : 1 + a j ∈ G j 0 ∩ G j 2 := ⟨Or.inr (hA _), Or.inr ⟨le_rfl, h6⟩⟩
    have h12 : 1 + b j ∈ G j 1 ∩ G j 2 := ⟨Or.inr (hA _), Or.inr ⟨h6, le_rfl⟩⟩
    fin_cases i <;> fin_cases i'
    · exact ⟨_, h01.1, h01.1⟩
    · exact ⟨_, h01⟩
    · exact ⟨_, h02⟩
    · exact ⟨_, h01.2, h01.1⟩
    · exact ⟨_, h01.2, h01.2⟩
    · exact ⟨_, h12⟩
    · exact ⟨_, h02.2, h02.1⟩
    · exact ⟨_, h12.2, h12.1⟩
    · exact ⟨_, h02.2, h02.2⟩
  have hm : ∀ (j) (S : Finset ℝ), (∀ i, ∃ s ∈ S, s ∈ G j i) → 2 ≤ #S := fun j S hS => by
    -- No point belongs to all three sets.
    by_contra hcon
    have h5 := hab j
    have h6 := hb1 j
    have h7 := ha0 j
    obtain ⟨s, hs, hs0⟩ := hS 0
    obtain ⟨t, ht, ht1⟩ := hS 1
    obtain ⟨u, hu, hu2⟩ := hS 2
    have hone := card_le_one.mp (by omega : #S ≤ 1)
    rw [hone t ht s hs] at ht1
    rw [hone u hu s hs] at hu2
    rcases hs0 with ⟨h8, h9⟩ | ⟨h8, h9⟩ <;> rcases ht1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
      rcases hu2 with ⟨h12, h13⟩ | ⟨h12, h13⟩ <;> linarith
  obtain ⟨F, hF, hFc, h1, h2, h3⟩ := exists_of_blocks G D hGD hD hint hm
  refine ⟨F, fun h hh => ?_, by simpa using hFc, h1, h2, h3⟩
  obtain ⟨j, i, rfl⟩ := hF h hh
  have h4 := ha0 j
  have h5 := hab j
  have h6 := hb1 j
  fin_cases i
  · exact ⟨a j, a j, 1 + a j, 1 + a j, h4, le_rfl, by linarith, by linarith, le_rfl, by linarith,
      rfl⟩
  · exact ⟨a j, a j, 1 + b j, 1 + b j, h4, le_rfl, by linarith, by linarith, le_rfl, by linarith,
      rfl⟩
  · exact ⟨b j, b j, 1 + a j, 1 + b j, by linarith, le_rfl, by linarith, by linarith, by linarith,
      by linarith, rfl⟩

/-- The end points of ten 2-intervals. -/
private def endPoints : Fin 10 → ℕ × ℕ × ℕ × ℕ :=
  ![(0, 1, 3, 3), (0, 0, 2, 3), (1, 1, 3, 5), (1, 3, 5, 5), (0, 0, 4, 5), (2, 3, 4, 5),
    (1, 2, 3, 4), (0, 2, 4, 4), (0, 2, 5, 5), (1, 2, 4, 5)]

private def IsIn (t : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Prop :=
  (e.1 ≤ t ∧ t ≤ e.2.1) ∨ (e.2.2.1 ≤ t ∧ t ≤ e.2.2.2)

private instance (t : ℕ) (e : ℕ × ℕ × ℕ × ℕ) : Decidable (IsIn t e) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem endPoints_lt : ∀ i, (endPoints i).1 ≤ (endPoints i).2.1 ∧
    (endPoints i).2.1 < (endPoints i).2.2.1 ∧ (endPoints i).2.2.1 ≤ (endPoints i).2.2.2 ∧
      (endPoints i).2.2.2 < 6 := by decide

private theorem endPoints_inter : ∀ i i', ∃ t : Fin 6, IsIn t (endPoints i) ∧
    IsIn t (endPoints i') := by decide

private theorem endPoints_pierce : ∀ T : Finset (Fin 6), (∀ i, ∃ t ∈ T, IsIn t (endPoints i)) →
    3 ≤ #T := by decide

/-- **The bound `3k` for 2-intervals is best possible**, a statement of T. Kaiser, *Transversals of
d-intervals* (1997). For every `k` there is a finite family of unions of two disjoint closed
intervals of the real line such that the maximal number of pairwise disjoint members is `k`, and
every set of points that meets all members has at least `3k` elements. -/
theorem exists_twoIntervals (k : ℕ) :
    ∃ F : Finset (Set ℝ), (∀ h ∈ F, ∃ a b c d : ℝ, a ≤ b ∧ b < c ∧ c ≤ d ∧
        h = Set.Icc a b ∪ Set.Icc c d) ∧ #F ≤ k * 10 ∧
      (∀ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id → #M ≤ k) ∧
      (∃ M ⊆ F, (M : Set (Set ℝ)).PairwiseDisjoint id ∧ #M = k) ∧
      ∀ S : Finset ℝ, (∀ h ∈ F, ∃ s ∈ S, s ∈ h) → 3 * k ≤ #S := by
  classical
  let G : Fin k → Fin 10 → Set ℝ := fun j i =>
    Set.Icc (6 * j + (endPoints i).1 : ℝ) (6 * j + (endPoints i).2.1) ∪
      Set.Icc (6 * j + (endPoints i).2.2.1 : ℝ) (6 * j + (endPoints i).2.2.2)
  let D : Fin k → Set ℝ := fun j => Set.Ico (6 * j : ℝ) (6 * j + 6)
  have hlt : ∀ j j' : Fin k, j < j' → ∀ x, x ∈ D j → x ∈ D j' → False := by
    intro j j' h x hx hx'
    have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
    linarith [hx.2, hx'.1]
  have hcast : ∀ i, ((endPoints i).1 : ℝ) ≤ (endPoints i).2.1 ∧
      ((endPoints i).2.1 : ℝ) < (endPoints i).2.2.1 ∧
      ((endPoints i).2.2.1 : ℝ) ≤ (endPoints i).2.2.2 ∧ ((endPoints i).2.2.2 : ℝ) < 6 := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := endPoints_lt i
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩
  have hGD : ∀ j i, G j i ⊆ D j := fun j i => by
    obtain ⟨h4, h5, h6, h7⟩ := hcast i
    have h8 : (0 : ℝ) ≤ (endPoints i).1 := Nat.cast_nonneg _
    rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) <;> constructor <;> linarith
  have hD : ∀ j j' x, x ∈ D j → x ∈ D j' → j = j' := fun j j' x hx hx' => by
    rcases lt_trichotomy j j' with h | h | h
    · exact (hlt j j' h x hx hx').elim
    · exact h
    · exact (hlt j' j h x hx' hx).elim
  have hint : ∀ j i i', (G j i ∩ G j i').Nonempty := fun j i i' => by
    obtain ⟨t, h4, h5⟩ := endPoints_inter i i'
    have key : ∀ i, IsIn t (endPoints i) → (6 * j + (t : ℕ) : ℝ) ∈ G j i := by
      rintro i (⟨h6, h7⟩ | ⟨h6, h7⟩)
      · exact Or.inl ⟨by gcongr, by gcongr⟩
      · exact Or.inr ⟨by gcongr, by gcongr⟩
    exact ⟨_, key i h4, key i' h5⟩
  have hm : ∀ (j) (S : Finset ℝ), (∀ i, ∃ s ∈ S, s ∈ G j i) → 3 ≤ #S := fun j S hS => by
    -- The integral parts of the points in `S` meet the corresponding sets of integers.
    let T : Finset (Fin 6) := {t | ∃ s ∈ S, ⌊s⌋ = 6 * (j : ℤ) + (t : ℕ)}
    have hTS : #T ≤ #S := by
      have h4 : ∀ t ∈ T, ∃ s ∈ S, ⌊s⌋ = 6 * (j : ℤ) + (t : ℕ) := fun t ht => (mem_filter.mp ht).2
      choose! f hf hft using h4
      refine card_le_card_of_injOn f hf fun t ht t' ht' htt => ?_
      have h5 := hft t ht
      rw [htt, hft t' ht'] at h5
      exact Fin.ext (by omega)
    refine (endPoints_pierce T fun i => ?_).trans hTS
    obtain ⟨s, hs, hsi⟩ := hS i
    obtain ⟨h4, h5, h6, h7⟩ := endPoints_lt i
    have hfloor : ∀ u v : ℕ, v < 6 → s ∈ Set.Icc (6 * j + u : ℝ) (6 * j + v) →
        ∃ t : Fin 6, t ∈ T ∧ u ≤ t.val ∧ t.val ≤ v := by
      rintro u v hv ⟨h8, h9⟩
      have h10 : 6 * (j : ℤ) + u ≤ ⌊s⌋ := Int.le_floor.mpr (by push_cast; exact h8)
      have h11 : ⌊s⌋ ≤ 6 * (j : ℤ) + v := by
        have h12 := (Int.floor_le s).trans h9
        exact_mod_cast h12
      refine ⟨⟨(⌊s⌋ - 6 * (j : ℤ)).toNat, by omega⟩, mem_filter.mpr ⟨mem_univ _, s, hs, ?_⟩, ?_, ?_⟩
      all_goals
        simp only
        omega
    rcases hsi with hsi | hsi
    · obtain ⟨t, ht, h8, h9⟩ := hfloor _ _ (by omega) hsi
      exact ⟨t, ht, Or.inl ⟨h8, h9⟩⟩
    · obtain ⟨t, ht, h8, h9⟩ := hfloor _ _ h7 hsi
      exact ⟨t, ht, Or.inr ⟨h8, h9⟩⟩
  obtain ⟨F, hF, hFc, h1, h2, h3⟩ := exists_of_blocks G D hGD hD hint hm
  refine ⟨F, fun h hh => ?_, by simpa using hFc, h1, h2, h3⟩
  obtain ⟨j, i, rfl⟩ := hF h hh
  obtain ⟨h4, h5, h6, -⟩ := hcast i
  exact ⟨_, _, _, _, by linarith, by linarith, by linarith, rfl⟩

end TopComb
