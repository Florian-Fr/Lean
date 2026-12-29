module

public import TopComb.RadonPartitions.Product
import TopComb.RadonPartitions.DisjointPairs

/-!
# The Radon number of axis-parallel boxes

Eckhoff's theorem: `q` points in `ℝ^n` always have a partition into two parts whose bounding boxes
meet if and only if `2 n < C(q, ⌊q / 2⌋)`. So the Radon number of the convexity space of
axis-parallel boxes in `ℝ^n` is the least such `q`.

* `not_isRadonPart_real_iff`: the partitions that are not Radon partitions on the line.
* `radonNumber_boxConvexity_le_iff`: the theorem.
* `isLeast_radonNumber_boxConvexity`: the Radon number as a least element.

For the upper bound, each coordinate order separates at most two of the sets with `⌊q / 2⌋`
elements from their complements. For the lower bound, the sets with `⌊q / 2⌋` elements are arranged
in `n` disjoint pairs, and each pair gives one coordinate.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset

namespace TopComb.RadonPartitions

variable {ι : Type*}

/-- On the line, `A` and its complement do not form a Radon partition if and only if one of these
sets lies strictly to the left of the other one. -/
theorem not_isRadonPart_real_iff [Fintype ι] {p : ι → ℝ} {A : Finset ι} :
    ¬ IsRadonPart p A ↔ (∀ a ∈ A, ∀ b ∉ A, p b < p a) ∨ ∀ a ∈ A, ∀ b ∉ A, p a < p b := by
  classical
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := not_isRadonPart_iff.1 h
    have h1 : ∀ k, φ ((1 : ℝ), p k) = φ (1, 0) + p k * φ (0, 1) := fun k ↦ by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    have h2 : ∀ a ∈ A, 0 < φ (1, 0) + p a * φ (0, 1) := fun a ha ↦ by
      simpa [patternSign, ha, h1] using hφ a
    have h3 : ∀ b ∉ A, φ (1, 0) + p b * φ (0, 1) < 0 := fun b hb ↦ by
      have := hφ b
      simp only [patternSign, hb, decide_false, h1] at this
      simp only [Bool.false_eq_true, ite_false] at this
      linarith
    rcases le_total 0 (φ ((0 : ℝ), (1 : ℝ))) with h4 | h4
    · refine .inl fun a ha b hb ↦ lt_of_not_ge fun hab ↦ ?_
      nlinarith [h2 a ha, h3 b hb, mul_le_mul_of_nonneg_right hab h4]
    · refine .inr fun a ha b hb ↦ lt_of_not_ge fun hab ↦ ?_
      nlinarith [h2 a ha, h3 b hb, mul_le_mul_of_nonpos_right hab h4]
  · rintro h ⟨x, hx, hx'⟩
    have hne : A.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      simp at hx
    rcases h with h | h
    · obtain ⟨a, ha, hmin⟩ := exists_min_image A p hne
      have h1 : x ∈ Set.Ici (p a) := by
        refine convexHull_min ?_ (convex_Ici _) hx
        rintro _ ⟨k, hk, rfl⟩
        exact hmin k hk
      have h2 : x ∈ Set.Iio (p a) := by
        refine convexHull_min ?_ (convex_Iio _) hx'
        rintro _ ⟨k, hk, rfl⟩
        exact h a ha k hk
      exact not_lt.2 h1 h2
    · obtain ⟨a, ha, hmax⟩ := exists_max_image A p hne
      have h1 : x ∈ Set.Iic (p a) := by
        refine convexHull_min ?_ (convex_Iic _) hx
        rintro _ ⟨k, hk, rfl⟩
        exact hmax k hk
      have h2 : x ∈ Set.Ioi (p a) := by
        refine convexHull_min ?_ (convex_Ioi _) hx'
        rintro _ ⟨k, hk, rfl⟩
        exact h a ha k hk
      exact not_lt.2 h1 h2

/-- Two sets of the same size that lie strictly to the right of their complements are equal. -/
theorem eq_of_forall_lt {p : ι → ℝ} {A B : Finset ι} (hAB : #A = #B)
    (hA : ∀ a ∈ A, ∀ b ∉ A, p b < p a) (hB : ∀ a ∈ B, ∀ b ∉ B, p b < p a) : A = B := by
  classical
  by_contra h
  obtain ⟨a, ha, haB⟩ := not_subset.1 fun h' ↦ h (eq_of_subset_of_card_le h' hAB.ge)
  obtain ⟨b, hb, hbA⟩ := not_subset.1 fun h' ↦ h (eq_of_subset_of_card_le h' hAB.le).symm
  exact lt_asymm (hA a ha b hbA) (hB b hb a haB)

/-- **A line separates at most two sets of a given size**: at most two sets with `m` elements do not
form a Radon partition with their complements. -/
theorem card_filter_not_isRadonPart_le_two [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (m : ℕ)
    [DecidablePred (IsRadonPart p)] :
    #((powersetCard m univ).filter fun A ↦ ¬ IsRadonPart p A) ≤ 2 := by
  classical
  have h : (powersetCard m univ).filter (fun A ↦ ¬ IsRadonPart p A) ⊆
      (powersetCard m univ).filter (fun A ↦ ∀ a ∈ A, ∀ b ∉ A, p b < p a) ∪
        (powersetCard m univ).filter fun A ↦ ∀ a ∈ A, ∀ b ∉ A, p a < p b := by
    intro A hA
    rw [mem_filter, not_isRadonPart_real_iff] at hA
    rw [mem_union, mem_filter, mem_filter]
    tauto
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_ : _ ≤ 1 + 1))
  · refine card_le_one.2 fun A hA B hB ↦ ?_
    rw [mem_filter, mem_powersetCard] at hA hB
    exact eq_of_forall_lt (hA.1.2.trans hB.1.2.symm) hA.2 hB.2
  · refine card_le_one.2 fun A hA B hB ↦ ?_
    rw [mem_filter, mem_powersetCard] at hA hB
    exact eq_of_forall_lt (p := fun k ↦ -p k) (hA.1.2.trans hB.1.2.symm)
      (fun a ha b hb ↦ neg_lt_neg (hA.2 a ha b hb)) fun a ha b hb ↦ neg_lt_neg (hB.2 a ha b hb)

/-- **Points without a common Radon partition of the coordinates**: if `C(q, ⌊q / 2⌋) ≤ 2 n`, then
there are `q` points in `ℝ^n` such that every partition into two parts is separated by a
coordinate. -/
theorem exists_forall_exists_not_isRadonPart [Fintype ι] {n : ℕ}
    (hn : (Fintype.card ι).choose (Fintype.card ι / 2) ≤ 2 * n) :
    ∃ x : ι → Fin n → ℝ, ∀ A : Finset ι, ∃ j, ¬ IsRadonPart (fun k ↦ x k j) A := by
  classical
  obtain ⟨A, B, hAB, hcov⟩ := exists_disjoint_pairs hn
  obtain ⟨Φ, hΦ, hchain⟩ := exists_chain_map (α := ι) (p := Fintype.card ι / 2) (by lia)
  -- The number of the sets with extension `C` that contain `k`.
  let c : Finset ι → ι → ℕ := fun C k ↦
    #(univ.filter fun S : Finset ι ↦ #S ≤ Fintype.card ι / 2 ∧ Φ S = C ∧ k ∈ S)
  have hc0 : ∀ C k, k ∉ C → c C k = 0 := fun C k hk ↦ by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun S _ h ↦ hk ?_)
    exact h.2.1 ▸ (hΦ S h.1).1 h.2.2
  have hclt : ∀ S : Finset ι, #S ≤ Fintype.card ι / 2 → ∀ a ∈ S, ∀ b ∉ S,
      c (Φ S) b < c (Φ S) a := by
    intro S hS a ha b hb
    refine card_lt_card ((ssubset_iff_of_subset fun T hT ↦ ?_).2 ⟨S, ?_, ?_⟩)
    · obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hT).2
      refine mem_filter.2 ⟨mem_univ _, h1, h2, ?_⟩
      exact ((hchain T S h1 hS h2).resolve_left fun h ↦ hb (h h3)) ha
    · exact mem_filter.2 ⟨mem_univ _, hS, rfl, ha⟩
    · exact fun h ↦ hb (mem_filter.1 h).2.2.2
  let x : ι → Fin n → ℝ := fun k j ↦ (c (A j) k : ℝ) - c (B j) k
  have key : ∀ S : Finset ι, #S ≤ Fintype.card ι / 2 → ∃ j, ¬ IsRadonPart (fun k ↦ x k j) S := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := hΦ S hS
    obtain ⟨j, hj | hj⟩ := hcov (Φ S) hS2 <;> refine ⟨j, not_isRadonPart_real_iff.2 ?_⟩
    · refine .inl fun a ha b hb ↦ ?_
      have h1 := hclt S hS a ha b hb
      have h2 := hc0 (B j) a (Finset.disjoint_left.1 (hAB j) (hj ▸ hS1 ha))
      rw [hj] at h1
      have h3 : (c (A j) b : ℝ) < c (A j) a := by exact_mod_cast h1
      have h4 : (0 : ℝ) ≤ c (B j) b := Nat.cast_nonneg _
      simp only [x, h2, Nat.cast_zero]
      linarith
    · refine .inr fun a ha b hb ↦ ?_
      have h1 := hclt S hS a ha b hb
      have h2 := hc0 (A j) a (Finset.disjoint_right.1 (hAB j) (hj ▸ hS1 ha))
      rw [hj] at h1
      have h3 : (c (B j) b : ℝ) < c (B j) a := by exact_mod_cast h1
      have h4 : (0 : ℝ) ≤ c (A j) b := Nat.cast_nonneg _
      simp only [x, h2, Nat.cast_zero]
      linarith
  refine ⟨x, fun S ↦ ?_⟩
  by_cases hS : #S ≤ Fintype.card ι / 2
  · exact key S hS
  · obtain ⟨j, hj⟩ := key Sᶜ (by rw [card_compl]; lia)
    exact ⟨j, fun h ↦ hj (isRadonPart_compl_iff.2 h)⟩

/-- **Eckhoff's theorem on the Radon number of boxes** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, Satz 3): for `n ≥ 1`, every `q` points in `ℝ^n` have a partition into two
parts such that the smallest axis-parallel boxes around the parts have a common point, if and only
if `2 n < C(q, ⌊q / 2⌋)`. -/
theorem radonNumber_boxConvexity_le_iff {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    (AbstractConvexity.boxConvexity (Fin n)).radonNumber 2 ≤ q ↔ 2 * n < q.choose (q / 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [boxConvexity_eq, radonNumber_euclideanProduct_le_iff]
  constructor
  · intro h
    by_contra! hq
    obtain ⟨x, hx⟩ := exists_forall_exists_not_isRadonPart (ι := Fin q) (n := n) (by simpa using hq)
    obtain ⟨A, hA⟩ := h x
    obtain ⟨j, hj⟩ := hx A
    exact hj (hA j)
  · intro hq x
    by_contra! hno
    have h1 : powersetCard (q / 2) (univ : Finset (Fin q)) ⊆ univ.biUnion fun j ↦
        (powersetCard (q / 2) univ).filter fun A ↦ ¬ IsRadonPart (fun k ↦ x k j) A := fun A hA ↦ by
      obtain ⟨j, hj⟩ := hno A
      exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨hA, hj⟩⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 2 fun j _ ↦
      card_filter_not_isRadonPart_le_two (fun k ↦ x k j) (q / 2))
    rw [card_powersetCard, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin] at h2
    lia

/-- **The Radon number of boxes** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen
II*, Satz 3): for `n ≥ 1`, the Radon number of the convexity space of axis-parallel boxes in `ℝ^n`
is the least `q` with `2 n < C(q, ⌊q / 2⌋)`. -/
theorem isLeast_radonNumber_boxConvexity {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℕ, (AbstractConvexity.boxConvexity (Fin n)).radonNumber 2 = q ∧
      IsLeast {q : ℕ | 2 * n < q.choose (q / 2)} q := by
  have h := radonNumber_boxConvexity_le_iff hn
  have h1 : 2 * n < (2 * n + 1).choose ((2 * n + 1) / 2) := by
    have := Nat.choose_le_middle 1 (2 * n + 1)
    rw [Nat.choose_one_right] at this
    lia
  obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.1
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ((h _).2 h1))
  refine ⟨q, hq.symm, (h q).1 hq.ge, fun m hm ↦ ?_⟩
  have := (h m).2 hm
  rw [← hq] at this
  exact_mod_cast this

end TopComb.RadonPartitions
