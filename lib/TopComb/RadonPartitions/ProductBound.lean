module

public import PaperLib.Topology.Dimension.GeneralPosition
public import TopComb.RadonPartitions.Product
import Mathlib.Analysis.Convex.KreinMilman
import TopComb.Convex.GenericConfigurations

/-!
# An upper bound for the Radon number of a product by counting

Let `E_1, …, E_k` be real vector spaces of dimensions `n_1, …, n_k ≥ 1`. If `N` points in the
product have no common Radon partition of their projections, then every partition of the `N` indices
is not a Radon partition for one of the projections. The number of partitions that are not Radon
partitions is bounded by the theorem on the least number of Radon partitions. Partitions with a part
of one element are counted separately, since at least `n + 1` points of a generic configuration in
`ℝ^n` do not lie in the convex hull of the other points.

* `card_not_isRadonPart_add_le`: the bound for one configuration.
* `radonNumber_euclideanProduct_le_of_lt`: the bound for the Radon number of the product.
* `two_factors_bound_iff`: for two factors of dimensions `m` and `n` the bound is `m + n + 2`.

## References

* J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen II*, Monatsh. Math. 73 (1969), 7–30.
-/

@[expose] public section

open Finset Module

namespace TopComb.RadonPartitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The set `A` and its complement have at least two elements. -/
def IsBalanced (A : Finset ι) : Prop := 2 ≤ #A ∧ 2 ≤ #Aᶜ

instance : DecidablePred (IsBalanced (ι := ι)) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- A small perturbation of a configuration, into general position, does not create new partitions
that are not Radon partitions. -/
theorem exists_inGeneralPosition_perturbation {n : ℕ} (p : ι → EuclideanSpace ℝ (Fin n)) :
    ∃ p' : ι → EuclideanSpace ℝ (Fin n), EuclideanSpace.InGeneralPosition p' ∧
      ∀ A, ¬ IsRadonPart p A → ¬ IsRadonPart p' A := by
  have h : ∀ A : Finset ι, ∀ᶠ p' in nhds p, ¬ IsRadonPart p A → ¬ IsRadonPart p' A := by
    intro A
    by_cases hA : IsRadonPart p A
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hA h
    obtain ⟨φ, hφ⟩ := not_isRadonPart_iff.1 hA
    have h1 : ∀ᶠ p' in nhds p, ∀ i, 0 < patternSign (decide (i ∈ A)) * φ ((1 : ℝ), p' i) := by
      refine Filter.eventually_all.2 fun i ↦ ?_
      have hc : Continuous fun p' : ι → EuclideanSpace ℝ (Fin n) ↦
          patternSign (decide (i ∈ A)) * φ ((1 : ℝ), p' i) :=
        continuous_const.mul (φ.continuous_of_finiteDimensional.comp
          (continuous_const.prodMk (continuous_apply i)))
      exact hc.continuousAt.eventually_mem (Ioi_mem_nhds (hφ i))
    exact h1.mono fun p' hp' _ ↦ not_isRadonPart_iff.2 ⟨φ, hp'⟩
  obtain ⟨p', hp', h'⟩ := (dense_inGeneralPosition ι n).inter_nhds_nonempty
    (Filter.eventually_all.2 h)
  exact ⟨p', hp', h'⟩

/-- At least `n + 1` points of a configuration of at least `n + 1` points in general position in
`ℝ^n` do not lie in the convex hull of the other points. -/
theorem exists_card_isVertex {n : ℕ} (hn : 1 ≤ n) {p : ι → EuclideanSpace ℝ (Fin n)}
    (hp : EuclideanSpace.InGeneralPosition p) (hι : n + 1 ≤ Fintype.card ι) :
    ∃ V : Finset ι, n + 1 ≤ #V ∧ ∀ i ∈ V, ¬ IsRadonPart p {i} := by
  classical
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have h1 := (hp {i, j} (by rw [card_pair hne]; lia)).injective
    have h2 := @h1 ⟨i, by simp⟩ ⟨j, by simp⟩ hij
    exact hne (congrArg Subtype.val h2)
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (Set.range p) with hK
  have hKc : IsCompact K := (Set.finite_range p).isCompact_convexHull ℝ
  let V : Finset ι := univ.filter fun i ↦ p i ∈ K.extremePoints ℝ
  have hext : K.extremePoints ℝ ⊆ (V.image p : Finset _) := fun x hx ↦ by
    obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset hx
    exact mem_coe.2 (mem_image_of_mem p (mem_filter.2 ⟨mem_univ i, hx⟩))
  have hKV : K ⊆ convexHull ℝ (V.image p : Finset (EuclideanSpace ℝ (Fin n))) := by
    rw [← closure_convexHull_extremePoints hKc (convex_convexHull ℝ _)]
    refine closure_minimal (convexHull_mono hext) ?_
    exact ((V.image p).finite_toSet.isCompact_convexHull ℝ).isClosed
  refine ⟨V, ?_, fun i hi ↦ ?_⟩
  · obtain ⟨T, -, hT⟩ := exists_subset_card_eq (hι.trans_eq (card_univ (α := ι)).symm)
    have h1 : AffineIndependent ℝ ((↑) : ↥(T.image p) → EuclideanSpace ℝ (Fin n)) := by
      have h := (hp T hT.le).range
      have hr : Set.range (fun i : T ↦ p i) = (T.image p : Finset (EuclideanSpace ℝ (Fin n))) := by
        ext x
        simp
      rw [hr] at h
      exact h
    have h2 := h1.card_le_card_of_subset_affineSpan (t := V.image p) fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      exact convexHull_subset_affineSpan _ (hKV (subset_convexHull ℝ _ ⟨i, rfl⟩))
    rwa [card_image_of_injective _ hinj, card_image_of_injective _ hinj, hT] at h2
  · rintro ⟨x, hx, hx'⟩
    rw [coe_singleton, Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] at hx
    subst hx
    have h1 := ((convex_convexHull ℝ _).mem_extremePoints_iff_convex_sdiff.1 (mem_filter.1 hi).2).2
    have h2 : p '' ((({i} : Finset ι) : Set ι)ᶜ) ⊆ K \ {p i} := by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, fun h ↦ hj (by simpa using hinj h)⟩
    exact (convexHull_min h2 h1 hx').2 rfl

/-- The sets with at most one element and their complements. -/
theorem card_unbalanced (hι : 3 ≤ Fintype.card ι) (V : Finset ι) :
    #(({∅, univ} : Finset (Finset ι)) ∪ (V.image (fun i ↦ {i}) ∪ V.image fun i ↦ {i}ᶜ)) =
      2 * (#V + 1) := by
  have h1 : ∀ i : ι, #({i}ᶜ : Finset ι) = Fintype.card ι - 1 := fun i ↦ by
    rw [card_compl, card_singleton]
  have h2 : (∅ : Finset ι) ≠ univ := fun h ↦ by
    have := congrArg card h
    rw [card_empty, card_univ] at this
    lia
  have h3 : #(V.image fun i ↦ ({i}ᶜ : Finset ι)) = #V :=
    card_image_of_injective _ (compl_injective.comp singleton_injective)
  rw [card_union_of_disjoint, card_union_of_disjoint, card_pair h2,
    card_image_of_injective _ singleton_injective, h3]
  · ring
  · refine Finset.disjoint_left.2 fun B hB hB' ↦ ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hB
    obtain ⟨j, -, hj⟩ := mem_image.1 hB'
    have := congrArg card hj
    rw [h1, card_singleton] at this
    lia
  · refine Finset.disjoint_left.2 fun B hB hB' ↦ ?_
    have h3 : #B = 0 ∨ #B = Fintype.card ι := by
      rcases mem_insert.1 hB with rfl | hB
      · exact .inl card_empty
      · exact .inr (by rw [mem_singleton.1 hB, card_univ])
    rcases mem_union.1 hB' with hB' | hB' <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hB'
    · rw [card_singleton] at h3
      lia
    · rw [h1] at h3
      lia

omit [Fintype ι] [DecidableEq ι] in
/-- The empty set does not give a Radon partition. -/
theorem not_isRadonPart_empty {E : Type*} [AddCommGroup E] [Module ℝ E] (p : ι → E) :
    ¬ IsRadonPart p ∅ := fun h ↦ not_nonempty_empty h.nonempty

/-- **Partitions that are not Radon partitions** (J. Eckhoff, *Der Satz von Radon in konvexen
Produktstrukturen II*, formula (10.5)): for `s ≥ n + 2` points in a real vector space of dimension
`n ≥ 1`, consider the sets `A` of indices such that `A` and the complement have at least two
elements and do not form a Radon partition. Their number is at most
`2 ∑_{i ≤ n} C(s - 1, i) - 2 (n + 2)`. -/
theorem card_not_isRadonPart_add_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 ≤ finrank ℝ E) (p : ι → E) [DecidablePred (IsRadonPart p)]
    (hι : finrank ℝ E + 2 ≤ Fintype.card ι) :
    #(univ.filter fun A : Finset ι ↦ IsBalanced A ∧ ¬ IsRadonPart p A) + 2 * (finrank ℝ E + 2) ≤
      2 * ∑ i ∈ range (finrank ℝ E + 1), (Fintype.card ι - 1).choose i := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by lia)
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  obtain ⟨p', hp', hpp'⟩ := exists_inGeneralPosition_perturbation fun i ↦ e.toLinearMap (p i)
  obtain ⟨V, hV, hVp⟩ := exists_card_isVertex hE hp' (by lia)
  -- The number of all sets that do not give a Radon partition of `p'`.
  have h1 : #(univ.filter fun A : Finset ι ↦ ¬ IsRadonPart p' A) =
      2 * ∑ i ∈ range (finrank ℝ E + 1), (Fintype.card ι - 1).choose i := by
    have h2 := (card_linearSignPatterns_eq_iff (V := ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)))
      (d := finrank ℝ E + 1) (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; lia)
      fun i ↦ ((1 : ℝ), p' i)).2 (isLinearGeneralPosition_iff.2 hp')
    have h3 := two_mul_card_radonPartitions_add p'
    have h4 := card_filter_add_card_filter_not (s := (univ : Finset (Finset ι))) (IsRadonPart p')
    rw [card_univ, Fintype.card_finset, ← two_mul_card_radonPartitions] at h4
    lia
  rw [← h1]
  let W := ({∅, univ} : Finset (Finset ι)) ∪ (V.image (fun i ↦ {i}) ∪ V.image fun i ↦ {i}ᶜ)
  have hW : #W = 2 * (#V + 1) := card_unbalanced (by lia) V
  have hWp : ∀ A ∈ W, ¬ IsRadonPart p' A ∧ ¬ IsBalanced A := by
    intro A hA
    simp only [W, mem_union, mem_insert, mem_singleton, mem_image] at hA
    rcases hA with (rfl | rfl) | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨not_isRadonPart_empty _, fun h ↦ by simpa using h.1⟩
    · refine ⟨fun h ↦ not_isRadonPart_empty p' ?_, fun h ↦ by simpa using h.2⟩
      rw [← isRadonPart_compl_iff, compl_univ] at h
      exact h
    · exact ⟨hVp i hi, fun h ↦ by simpa using h.1⟩
    · exact ⟨fun h ↦ hVp i hi (isRadonPart_compl_iff.1 h), fun h ↦ by simpa using h.2⟩
  have hdisj : Disjoint (univ.filter fun A : Finset ι ↦ IsBalanced A ∧ ¬ IsRadonPart p A) W :=
    Finset.disjoint_left.2 fun A hA hA' ↦ (hWp A hA').2 (mem_filter.1 hA).2.1
  calc _ ≤ #(univ.filter fun A : Finset ι ↦ IsBalanced A ∧ ¬ IsRadonPart p A) + #W := by lia
    _ = _ := (card_union_of_disjoint hdisj).symm
    _ ≤ _ := by
      refine card_le_card fun A hA ↦ mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hA with hA | hA
      · refine hpp' A fun h ↦ (mem_filter.1 hA).2.2 ?_
        exact (isRadonPart_comp_iff e.toLinearMap e.injective).1 h
      · exact (hWp A hA).1

/-- **An upper bound for the Radon number of a product** (J. Eckhoff, *Der Satz von Radon in
konvexen Produktstrukturen II*, Satz 5): let `E i` be `k` real vector spaces of dimensions
`n i ≥ 1`, and let `N ≥ n i + 2` for all `i`. If
`(k - 1) (2 ^ (N - 1) - 1) + N < ∑ f(n i, N) + ∑ n i + k`, then any `N` points in the product of the
spaces `E i` have a common Radon partition of the projections. -/
theorem radonNumber_euclideanProduct_le_of_lt {κ : Type*} [Fintype κ] [Nonempty κ] {E : κ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {N : ℕ}
    (hE : ∀ i, 1 ≤ finrank ℝ (E i)) (hN : ∀ i, finrank ℝ (E i) + 2 ≤ N)
    (h : (Fintype.card κ - 1) * (2 ^ (N - 1) - 1) + N <
      ∑ i, minRadonPartitions (finrank ℝ (E i)) N + ∑ i, finrank ℝ (E i) + Fintype.card κ) :
    (euclideanProduct E).radonNumber 2 ≤ N := by
  classical
  rw [radonNumber_euclideanProduct_le_iff]
  intro x
  by_contra! hno
  have hN3 : 3 ≤ N := by
    have := hE (Classical.arbitrary κ)
    have := hN (Classical.arbitrary κ)
    lia
  have : Nonempty (Fin N) := ⟨⟨0, by lia⟩⟩
  have h1 : 2 ^ N ≤ #(univ.filter fun A : Finset (Fin N) ↦ IsBalanced A) + 2 * (N + 1) := by
    have h2 := card_unbalanced (ι := Fin N) (by simpa using hN3) univ
    rw [card_fin] at h2
    rw [← h2]
    refine le_trans (le_of_eq ?_) (card_union_le _ _)
    rw [show 2 ^ N = #(univ : Finset (Finset (Fin N))) by simp]
    congr 1
    symm
    refine eq_univ_of_forall fun A ↦ ?_
    by_cases hA : IsBalanced A
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hA⟩)
    refine mem_union_right _ ?_
    rw [IsBalanced, not_and_or, not_le, not_le, Nat.lt_succ_iff, Nat.lt_succ_iff,
      card_le_one_iff_subset_singleton, card_le_one_iff_subset_singleton] at hA
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and]
    rcases hA with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases subset_singleton_iff.1 hi with hi | hi
    · exact .inl (.inl hi)
    · exact .inr (.inl ⟨i, hi.symm⟩)
    · exact .inl (.inr (by rwa [compl_eq_empty_iff] at hi))
    · exact .inr (.inr ⟨i, by rw [← hi, compl_compl]⟩)
  have h2 : #(univ.filter fun A : Finset (Fin N) ↦ IsBalanced A) ≤
      ∑ i, #(univ.filter fun A : Finset (Fin N) ↦
        IsBalanced A ∧ ¬ IsRadonPart (fun k ↦ x k i) A) := by
    refine le_trans (card_le_card fun A hA ↦ ?_) card_biUnion_le
    obtain ⟨i, hi⟩ := hno A
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2, hi⟩⟩
  have h3 : ∀ i, #(univ.filter fun A : Finset (Fin N) ↦
      IsBalanced A ∧ ¬ IsRadonPart (fun k ↦ x k i) A) + 2 * finrank ℝ (E i) + 4 +
        2 * minRadonPartitions (finrank ℝ (E i)) N ≤ 2 ^ N := fun i ↦ by
    have h4 := card_not_isRadonPart_add_le (hE i) (fun k ↦ x k i) (by simpa using hN i)
    have h5 := sum_add_minRadonPartitions (n := finrank ℝ (E i)) (s := N) (by lia)
    have h6 : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by lia)]
    rw [Fintype.card_fin] at h4
    lia
  have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) ↦ h3 i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul] at h4
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card κ = k + 1 :=
    ⟨Fintype.card κ - 1, (Nat.sub_add_cancel Fintype.card_pos).symm⟩
  obtain ⟨M, hM⟩ : ∃ M, 2 ^ (N - 1) = M + 1 :=
    ⟨2 ^ (N - 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have h6 : 2 ^ N = 2 * (M + 1) := by rw [← hM, ← pow_succ', Nat.sub_add_cancel (by lia)]
  rw [hk, h6] at h4
  rw [hk, hM] at h
  rw [h6] at h1
  simp only [Nat.add_sub_cancel] at h
  nlinarith

/-- **The bound for two factors** (J. Eckhoff, *Der Satz von Radon in konvexen Produktstrukturen
II*, formula (10.7)): for `k = 2` factors of dimensions `m` and `n`, the inequality in
`radonNumber_euclideanProduct_le_of_lt` holds if and only if `N ≥ m + n + 2`. -/
theorem two_factors_bound_iff {m n N : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmN : m + 2 ≤ N)
    (hnN : n + 2 ≤ N) :
    2 ^ (N - 1) - 1 + N < minRadonPartitions m N + minRadonPartitions n N + (m + n) + 2 ↔
      m + n + 2 ≤ N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by lia⟩
  have h1 := sum_add_minRadonPartitions (n := m) (s := M + 1) (by lia)
  have h2 := sum_add_minRadonPartitions (n := n) (s := M + 1) (by lia)
  rw [Nat.add_sub_cancel] at h1 h2 ⊢
  have hP : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  -- The sum for `n`, read from the other end.
  have h3 : ∑ i ∈ range (n + 1), M.choose i = ∑ i ∈ Ico (M - n) (M + 1), M.choose i := by
    have h := sum_Ico_reflect M.choose 0 (by lia : n + 1 ≤ M + 1)
    rw [show M + 1 - (n + 1) = M - n by lia, Nat.sub_zero] at h
    rw [range_eq_Ico, ← h]
    refine sum_congr rfl fun i hi ↦ (Nat.choose_symm ?_).symm
    rw [mem_Ico] at hi
    lia
  have h4 := Nat.sum_range_choose M
  constructor
  · intro h
    by_contra! hN
    have h5 := sum_range_add_sum_Ico M.choose (by lia : M - n ≤ M + 1)
    have h6 := sum_range_add_sum_Ico M.choose (by lia : M - n ≤ m + 1)
    have h7 : #(Ico (M - n) (m + 1)) * 2 ≤ ∑ i ∈ Ico (M - n) (m + 1), M.choose i := by
      refine card_nsmul_le_sum _ _ 2 fun i hi ↦ ?_
      rw [mem_Ico] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
      obtain ⟨L, rfl⟩ : ∃ L, M = L + 1 := ⟨M - 1, by lia⟩
      rw [Nat.choose_succ_succ]
      exact Nat.add_le_add (Nat.choose_pos (by lia)) (Nat.choose_pos (by lia) : 1 ≤ _)
    rw [Nat.card_Ico] at h7
    lia
  · intro hN
    have h5 := sum_range_add_sum_Ico M.choose (by lia : M - n ≤ M + 1)
    have h6 := sum_range_add_sum_Ico M.choose (by lia : m + 1 ≤ M - n)
    have h7 : #(Ico (m + 1) (M - n)) * 1 ≤ ∑ i ∈ Ico (m + 1) (M - n), M.choose i := by
      refine card_nsmul_le_sum _ _ 1 fun i hi ↦ Nat.choose_pos ?_
      rw [mem_Ico] at hi
      lia
    rw [Nat.card_Ico] at h7
    lia

end TopComb.RadonPartitions
