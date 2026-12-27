module

public import LecturesOnDiscreteGeometry.Chapter10.TransversalsAndPackings
public import TopComb.Convex.MomentHyperplanes
public import TopComb.Piercing.InfiniteFamilies

/-!
# Chapter 10: Lines in general position and infinite systems

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1, pp. 232–235.
-/

public section

open Finset MeasureTheory TopComb TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Lines in general position** (p. 232): `ν = 1` and `τ ≥ n / 2`. Let `L` be a set of `n ≥ 1`
lines in the plane such that any two of them have a common point and no point lies on three of them.
Any two members of the system `L` meet, so `ν(L) = 1`, and `n ≤ 2 k` whenever `τ(L) ≤ k`. Such sets
of lines exist for every `n`. -/
theorem page_232_lines :
    (∀ L : Set (Set (EuclideanSpace ℝ (Fin 2))), L.Finite → L.Nonempty →
      (∀ l ∈ L, ∃ a b c : ℝ, (a, b) ≠ 0 ∧ l = {x | a * x 0 + b * x 1 = c}) →
      (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → (l ∩ l').Nonempty) →
      (∀ x, {l ∈ L | x ∈ l}.ncard ≤ 2) →
      (⟨Set.univ, L, fun _ _ => Set.subset_univ _⟩ : Hypergraph _).matchingNum = 1 ∧
      ∀ k : ℕ, (⟨Set.univ, L, fun _ _ => Set.subset_univ _⟩ : Hypergraph _).vertexCoverNum ≤ k →
        L.ncard ≤ 2 * k) ∧
    ∀ n : ℕ, ∃ L : Set (Set (EuclideanSpace ℝ (Fin 2))), L.ncard = n ∧ L.Finite ∧
      (∀ l ∈ L, ∃ a b c : ℝ, (a, b) ≠ 0 ∧ l = {x | a * x 0 + b * x 1 = c}) ∧
      (∀ l ∈ L, ∀ l' ∈ L, l ≠ l' → (l ∩ l').Nonempty) ∧ ∀ x, {l ∈ L | x ∈ l}.ncard ≤ 2 := by
  classical
  constructor
  · intro L hL hne _ hmeet hthree
    set H : Hypergraph (EuclideanSpace ℝ (Fin 2)) := ⟨Set.univ, L, fun _ _ => Set.subset_univ _⟩
    have hT := page_232_transversal_packing H
    refine ⟨le_antisymm ?_ ?_, fun k hk => ?_⟩
    · by_contra! hlt
      obtain ⟨M, hM, hM2⟩ := (hT.2.2.2 2).1 (Order.add_one_le_of_lt hlt)
      obtain ⟨l, hl, l', hl', hll⟩ := Set.one_lt_encard_iff_nontrivial.1
        (lt_of_lt_of_le (by norm_num) hM2)
      have h1 := (hT.2.2.1 M).1 hM
      exact (hmeet l (h1.1 hl) l' (h1.1 hl') hll).ne_empty (h1.2 l hl l' hl' hll)
    · obtain ⟨l, hl⟩ := hne
      refine (hT.2.2.2 1).2 ⟨{l}, (hT.2.2.1 _).2 ⟨Set.singleton_subset_iff.2 hl, ?_⟩, by simp⟩
      rintro S rfl S' rfl h
      exact (h rfl).elim
    · obtain ⟨N, hN, h⟩ := (hT.2.1 k).1 hk
      have h1 : hL.toFinset ⊆ N.biUnion fun x => hL.toFinset.filter fun l => x ∈ l := by
        intro l hl
        obtain ⟨x, hx, hxl⟩ := h l (hL.mem_toFinset.1 hl)
        exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hl, hxl⟩⟩
      rw [Set.ncard_eq_toFinset_card L hL]
      refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ 2 fun x _ => ?_).trans ?_)
      · refine le_trans (le_of_eq ?_) (hthree x)
        rw [← Set.ncard_coe_finset]
        congr 1
        ext l
        simp
      · rw [mul_comm]
        exact Nat.mul_le_mul_left 2 hN
  · intro n
    let l (t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | WithLp.ofLp x ∈ momentHyperplane 2 t}
    have hl (t : ℝ) : l t = {x | 1 * x 0 + t * x 1 = t ^ 2} := by
      ext x
      simp [l, mem_momentHyperplane, Fin.sum_univ_two]
    have hinj : Function.Injective l := by
      intro s t hst
      have h1 : (WithLp.toLp 2 ![s ^ 2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ l t := by
        rw [← hst, hl]
        simp
      have h2 : (WithLp.toLp 2 ![s ^ 2 - s, 1] : EuclideanSpace ℝ (Fin 2)) ∈ l t := by
        rw [← hst, hl]
        simp
      rw [hl] at h1 h2
      simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      linarith
    let T : Finset ℝ := (range n).image (fun i : ℕ => (i : ℝ))
    have hT : #T = n := by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
    refine ⟨l '' T, ?_, T.finite_toSet.image l, ?_, ?_, fun x => ?_⟩
    · rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, hT]
    · rintro _ ⟨t, -, rfl⟩
      exact ⟨1, t, t ^ 2, by simp, hl t⟩
    · rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩ -
      obtain ⟨x, hx⟩ := exists_forall_mem_momentHyperplane (d := 2) (s := {s, t}) card_le_two
      exact ⟨WithLp.toLp 2 x, hx s (by simp), hx t (by simp)⟩
    · have h1 : {m ∈ l '' T | x ∈ m} = l '' (T.filter fun t => x ∈ l t : Finset ℝ) := by
        ext m
        constructor
        · rintro ⟨⟨t, ht, rfl⟩, hx⟩
          exact ⟨t, mem_coe.2 (mem_filter.2 ⟨ht, hx⟩), rfl⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨⟨t, (mem_filter.1 (mem_coe.1 ht)).1, rfl⟩, (mem_filter.1 (mem_coe.1 ht)).2⟩
      rw [h1, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
      exact card_le_of_forall_mem_momentHyperplane fun t ht => (mem_filter.1 ht).2

open scoped Classical in
/-- **The intervals `[i, ∞)`** (p. 234), `i = 1, 2, …`. For weights `ψ ≥ 0` on finitely many of them
such that the intervals that contain a point have total weight at most `1`, the total weight is at
most `1`, and `1` is attained. No weights on finitely many points, and more generally no finite
Borel measure on the line, give every interval at least the weight `1`. -/
theorem page_234_intervals :
    (∀ ψ : ℕ →₀ ℝ, (∀ i, 0 ≤ ψ i) →
      (∀ x : ℝ, ∑ i ∈ ψ.support with x ∈ Set.Ici (((i : ℕ) : ℝ) + 1), ψ i ≤ 1) →
      ∑ i ∈ ψ.support, ψ i ≤ 1) ∧
    (∃ ψ : ℕ →₀ ℝ, (∀ i, 0 ≤ ψ i) ∧
      (∀ x : ℝ, ∑ i ∈ ψ.support with x ∈ Set.Ici (((i : ℕ) : ℝ) + 1), ψ i ≤ 1) ∧
      ∑ i ∈ ψ.support, ψ i = 1) ∧
    (¬ ∃ w : ℝ →₀ ℝ, IsFractionalTransversal (fun i : ℕ => Set.Ici ((i : ℝ) + 1)) w) ∧
    ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], ¬ ∀ i : ℕ, 1 ≤ μ (Set.Ici ((i : ℝ) + 1)) := by
  refine ⟨fun ψ _ h => ?_, ⟨Finsupp.single 0 1, fun i => ?_, fun x => ?_, ?_⟩, ?_, fun μ _ h => ?_⟩
  · refine le_trans (le_of_eq ?_) (h (ψ.support.sup id + 1 : ℕ))
    rw [filter_true_of_mem fun i hi => ?_]
    have h1 : i ≤ ψ.support.sup id := le_sup (f := id) hi
    simp only [Set.mem_Ici]
    exact_mod_cast Nat.succ_le_succ h1
  · rw [Finsupp.single_apply]
    split_ifs <;> simp
  · rw [Finsupp.support_single _ one_ne_zero, sum_filter, sum_singleton]
    split_ifs <;> simp
  · rw [Finsupp.support_single _ one_ne_zero, sum_singleton, Finsupp.single_eq_same]
  · rintro ⟨w, hw, h⟩
    obtain ⟨M, hM⟩ := w.support.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 : mass w (Set.Ici ((n : ℝ) + 1)) = 0 := by
      rw [mass, filter_false_of_mem fun x hx h2 => ?_, sum_empty]
      have h3 := hM (mem_coe.2 hx)
      have h4 : (n : ℝ) + 1 ≤ x := h2
      linarith
    have h2 := h n
    rw [h1] at h2
    linarith
  · refine not_forall_one_le_measure_Ici μ fun i => ?_
    exact (h i).trans (measure_mono (Set.Ici_subset_Ici.2 (by linarith)))

open scoped Classical in
/-- **Compact sets of measure `1 / 2`** (p. 235). Let `F` be the system of the compact subsets of
`[0, 1]` of Lebesgue measure `1 / 2`. A fractional packing for `F` with finitely many nonzero
weights has size at most `2`, but every finite set of points is disjoint from some member of `F`, so
there is no fractional transversal with weights on finitely many points. -/
theorem page_235_compact_sets :
    (∀ ψ : Set ℝ →₀ ℝ, (∀ S, 0 ≤ ψ S) →
      (∀ S ∈ ψ.support, IsCompact S ∧ S ⊆ Set.Icc 0 1 ∧ volume S = 1 / 2) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ S ∈ ψ.support with x ∈ S, ψ S ≤ 1) → ∑ S ∈ ψ.support, ψ S ≤ 2) ∧
    (∀ N : Finset ℝ, ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Set.Icc 0 1 ∧ volume S = 1 / 2 ∧ S ∩ N = ∅) ∧
    ¬ ∃ w : ℝ →₀ ℝ, IsFractionalTransversal
      (fun S : {S : Set ℝ // IsCompact S ∧ S ⊆ Set.Icc 0 1 ∧ volume S = 1 / 2} =>
        (S : Set ℝ)) w := by
  have key (N : Finset ℝ) :
      ∃ S : Set ℝ, IsCompact S ∧ S ⊆ Set.Icc 0 1 ∧ volume S = 1 / 2 ∧ S ∩ N = ∅ := by
    obtain ⟨S, hS, hSN, hv⟩ := exists_isCompact_subset_diff_volume_eq N.finite_toSet
    exact ⟨S, hS, hSN.trans Set.sdiff_subset, hv,
      Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun x hx => (hSN hx).2)⟩
  refine ⟨fun ψ hψ hS h => ?_, key, ?_⟩
  · have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
    refine (sum_le_one_div_of_le_measureReal (volume.restrict (Set.Icc (0 : ℝ) 1)) (c := 1 / 2)
      (by norm_num) hψ (fun S hS' => ?_) fun x => ?_).trans_eq (by norm_num)
    · obtain ⟨h1, h2, h3⟩ := hS S hS'
      refine ⟨h1.measurableSet, le_of_eq ?_⟩
      rw [measureReal_def, Measure.restrict_eq_self _ h2, h3]
      simp
    · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact h x hx
      · rw [filter_false_of_mem fun S hS' hxS => hx ((hS S hS').2.1 hxS), sum_empty]
        exact zero_le_one
  · rintro ⟨w, hw, h⟩
    obtain ⟨S, h1, h2, h3, h4⟩ := key w.support
    have h5 := h ⟨S, h1, h2, h3⟩
    rw [mass, filter_false_of_mem fun x hx hxS => (h4 ▸ ⟨hxS, hx⟩ : x ∈ (∅ : Set ℝ)),
      sum_empty] at h5
    linarith

end LecturesOnDiscreteGeometry
