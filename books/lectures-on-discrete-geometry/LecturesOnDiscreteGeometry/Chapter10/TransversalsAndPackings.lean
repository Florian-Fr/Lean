module

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import TopComb.Combinatorics.Ryser
public import TopComb.Piercing.Duality

/-!
# Chapter 10: Transversals and packings

J. Matoušek, *Lectures on Discrete Geometry*, Section 10.1, pp. 231–235.

A system of sets on a ground set is given by a hypergraph `H`, with the system `E(H)`, or, where
fractional weights occur, by a family `U i`, `i ∈ ι`. The transversal number is `H.vertexCoverNum`
and the packing number is `H.matchingNum`; both have values in `ℕ∞`. -/

public section

open Finset TopComb TopComb.Piercing

namespace LecturesOnDiscreteGeometry

/-- **Transversals and packings** (pp. 231–232). A transversal of the system `E(H)` is a set that
meets all members, and `τ` is the smallest cardinality of a transversal: `τ ≤ k` if and only if some
set of at most `k` points meets all members. A packing is a system of pairwise disjoint members, and
`ν` is the largest cardinality of a packing: `ν ≥ k` if and only if there are `k` pairwise disjoint
members. -/
theorem page_232_transversal_packing {X : Type*} (H : Hypergraph X) :
    (∀ T, H.IsVertexCover T ↔ ∀ S ∈ H.edgeSet, (S ∩ T).Nonempty) ∧
      (∀ k : ℕ, H.vertexCoverNum ≤ k ↔
        ∃ N : Finset X, #N ≤ k ∧ ∀ S ∈ H.edgeSet, ∃ x ∈ N, x ∈ S) ∧
      (∀ M, H.IsMatching M ↔ M ⊆ H.edgeSet ∧ ∀ S ∈ M, ∀ S' ∈ M, S ≠ S' → S ∩ S' = ∅) ∧
      (∀ k : ℕ, k ≤ H.matchingNum ↔ ∃ M, H.IsMatching M ∧ k ≤ M.encard) := by
  refine ⟨fun T => Iff.rfl, fun k => ⟨fun h => ?_, ?_⟩, fun M => ?_, fun k => ⟨fun h => ?_, ?_⟩⟩
  · by_contra! hN
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ H.vertexCoverNum := by
      refine le_sInf ?_
      rintro _ ⟨T, hT, rfl⟩
      by_contra! hlt
      have hle : T.encard ≤ k := by
        rw [Nat.cast_add, Nat.cast_one] at hlt
        exact Order.le_of_lt_add_one hlt
      have hfin : T.Finite := Set.finite_of_encard_le_coe hle
      rw [hfin.encard_eq_coe_toFinset_card] at hle
      obtain ⟨S, hS, hS'⟩ := hN hfin.toFinset (Nat.cast_le.1 hle)
      obtain ⟨x, hx, hxT⟩ := hT S hS
      exact hS' x (hfin.mem_toFinset.2 hxT) hx
    exact absurd (Nat.cast_le.1 (h1.trans h)) (by omega)
  · rintro ⟨N, hN, h⟩
    have h1 : H.IsVertexCover (N : Set X) := fun S hS => by
      obtain ⟨x, hx, hxS⟩ := h S hS
      exact ⟨x, hxS, hx⟩
    refine h1.vertexCoverNum_le_encard.trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 hN
  · refine and_congr_right fun _ => ?_
    simp only [Set.Pairwise, Set.disjoint_iff_inter_eq_empty]
  · by_contra! hM
    rcases k with _ | k
    · exact absurd (hM ∅ H.isMatching_empty) (by simp)
    have h1 : H.matchingNum ≤ k := by
      refine sSup_le ?_
      rintro _ ⟨M, hM', rfl⟩
      have := hM M hM'
      rw [Nat.cast_add, Nat.cast_one] at this
      exact Order.le_of_lt_add_one this
    exact absurd (Nat.cast_le.1 (h.trans h1)) (by omega)
  · rintro ⟨M, hM, h⟩
    exact h.trans hM.encard_le_matchingNum

/-- **The basic inequality** (p. 232): `ν(F) ≤ τ(F)` for every system `F` of sets. -/
theorem page_232_packing_le_transversal {X : Type*} (H : Hypergraph X) :
    H.matchingNum ≤ H.vertexCoverNum :=
  H.matchingNum_le_vertexCoverNum

section Fractional

variable {ι X : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem fractionalTransversalNumber_le {U : ι → Set X} {w : X →₀ ℝ}
    (hw : IsFractionalTransversal U w) : fractionalTransversalNumber U ≤ mass w Set.univ :=
  csInf_le ⟨0, fun _ ⟨_, hw', h⟩ => h ▸ mass_nonneg hw'.1 _⟩ ⟨w, hw, rfl⟩

/-- **Fractional transversals and packings** (pp. 232–233). For finitely many nonempty subsets `U i`
of a finite ground set, `τ*` is the infimum of the total weights `∑ φ(x)` of the functions `φ : X →
[0, 1]` that have the sum at least `1` over every set, and `ν*` is the supremum of the total weights
`∑ ψ(i)` of the functions `ψ` with values in `[0, 1]` such that for each point the weights of the
sets that contain it have the sum at most `1`. -/
theorem page_233_fractional_numbers [Fintype X] {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) :
    open scoped Classical in
    fractionalTransversalNumber U = sInf {t : ℝ | ∃ φ : X → ℝ, (∀ x, φ x ∈ Set.Icc 0 1) ∧
        (∀ i, 1 ≤ ∑ x with x ∈ U i, φ x) ∧ ∑ x, φ x = t} ∧
      fractionalMatchingNumber U = sSup {t : ℝ | ∃ ψ : ι → ℝ, (∀ i, ψ i ∈ Set.Icc 0 1) ∧
        (∀ x, ∑ i with x ∈ U i, ψ i ≤ 1) ∧ ∑ i, ψ i = t} := by
  classical
  have hm : ∀ (w : X →₀ ℝ) (S : Set X), mass w S = ∑ x with x ∈ S, w x := by
    intro w S
    rw [mass]
    refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun x _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩
    · simp only [mem_sdiff, mem_filter, mem_univ, true_and, not_and, Finsupp.mem_support_iff] at hx
      by_contra h
      exact hx.2 h hx.1
  constructor
  · refine le_antisymm (le_csInf ?_ ?_) (le_csInf ?_ ?_)
    · refine ⟨_, fun _ => 1, fun _ => by simp, fun i => ?_, rfl⟩
      obtain ⟨x, hx⟩ := hU i
      exact single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (mem_filter.2 ⟨mem_univ x, hx⟩)
    · rintro _ ⟨φ, h1, h2, rfl⟩
      have h3 : IsFractionalTransversal U (Finsupp.equivFunOnFinite.symm φ) :=
        ⟨fun x => (h1 x).1, fun i => by
          rw [hm]
          exact h2 i⟩
      refine (fractionalTransversalNumber_le h3).trans_eq ?_
      simp [hm]
    · obtain ⟨w, -, h, -⟩ := exists_isFractionalTransversal_isFractionalMatching hU
      exact ⟨_, w, h, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine le_trans (csInf_le ⟨0, ?_⟩ ⟨fun x => min (w x) 1, fun x =>
        ⟨le_min (hw.1 x) zero_le_one, min_le_right _ _⟩, fun i => ?_, rfl⟩) ?_
      · rintro _ ⟨φ, h1, -, rfl⟩
        exact sum_nonneg fun x _ => (h1 x).1
      · by_cases h : ∃ x ∈ U i, 1 ≤ w x
        · obtain ⟨x, hx, hx1⟩ := h
          refine le_trans ?_ (single_le_sum (f := fun x => min (w x) 1)
            (fun x _ => le_min (hw.1 x) zero_le_one) (mem_filter.2 ⟨mem_univ x, hx⟩))
          exact le_min hx1 le_rfl
        · push Not at h
          refine (hw.2 i).trans ?_
          rw [hm]
          exact sum_le_sum fun x hx => le_min le_rfl (h x (mem_filter.1 hx).2).le
      · rw [hm]
        simpa using sum_le_sum fun x (_ : x ∈ univ) => min_le_left (w x) 1
  · refine congrArg sSup (Set.ext fun t => exists_congr fun ψ => ?_)
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨fun i => ⟨h0 i, ?_⟩, h1, h2⟩
      obtain ⟨x, hx⟩ := hU i
      exact (single_le_sum (fun j _ => h0 j) (mem_filter.2 ⟨mem_univ i, hx⟩)).trans (h1 x)
    · rintro ⟨h0, h1, h2⟩
      exact ⟨⟨fun i => (h0 i).1, h1⟩, h2⟩

/-- **Theorem 10.1.1** (p. 233), the equality. For finitely many nonempty sets `ν* = τ*`, and there
are an optimal fractional transversal and an optimal fractional packing. The ground set may be
infinite. -/
theorem theorem_10_1_1 {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) :
    fractionalMatchingNumber U = fractionalTransversalNumber U ∧
      (∃ w, IsFractionalTransversal U w ∧ mass w Set.univ = fractionalTransversalNumber U) ∧
      ∃ y, IsFractionalMatching U y ∧ ∑ i, y i = fractionalMatchingNumber U := by
  obtain ⟨w, y, hw, hy, h⟩ := exists_isFractionalTransversal_isFractionalMatching hU
  have h1 : mass w Set.univ = fractionalTransversalNumber U := by
    refine le_antisymm (le_csInf ⟨_, w, hw, rfl⟩ ?_) (fractionalTransversalNumber_le hw)
    rintro _ ⟨w', hw', rfl⟩
    exact h.trans_le (hy.sum_le hw')
  have h2 := fractionalTransversalNumber_eq hU
  exact ⟨h2.symm, ⟨w, hw, h1⟩, y, hy, h.symm.trans (h1.trans h2)⟩

/-- **The inequalities between the integral and the fractional numbers** (p. 233): `ν ≤ ν*` and
`τ* ≤ τ`, here for the system of the edges of a hypergraph with finitely many nonempty edges. -/
theorem page_233_inequalities (H : Hypergraph X) [Fintype H.edgeSet]
    (hH : ∀ S ∈ H.edgeSet, S.Nonempty) :
    (∀ k : ℕ, k ≤ H.matchingNum →
      (k : ℝ) ≤ fractionalMatchingNumber ((↑) : H.edgeSet → Set X)) ∧
    ∀ k : ℕ, H.vertexCoverNum ≤ k →
      fractionalTransversalNumber ((↑) : H.edgeSet → Set X) ≤ k := by
  classical
  have hU : ∀ S : H.edgeSet, (S : Set X).Nonempty := fun S => hH S S.2
  constructor
  · intro k hk
    obtain ⟨M, hM, hkM⟩ := ((page_232_transversal_packing H).2.2.2 k).1 hk
    have hMfin : M.Finite := (Set.toFinite H.edgeSet).subset hM.1
    rw [hMfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hkM
    obtain ⟨w, hw, hw1⟩ := (theorem_10_1_1 hU).2.1
    let y : H.edgeSet → ℝ := fun S => if (S : Set X) ∈ M then 1 else 0
    have hy : IsFractionalMatching ((↑) : H.edgeSet → Set X) y := by
      refine ⟨fun S => by dsimp [y]; split_ifs <;> simp, fun x => ?_⟩
      rw [load, sum_filter]
      by_cases h : ∃ S ∈ M, x ∈ S
      · obtain ⟨S, hS, hx⟩ := h
        rw [sum_eq_single ⟨S, hM.1 hS⟩]
        · simp only [y]
          split_ifs; simp
        · intro T _ hT
          split_ifs with hxT
          · refine ite_eq_right fun hTM => ?_
            exact Set.disjoint_left.1 (hM.2 hTM hS fun h => hT (Subtype.ext h)) hxT hx
          · rfl
        · simp
      · push Not at h
        refine (sum_nonpos fun S _ => ?_).trans zero_le_one
        split_ifs with hx
        · simp only [y]
          rw [ite_eq_right fun hS => h S hS hx]
        · exact le_rfl
    rw [(theorem_10_1_1 hU).1, ← hw1]
    refine le_trans (Nat.cast_le.2 hkM) (le_trans (le_of_eq ?_) (hy.sum_le hw))
    simp only [y, sum_boole, Nat.cast_inj]
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext S
    simpa using fun hS => hM.1 hS
  · intro k hk
    obtain ⟨N, hN, h⟩ := ((page_232_transversal_packing H).2.1 k).1 hk
    let w : X →₀ ℝ := Finsupp.indicator N fun _ _ => 1
    have hmass : ∀ S : Set X, mass w S = #{x ∈ N | x ∈ S} := fun S => by
      rw [mass_eq_sum (Finsupp.support_indicator_subset _ _), ← sum_filter,
        sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => ?_]
      · simp
      · simp [Finsupp.indicator_apply, (mem_filter.1 hx).1]
    refine (fractionalTransversalNumber_le (w := w) ⟨fun x => ?_, fun S => ?_⟩).trans ?_
    · simp only [w, Finsupp.indicator_apply]
      split_ifs <;> simp
    · obtain ⟨x, hx, hxS⟩ := h S S.2
      rw [hmass, Nat.one_le_cast]
      exact card_pos.2 ⟨x, mem_filter.2 ⟨hx, hxS⟩⟩
    · rw [hmass]
      simpa using hN

/-- **The triangle** (p. 233): for the system of the three sets of two points of a set of three
points `ν = 1`, `τ = 2` and `ν* = τ* = 3/2`. -/
theorem page_233_triangle :
    Hypergraph.triangleHypergraphFinThree.edgeSet = {{0, 1}, {1, 2}, {0, 2}} ∧
      Hypergraph.triangleHypergraphFinThree.matchingNum = 1 ∧
      Hypergraph.triangleHypergraphFinThree.vertexCoverNum = 2 ∧
      fractionalMatchingNumber (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Set (Fin 3)) = 3 / 2 ∧
      fractionalTransversalNumber (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Set (Fin 3)) = 3 / 2 := by
  classical
  have hU : ∀ i, ((![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Set (Fin 3)) i).Nonempty := by
    intro i
    fin_cases i <;> simp
  refine ⟨rfl, Hypergraph.matchingNum_triangleHypergraphFinThree,
    Hypergraph.vertexCoverNum_triangleHypergraphFinThree, ?_⟩
  have h := page_233_fractional_numbers hU
  have h0 := (theorem_10_1_1 hU).1
  have h1 : fractionalTransversalNumber (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Set (Fin 3)) ≤
      3 / 2 := by
    rw [h.1]
    refine csInf_le ⟨0, ?_⟩ ⟨fun _ => 1 / 2, fun _ => by norm_num, fun i => ?_, ?_⟩
    · rintro _ ⟨φ, h1, -, rfl⟩
      exact sum_nonneg fun x _ => (h1 x).1
    · rw [sum_filter, Fin.sum_univ_three]
      fin_cases i <;> norm_num
    · norm_num
  have h2 : 3 / 2 ≤ fractionalMatchingNumber (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Set (Fin 3)) := by
    rw [h.2]
    refine le_csSup ⟨3, ?_⟩ ⟨fun _ => 1 / 2, fun _ => by norm_num, fun x => ?_, ?_⟩
    · rintro _ ⟨ψ, h1, -, rfl⟩
      exact (sum_le_sum fun x _ => (h1 x).2).trans (by simp)
    · rw [sum_filter, Fin.sum_univ_three]
      fin_cases x <;> norm_num
    · norm_num
  exact ⟨(h0.trans_le h1).antisymm h2, h1.antisymm (h2.trans_eq h0)⟩

/-- **Finitely many sets on an infinite ground set** (p. 234). For finitely many nonempty subsets `U
i` of an arbitrary set `X` there is a finite set `Y ⊆ X`, with one point from every class of points
that lie in the same sets `U i`, such that the traces on `Y` are nonempty and have the same
fractional transversal number and the same fractional packing number. -/
theorem page_234_infinite_ground_set {U : ι → Set X} (hU : ∀ i, (U i).Nonempty) :
    ∃ Y : Finset X, (∀ x, ∃! y, y ∈ Y ∧ ∀ i, x ∈ U i ↔ y ∈ U i) ∧
      (∀ i, ((↑) ⁻¹' U i : Set Y).Nonempty) ∧
      fractionalMatchingNumber (fun i => ((↑) ⁻¹' U i : Set Y)) = fractionalMatchingNumber U ∧
      fractionalTransversalNumber (fun i => ((↑) ⁻¹' U i : Set Y)) =
        fractionalTransversalNumber U := by
  classical
  let r : Setoid X := ⟨fun x y => ∀ i, x ∈ U i ↔ y ∈ U i, fun x i => Iff.rfl,
    fun h i => (h i).symm, fun h h' i => (h i).trans (h' i)⟩
  let f : Quotient r → Finset ι := Quotient.lift (fun x => ({i | x ∈ U i} : Finset ι))
    fun x y h => by ext i; simpa using h i
  have hf : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro h
    refine Quotient.sound fun i => ?_
    simpa [f] using Finset.ext_iff.1 h i
  have : Finite (Quotient r) := Finite.of_injective f hf
  have := Fintype.ofFinite (Quotient r)
  have hq : ∀ x i, x ∈ U i ↔ (Quotient.mk r x).out ∈ U i := fun x i =>
    (Quotient.exact (Quotient.out_eq (Quotient.mk r x)) i).symm
  let Y : Finset X := univ.image (Quotient.out : Quotient r → X)
  have hY : ∀ x, (Quotient.mk r x).out ∈ Y := fun x => mem_image_of_mem _ (mem_univ _)
  have hne : ∀ i, ((↑) ⁻¹' U i : Set Y).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hU i
    exact ⟨⟨_, hY x⟩, (hq x i).1 hx⟩
  have hν : fractionalMatchingNumber (fun i => ((↑) ⁻¹' U i : Set Y)) =
      fractionalMatchingNumber U := by
    refine congrArg sSup (Set.ext fun t => exists_congr fun y => and_congr_left fun _ =>
      and_congr_right fun _ => ⟨fun h x => ?_, fun h x => h x⟩)
    refine (le_of_eq ?_).trans (h ⟨_, hY x⟩)
    simp only [load, Set.mem_preimage]
    exact sum_congr (filter_congr fun i _ => hq x i) fun _ _ => rfl
  refine ⟨Y, fun x => ⟨_, ⟨hY x, hq x⟩, ?_⟩, hne, hν, ?_⟩
  · rintro y ⟨hy, h⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hy
    congr 1
    rw [← Quotient.out_eq a]
    exact Quotient.sound fun i => (h i).symm
  · rw [← (theorem_10_1_1 hne).1, ← (theorem_10_1_1 hU).1, hν]

end Fractional

/-- **Kőnig's edge-covering theorem** (p. 235): `ν(F) = τ(F)` for the system `F` of the edges of a
finite bipartite graph. The vertices are divided into two classes, and every edge has exactly one
vertex in each class. -/
theorem page_235_koenig {X : Type*} {H : Hypergraph X} (hX : H.vertexSet.Finite)
    {P : Fin 2 → Set X} (hP : Disjoint (P 0) (P 1)) (hPX : P 0 ∪ P 1 = H.vertexSet)
    (h : ∀ S ∈ H.edgeSet, ∀ i, ∃! x, x ∈ S ∧ x ∈ P i) : H.matchingNum = H.vertexCoverNum := by
  refine (Hypergraph.IsPartite.vertexCoverNum_eq_matchingNum_of_two hX ⟨P, ?_, ?_, h⟩).symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, disjoint_comm]
  · rw [← hPX]
    ext x
    simp

/-- **Aharoni's theorem** (p. 235): `τ(F) ≤ 2 ν(F)` for every finite tripartite 3-uniform
hypergraph. The vertices are divided into three classes, and every edge has exactly one vertex in
each class. This is the case `k = 3` of Ryser's conjecture. -/
theorem page_235_aharoni {X : Type*} {H : Hypergraph X} (hX : H.vertexSet.Finite)
    {P : Fin 3 → Set X} (hP : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hPX : ⋃ i, P i = H.vertexSet)
    (h : ∀ S ∈ H.edgeSet, ∀ i, ∃! x, x ∈ S ∧ x ∈ P i) :
    H.vertexCoverNum ≤ 2 * H.matchingNum :=
  ryserConjectureFor_three.vertexCoverNum_le hX ⟨P, fun i j hij => hP i j hij, hPX, h⟩

end LecturesOnDiscreteGeometry
