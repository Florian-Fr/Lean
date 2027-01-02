module

public import SmallCoverColoring.FiniteFields

/-!
# The oriented case

This file contains Proposition 13 of arXiv:2611.31219 and the statements after it. By a criterion of
Nakayama and Nishimura a small cover is orientable if and only if, for a suitable basis of
`(ℤ/2)ⁿ`, all values of the characteristic map have an odd number of nonzero coordinates. The
statements of this file are about characteristic maps with this property.

## Main results

* `SmallCoverColoring.IsOddVector`: vectors with an odd number of nonzero coordinates.
* `SmallCoverColoring.chromaticNumber_le_of_odd`: the upper bound `2ⁿ⁻¹`.
* `SmallCoverColoring.proposition_13`, `SmallCoverColoring.proposition_13_max`,
  `SmallCoverColoring.proposition_13_smallCover`: Proposition 13.
* `SmallCoverColoring.proposition_13_refinement`: truncations of arbitrary simple polytopes.

## References

* H. Nakayama, Y. Nishimura, *The orientability of small covers and coloring simple polytopes*,
  Osaka J. Math. 42 (2005), 243–256.
* Dj. Baralić, R. Škrekovski, *Upper bound 2ⁿ − 1 for chromatic number of orbit polytope of a small
  cover is attained for every n ≥ 4*, arXiv:2611.31219.
-/

@[expose] public section

open Set Convex Relation TopComb.Polytopes TopComb.Polytope TopComb.QuasitoricManifolds

namespace SmallCoverColoring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}

/-- **Vectors of odd weight**: vectors over `ℤ/2` with an odd number of nonzero coordinates. -/
def IsOddVector (x : Fin n → ZMod 2) : Prop := Odd (Finset.univ.filter fun i => x i ≠ 0).card

instance : DecidablePred (IsOddVector (n := n)) := fun _ => Nat.instDecidablePredOdd _

/-- A vector has odd weight if and only if the sum of its coordinates is `1`. -/
theorem isOddVector_iff {x : Fin n → ZMod 2} : IsOddVector x ↔ ∑ i, x i = 1 := by
  have h1 : ∑ i, x i = ((Finset.univ.filter fun i => x i ≠ 0).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ∀ a : ZMod 2, a = ((if a ≠ 0 then 1 else 0 : ℕ) : ZMod 2) := by decide
    exact h2 _
  rw [h1, IsOddVector, ZMod.natCast_eq_one_iff_odd]

/-- The set of the vectors of odd weight. -/
def oddVectors (n : ℕ) : Finset (Fin n → ZMod 2) := Finset.univ.filter IsOddVector

@[simp] theorem mem_oddVectors {x : Fin n → ZMod 2} : x ∈ oddVectors n ↔ IsOddVector x := by
  simp [oddVectors]

/-- There are `2ⁿ⁻¹` vectors of odd weight. -/
theorem card_oddVectors (hn : 1 ≤ n) : (oddVectors n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 : (oddVectors n).card = (oddVectors n)ᶜ.card := by
    refine Finset.card_bij' (fun x _ => x + Pi.single i₀ 1) (fun x _ => x + Pi.single i₀ 1)
      ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_oddVectors, isOddVector_iff] at hx
      rw [Finset.mem_compl, mem_oddVectors, isOddVector_iff]
      simp only [Pi.add_apply, Finset.sum_add_distrib, hx, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
      decide
    · intro x hx
      rw [Finset.mem_compl, mem_oddVectors, isOddVector_iff] at hx
      rw [mem_oddVectors, isOddVector_iff]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
      have h2 : ∀ a : ZMod 2, a ≠ 1 → a + 1 = 1 := by decide
      exact h2 _ hx
    all_goals
      intro x _
      funext i
      simp only [Pi.add_apply]
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 := Finset.card_add_card_compl (oddVectors n)
  rw [← h1, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h2
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ] at h2
  rw [Nat.add_sub_cancel]
  omega

/-- The vectors of odd weight are not zero. -/
theorem zero_notMem_oddVectors : (0 : Fin n → ZMod 2) ∉ oddVectors n := by
  simp [IsOddVector]

/-- The vectors of odd weight span `(ℤ/2)ⁿ`. -/
theorem span_oddVectors : Submodule.span (ZMod 2) (oddVectors n : Set (Fin n → ZMod 2)) = ⊤ := by
  rw [← top_le_iff, ← (Pi.basisFun (ZMod 2) (Fin n)).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  refine Submodule.subset_span ?_
  rw [Finset.mem_coe, mem_oddVectors, isOddVector_iff, Pi.basisFun_apply]
  simp

/-- The sum of a circuit of vectors over `ℤ/2` is zero. -/
theorem sum_eq_zero_of_isCircuit {ι U : Type*} [AddCommGroup U] [Module (ZMod 2) U] {l : ι → U}
    {C : Finset ι} (hC : IsCircuit (ZMod 2) l C) : ∑ i ∈ C, l i = 0 := by
  classical
  have h1 := hC.1
  rw [linearIndepOn_finset_iff] at h1
  push Not at h1
  obtain ⟨g, hg, i, hi, hgi⟩ := h1
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have h3 : ∀ j ∈ C, g j ≠ 0 := by
    by_contra! hcon
    obtain ⟨j, hj, hgj⟩ := hcon
    have h4 := hC.2 (C.filter fun j => g j ≠ 0)
      (Finset.filter_ssubset.2 ⟨j, hj, by simpa using hgj⟩)
    rw [linearIndepOn_finset_iff] at h4
    refine hgi (h4 g ?_ i (Finset.mem_filter.2 ⟨hi, hgi⟩))
    rw [← hg]
    exact Finset.sum_filter_of_ne fun j _ h h0 => h (by rw [h0, zero_smul])
  rw [← hg]
  exact Finset.sum_congr rfl fun j hj => by rw [h2 _ (h3 j hj), one_smul]

/-- A circuit of vectors of odd weight has an even number of elements. -/
theorem even_card_of_isCircuit {ι : Type*} {l : ι → Fin n → ZMod 2} {C : Finset ι}
    (hl : ∀ i ∈ C, IsOddVector (l i)) (hC : IsCircuit (ZMod 2) l C) : Even C.card := by
  have h1 := congrArg (fun x : Fin n → ZMod 2 => ∑ j, x j) (sum_eq_zero_of_isCircuit hC)
  simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_const_zero] at h1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i hi => isOddVector_iff.1 (hl i hi),
    Finset.sum_const, nsmul_one] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

omit [FiniteDimensional ℝ E] in
/-- The bound for oriented small covers: if all values of a characteristic map over `ℤ/2` have odd
weight, then the chromatic number is at most `2ⁿ⁻¹`. -/
theorem chromaticNumber_le_of_odd (hn : 1 ≤ n) {P : Set E} (hP : IsPolytope P)
    {Λ : Set E → Fin n → ZMod 2} (hΛ : IsNonsingularLabelling (ZMod 2) P Λ)
    (hodd : ∀ F, IsFacet P F → IsOddVector (Λ F)) :
    (facetIntersectionGraph P).chromaticNumber ≤ (2 ^ (n - 1) : ℕ) := by
  rw [← card_oddVectors hn, ← ncard_coe_finset]
  exact hΛ.chromaticNumber_le_ncard hP (oddVectors n).finite_toSet fun F hF => by
    simpa using hodd F hF

/-- **Refinements with oriented small covers**, the last statement of Section 5 of
arXiv:2611.31219. Let `Q` be a simple polytope of dimension `n ≥ 1` with `χ(Q) = k ≤ 2ⁿ⁻¹`. Then
there is a simple polytope `P`, obtained from `Q` by truncations of faces of codimension at least
`4`, with `χ(P) = k`, that is the orbit space of a small cover with a characteristic map whose
values have odd weight. The original facets induce in `P` the same intersection graph as in `Q`. -/
theorem proposition_13_refinement {k : ℕ} (hn : 1 ≤ n) {Q : Set E} (hQ : IsPolytope Q)
    (hs : IsSimple Q) (hd : affineDim Q = n) (hχ : (facetIntersectionGraph Q).chromaticNumber = k)
    (hk : k ≤ 2 ^ (n - 1)) :
    ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2), ReflTransGen (TruncationStep 4) Q P ∧
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      HasSmallCover P Λ ∧ (∀ F, IsFacet P F → IsOddVector (Λ F)) ∧
      (facetIntersectionGraph P).chromaticNumber = k ∧ PreservesFacetIntersections Q P := by
  obtain ⟨P, Λ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_truncationSteps_chromaticNumber_eq
    (Y := oddVectors n) (m := 4) span_oddVectors (fun x hx y hy hxy =>
      linearIndependent_pair_of_ne (fun h => zero_notMem_oddVectors (h ▸ hx))
        (fun h => zero_notMem_oddVectors (h ▸ hy)) hxy) zero_notMem_oddVectors (by omega)
    (fun ν C hν hC h3 => by
      obtain ⟨j, hj⟩ := even_card_of_isCircuit (fun F hF => mem_oddVectors.1 (hν F hF)) hC
      omega)
    hQ hs (by rw [hd, Module.finrank_fin_fun]) hχ (by rwa [card_oddVectors hn])
  exact ⟨P, Λ, h1, h2, h3, h4.trans hd, h6, h6.hasSmallCover hn h2 h3 (h4.trans hd),
    fun F hF => mem_oddVectors.1 (h7 F hF), h8, h5⟩

/-- The chromatic numbers of the simple polytopes of dimension `n` with a characteristic map over
`ℤ/2` all of whose values have odd weight. By the criterion of Nakayama and Nishimura these are the
orbit polytopes of the orientable small covers. -/
def orientedChromaticNumbers (n : ℕ) : Set ℕ∞ :=
  {c | ∃ P : Set (EuclideanSpace ℝ (Fin n)), IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧
    (∃ Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2, IsNonsingularLabelling (ZMod 2) P Λ ∧
      ∀ F, IsFacet P F → IsOddVector (Λ F)) ∧ (facetIntersectionGraph P).chromaticNumber = c}

/-- **Proposition 13 of arXiv:2611.31219.** For every `n ≥ 4` the chromatic numbers of the simple
polytopes of dimension `n` with a characteristic map over `ℤ/2` whose values have odd weight are
exactly the integers between `n` and `2ⁿ⁻¹`. -/
theorem proposition_13 (hn : 4 ≤ n) :
    orientedChromaticNumbers n = {c : ℕ∞ | ∃ k : ℕ, c = k ∧ n ≤ k ∧ k ≤ 2 ^ (n - 1)} := by
  ext c
  constructor
  · rintro ⟨P, hP, hs, hd, ⟨Λ, hΛ, hodd⟩, rfl⟩
    have h1 := chromaticNumber_le_of_odd (by omega) hP hΛ hodd
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1)
    have h2 := affineDim_le_chromaticNumber hP hs
    rw [← hk] at h1 h2
    rw [hd] at h2
    exact ⟨k, hk.symm, by exact_mod_cast h2, by exact_mod_cast h1⟩
  · rintro ⟨k, rfl, h1, h2⟩
    obtain ⟨Q, hQ, hs, hd, hχ⟩ := exists_isSimple_chromaticNumber_eq hn h1
    obtain ⟨P, Λ, -, hP, hsP, hdP, hΛ, -, hodd, hχP, -⟩ :=
      proposition_13_refinement (by omega) hQ hs hd hχ h2
    exact ⟨P, hP, hsP, hdP, ⟨Λ, hΛ, hodd⟩, hχP⟩

/-- **Proposition 13 of arXiv:2611.31219, with the small covers.** Let `n ≥ 4`. There is a small
cover whose characteristic map has values of odd weight and whose orbit polytope has dimension `n`
and the chromatic number `k` if and only if `n ≤ k ≤ 2ⁿ⁻¹`. -/
theorem proposition_13_smallCover (hn : 4 ≤ n) (k : ℕ) :
    (∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
      IsPolytope P ∧ IsSimple P ∧ affineDim P = n ∧ IsNonsingularLabelling (ZMod 2) P Λ ∧
      HasSmallCover P Λ ∧ (∀ F, IsFacet P F → IsOddVector (Λ F)) ∧
      (facetIntersectionGraph P).chromaticNumber = k) ↔ n ≤ k ∧ k ≤ 2 ^ (n - 1) := by
  have h := Set.ext_iff.1 (proposition_13 hn) k
  constructor
  · rintro ⟨P, Λ, hP, hs, hd, hΛ, -, hodd, hχ⟩
    obtain ⟨m, hm, h1⟩ := h.1 ⟨P, hP, hs, hd, ⟨Λ, hΛ, hodd⟩, hχ⟩
    rwa [Nat.cast_injective hm]
  · intro hk
    obtain ⟨P, hP, hs, hd, ⟨Λ, hΛ, hodd⟩, hχ⟩ := h.2 ⟨k, rfl, hk⟩
    exact ⟨P, Λ, hP, hs, hd, hΛ, hΛ.hasSmallCover (by omega) hP hs hd, hodd, hχ⟩

/-- **Proposition 13 of arXiv:2611.31219, the maximum.** For every `n ≥ 4` there is a simple
polytope of dimension `n` with the chromatic number `2ⁿ⁻¹` and with a characteristic map over `ℤ/2`
whose values have odd weight, and `2ⁿ⁻¹` is the largest chromatic number of such polytopes. -/
theorem proposition_13_max (hn : 4 ≤ n) :
    IsGreatest (orientedChromaticNumbers n) (2 ^ (n - 1) : ℕ) := by
  rw [proposition_13 hn]
  refine ⟨⟨_, rfl, ?_, le_rfl⟩, ?_⟩
  · have := Nat.lt_two_pow_self (n := n - 1)
    omega
  · rintro _ ⟨k, rfl, -, h⟩
    exact_mod_cast h

end SmallCoverColoring
