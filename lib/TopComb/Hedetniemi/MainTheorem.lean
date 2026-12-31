module

public import TopComb.Hedetniemi.Clifford
public import TopComb.Hedetniemi.Endgame.Framework
public import TopComb.Hedetniemi.GraphPairs
public import TopComb.Hedetniemi.KU.QuaternionicIndex
public import TopComb.Hedetniemi.Squaring.Vanishing

/-!
# Indices of products of complexes with free involutions

Finite free simplicial `ℤ/2`-complexes `X` and `Y` with `ind X = ind Y = M` and `ind (X × Y) = n`,
for the pairs `(M, n)` of Theorem 2 of *Counterexamples to the topological Hedetniemi conjecture*.
The first one of them has height `M`, and the second one and the product have height `n`.

* `isIndexPair_add_one`: `M = n + 1` and `n ≥ 11`.
* `isIndexPair_add`: `M = n + g`, `g ≥ 1` and `n ≥ 3 g + 14`.
* `isIndexPair_halfIndex`: `n = halfIndex M = M / 2 + O(M / log M)` and `M ≥ 64`;
  `exists_isIndexPair_isBigO` is the asymptotic form.
* `isHeightIndexPair_add_one`, `isHeightIndexPair_add`, `isHeightIndexPair_halfIndex`: the same
  complexes with their heights `ht X = M` and `ht Y = ht (X × Y) = n`.
* `minProductIndex M` is the smallest index of a product of two finite free complexes of index `M`,
  with the bounds `minProductIndex_le_sub_one`, `minProductIndex_le_sub_div` and
  `minProductIndex_le_halfIndex`.
* `exists_indexLE_prod_of_not_indexLE`: for `n ≥ 11` there are complexes `X`, `Y` that have no
  equivariant map to the antipodal sphere `Sⁿ`, while `X × Y` has such a map.
* `exists_graphs_add_one`, `exists_graphs_add`, `exists_graphs_halfIndex`: finite graphs `P`, `Q`
  without short odd cycles, with `χ(P) = χ(Q) = M + 2` and `χ(P × Q) = n + 2`.
* `existsJoinDefectGE`: the defect `ind X + ind Y + 1 - ind (X ∗ Y)` is unbounded.
-/

@[expose] public section

open Filter Asymptotics

namespace TopComb.Hedetniemi

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  AbstractSimplicialComplex.continuousConstSMul_realization

/-! ### Indices and heights -/

/-- `ind X = ind Y = ht X = n + 1` and `ind (X × Y) = ht Y = ht (X × Y) = n` for `n ≥ 11`. -/
theorem isHeightIndexPair_add_one {n : ℕ} (hn : 11 ≤ n) : IsHeightIndexPair (n + 1) n := by
  by_cases h : 13 ≤ n
  · obtain ⟨r, hr, h⟩ := exists_admissible_two_mul h
    exact isHeightIndexPair_of_admissible h (by norm_num) (by norm_num) trivialSignBundle_four_four
      (squaringVanishes (by norm_num)) (nullFamilyObstruction_two_mul hr)
  · exact isHeightIndexPair_of_admissible (admissible_three_four hn (by omega)) (by norm_num)
      (by norm_num) trivialSignBundle_four_four
      (squaringVanishes (by norm_num)) nullFamilyObstruction_three

/-- `ind X = ind Y = ht X = n + g` and `ind (X × Y) = ht Y = ht (X × Y) = n` for `g ≥ 1` and
`n ≥ 3 g + 14`. -/
theorem isHeightIndexPair_add {n g : ℕ} (hg : 1 ≤ g) (hn : 3 * g + 14 ≤ n) :
    IsHeightIndexPair (n + g) n := by
  obtain ⟨r, hr, h⟩ := exists_admissible_add hg hn
  exact isHeightIndexPair_of_admissible h (by norm_num) (by norm_num) trivialSignBundle_four_four
    (squaringVanishes (by norm_num)) (nullFamilyObstruction_two_mul hr)

/-- `ind X = ind Y = ht X = M` and `ind (X × Y) = ht Y = ht (X × Y) = halfIndex M` for `M ≥ 64`. -/
theorem isHeightIndexPair_halfIndex {M : ℕ} (hM : 64 ≤ M) : IsHeightIndexPair M (halfIndex M) := by
  have hb := three_le_halfLog hM
  refine isHeightIndexPair_of_admissible (admissible_halfIndex hM)
    (by have := four_le_two_pow hM; omega) (by omega) (trivialSignBundle_two_pow (by omega))
    (squaringVanishes (by have := four_le_two_pow hM; omega))
    (nullFamilyObstruction_two_mul ?_)
  have := le_halfExponent_mul hM
  by_contra h
  rw [show halfExponent M = 0 by omega, zero_mul] at this
  omega

/-! ### Theorem 2 -/

/-- **Theorem 2 (i) of *Counterexamples to the topological Hedetniemi conjecture*.** For `n ≥ 11`
there are finite free simplicial `ℤ/2`-complexes `X`, `Y` with `ind X = ind Y = n + 1` and
`ind (X × Y) = n`. -/
theorem isIndexPair_add_one {n : ℕ} (hn : 11 ≤ n) : IsIndexPair (n + 1) n :=
  (isHeightIndexPair_add_one hn).isIndexPair

/-- **Theorem 2 (ii) of *Counterexamples to the topological Hedetniemi conjecture*.** For `g ≥ 1`
and `n ≥ 3 g + 14` there are finite free simplicial `ℤ/2`-complexes `X`, `Y` with
`ind X = ind Y = n + g` and `ind (X × Y) = n`. -/
theorem isIndexPair_add {n g : ℕ} (hg : 1 ≤ g) (hn : 3 * g + 14 ≤ n) : IsIndexPair (n + g) n :=
  (isHeightIndexPair_add hg hn).isIndexPair

/-- **Theorem 2 (iii) of *Counterexamples to the topological Hedetniemi conjecture*, with explicit
numbers.** For `M ≥ 64` there are finite free simplicial `ℤ/2`-complexes `X`, `Y` with
`ind X = ind Y = M` and `ind (X × Y) = halfIndex M`, where
`M / 2 ≤ halfIndex M ≤ M / 2 + 16 M / (3 log₄ M)`. -/
theorem isIndexPair_halfIndex {M : ℕ} (hM : 64 ≤ M) : IsIndexPair M (halfIndex M) :=
  (isHeightIndexPair_halfIndex hM).isIndexPair

/-- **Theorem 2 (iii) of *Counterexamples to the topological Hedetniemi conjecture*.** There are
numbers `n(M) = M / 2 + O(M / log M)` such that for all sufficiently large `M` there are finite free
simplicial `ℤ/2`-complexes `X`, `Y` with `ind X = ind Y = M` and `ind (X × Y) = n(M)`. -/
theorem exists_isIndexPair_isBigO :
    ∃ n : ℕ → ℕ, (∀ᶠ M in atTop, IsIndexPair M (n M)) ∧
      (fun M : ℕ => (n M : ℝ) - M / 2) =O[atTop] fun M : ℕ => (M : ℝ) / Real.log M :=
  ⟨halfIndex, eventually_atTop.mpr ⟨64, fun _ hM => isIndexPair_halfIndex hM⟩, halfIndex_isBigO⟩

/-- For `n ≥ 11` there are finite free simplicial `ℤ/2`-complexes `X` and `Y` without equivariant
maps to the sphere `Sⁿ` with the antipodal involution such that `X × Y` has an equivariant map to
`Sⁿ`: this sphere is not multiplicative. -/
theorem exists_indexLE_prod_of_not_indexLE {n : ℕ} (hn : 11 ≤ n) :
    ∃ (T : Type) (_ : Fintype T) (_ : MulAction ℤˣ T)
      (L : AbstractSimplicialComplex T) (_ : L.IsSimplicialAction ℤˣ)
      (U : Type) (_ : Fintype U) (_ : MulAction ℤˣ U)
      (K : AbstractSimplicialComplex U) (_ : K.IsSimplicialAction ℤˣ),
      IsCancelSMul ℤˣ L.Realization ∧ IsCancelSMul ℤˣ K.Realization ∧
      ¬Z2.IndexLE L.Realization n ∧ ¬Z2.IndexLE K.Realization n ∧
      Z2.IndexLE (L.Realization × K.Realization) n := by
  obtain ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, h3, h4, h5⟩ := isIndexPair_add_one hn
  refine ⟨T, hT, aT, L, hL, U, hU, aU, K, hK, h1, h2, fun h => ?_, fun h => ?_,
    Z2.ind_le_iff.mp h5.le⟩
  · have := h3.symm.le.trans (Z2.ind_le_iff.mpr h)
    exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)
  · have := h4.symm.le.trans (Z2.ind_le_iff.mpr h)
    exact absurd (by exact_mod_cast this) (Nat.not_succ_le_self n)

/-! ### The smallest index of a product -/

/-- The smallest index of `X × Y` for finite free simplicial `ℤ/2`-complexes `X`, `Y` with
`ind X = ind Y = M`, the number `T(M)` of *Counterexamples to the topological Hedetniemi
conjecture*. The topological Hedetniemi conjecture states that it is equal to `M`. -/
noncomputable def minProductIndex (M : ℕ) : ℕ := sInf {n | IsIndexPair M n}

theorem IsIndexPair.minProductIndex_le {M n : ℕ} (h : IsIndexPair M n) : minProductIndex M ≤ n :=
  Nat.sInf_le h

/-- The number `minProductIndex M` is the index of a product as soon as there is a pair of finite
free simplicial complexes of index `M`. -/
theorem IsIndexPair.isIndexPair_minProductIndex {M n : ℕ} (h : IsIndexPair M n) :
    IsIndexPair M (minProductIndex M) :=
  Nat.sInf_mem (s := {n | IsIndexPair M n}) ⟨n, h⟩

/-- `T(M) ≤ M - 1` for `M ≥ 12`. -/
theorem minProductIndex_le_sub_one {M : ℕ} (hM : 12 ≤ M) : minProductIndex M ≤ M - 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ M by omega)
  exact (isIndexPair_add_one (by omega)).minProductIndex_le

/-- `T(M) ≤ M - ⌊(M - 14) / 4⌋` for `M ≥ 18`. -/
theorem minProductIndex_le_sub_div {M : ℕ} (hM : 18 ≤ M) :
    minProductIndex M ≤ M - (M - 14) / 4 := by
  have h := isIndexPair_add (n := M - (M - 14) / 4) (g := (M - 14) / 4) (by omega) (by omega)
  rw [show M - (M - 14) / 4 + (M - 14) / 4 = M by omega] at h
  exact h.minProductIndex_le

/-- `T(M) ≤ M / 2 + 16 M / (3 log₄ M)` for `M ≥ 64`. -/
theorem minProductIndex_le_halfIndex {M : ℕ} (hM : 64 ≤ M) :
    (minProductIndex M : ℝ) ≤ M / 2 + 16 / 3 * (M / Real.logb 4 M) := by
  have h1 := (isIndexPair_halfIndex hM).minProductIndex_le
  have h2 : (minProductIndex M : ℝ) ≤ halfIndex M := by exact_mod_cast h1
  linarith [halfIndex_sub_half_le hM]

/-! ### Joins -/

/-- **Corollary 3 of *Counterexamples to the topological Hedetniemi conjecture*.** For every `D`
there are finite free simplicial `ℤ/2`-complexes with `ind X + ind Y + 1 - ind (X ∗ Y) ≥ D`. -/
theorem existsJoinDefectGE (D : ℤ) : ExistsJoinDefectGE D := by
  refine existsJoinDefectGE_of_forall_isIndexPair (fun D => ?_) D
  exact ⟨3 * (D + 1) + 14 + (D + 1), 3 * (D + 1) + 14, by omega,
    isIndexPair_add (by omega) le_rfl⟩

/-! ### Chromatic numbers -/

open Lovasz KneserProducts

/-- **Corollary 4 of *Counterexamples to the topological Hedetniemi conjecture* for `M = n + 1`.**
For `n ≥ 11` and every `h` there are finite simple graphs `P`, `Q` without odd cycles of length at
most `h` such that `χ(P) = χ(Q) = n + 3` and `χ(P × Q) = n + 2`, and such that the lower bound
`ind B + 2` is sharp for `P`, `Q` and `P × Q`. -/
theorem exists_graphs_add_one {n : ℕ} (hn : 11 ≤ n) (h : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      (∀ v (c : Q.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      P.chromaticNumber = (n + 1 : ℕ) + 2 ∧ Q.chromaticNumber = (n + 1 : ℕ) + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      (P.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex P).Realization + 2 ∧
      (Q.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex Q).Realization + 2 ∧
      ((tensor P Q).chromaticNumber : WithBot ℕ∞) =
        Z2.ind (boxComplex (tensor P Q)).Realization + 2 :=
  exists_graphs_of_isIndexPair_of_oddCycles (isIndexPair_add_one hn) h

/-- Corollary 4 of *Counterexamples to the topological Hedetniemi conjecture* for `M = n + g`,
`g ≥ 1` and `n ≥ 3 g + 14`. -/
theorem exists_graphs_add {n g : ℕ} (hg : 1 ≤ g) (hn : 3 * g + 14 ≤ n) (h : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      (∀ v (c : Q.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      P.chromaticNumber = (n + g : ℕ) + 2 ∧ Q.chromaticNumber = (n + g : ℕ) + 2 ∧
      (tensor P Q).chromaticNumber = n + 2 ∧
      (P.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex P).Realization + 2 ∧
      (Q.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex Q).Realization + 2 ∧
      ((tensor P Q).chromaticNumber : WithBot ℕ∞) =
        Z2.ind (boxComplex (tensor P Q)).Realization + 2 :=
  exists_graphs_of_isIndexPair_of_oddCycles (isIndexPair_add hg hn) h

/-- Corollary 4 of *Counterexamples to the topological Hedetniemi conjecture* for `M ≥ 64` and
`n = halfIndex M`, a number of size `M / 2 + O(M / log M)`. -/
theorem exists_graphs_halfIndex {M : ℕ} (hM : 64 ≤ M) (h : ℕ) :
    ∃ (a b : ℕ) (P : SimpleGraph (Fin a)) (Q : SimpleGraph (Fin b)),
      (∀ v (c : P.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      (∀ v (c : Q.Walk v v), c.IsCycle → Odd c.length → ¬ c.length ≤ h) ∧
      P.chromaticNumber = M + 2 ∧ Q.chromaticNumber = M + 2 ∧
      (tensor P Q).chromaticNumber = halfIndex M + 2 ∧
      (P.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex P).Realization + 2 ∧
      (Q.chromaticNumber : WithBot ℕ∞) = Z2.ind (boxComplex Q).Realization + 2 ∧
      ((tensor P Q).chromaticNumber : WithBot ℕ∞) =
        Z2.ind (boxComplex (tensor P Q)).Realization + 2 :=
  exists_graphs_of_isIndexPair_of_oddCycles (isIndexPair_halfIndex hM) h

end TopComb.Hedetniemi
