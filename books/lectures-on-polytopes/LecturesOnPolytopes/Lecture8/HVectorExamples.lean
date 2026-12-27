module

public import LecturesOnPolytopes.Lecture8.PartitionableComplexes
public import TopComb.Shelling.DifferenceTable

/-!
# Lecture 8: h-vectors by the difference table

G. M. Ziegler, *Lectures on Polytopes*, Section 8.3, pp. 250–253: Stanley's trick and the
Examples 8.20 and 8.22.

The octahedron is given by the eight facets of its boundary complex, as sets of vertices. The pairs
of opposite vertices are `1, 4` and `2, 5` and `3, 6`.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb

namespace LecturesOnPolytopes

/-- **Stanley's trick** (p. 250). The difference table for the numbers `f_(-1), f_0, …` of the faces
of a simplicial complex contains the h-vector in its row `d + 1`. -/
theorem page_250_difference_table {ι : Type*} (K : PreAbstractSimplicialComplex ι) {d k : ℕ}
    (hk : k ≤ d) : differenceTable (fun i => (K.augFaceCount i : ℤ)) (d + 1) k = K.hNumber d k :=
  differenceTable_augFaceCount K hk

/-- The h-vector from the f-vector, by a finite computation of the difference table. -/
private theorem hNumber_of_table {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}
    {f : ℕ → ℤ} (hf : ∀ i ≤ d, (K.augFaceCount i : ℤ) = f i) {k : ℕ} (hk : k ≤ d) :
    K.hNumber d k = differenceTable f (d + 1) k := by
  have key : ∀ n ≤ d, ∀ k ≤ n, differenceTable (fun i => (K.augFaceCount i : ℤ)) n k =
      differenceTable f n k := by
    intro n
    induction n with
    | zero =>
      intro _ k hk
      obtain rfl := Nat.le_zero.1 hk
      simpa using hf 0 (Nat.zero_le _)
    | succ n ih =>
      intro hn k hk
      cases k with
      | zero => simpa using hf 0 (Nat.zero_le _)
      | succ k =>
        rcases (Nat.succ_le_succ_iff.1 hk).eq_or_lt with rfl | hlt
        · simpa using hf (k + 1) hn
        · rw [differenceTable_succ_succ hlt, differenceTable_succ_succ hlt,
            ih (by omega) _ hlt, ih (by omega) _ hlt.le]
  rw [← differenceTable_augFaceCount K hk]
  cases k with
  | zero => simpa using hf 0 (Nat.zero_le _)
  | succ k =>
    rw [differenceTable_succ_succ hk, differenceTable_succ_succ hk, key d le_rfl _ hk,
      key d le_rfl _ (by omega)]

/-- **Example 8.20(i)** (p. 251). The table for the f-vector `(1, 6, 7)` of the graph on p. 248: its
rows are `1`, then `1, 6`, then `1, 5, 7`, and the h-vector `(1, 4, 2)`. -/
theorem example_8_20_i :
    (∀ i ≤ 2, ((ofFacets graphFacets).augFaceCount i : ℤ) = [1, 6, 7].getD i 0) ∧
      (List.range 3).map ((ofFacets graphFacets).hNumber 2) = [1, 4, 2] := by
  have h : ∀ i ≤ 2, ((ofFacets graphFacets).augFaceCount i : ℤ) = [1, 6, 7].getD i 0 := by
    intro i hi
    rw [page_248_example_partition.augFaceCount_eq hi]
    revert i
    decide +kernel
  refine ⟨h, ?_⟩
  rw [List.map_congr_left fun k hk => hNumber_of_table h (Nat.le_of_lt_succ (List.mem_range.1 hk))]
  decide +kernel

/-! ### The octahedron -/

/-- The facets `123, 126, 135, 156, 234, 246, 345, 456` of the octahedron. The vertex `i` of the
book is `i - 1` here. -/
def octahedronFacets : Fin 8 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 1, 5}, {0, 2, 4}, {0, 4, 5}, {1, 2, 3}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}]

/-- The restriction sets `∅, 6, 5, 56, 4, 46, 45, 456`. -/
def octahedronRestrictions : Fin 8 → Finset (Fin 6) :=
  ![∅, {5}, {4}, {4, 5}, {3}, {3, 5}, {3, 4}, {3, 4, 5}]

/-- The restriction sets `∅, 3, 2, 23, 1, 13, 12, 123` of the reversed order. -/
def octahedronReversedRestrictions : Fin 8 → Finset (Fin 6) :=
  ![∅, {2}, {1}, {1, 2}, {0}, {0, 2}, {0, 1}, {0, 1, 2}]

/-- The faces of the octahedron are the nonempty sets of vertices that contain no pair of opposite
vertices. -/
theorem mem_octahedron_iff {σ : Finset (Fin 6)} :
    σ ∈ ofFacets octahedronFacets ↔ σ.Nonempty ∧ ∀ i ∈ σ, i + 3 ∉ σ := by
  rw [mem_ofFacets_iff]
  revert σ
  decide +kernel

/-- **Example 8.22** (pp. 252–253). The order `123, 126, 135, 156, 234, 246, 345, 456` of the facets
of the octahedron is a shelling, with the restriction sets `∅, 6, 5, 56, 4, 46, 45, 456`. -/
theorem example_8_22_shelling : IsShellingOrder 2 octahedronFacets ∧
    ∀ j, restrictionSet octahedronFacets j = octahedronRestrictions j := by
  constructor
  · rw [isShellingOrder_iff_finset]
    decide +kernel
  · intro j
    ext x
    rw [mem_restrictionSet_iff_erase_subset]
    revert j x
    decide +kernel

/-- **Example 8.22** (p. 253), the reversed order. It is a shelling as well, with the restriction
sets `∅, 3, 2, 23, 1, 13, 12, 123`. -/
theorem example_8_22_reversed : IsShellingOrder 2 (octahedronFacets ∘ Fin.rev) ∧
    ∀ j, restrictionSet (octahedronFacets ∘ Fin.rev) j = octahedronReversedRestrictions j := by
  constructor
  · rw [isShellingOrder_iff_finset]
    decide +kernel
  · intro j
    ext x
    rw [mem_restrictionSet_iff_erase_subset]
    revert j x
    decide +kernel

/-- **Example 8.22** (p. 253). The restriction sets in the reversed shelling are the complements in
the facets of the restriction sets in the shelling. -/
theorem example_8_22_complements (j : Fin 8) :
    octahedronReversedRestrictions j.rev = octahedronFacets j \ octahedronRestrictions j := by
  revert j
  decide

/-- **Examples 8.20(ii) and 8.22** (pp. 251–253). The boundary complex of the octahedron has the
f-vector `(1, 6, 12, 8)` and the h-vector `(1, 3, 3, 1)`. -/
theorem example_8_20_ii :
    (∀ i ≤ 3, ((ofFacets octahedronFacets).augFaceCount i : ℤ) = [1, 6, 12, 8].getD i 0) ∧
      (List.range 4).map ((ofFacets octahedronFacets).hNumber 3) = [1, 3, 3, 1] := by
  have hp := isFacePartition_restrictionSet (by decide) example_8_22_shelling.1
  rw [funext example_8_22_shelling.2] at hp
  have h : ∀ i ≤ 3, ((ofFacets octahedronFacets).augFaceCount i : ℤ) =
      [1, 6, 12, 8].getD i 0 := by
    intro i hi
    rw [hp.augFaceCount_eq hi]
    revert i
    decide +kernel
  refine ⟨h, ?_⟩
  rw [List.map_congr_left fun k hk => hNumber_of_table h (Nat.le_of_lt_succ (List.mem_range.1 hk))]
  decide +kernel

/-! ### A simplex and six points -/

/-- The facets of the complex in Example 8.20(iii): a simplex with six vertices and six points. -/
def simplexAndPoints : Fin 7 → Finset (Fin 12) :=
  ![{0, 1, 2, 3, 4, 5}, {6}, {7}, {8}, {9}, {10}, {11}]

/-- **Example 8.20(iii)** (p. 251). A simplex of dimension five with six further isolated vertices
has the f-vector `(1, 12, 15, 20, 15, 6, 1)` and the h-vector `(1, 6, -30, 60, -60, 30, -6)`. -/
theorem example_8_20_iii :
    (∀ i ≤ 6, ((ofFacets simplexAndPoints).augFaceCount i : ℤ) =
        [1, 12, 15, 20, 15, 6, 1].getD i 0) ∧
      (List.range 7).map ((ofFacets simplexAndPoints).hNumber 6) =
        [1, 6, -30, 60, -60, 30, -6] := by
  have h0 : (ofFacets simplexAndPoints).faceCount 0 = 12 := by
    rw [faceCount_def, show {σ : Finset (Fin 12) | σ ∈ ofFacets simplexAndPoints ∧
      σ.card = 0 + 1} = ((Finset.univ.powersetCard 1 : Finset (Finset (Fin 12))) :
        Set (Finset (Fin 12))) from ?_, Set.ncard_coe_finset, Finset.card_powersetCard]
    · rfl
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    rw [mem_ofFacets_iff]
    revert x
    decide +kernel
  have h1 : ∀ i, (ofFacets simplexAndPoints).faceCount (i + 1) = Nat.choose 6 (i + 2) := by
    intro i
    rw [faceCount_def, show {σ : Finset (Fin 12) | σ ∈ ofFacets simplexAndPoints ∧
      σ.card = i + 1 + 1} = ((Finset.powersetCard (i + 2) {0, 1, 2, 3, 4, 5} :
        Finset (Finset (Fin 12))) : Set (Finset (Fin 12))) from ?_, Set.ncard_coe_finset,
        Finset.card_powersetCard]
    · rfl
    ext σ
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard, mem_ofFacets_iff]
    refine ⟨fun ⟨⟨_, j, hj⟩, h⟩ => ⟨?_, h⟩, fun ⟨h, hc⟩ =>
      ⟨⟨Finset.card_pos.1 (by omega), 0, h⟩, hc⟩⟩
    by_cases hj0 : j = 0
    · subst hj0
      exact hj
    · have h2 : (simplexAndPoints j).card = 1 := by
        clear hj
        revert j
        decide
      have := Finset.card_le_card hj
      omega
  have h : ∀ i ≤ 6, ((ofFacets simplexAndPoints).augFaceCount i : ℤ) =
      [1, 12, 15, 20, 15, 6, 1].getD i 0 := by
    intro i hi
    rcases i with - | - | i
    · simp
    · rw [augFaceCount_succ, h0]
      rfl
    · rw [augFaceCount_succ, h1]
      have : i ≤ 4 := by omega
      clear hi
      revert i
      decide
  refine ⟨h, ?_⟩
  rw [List.map_congr_left fun k hk => hNumber_of_table h (Nat.le_of_lt_succ (List.mem_range.1 hk))]
  decide +kernel

end LecturesOnPolytopes
