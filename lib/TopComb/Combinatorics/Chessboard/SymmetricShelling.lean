module

public import TopComb.Combinatorics.Chessboard.SymmetricComplex
public import TopComb.Combinatorics.Chessboard.Shelling
public import TopComb.Combinatorics.Chessboard.SymmetricBasic
public import TopComb.Combinatorics.Chessboard.SymmetricTransfer

/-!
# Shellability of symmetric multiple chessboard complexes

Balanced column capacities differ by at most one. Their permutations are ordered by decreasing
lexicographic order, and the full placements with each capacity vector use the fixed-capacity
shelling order. Between distinct capacity vectors, transferring one rook from a later surplus
column to the first deficient column gives the shelling exchange.

This proves Theorem 4.2 of arXiv:1502.05290, stated as Theorem 3.2 of arXiv:1702.05466.
-/

@[expose] public section

open Finset OrderDual

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Lexicographic comparison of finite coordinate vectors at their first difference. -/
theorem ofFn_lt_iff_first_difference {a b : Fin n → ℕ} :
    List.ofFn a < List.ofFn b ↔
      ∃ i, (∀ j, j < i → a j = b j) ∧ a i < b i := by
  constructor
  · intro h
    rcases List.lt_iff_exists.mp h with hprefix | ⟨i, hi, _, hprior, hlt⟩
    · simp only [List.length_ofFn, lt_self_iff_false, and_false] at hprefix
    · have hin : i < n := by simpa only [List.length_ofFn] using hi
      refine ⟨⟨i, hin⟩, ?_, ?_⟩
      · intro j hji
        simpa only [List.getElem_ofFn] using hprior j.val hji
      · simpa only [List.getElem_ofFn] using hlt
  · rintro ⟨i, hprior, hlt⟩
    apply List.lt_iff_exists.mpr
    refine Or.inr ⟨i.val, ?_, ?_, ?_, ?_⟩
    · simpa only [List.length_ofFn] using i.isLt
    · simpa only [List.length_ofFn] using i.isLt
    · intro j hji
      simpa only [List.getElem_ofFn] using hprior ⟨j, lt_trans hji i.isLt⟩ hji
    · simpa only [List.getElem_ofFn] using hlt

/-- The capacity vector in decreasing lexicographic order, followed by the fixed-capacity key. -/
def symmetricShellingKey (U : Finset α) (A : Fin n → Finset α) :
    (List ℕ)ᵒᵈ ×ₗ List (ShellingHead α) :=
  toLex (toDual (List.ofFn fun i => (A i).card), shellingKey U A)

/-- A larger lexicographic capacity vector appears earlier in the symmetric shelling. -/
theorem symmetricShellingKey_lt_of_capacity_lt {U : Finset α}
    {A B : Fin n → Finset α}
    (h : List.ofFn (fun i => (B i).card) < List.ofFn (fun i => (A i).card)) :
    symmetricShellingKey U A < symmetricShellingKey U B := by
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Within one capacity vector, the symmetric key uses the fixed-capacity shelling order. -/
theorem symmetricShellingKey_lt_of_capacity_eq {U : Finset α}
    {A B : Fin n → Finset α} (hcard : ∀ i, (A i).card = (B i).card)
    (hkey : shellingKey U A < shellingKey U B) :
    symmetricShellingKey U A < symmetricShellingKey U B := by
  exact Prod.Lex.toLex_lt_toLex.mpr
    (Or.inr ⟨congrArg (fun f : Fin n → ℕ => toDual (List.ofFn f)) (funext hcard), hkey⟩)

/-- Distinct symmetric full placements have distinct ordered keys. -/
theorem SymmetricPlacement.symmetricShellingKey_injective
    {U : Finset α} {k : Fin n → ℕ} :
    Function.Injective (fun A : SymmetricPlacement U k => symmetricShellingKey U A) := by
  intro A B heq
  have hkey : shellingKey U A = shellingKey U B :=
    congrArg (fun h => (ofLex h).2) heq
  apply Subtype.ext
  exact shellingKey_injective_of_grounded_disjoint
    A.toPlacement.property.1 A.toPlacement.property.2.2
    B.toPlacement.property.1 B.toPlacement.property.2.2 hkey

/-- Equal total capacities force a compensating surplus after the first deficit. -/
theorem exists_later_capacity_surplus {a b : Fin n → ℕ} (hsum : ∑ i, a i = ∑ i, b i)
    {i : Fin n} (hprior : ∀ j, j < i → b j = a j) (hi : b i < a i) :
    ∃ j, i < j ∧ a j < b j := by
  have hex : ∃ j, a j < b j := by
    by_contra! hnot
    have hlt : ∑ j, b j < ∑ j, a j :=
      sum_lt_sum (fun j _ => hnot j) ⟨i, mem_univ _, hi⟩
    exact (ne_of_lt hlt) hsum.symm
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_, hj⟩
  rcases lt_trichotomy j i with hji | rfl | hij
  · have heq := hprior j hji
    omega
  · omega
  · exact hij

/-- The exchange between distinct balanced capacity vectors in Theorem 4.2 of
arXiv:1502.05290 transfers a rook from a later surplus column to the first deficient column. -/
theorem symmetric_exchange_of_capacity_lt {U : Finset α} {k : Fin n → ℕ}
    (A B : SymmetricPlacement U k) (hk : ∀ i j, k i ≤ k j + 1)
    (hlt : List.ofFn B.capacity < List.ofFn A.capacity) :
    ∃ C : SymmetricPlacement U k,
      symmetricShellingKey U C < symmetricShellingKey U B ∧
        ∃ x ∈ vertices B \ vertices A, vertices C ∩ vertices B = (vertices B).erase x := by
  obtain ⟨i, hprior, hi⟩ := ofFn_lt_iff_first_difference.mp hlt
  have hsum : ∑ l, A.capacity l = ∑ l, B.capacity l := by simp only [A.sum_capacity,
    B.sum_capacity]
  obtain ⟨j, hij, hj⟩ := exists_later_capacity_surplus hsum hprior hi
  have hupper := B.capacity_le_capacity_add_one B hk j i
  have hlower := A.capacity_le_capacity_add_one A hk i j
  have hgap : (B j).card = (B i).card + 1 := by
    change B.capacity j = B.capacity i + 1
    omega
  obtain ⟨a, haB, haA⟩ := exists_mem_notMem_of_card_lt_card hj
  let C := B.transfer i j a hij.ne haB hgap
  refine ⟨C, ?_, (a, j), ?_, ?_⟩
  · apply symmetricShellingKey_lt_of_capacity_lt
    apply ofFn_lt_iff_first_difference.mpr
    refine ⟨i, ?_, ?_⟩
    · intro l hli
      exact (B.capacity_transfer_of_ne i j a hij.ne haB hgap
        hli.ne (hli.trans hij).ne).symm
    · have htarget := B.capacity_transfer_target i j a hij.ne haB hgap
      change B.capacity i < C.capacity i
      dsimp only [C]
      omega
  · exact mem_sdiff.mpr ⟨mem_vertices.mpr haB, fun h => haA (mem_vertices.mp h)⟩
  · exact B.vertices_transfer_inter i j a hij.ne haB hgap

/-- Placements in the same capacity class use the fixed-capacity chessboard exchange. -/
theorem symmetric_exchange_of_capacity_eq {U : Finset α} {k : Fin n → ℕ}
    (A B : SymmetricPlacement U k) (hcap : A.capacity = B.capacity)
    (hslack : (∑ i, k i) + n ≤ U.card + 1)
    (hlt : shellingKey U A < shellingKey U B) :
    ∃ C : SymmetricPlacement U k,
      symmetricShellingKey U C < symmetricShellingKey U B ∧
        ∃ x ∈ vertices B \ vertices A, vertices C ∩ vertices B = (vertices B).erase x := by
  let A' : Placement U B.capacity := ⟨A, by
    have hA := A.toPlacement.property
    change IsPlacement U A.capacity (A : Fin n → Finset α) at hA
    rwa [hcap] at hA⟩
  have hslack' : (∑ i, B.capacity i) + n ≤ U.card + 1 := by
    rwa [B.sum_capacity]
  have hlt' : shellingKey U A' < shellingKey U B.toPlacement := by
    simpa only [A', SymmetricPlacement.toPlacement] using hlt
  obtain ⟨s, a, c, ha, hna, hc, hmove⟩ :=
    exists_earlier_move A' B.toPlacement hslack' hlt'
  obtain ⟨hcU, hcfresh⟩ := mem_holes.mp hc
  let C' := B.toPlacement.move s a c ha hcU hcfresh
  refine ⟨B.ofPlacement C', ?_, (a, s), ?_, ?_⟩
  · apply symmetricShellingKey_lt_of_capacity_eq
    · intro i
      exact congrFun (B.capacity_ofPlacement C') i
    · simpa only [SymmetricPlacement.ofPlacement, SymmetricPlacement.ofPermutedCapacity,
        C', Placement.move, SymmetricPlacement.toPlacement] using hmove
  · exact mem_sdiff.mpr ⟨mem_vertices.mpr ha, fun h => hna (mem_vertices.mp h)⟩
  · simpa only [SymmetricPlacement.ofPlacement, SymmetricPlacement.ofPermutedCapacity,
      C', Placement.move, SymmetricPlacement.toPlacement] using
      B.toPlacement.vertices_move_inter s a c ha hcU hcfresh

/-- The facet exchange criterion for the capacity-block shelling of Theorem 4.2 of
arXiv:1502.05290, cited as Theorem 3.2 of arXiv:1702.05466. -/
theorem symmetric_shelling_exchange {U : Finset α} {k : Fin n → ℕ}
    (A B : SymmetricPlacement U k) (hk : ∀ i j, k i ≤ k j + 1)
    (hslack : (∑ i, k i) + n ≤ U.card + 1)
    (hlt : symmetricShellingKey U A < symmetricShellingKey U B) :
    ∃ C : SymmetricPlacement U k,
      symmetricShellingKey U C < symmetricShellingKey U B ∧
        ∃ x ∈ vertices B \ vertices A, vertices C ∩ vertices B = (vertices B).erase x := by
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with hcap | ⟨hcap, hkey⟩
  · exact symmetric_exchange_of_capacity_lt A B hk hcap
  · have hcap' : A.capacity = B.capacity :=
      List.ofFn_injective (toDual.injective hcap)
    exact symmetric_exchange_of_capacity_eq A B hcap' hslack hkey

/-- Symmetric multiple chessboard complexes with balanced capacities are shellable under
the size bound of Theorem 4.2 of arXiv:1502.05290 and Theorem 3.2 of arXiv:1702.05466. -/
theorem isShellable_symmetricPre {U : Finset α} {k : Fin n → ℕ}
    (hk : ∀ i j, k i ≤ k j + 1) (hslack : (∑ i, k i) + n ≤ U.card + 1) :
    (symmetricPre U k).IsShellable ((∑ i, k i) - 1) := by
  by_cases hzero : (∑ i, k i) = 0
  · rw [symmetricPre_eq_bot_of_sum_eq_zero hzero]
    refine PreAbstractSimplicialComplex.isShellable_iff.mpr
      ⟨0, Fin.elim0, ?_, ?_⟩
    · apply PreAbstractSimplicialComplex.isShellingOrder_iff.mpr
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · exact (PreAbstractSimplicialComplex.ofFacets_zero _).symm
  · have hpos : 0 < ∑ i, k i := Nat.pos_of_ne_zero hzero
    have hU : ∑ i, k i ≤ U.card := by
      cases n with
      | zero => simp
      | succ n => omega
    apply TopComb.isShellable_of_keyed_facets
      (fun A : SymmetricPlacement U k => vertices A) (fun A => symmetricShellingKey U A)
      SymmetricPlacement.symmetricShellingKey_injective
    · intro A
      rw [A.card_vertices]
      omega
    · exact mem_symmetricPre_iff_exists_placement hU
    · exact fun A B hlt => symmetric_shelling_exchange A B hk hslack hlt

end TopComb.Chessboard

namespace TopComb

/-- Balanced symmetric multiple chessboard complexes are shellable under the bound of
Theorem 3.2 of arXiv:1702.05466, proved in Theorem 4.2 of arXiv:1502.05290. -/
theorem isShellable_symmetricMultiChessCx {m n : ℕ} (k : Fin n → ℕ)
    (hk : ∀ i j, k i ≤ k j + 1) (hbound : (∑ i, k i) + n - 1 ≤ m) :
    (symmetricMultiChessCx m k).IsShellable ((∑ i, k i) - 1) := by
  apply isShellable_symmetricMultiChessCx_of_pre k
  apply Chessboard.isShellable_symmetricPre hk
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (show (∑ i, k i) + n ≤ m + 1 by omega)

end TopComb
