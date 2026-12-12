module

public import TopComb.Combinatorics.Chessboard.Exchange
public import TopComb.Combinatorics.Chessboard.Move
public import TopComb.Combinatorics.Chessboard.Residual
public import TopComb.Combinatorics.Chessboard.Facets
public import TopComb.Combinatorics.Chessboard.OrderedFacets
public import TopComb.Combinatorics.Chessboard.Complex

/-!
# Shellability of multiple chessboard complexes

A multiple chessboard with column capacities `k` is shellable when the number of ground labels
is at least `∑ i, k i + n - 1`. The proof orders full placements recursively and supplies a
single-rook exchange for every earlier placement. This is the shellability statement of
Jojić--Vrećica--Živaljević, arXiv:1412.0386, Theorem 4.4, and Frick,
arXiv:1702.05466, Theorem 3.1.
-/

@[expose] public section

open Finset

namespace TopComb.Chessboard

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Distinct prefix assignments provide a move that decreases the first hole. -/
theorem hasEarlierMove_of_prefix_ne {U : Finset α} {k : Fin (n + 1) → ℕ}
    (A B : Placement U k) (hcap : (∑ i, k i) < U.card)
    (hfirst : A 0 = B 0)
    (hprefix : prefixRows (firstHole U B) A ≠ prefixRows (firstHole U B) B) :
    HasEarlierMove U A B := by
  obtain ⟨i, a, ha, hna⟩ := exists_prefix_vertex_not_mem A B hfirst hprefix
  obtain ⟨c, hc⟩ := B.holes_nonempty hcap
  obtain ⟨ha, hlt⟩ := mem_prefixRows.mp ha
  refine ⟨i.succ, a, c, ha, hna, hc, ?_⟩
  apply shellingKey_lt_of_hole_lt
  · exact moveRows_apply_ne B a c i.succ_ne_zero.symm
  · exact firstHole_move_lt B.property ha hc hlt

/-- Every pair of full placements in the recursive order admits a single-rook exchange.
This is the exchange criterion used for Theorem 4.4 of arXiv:1412.0386. -/
theorem exists_earlier_move {U : Finset α} {k : Fin n → ℕ} (A B : Placement U k)
    (hslack : (∑ i, k i) + n ≤ U.card + 1)
    (hlt : shellingKey U A < shellingKey U B) : HasEarlierMove U A B := by
  induction n generalizing U with
  | zero => exact (lt_irrefl _ hlt).elim
  | succ n ih =>
    rcases shellingKey_lt_cases hlt with hfirst | ⟨hfirst, hhole⟩ |
      ⟨hfirst, hhole, hprefix⟩ | ⟨hhead, htail⟩
    · exact hasEarlierMove_of_first_lt A B hslack hfirst
    · have hn := pos_tail_of_key_lt_of_first_eq hfirst hlt
      exact hasEarlierMove_of_hole_lt A B (by omega) hfirst hhole
    · have hn := pos_tail_of_key_lt_of_first_eq hfirst hlt
      apply hasEarlierMove_of_prefix_ne A B (by omega) hfirst
      intro heq
      have hpk : prefixKey (firstHole U A) A = prefixKey (firstHole U B) B :=
        prefixKey_eq_iff.mpr (by simpa only [hhole] using heq)
      exact ne_of_lt hprefix hpk
    · obtain ⟨hfirst, hhole, _⟩ := shellingHead_eq_iff.mp hhead
      have hn := pos_tail_of_key_lt_of_first_eq hfirst hlt
      have hground := residualGround_eq_of_shellingHead_eq hhead
      have hcapacity := residualCapacity_eq_of_shellingHead_eq (k := k) hhead
      let A' : Placement (residualGround U (B 0) (firstHole U B))
          (residualCapacity k (firstHole U B) B) :=
        ⟨residualRows (firstHole U A) A, by
          have hp := A.residual.property
          change IsPlacement _ _ (residualRows (firstHole U A) A) at hp
          rwa [hground, hcapacity] at hp⟩
      have htail' : shellingKey (residualGround U (B 0) (firstHole U B)) A' <
          shellingKey (residualGround U (B 0) (firstHole U B)) B.residual := by
        simpa only [A', Placement.residual, hground] using htail
      obtain ⟨s, a, c, ha, hna, hc, hmove⟩ :=
        ih A' B.residual (B.residual_slack hn hslack) htail'
      obtain ⟨haB, haabove⟩ := mem_residualRows.mp ha
      obtain ⟨hcground, hcfresh⟩ := mem_holes.mp hc
      obtain ⟨hcU, hcfirst, hcabove⟩ := mem_residualGround.mp hcground
      have hcfresh' : ∀ i, c ∉ B i := by
        intro i
        refine Fin.cases hcfirst (fun j hj => ?_) i
        exact hcfresh j (mem_residualRows.mpr ⟨hj, hcabove⟩)
      have hna' : a ∉ A s.succ := by
        intro haA
        apply hna
        exact mem_residualRows.mpr ⟨haA, by simpa only [hhole] using haabove⟩
      refine ⟨s.succ, a, c, haB, hna', mem_holes.mpr ⟨hcU, hcfresh'⟩, ?_⟩
      have hheadMove := shellingHead_move_eq_of_above U B s a c haabove hcabove
      apply shellingKey_lt_of_head_eq hheadMove
      have hholeMove := firstHole_move_eq_of_above U B s.succ a c haabove hcabove
      rw [hholeMove, moveRows_apply_ne B a c s.succ_ne_zero.symm,
        residualRows_move B s a c hcabove]
      exact hmove

/-- The multiple chessboard complex is shellable under the size bound of Theorem 4.4 of
arXiv:1412.0386, stated as Theorem 3.1 of arXiv:1702.05466. Zero capacities are permitted. -/
theorem isShellable_legalPre {U : Finset α} {k : Fin n → ℕ}
    (hslack : (∑ i, k i) + n ≤ U.card + 1) :
    (legalPre U k).IsShellable ((∑ i, k i) - 1) := by
  by_cases hk : (∑ i, k i) = 0
  · rw [legalPre_eq_bot_of_sum_eq_zero hk]
    refine PreAbstractSimplicialComplex.isShellable_iff.mpr
      ⟨0, Fin.elim0, ?_, ?_⟩
    · apply PreAbstractSimplicialComplex.isShellingOrder_iff.mpr
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    · exact (PreAbstractSimplicialComplex.ofFacets_zero _).symm
  · have hpos : 0 < ∑ i, k i := Nat.pos_of_ne_zero hk
    have hU : ∑ i, k i ≤ U.card := by
      cases n with
      | zero => simp
      | succ n => omega
    apply TopComb.isShellable_of_keyed_facets
      (fun A : Placement U k => vertices A) (fun A => shellingKey U A)
      Placement.shellingKey_injective
    · intro A
      rw [A.card_vertices]
      omega
    · exact mem_legalPre_iff_exists_placement hU
    · intro A B hlt
      obtain ⟨s, a, c, ha, hna, hc, hmove⟩ := exists_earlier_move A B hslack hlt
      obtain ⟨hcU, hcfresh⟩ := mem_holes.mp hc
      refine ⟨B.move s a c ha hcU hcfresh, hmove, (a, s), ?_, ?_⟩
      · exact mem_sdiff.mpr ⟨mem_vertices.mpr ha, fun h => hna (mem_vertices.mp h)⟩
      · exact B.vertices_move_inter s a c ha hcU hcfresh

end TopComb.Chessboard

namespace TopComb

/-- Multiple chessboard complexes are shellable under the bound of Theorem 4.4 of
arXiv:1412.0386, stated as Theorem 3.1 of arXiv:1702.05466. -/
theorem isShellable_multiChessCx {m n : ℕ} (k : Fin n → ℕ)
    (hbound : (∑ i, k i) + n - 1 ≤ m) :
    (multiChessCx m k).IsShellable ((∑ i, k i) - 1) := by
  apply isShellable_multiChessCx_of_legalPre
  apply Chessboard.isShellable_legalPre
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (show (∑ i, k i) + n ≤ m + 1 by omega)

end TopComb
