module

public import TopComb.Greedoids.BasisComplex

/-!
# The shortest circuits in basis graphs

* `TopComb.Greedoids.isFirstKind_or_isSecondKind`: every triangle in the basis graph of a matroid is
  of the first or of the second kind.
* `TopComb.Greedoids.isBasisSquare_iff`: the circuits of length four without diagonals in the basis
  graph of a matroid are the squares `A ∪ x ∪ u`, `A ∪ x ∪ v`, `A ∪ y ∪ v`, `A ∪ y ∪ u`.
* `TopComb.Greedoids.homotopic_matroid_of_length`: Maurer's theorem with all closed walks of length
  two, three and four as elementary homotopies.
* `TopComb.Greedoids.threePointGreedoid`: a 3-connected interval greedoid of rank three whose basis
  graph has a triangle of neither kind (`not_isFirstKind_threePointGreedoid`,
  `not_isSecondKind_threePointGreedoid`). So the description of the triangles is a property of
  matroids and not of all greedoids.
* `TopComb.Greedoids.exists_isKConnected_not_isConnBelow`: a greedoid of rank one that is
  `k`-connected for every `k` although the poset of its nonempty feasible sets is not connected.

## References

* S. B. Maurer, *Matroid basis graphs. I*, J. Combin. Theory Ser. B 14 (1973), 216–240.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
-/

@[expose] public section

open Finset TopComb.PolygonComplexes TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.Greedoids

open Greedoid SimpleGraph

variable {E : Type*} [DecidableEq E] [Finite E]

section General

variable {F : Greedoid E} {B C D D' : Base F}

/-- If `B` and `C` are adjacent and `i ∈ B` is not in `C`, all other elements of `B` are in `C`. -/
theorem erase_subset_of_adj (h : (basisGraph F).Adj B C) {i : E} (hi : i ∈ B.1) (hiC : i ∉ C.1) :
    B.1.erase i ⊆ C.1 := by
  have h1 : B.1 ∩ C.1 = B.1.erase i := eq_of_subset_of_card_le
    (fun e he => mem_erase.2 ⟨fun h => hiC (h ▸ (mem_inter.1 he).2), (mem_inter.1 he).1⟩)
    (by rw [card_erase_of_mem hi, B.2.card, ← h.2]; omega)
  exact h1 ▸ inter_subset_right

/-- The diagonals of a square are not edges of the basis graph. -/
theorem IsBasisSquare.not_adj (h : IsBasisSquare B C D D') (hBC : B ≠ C) (hBD : B ≠ D') :
    ¬ (basisGraph F).Adj B D ∧ ¬ (basisGraph F).Adj C D' := by
  obtain ⟨A, x, y, u, v, hA, hr, hB, hC, hD, hD'⟩ := h
  have hxy : x ≠ y := by
    rintro rfl
    exact hBD (Subtype.ext (hB.trans hD'.symm))
  have huv : u ≠ v := by
    rintro rfl
    exact hBC (Subtype.ext (hB.trans hC.symm))
  have kB := insert_insert_ne_notMem hB (by rw [B.2.card, hr])
  have kC := insert_insert_ne_notMem hC (by rw [C.2.card, hr])
  have kD := insert_insert_ne_notMem hD (by rw [D.2.card, hr])
  have kD' := insert_insert_ne_notMem hD' (by rw [D'.2.card, hr])
  constructor
  · intro h
    have h1 : B.1 ∩ D.1 = A := by
      ext e
      rw [hB, hD]
      simp only [mem_inter, mem_insert]
      grind
    have := h.2
    rw [h1] at this
    omega
  · intro h
    have h1 : C.1 ∩ D'.1 = A := by
      ext e
      rw [hC, hD']
      simp only [mem_inter, mem_insert]
      grind
    have := h.2
    rw [h1] at this
    omega

end General

/-! ### Matroids -/

section Matroid

variable {M : Matroid E} {B C D D' : Base (ofMatroid M)}

/-- In a matroid, different bases with at least `r - 1` common elements are adjacent. -/
theorem adj_of_subset_matroid {A : Finset E} (hB : A ⊆ B.1) (hC : A ⊆ C.1)
    (hr : (ofMatroid M).rank ≤ A.card + 1) (hBC : B ≠ C) : (basisGraph (ofMatroid M)).Adj B C :=
  basisGraph_adj_of_subset (B.2.feasible.subset (coe_subset.2 hB)) hr hB hC hBC

/-- **The triangles in the basis graph of a matroid** are of the first or of the second kind. -/
theorem isFirstKind_or_isSecondKind (h₁ : (basisGraph (ofMatroid M)).Adj B C)
    (h₂ : (basisGraph (ofMatroid M)).Adj C D) (h₃ : (basisGraph (ofMatroid M)).Adj D B) :
    IsFirstKind B C D ∨ IsSecondKind B C D := by
  obtain ⟨b, hb⟩ := exists_eq_insert h₁.2 (inter_subset_left (s₁ := B.1) (s₂ := C.1))
  obtain ⟨c, hc⟩ := exists_eq_insert h₁.2 (inter_subset_right (s₁ := B.1) (s₂ := C.1))
  by_cases hD : B.1 ∩ C.1 ⊆ D.1
  · obtain ⟨d, hd⟩ := exists_eq_insert h₁.2 hD
    exact .inl ⟨_, b, c, d, h₁.1, h₁.2, hb, hc, hd⟩
  obtain ⟨i, hi, hiD⟩ := not_subset.1 hD
  obtain ⟨hiB, hiC⟩ := mem_inter.1 hi
  have h4 := erase_subset_of_adj h₃.symm hiB hiD
  have h5 := erase_subset_of_adj h₂ hiC hiD
  have hr := h₁.2
  have hIf := h₁.1
  have hbc : b ≠ c := by
    rintro rfl
    exact h₁.ne (Subtype.ext (hb.trans hc.symm))
  have hbI : b ∉ B.1 ∩ C.1 := fun h => by
    have := B.2.card
    rw [hb, insert_eq_of_mem h] at this
    omega
  have hcI : c ∉ B.1 ∩ C.1 := fun h => by
    have := C.2.card
    rw [hc, insert_eq_of_mem h] at this
    omega
  generalize B.1 ∩ C.1 = I at *
  have hbi : b ≠ i := fun h => hbI (h ▸ hi)
  have hci : c ≠ i := fun h => hcI (h ▸ hi)
  have hsub : insert b (insert c (I.erase i)) ⊆ D.1 := by
    refine insert_subset (h4 (mem_erase.2 ⟨hbi, hb ▸ mem_insert_self _ _⟩))
      (insert_subset (h5 (mem_erase.2 ⟨hci, hc ▸ mem_insert_self _ _⟩)) ?_)
    exact (erase_subset_erase _ (hb ▸ subset_insert _ _)).trans h4
  have hIi := card_erase_add_one hi
  have hf : (ofMatroid M).Feasible (I.erase i) := hIf.subset (coe_subset.2 (erase_subset _ _))
  refine .inr ⟨I.erase i, i, b, c, hf, by omega, ?_, ?_,
    (eq_of_subset_of_card_le hsub ?_).symm⟩
  · rw [insert_comm, insert_erase hi, hb]
  · rw [insert_comm, insert_erase hi, hc]
  · rw [D.2.card, card_insert_of_notMem (by simp [hbc, hbI]), card_insert_of_notMem (by simp [hcI])]
    omega

/-- **The squares in the basis graph of a matroid** are the circuits of length four without
diagonals. -/
theorem isBasisSquare_iff (h₁ : (basisGraph (ofMatroid M)).Adj B C)
    (h₂ : (basisGraph (ofMatroid M)).Adj C D) (h₃ : (basisGraph (ofMatroid M)).Adj D D')
    (h₄ : (basisGraph (ofMatroid M)).Adj D' B) (hBD : B ≠ D) (hCD : C ≠ D') :
    IsBasisSquare B C D D' ↔ ¬ (basisGraph (ofMatroid M)).Adj B D ∧
      ¬ (basisGraph (ofMatroid M)).Adj C D' := by
  refine ⟨fun h => h.not_adj h₁.ne h₄.ne', fun ⟨n₁, n₂⟩ => ?_⟩
  obtain ⟨u, hu⟩ := exists_eq_insert h₁.2 (inter_subset_left (s₁ := B.1) (s₂ := C.1))
  obtain ⟨v, hv⟩ := exists_eq_insert h₁.2 (inter_subset_right (s₁ := B.1) (s₂ := C.1))
  have hID : ¬ B.1 ∩ C.1 ⊆ D.1 := fun h =>
    n₁ (basisGraph_adj_of_subset h₁.1 h₁.2.ge inter_subset_left h hBD)
  obtain ⟨x, hx, hxD⟩ := not_subset.1 hID
  have hxC := (mem_inter.1 hx).2
  have h5 := erase_subset_of_adj h₂ hxC hxD
  have hr := h₁.2
  have hIf := h₁.1
  have huv : u ≠ v := by
    rintro rfl
    exact h₁.ne (Subtype.ext (hu.trans hv.symm))
  have huI : u ∉ B.1 ∩ C.1 := fun h => by
    have := B.2.card
    rw [hu, insert_eq_of_mem h] at this
    omega
  have hvI : v ∉ B.1 ∩ C.1 := fun h => by
    have := C.2.card
    rw [hv, insert_eq_of_mem h] at this
    omega
  generalize B.1 ∩ C.1 = I at *
  have hIx := card_erase_add_one hx
  have hvx : v ≠ x := fun h => hvI (h ▸ hx)
  have hux : u ≠ x := fun h => huI (h ▸ hx)
  -- the set `A` and the representation of the bases
  obtain ⟨A, hA⟩ : ∃ A, A = I.erase x := ⟨_, rfl⟩
  have hxA : x ∉ A := by simp [hA]
  have huA : u ∉ A := by simp [hA, huI]
  have hvA : v ∉ A := by simp [hA, hvI]
  have hI : I = insert x A := by rw [hA, insert_erase hx]
  have hB : B.1 = insert x (insert u A) := by rw [hu, hI, insert_comm]
  have hC : C.1 = insert x (insert v A) := by rw [hv, hI, insert_comm]
  have hAr : A.card + 2 = (ofMatroid M).rank := by rw [hA]; omega
  have hAf : (ofMatroid M).Feasible A := hIf.subset (coe_subset.2 (hA ▸ erase_subset _ _))
  have hvAD : insert v A ⊆ D.1 := by
    rwa [hC, erase_insert (by simp [hxA, Ne.symm hvx])] at h5
  obtain ⟨y, hy⟩ := exists_eq_insert (by rw [card_insert_of_notMem hvA]; omega) hvAD
  have hyA := insert_insert_ne_notMem hy (by rw [D.2.card, hAr])
  have hyx : y ≠ x := fun h => hxD (hy ▸ h ▸ mem_insert_self _ _)
  have hyu : y ≠ u := by
    rintro rfl
    refine n₁ (adj_of_subset_matroid (A := insert y A) ?_ ?_ ?_ hBD)
    · rw [hB]
      exact subset_insert _ _
    · rw [hy]
      exact insert_subset_insert _ (subset_insert _ _)
    · rw [card_insert_of_notMem huA]
      omega
  -- the fourth base
  have hD'r := D'.2.card
  obtain ⟨j, hj, hjD⟩ : ∃ j ∈ B.1, j ∉ D'.1 := not_subset.1 fun h => h₄.ne
    (Subtype.ext (eq_of_subset_of_card_le h (by rw [B.2.card, hD'r])).symm)
  obtain ⟨j', hj', hjD'⟩ : ∃ j ∈ D.1, j ∉ D'.1 := not_subset.1 fun h => h₃.ne
    (Subtype.ext (eq_of_subset_of_card_le h (by rw [D.2.card, hD'r])))
  have h6 := erase_subset_of_adj h₄.symm hj hjD
  have h7 := erase_subset_of_adj h₃ hj' hjD'
  rw [hB] at hj h6
  rw [hy] at hj' h7
  have hjA : j ∉ A := by
    intro hjA
    have hsub : insert x (insert u (insert v (insert y (A.erase j)))) ⊆ D'.1 := by
      intro e he
      have h8 := @h6 e
      have h9 := @h7 e
      have : j' = j := by
        by_contra hne
        exact hjD (h7 (mem_erase.2 ⟨Ne.symm hne, by simp [hjA]⟩))
      subst this
      simp only [mem_insert, mem_erase] at he h8 h9
      grind
    have h8 := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hxA, Ne.symm hux, Ne.symm hvx, Ne.symm hyx]),
      card_insert_of_notMem (by simp [huA, huv, Ne.symm hyu]),
      card_insert_of_notMem (by simp [hvA, Ne.symm hyA.1]),
      card_insert_of_notMem (by simp [hyA.2.1])] at h8
    have := card_erase_add_one hjA
    omega
  have hAD' : A ⊆ D'.1 := fun e he => h6 (mem_erase.2 ⟨fun h => hjA (h ▸ he), by simp [he]⟩)
  have hj'A : j' ∉ A := fun h => hjD' (hAD' h)
  have key : ∀ s t, s ∈ D'.1 → t ∈ D'.1 → s ≠ t → s ∉ A → t ∉ A →
      D'.1 = insert s (insert t A) := fun s t hs ht hst hsA htA =>
    (eq_of_subset_of_card_le (insert_subset hs (insert_subset ht hAD'))
      (by rw [hD'r, card_insert_of_notMem (by simp [hst, hsA]), card_insert_of_notMem htA]
          omega)).symm
  have hadj : ∀ s, s ∉ A → s ∈ D'.1 → s ∈ C.1 → False := fun s hsA hs hsC =>
    n₂ (adj_of_subset_matroid (A := insert s A)
      (insert_subset hsC (by rw [hC]; exact (subset_insert _ _).trans (subset_insert _ _)))
      (insert_subset hs hAD') (by rw [card_insert_of_notMem hsA]; omega) hCD)
  have hxD' : x ∉ D'.1 := fun h => hadj x hxA h (by simp [hC])
  have hvD' : v ∉ D'.1 := fun h => hadj v hvA h (by simp [hC])
  have huD' : u ∈ D'.1 := by
    refine h6 (mem_erase.2 ⟨fun h => ?_, by simp⟩)
    exact hxD' (h6 (mem_erase.2 ⟨fun h' => hux (h.trans h'.symm), by simp⟩))
  have hyD' : y ∈ D'.1 := by
    refine h7 (mem_erase.2 ⟨fun h => ?_, by simp⟩)
    exact hvD' (h7 (mem_erase.2 ⟨fun h' => hyA.1 (h.trans h'.symm), by simp⟩))
  exact ⟨A, x, y, u, v, hAf, hAr, hB, hC, hy, key y u hyD' huD' hyu hyA.2.1 huA⟩

/-- The circuits in `basisCycles` have length three or four. -/
theorem length_of_toSubgraph_mem_basisCycles {F : Greedoid E} {B : Base F}
    {w : (basisGraph F).Walk B B} (hw : w.IsCycle) (h : w.toSubgraph ∈ basisCycles F) :
    w.length = 3 ∨ w.length = 4 := by
  have key : ∀ {C : Base F} {w' : (basisGraph F).Walk C C}, w'.IsCycle →
      w'.toSubgraph = w.toSubgraph → w.length = w'.length := by
    classical
    intro C w' hw' h
    have h1 : ∀ {D : Base F} {p : (basisGraph F).Walk D D}, p.IsCycle →
        p.length = p.toSubgraph.edgeSet.ncard := by
      intro D p hp
      have h2 : p.toSubgraph.edgeSet = (p.edges.toFinset : Set _) := by
        ext e
        simp
      rw [h2, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.isTrail.edges_nodup,
        Walk.length_edges]
    rw [h1 hw, h1 hw', h]
  rcases h with ⟨B, C, D, h₁, h₂, h₃, -, h⟩ | ⟨B, C, D, D', h₁, h₂, h₃, h₄, h, h', -, h''⟩
  · exact .inl (key (isCycle_triangle h₁ h₂ h₃) h)
  · exact .inr (key ((isCycle_square_iff h₁ h₂ h₃ h₄).2 ⟨h, h'⟩) h'')

/-- **Maurer's homotopy theorem**, with all closed walks `B C B`, `B C D B` and `B C D D' B` as
elementary homotopies. -/
theorem homotopic_matroid_of_length (p q : (basisGraph (ofMatroid M)).Walk B C) :
    WalkHomotopic (fun _ r => r.length = 2 ∨ r.length = 3 ∨ r.length = 4) p q := by
  refine (homotopic_basisGraph_matroid M p q).mono fun D r hr => ?_
  cases hr with
  | backtrack h => exact .inl rfl
  | cycle _ hw h => exact .inr (length_of_toSubgraph_mem_basisCycles hw h)

end Matroid

/-! ### Examples -/

/-- The greedoid on four elements in which all sets with at most three elements are feasible except
for the one-element set `{3}`. -/
def threePointGreedoid : Greedoid (Fin 4) where
  Feasible A := A.card ≤ 3 ∧ A ≠ {3}
  feasible_empty := by decide
  exists_erase := by decide +kernel
  exists_insert := by decide +kernel

instance (A : Finset (Fin 4)) : Decidable (threePointGreedoid.Feasible A) :=
  inferInstanceAs (Decidable (A.card ≤ 3 ∧ A ≠ {3}))

theorem rank_threePointGreedoid : threePointGreedoid.rank = 3 :=
  rank_eq (B := {0, 1, 2}) (by decide) fun _ hA => hA.1

theorem isInterval_threePointGreedoid : threePointGreedoid.IsInterval := by
  intro A B C x _ _ hC hAB hBC hxC _ _
  have h1 := card_lt_card hAB
  have h2 := card_lt_card hBC
  have h3 := card_insert_of_notMem fun h => hxC (hBC.subset h)
  refine ⟨by have := hC.1; omega, fun h => ?_⟩
  rw [h, card_singleton] at h3
  omega

theorem isKConnected_threePointGreedoid : threePointGreedoid.IsKConnected 3 := by
  unfold IsKConnected
  rw [rank_threePointGreedoid]
  decide +kernel

/-- Three bases of `threePointGreedoid` that are pairwise adjacent. -/
def threePointBase (i : Fin 3) : Base threePointGreedoid :=
  ⟨univ.erase i.castSucc, isBase_iff.2 (by rw [rank_threePointGreedoid]; revert i; decide)⟩

theorem adj_threePointBase {i j : Fin 3} (h : i ≠ j) :
    (basisGraph threePointGreedoid).Adj (threePointBase i) (threePointBase j) := by
  rw [basisGraph_adj_iff, rank_threePointGreedoid]
  revert i j
  decide

/-- The triangle is not of the first kind. -/
theorem not_isFirstKind_threePointGreedoid :
    ¬ IsFirstKind (threePointBase 0) (threePointBase 1) (threePointBase 2) := by
  unfold IsFirstKind
  rw [rank_threePointGreedoid]
  decide +kernel

/-- The triangle is not of the second kind. -/
theorem not_isSecondKind_threePointGreedoid :
    ¬ IsSecondKind (threePointBase 0) (threePointBase 1) (threePointBase 2) := by
  unfold IsSecondKind
  rw [rank_threePointGreedoid]
  decide +kernel

/-- The greedoid of the uniform matroid of rank one on two elements. -/
def twoPointGreedoid : Greedoid (Fin 2) where
  Feasible A := A.card ≤ 1
  feasible_empty := by decide
  exists_erase := by decide
  exists_insert := by decide

/-- **The condition on the rank in the connectivity of the poset of feasible sets**: there is an
interval greedoid of rank one that is `k`-connected for every `k`, in which every subset of a
feasible set is feasible, and for which the poset of the nonempty feasible sets is not connected. -/
theorem exists_isKConnected_not_isConnBelow : ∃ F : Greedoid (Fin 2), F.rank = 1 ∧ F.IsInterval ∧
    (∀ A B, F.Feasible B → A ⊆ B → F.Feasible A) ∧ (∀ k, F.IsKConnected k) ∧
      ¬ IsConnBelow 1 (orderComplex (FeasiblePoset F)).Realization := by
  have hsub : ∀ A B, twoPointGreedoid.Feasible B → A ⊆ B → twoPointGreedoid.Feasible A :=
    fun A B hB hAB => (card_le_card hAB).trans hB
  obtain ⟨M, hM⟩ := exists_ofMatroid_eq_iff.2 hsub
  refine ⟨twoPointGreedoid, rank_eq (B := {0}) (by change _ ≤ 1; decide) fun _ hA => hA,
    hM ▸ isInterval_ofMatroid M, hsub, fun k => hM ▸ isKConnected_ofMatroid M, fun h => ?_⟩
  have := ((isConnBelow_one_iff _).1 h).2
  have key : ∀ {A B : FeasiblePoset twoPointGreedoid},
      (orderComplex (FeasiblePoset twoPointGreedoid)).EdgePath A B → A = B := by
    intro A B p
    induction p with
    | nil => rfl
    | @cons A B C h _ ih =>
      refine Eq.trans ?_ ih
      have hA : B.1.card ≤ A.1.card := (show B.1.card ≤ 1 from B.2.1).trans A.2.2.card_pos
      have hB : A.1.card ≤ B.1.card := (show A.1.card ≤ 1 from A.2.1).trans B.2.2.card_pos
      rcases isEdge_orderComplex_iff.1 h with h | h
      · exact Subtype.ext (eq_of_subset_of_card_le h hA)
      · exact Subtype.ext (eq_of_subset_of_card_le h hB).symm
  obtain ⟨p⟩ := AbstractSimplicialComplex.nonempty_edgePath_of_pathConnectedSpace_realization
    (orderComplex (FeasiblePoset twoPointGreedoid)) ⟨{0}, by change _ ≤ 1; decide, by decide⟩
    ⟨{1}, by change _ ≤ 1; decide, by decide⟩
  have h01 : ({0} : Finset (Fin 2)) = {1} := congrArg Subtype.val (key p)
  revert h01
  decide

end TopComb.Greedoids
