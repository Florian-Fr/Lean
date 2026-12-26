module

public import TopComb.ConnectedMaps.Fibers
public import TopComb.Greedoids.FeasibleSets
public import TopComb.Greedoids.RankTwo

/-!
# Basis complexes of greedoids

* `TopComb.Greedoids.exists_isRegularCW_basisCell`: the basis complex is a regular CW complex, whose
  closed cells are the bases, the edges of the basis graph, the triangles of the first and second
  kind and the squares.
* `TopComb.Greedoids.contractEmbedding`: the basis graph of a contraction `F / A` is the induced
  subgraph of the basis graph of `F` on the bases that contain `A`, and
  `TopComb.Greedoids.nonempty_basisCell_contract_iso`: the cells of the basis complex of `F / A` are
  the cells all of whose bases contain `A`.
* `TopComb.Greedoids.isConnBelow_basisComplex`: **the basis complex of a 3-connected interval
  greedoid is connected and simply connected** (Björner, Korte and Lovász).
* `TopComb.Greedoids.homotopic_basisGraph`: any two walks in the basis graph of a 3-connected
  interval greedoid with the same ends are homotopic;
  `TopComb.Greedoids.homotopic_basisGraph_matroid` is the case of matroids, **Maurer's homotopy
  theorem**.
* `TopComb.Greedoids.isConnBelow_basisComplex_iff`: the two formulations are equivalent for every
  greedoid.

For the proof the cells of the basis complex are mapped to the poset of the feasible sets with at
least `r - 2` elements: the image of a cell is the intersection of its bases. This poset is
connected and simply connected, and the fibers are the basis complexes of contractions of rank at
most two.

## References

* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Theorems 6.6 and 6.7.
* S. B. Maurer, *Matroid basis graphs. I*, J. Combin. Theory Ser. B 14 (1973), 216–240.
-/

@[expose] public section

noncomputable section

open Finset TopComb.PolygonComplexes TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.Greedoids

open Greedoid SimpleGraph

variable {E : Type*} [DecidableEq E] [Finite E] {F : Greedoid E} {A : Finset E}

/-- **The basis complex is a finite regular CW complex** of dimension at most two whose face poset
is the poset of the bases, the edges of the basis graph, and the triangles and squares. -/
theorem exists_isRegularCW_basisCell (F : Greedoid E) :
    ∃ _ : Topology.CWComplex (Set.univ : Set (orderComplex (BasisCell F)).Realization),
      CW.IsRegularCW (Set.univ : Set (orderComplex (BasisCell F)).Realization) ∧
      Topology.RelCWComplex.Finite (Set.univ : Set (orderComplex (BasisCell F)).Realization) ∧
      Nonempty (BasisCell F ≃o CW.FacePoset (orderComplex (BasisCell F)).Realization) :=
  exists_isRegularCW_cell isCycleFamily_basisCycles

/-! ### Contractions -/

/-- **The basis graph of a contraction**: `X ↦ A ∪ X` is an isomorphism from the basis graph of
`F / A` to an induced subgraph of the basis graph of `F`. -/
def contractEmbedding (hA : F.Feasible A) : basisGraph (F.contract A hA) ↪g basisGraph F where
  toFun X := ⟨A ∪ X.1, ((contract_isBase_iff hA).1 X.2).2⟩
  inj' X Y h := Subtype.ext (by
    have h1 := ((contract_isBase_iff hA).1 X.2).1
    have h2 := ((contract_isBase_iff hA).1 Y.2).1
    have h3 : A ∪ X.1 = A ∪ Y.1 := congrArg Subtype.val h
    rw [← union_sdiff_cancel_left h1, h3, union_sdiff_cancel_left h2])
  map_rel_iff' {X Y} := by
    have h1 := ((contract_isBase_iff hA).1 X.2).1
    have h2 : Disjoint A (X.1 ∩ Y.1) := disjoint_of_subset_right inter_subset_left h1
    change (basisGraph F).Adj ⟨A ∪ X.1, _⟩ ⟨A ∪ Y.1, _⟩ ↔ _
    rw [basisGraph_adj_iff, basisGraph_adj_iff, contract_feasible_iff, rank_contract,
      ← union_inter_distrib_left, card_union_of_disjoint h2]
    have := card_le_rank hA
    constructor
    · exact fun ⟨h, h'⟩ => ⟨⟨h2, h⟩, by omega⟩
    · exact fun ⟨⟨_, h⟩, h'⟩ => ⟨h, by omega⟩

variable {hA : F.Feasible A} {X Y Z W : Base (F.contract A hA)}

theorem contractEmbedding_apply : (contractEmbedding hA X).1 = A ∪ X.1 := rfl

theorem disjoint_base_contract (X : Base (F.contract A hA)) : Disjoint A X.1 :=
  ((contract_isBase_iff hA).1 X.2).1

theorem mem_range_contractEmbedding_iff {B : Base F} :
    B ∈ Set.range (contractEmbedding hA) ↔ A ⊆ B.1 := by
  constructor
  · rintro ⟨X, rfl⟩
    exact subset_union_left
  · intro h
    have h' : A ∪ B.1 \ A = B.1 := union_sdiff_of_subset h
    exact ⟨⟨B.1 \ A, (contract_isBase_iff hA).2 ⟨disjoint_sdiff, h'.symm ▸ B.2⟩⟩, Subtype.ext h'⟩

/-- A feasible set of `F` that contains `A`, as a feasible set of the contraction. -/
theorem contract_feasible_sdiff_card {A₁ : Finset E} {n : ℕ} (hA₁ : F.Feasible A₁) (h : A ⊆ A₁)
    (hn : A₁.card + n = F.rank) : (F.contract A hA).Feasible (A₁ \ A) ∧
      (A₁ \ A).card + n = (F.contract A hA).rank := by
  refine ⟨contract_feasible_sdiff hA hA₁ h, ?_⟩
  have := card_le_card h
  rw [card_sdiff_of_subset h, rank_contract]
  omega

theorem feasible_union_card {A₁ : Finset E} {n : ℕ} (hA₁ : (F.contract A hA).Feasible A₁)
    (hn : A₁.card + n = (F.contract A hA).rank) (h0 : 1 ≤ n) : F.Feasible (A ∪ A₁) ∧
      (A ∪ A₁).card + n = F.rank := by
  refine ⟨hA₁.2, ?_⟩
  rw [card_union_of_disjoint hA₁.1]
  rw [rank_contract] at hn
  omega

theorem isFirstKind_contract_iff (hXY : X ≠ Y) : IsFirstKind X Y Z ↔ IsFirstKind
    (contractEmbedding hA X) (contractEmbedding hA Y) (contractEmbedding hA Z) := by
  simp only [IsFirstKind, contractEmbedding_apply]
  constructor
  · rintro ⟨A₁, x, y, z, h1, h2, hx, hy, hz⟩
    obtain ⟨h1, h2⟩ := feasible_union_card h1 h2 le_rfl
    exact ⟨A ∪ A₁, x, y, z, h1, h2, by rw [hx, union_insert], by rw [hy, union_insert],
      by rw [hz, union_insert]⟩
  · rintro ⟨A₁, x, y, z, h1, h2, hx, hy, hz⟩
    have dX := disjoint_left.1 (disjoint_base_contract X)
    have dY := disjoint_left.1 (disjoint_base_contract Y)
    have dZ := disjoint_left.1 (disjoint_base_contract Z)
    have hxy : x ≠ y := by
      rintro rfl
      exact hXY ((contractEmbedding hA).injective (Subtype.ext (hx.trans hy.symm)))
    have hc : ∀ D : Base F, D.1.card = A₁.card + 1 := fun D => by rw [D.2.card, h2]
    have nx : x ∉ A₁ := fun h => by
      have := hc (contractEmbedding hA X)
      rw [contractEmbedding_apply, hx, insert_eq_of_mem h] at this
      omega
    have ny : y ∉ A₁ := fun h => by
      have := hc (contractEmbedding hA Y)
      rw [contractEmbedding_apply, hy, insert_eq_of_mem h] at this
      omega
    have nz : z ∉ A₁ := fun h => by
      have := hc (contractEmbedding hA Z)
      rw [contractEmbedding_apply, hz, insert_eq_of_mem h] at this
      omega
    rw [Finset.ext_iff] at hx hy hz
    simp only [mem_union, mem_insert] at hx hy hz
    have hAA : A ⊆ A₁ := fun a ha => by grind
    obtain ⟨h1, h2⟩ := contract_feasible_sdiff_card (hA := hA) h1 hAA h2
    refine ⟨A₁ \ A, x, y, z, h1, h2, ?_, ?_, ?_⟩ <;> ext a <;>
      simp only [mem_insert, mem_sdiff] <;> grind

theorem isSecondKind_contract_iff : IsSecondKind X Y Z ↔ IsSecondKind
    (contractEmbedding hA X) (contractEmbedding hA Y) (contractEmbedding hA Z) := by
  simp only [IsSecondKind, contractEmbedding_apply]
  constructor
  · rintro ⟨A₁, x, y, z, h1, h2, hx, hy, hz⟩
    obtain ⟨h1, h2⟩ := feasible_union_card h1 h2 one_le_two
    exact ⟨A ∪ A₁, x, y, z, h1, h2, by rw [hx, union_insert, union_insert],
      by rw [hy, union_insert, union_insert], by rw [hz, union_insert, union_insert]⟩
  · rintro ⟨A₁, x, y, z, h1, h2, hx, hy, hz⟩
    have dX := disjoint_left.1 (disjoint_base_contract X)
    have dY := disjoint_left.1 (disjoint_base_contract Y)
    have dZ := disjoint_left.1 (disjoint_base_contract Z)
    have hc : ∀ D : Base F, D.1.card = A₁.card + 2 := fun D => by rw [D.2.card, h2]
    have kx := insert_insert_ne_notMem hx (hc (contractEmbedding hA X))
    have ky := insert_insert_ne_notMem hy (hc (contractEmbedding hA Y))
    have kz := insert_insert_ne_notMem hz (hc (contractEmbedding hA Z))
    rw [Finset.ext_iff] at hx hy hz
    simp only [mem_union, mem_insert] at hx hy hz
    have hAA : A ⊆ A₁ := fun a ha => by grind
    obtain ⟨h1, h2⟩ := contract_feasible_sdiff_card (hA := hA) h1 hAA h2
    refine ⟨A₁ \ A, x, y, z, h1, h2, ?_, ?_, ?_⟩ <;> ext a <;>
      simp only [mem_insert, mem_sdiff] <;> grind

theorem isBasisSquare_contract_iff (hXY : X ≠ Y) (hXW : X ≠ W) :
    IsBasisSquare X Y Z W ↔ IsBasisSquare (contractEmbedding hA X) (contractEmbedding hA Y)
      (contractEmbedding hA Z) (contractEmbedding hA W) := by
  simp only [IsBasisSquare, contractEmbedding_apply]
  constructor
  · rintro ⟨A₁, x, y, u, v, h1, h2, hx, hy, hz, hw⟩
    obtain ⟨h1, h2⟩ := feasible_union_card h1 h2 one_le_two
    exact ⟨A ∪ A₁, x, y, u, v, h1, h2, by rw [hx, union_insert, union_insert],
      by rw [hy, union_insert, union_insert], by rw [hz, union_insert, union_insert],
      by rw [hw, union_insert, union_insert]⟩
  · rintro ⟨A₁, x, y, u, v, h1, h2, hx, hy, hz, hw⟩
    have dX := disjoint_left.1 (disjoint_base_contract X)
    have dY := disjoint_left.1 (disjoint_base_contract Y)
    have dZ := disjoint_left.1 (disjoint_base_contract Z)
    have dW := disjoint_left.1 (disjoint_base_contract W)
    have hxy : x ≠ y := by
      rintro rfl
      exact hXW ((contractEmbedding hA).injective (Subtype.ext (hx.trans hw.symm)))
    have huv : u ≠ v := by
      rintro rfl
      exact hXY ((contractEmbedding hA).injective (Subtype.ext (hx.trans hy.symm)))
    have hc : ∀ D : Base F, D.1.card = A₁.card + 2 := fun D => by rw [D.2.card, h2]
    have kx := insert_insert_ne_notMem hx (hc (contractEmbedding hA X))
    have ky := insert_insert_ne_notMem hy (hc (contractEmbedding hA Y))
    have kz := insert_insert_ne_notMem hz (hc (contractEmbedding hA Z))
    have kw := insert_insert_ne_notMem hw (hc (contractEmbedding hA W))
    rw [Finset.ext_iff] at hx hy hz hw
    simp only [mem_union, mem_insert] at hx hy hz hw
    have hAA : A ⊆ A₁ := fun a ha => by grind
    obtain ⟨h1, h2⟩ := contract_feasible_sdiff_card (hA := hA) h1 hAA h2
    refine ⟨A₁ \ A, x, y, u, v, h1, h2, ?_, ?_, ?_, ?_⟩ <;> ext a <;>
      simp only [mem_insert, mem_sdiff] <;> grind

/-- The triangles and squares of a contraction are the triangles and squares through bases that
contain `A`. -/
theorem mem_basisCycles_contract_iff (S : (basisGraph (F.contract A hA)).Subgraph) :
    S ∈ basisCycles (F.contract A hA) ↔
      S.map (contractEmbedding hA).toHom ∈ basisCycles F := by
  have hinj : ∀ {S T : (basisGraph (F.contract A hA)).Subgraph},
      S.map (contractEmbedding hA).toHom = T.map (contractEmbedding hA).toHom → S = T :=
    fun h => le_antisymm ((map_le_map_iff _).1 h.le) ((map_le_map_iff _).1 h.ge)
  constructor
  · rintro (⟨X, Y, Z, h₁, h₂, h₃, h, rfl⟩ | ⟨X, Y, Z, W, h₁, h₂, h₃, h₄, hXZ, hYW, h, rfl⟩)
    · refine .inl ⟨_, _, _, (contractEmbedding hA).map_adj_iff.2 h₁,
        (contractEmbedding hA).map_adj_iff.2 h₂, (contractEmbedding hA).map_adj_iff.2 h₃, ?_,
        Walk.toSubgraph_map (contractEmbedding hA).toHom (triangle h₁ h₂ h₃)⟩
      exact h.imp (isFirstKind_contract_iff h₁.ne).1 isSecondKind_contract_iff.1
    · exact .inr ⟨_, _, _, _, (contractEmbedding hA).map_adj_iff.2 h₁,
        (contractEmbedding hA).map_adj_iff.2 h₂, (contractEmbedding hA).map_adj_iff.2 h₃,
        (contractEmbedding hA).map_adj_iff.2 h₄, (contractEmbedding hA).injective.ne hXZ,
        (contractEmbedding hA).injective.ne hYW,
        (isBasisSquare_contract_iff h₁.ne h₄.ne').1 h,
        Walk.toSubgraph_map (contractEmbedding hA).toHom (square h₁ h₂ h₃ h₄)⟩
  · have hr : ∀ B ∈ (S.map (contractEmbedding hA).toHom).verts, ∃ X, contractEmbedding hA X = B :=
      fun B ⟨X, _, h⟩ => ⟨X, h⟩
    rintro (⟨B, C, D, h₁, h₂, h₃, h, hS⟩ | ⟨B, C, D, D', h₁, h₂, h₃, h₄, hBD, hCD, h, hS⟩)
    · obtain ⟨X, rfl⟩ := hr B (by rw [← hS]; simp [triangle])
      obtain ⟨Y, rfl⟩ := hr C (by rw [← hS]; simp [triangle])
      obtain ⟨Z, rfl⟩ := hr D (by rw [← hS]; simp [triangle])
      rw [(contractEmbedding hA).map_adj_iff] at h₁ h₂ h₃
      refine .inl ⟨X, Y, Z, h₁, h₂, h₃,
        h.imp (isFirstKind_contract_iff h₁.ne).2 isSecondKind_contract_iff.2, hinj ?_⟩
      rw [← hS, ← Walk.toSubgraph_map]
      rfl
    · obtain ⟨X, rfl⟩ := hr B (by rw [← hS]; simp [square])
      obtain ⟨Y, rfl⟩ := hr C (by rw [← hS]; simp [square])
      obtain ⟨Z, rfl⟩ := hr D (by rw [← hS]; simp [square])
      obtain ⟨W, rfl⟩ := hr D' (by rw [← hS]; simp [square])
      rw [(contractEmbedding hA).map_adj_iff] at h₁ h₂ h₃ h₄
      have hXZ : X ≠ Z := fun h => hBD (h ▸ rfl)
      have hYW : Y ≠ W := fun h => hCD (h ▸ rfl)
      refine .inr ⟨X, Y, Z, W, h₁, h₂, h₃, h₄, hXZ, hYW,
        (isBasisSquare_contract_iff h₁.ne h₄.ne').2 h, hinj ?_⟩
      rw [← hS, ← Walk.toSubgraph_map]
      rfl

/-- **The basis complex of a contraction** `F / A` consists of the cells of the basis complex of `F`
all of whose bases contain `A`. -/
theorem nonempty_basisCell_contract_iso (hA : F.Feasible A) : Nonempty
    (BasisCell (F.contract A hA) ≃o {c : BasisCell F // ∀ B ∈ c.1.verts, A ⊆ B.1}) := by
  obtain ⟨e⟩ := nonempty_cellEmbeddingIso (contractEmbedding hA)
    (𝒞 := basisCycles F) mem_basisCycles_contract_iff
  refine ⟨e.trans (Set.orderIsoOfEq (s := {c : BasisCell F | c.1.verts ⊆ _})
    (t := {c : BasisCell F | ∀ B ∈ c.1.verts, A ⊆ B.1}) (Set.ext fun c => ?_))⟩
  exact forall₂_congr fun B _ => mem_range_contractEmbedding_iff

/-! ### The intersection of the bases of a cell -/

open Classical in
/-- The intersection of the bases of a cell of the basis complex. -/
def cellMeet (c : BasisCell F) : Finset E :=
  (Set.toFinite {e : E | ∀ B ∈ c.1.verts, e ∈ B.1}).toFinset

theorem mem_cellMeet {c : BasisCell F} {e : E} : e ∈ cellMeet c ↔ ∀ B ∈ c.1.verts, e ∈ B.1 := by
  rw [cellMeet, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem subset_cellMeet_iff {c : BasisCell F} : A ⊆ cellMeet c ↔ ∀ B ∈ c.1.verts, A ⊆ B.1 :=
  ⟨fun h B hB _ he => mem_cellMeet.1 (h he) B hB,
    fun h _ he => mem_cellMeet.2 fun B hB => h B hB he⟩

/-- **The intersection of the bases of a cell** is a feasible set with at least `r - 2` elements. -/
theorem feasible_cellMeet (c : BasisCell F) :
    F.Feasible (cellMeet c) ∧ F.rank ≤ (cellMeet c).card + 2 := by
  obtain ⟨S, ⟨B, rfl⟩ | ⟨B, C, h, rfl⟩ | hS⟩ := c
  · have h1 : cellMeet ⟨(basisGraph F).singletonSubgraph B, .inl ⟨B, rfl⟩⟩ = B.1 := by
      ext e
      simp [mem_cellMeet]
    rw [h1, B.2.card]
    exact ⟨B.2.feasible, by omega⟩
  · have h1 : cellMeet ⟨(basisGraph F).subgraphOfAdj h, .inr (.inl ⟨B, C, h, rfl⟩)⟩ =
        B.1 ∩ C.1 := by
      ext e
      simp [mem_cellMeet]
    rw [h1]
    exact ⟨h.1, by have := h.2; omega⟩
  · rcases id hS with ⟨B, C, D, h₁, h₂, h₃, h, rfl⟩ | ⟨B, C, D, D', h₁, h₂, h₃, h₄, h5, h6, h, rfl⟩
    · have h1 : ∀ e, e ∈ cellMeet ⟨_, .inr (.inr hS)⟩ ↔ e ∈ B.1 ∧ e ∈ C.1 ∧ e ∈ D.1 := by
        intro e
        simp only [mem_cellMeet, triangle, Walk.verts_toSubgraph, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
        grind
      rcases h with ⟨A₁, x, y, z, hA₁, hr, hB, hC, hD⟩ | ⟨A₁, x, y, z, hA₁, hr, hB, hC, hD⟩
      · have hxy : x ≠ y := by
          rintro rfl
          exact h₁.ne (Subtype.ext (hB.trans hC.symm))
        have h2 : cellMeet ⟨_, .inr (.inr hS)⟩ = A₁ := by
          ext e
          rw [h1, hB, hC, hD]
          simp only [mem_insert]
          grind
        rw [h2]
        exact ⟨hA₁, by omega⟩
      · have kx := insert_insert_ne_notMem hB (by rw [B.2.card, hr])
        have ky := insert_insert_ne_notMem hC (by rw [C.2.card, hr])
        have kz := insert_insert_ne_notMem hD (by rw [D.2.card, hr])
        have h2 : cellMeet ⟨_, .inr (.inr hS)⟩ = A₁ := by
          ext e
          rw [h1, hB, hC, hD]
          simp only [mem_insert]
          grind
        rw [h2]
        exact ⟨hA₁, by omega⟩
    · have h1 : ∀ e, e ∈ cellMeet ⟨_, .inr (.inr hS)⟩ ↔
          e ∈ B.1 ∧ e ∈ C.1 ∧ e ∈ D.1 ∧ e ∈ D'.1 := by
        intro e
        simp only [mem_cellMeet, square, Walk.verts_toSubgraph, Walk.support_cons,
          Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq]
        grind
      obtain ⟨A₁, x, y, u, v, hA₁, hr, hB, hC, hD, hD'⟩ := h
      have hxy : x ≠ y := by
        rintro rfl
        exact h₄.ne (Subtype.ext (hD'.trans hB.symm))
      have huv : u ≠ v := by
        rintro rfl
        exact h₁.ne (Subtype.ext (hB.trans hC.symm))
      have h2 : cellMeet ⟨_, .inr (.inr hS)⟩ = A₁ := by
        ext e
        rw [h1, hB, hC, hD, hD']
        simp only [mem_insert]
        grind
      rw [h2]
      exact ⟨hA₁, by omega⟩

/-- The intersection of the bases of a cell, as an order-reversing map to the poset of the feasible
sets with at least `r - 2` elements. -/
def cellMeetHom (hr : 3 ≤ F.rank) :
    BasisCell F →o ({A : FeasiblePoset F | F.rank ≤ A.1.card + 2} : Set (FeasiblePoset F))ᵒᵈ where
  toFun c := OrderDual.toDual ⟨⟨cellMeet c, (feasible_cellMeet c).1, card_pos.1 (by
    have := (feasible_cellMeet c).2
    omega)⟩, (feasible_cellMeet c).2⟩
  monotone' _ c' h := subset_cellMeet_iff.2 fun B hB => subset_cellMeet_iff.1
    (Subset.refl (cellMeet c')) B (h.1 hB)

/-! ### The theorems -/

/-- **The basis complex of a 3-connected interval greedoid is connected and simply connected**
(A. Björner, B. Korte and L. Lovász, *Homotopy properties of greedoids*, 1985; A. Björner,
*Topological methods*, 1995, Theorem 6.6). -/
theorem isConnBelow_basisComplex (h : F.IsInterval) (hF : F.IsKConnected 3) :
    IsConnBelow 2 (orderComplex (BasisCell F)).Realization := by
  classical
  rcases Nat.lt_or_ge F.rank 3 with hr | hr
  · exact isConnBelow_basisComplex_of_rank_le_two (hF.mono (by norm_num)) (by omega)
  have hQ := (isConnBelow_upperLevels h hF (by norm_num) hr)
  rw [IsConnBelow.homeomorph_iff (Nerve.orderComplexDualHomeomorph _)] at hQ
  refine (isConnBelow_iff_of_isNConnected (n := 2)
    (ConnectedMaps.isNConnected_orderComplexMap_of_isConnBelow_Iic (cellMeetHom hr)
      fun A => ?_) le_rfl).2 hQ
  obtain ⟨⟨A, hA, hne⟩, hAr⟩ := A
  obtain ⟨e⟩ := nonempty_basisCell_contract_iso hA
  let e' : BasisCell (F.contract A hA) ≃o
      {c : BasisCell F // cellMeetHom hr c ≤ OrderDual.toDual ⟨⟨A, hA, hne⟩, hAr⟩} :=
    e.trans (Set.orderIsoOfEq (s := {c : BasisCell F | ∀ B ∈ c.1.verts, A ⊆ B.1})
      (t := {c | cellMeetHom hr c ≤ OrderDual.toDual ⟨⟨A, hA, hne⟩, hAr⟩})
      (Set.ext fun c => subset_cellMeet_iff.symm))
  refine (IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso e') 2).1 ?_
  refine isConnBelow_basisComplex_of_rank_le_two ((hF.contract hA).mono (by norm_num)) ?_
  rw [Set.mem_ofPred_eq] at hAr
  rw [rank_contract]
  exact Nat.sub_le_iff_le_add'.2 hAr

/-- **The two formulations of the theorem**: the basis complex of a greedoid is connected and simply
connected if and only if the basis graph is connected and any two walks in it with the same ends are
homotopic. The elementary homotopies insert or delete closed walks `B C B` along an edge and
circuits around a triangle of the first or second kind or around a square. -/
theorem isConnBelow_basisComplex_iff :
    IsConnBelow 2 (orderComplex (BasisCell F)).Realization ↔ (basisGraph F).Connected ∧
      ∀ {B C : Base F} (p q : (basisGraph F).Walk B C),
        WalkHomotopic (CellLoop (basisCycles F)) p q :=
  isConnBelow_two_cell_iff isCycleFamily_basisCycles

/-- Any two walks in the basis graph of a 3-connected interval greedoid with the same ends are
homotopic. -/
theorem homotopic_basisGraph (h : F.IsInterval) (hF : F.IsKConnected 3) {B C : Base F}
    (p q : (basisGraph F).Walk B C) : WalkHomotopic (CellLoop (basisCycles F)) p q :=
  (isConnBelow_basisComplex_iff.1 (isConnBelow_basisComplex h hF)).2 p q

/-- **Maurer's homotopy theorem** (S. B. Maurer, *Matroid basis graphs. I*, 1973; A. Björner,
*Topological methods*, 1995, Theorem 6.7). Any two walks in the basis graph of a matroid with the
same ends are homotopic. -/
theorem homotopic_basisGraph_matroid (M : Matroid E) {B C : Base (ofMatroid M)}
    (p q : (basisGraph (ofMatroid M)).Walk B C) :
    WalkHomotopic (CellLoop (basisCycles (ofMatroid M))) p q :=
  homotopic_basisGraph (isInterval_ofMatroid M) (isKConnected_ofMatroid M) p q

end TopComb.Greedoids
