module

public import TopComb.Greedoids.Basic
public import TopComb.PolygonComplexes.Polygons

/-!
# Basis graphs of greedoids

Let `F` be a greedoid of rank `r` on a finite set. Two bases `B` and `C` are *adjacent* if `B ∩ C`
is a feasible set with `r - 1` elements.

* `TopComb.Greedoids.basisGraph`: the basis graph.
* `TopComb.Greedoids.IsFirstKind`, `TopComb.Greedoids.IsSecondKind`,
  `TopComb.Greedoids.IsBasisSquare`: triangles of the first and of the second kind, and squares.
* `TopComb.Greedoids.basisCycles`: the circuits of the basis graph of these three types.
* `TopComb.Greedoids.homotopic_of_forall_subset`: walks through bases that contain a given feasible
  set with at least `r - 1` elements are homotopic if they have the same ends.
* `TopComb.Greedoids.connected_basisGraph`: **the basis graph of a 2-connected greedoid is
  connected.**

## References

* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6.
* S. B. Maurer, *Matroid basis graphs. I*, J. Combin. Theory Ser. B 14 (1973), 216–240.
-/

@[expose] public section

open Finset TopComb.PolygonComplexes

namespace TopComb.Greedoids

open Greedoid SimpleGraph

variable {E : Type*} [DecidableEq E]

/-- The bases of a greedoid. -/
abbrev Base (F : Greedoid E) : Type _ := {B : Finset E // F.IsBase B}

variable [Finite E]

/-- **The basis graph**: two bases `B` and `C` are adjacent if `B ∩ C` is a feasible set with
`r - 1` elements, where `r` is the rank. -/
def basisGraph (F : Greedoid E) : SimpleGraph (Base F) where
  Adj B C := F.Feasible (B.1 ∩ C.1) ∧ (B.1 ∩ C.1).card + 1 = F.rank
  symm := ⟨fun B C h => by rwa [inter_comm]⟩
  loopless := ⟨fun B h => by
    have := B.2.card
    rw [inter_self] at h
    omega⟩

variable {F : Greedoid E} {A : Finset E} {B C D D' : Base F}

theorem basisGraph_adj_iff : (basisGraph F).Adj B C ↔
    F.Feasible (B.1 ∩ C.1) ∧ (B.1 ∩ C.1).card + 1 = F.rank := Iff.rfl

/-- Different bases that contain a feasible set with at least `r - 1` elements are adjacent. -/
theorem basisGraph_adj_of_subset (hA : F.Feasible A) (hr : F.rank ≤ A.card + 1) (hB : A ⊆ B.1)
    (hC : A ⊆ C.1) (hBC : B ≠ C) : (basisGraph F).Adj B C := by
  have h1 : (B.1 ∩ C.1).card < F.rank := by
    rw [← B.2.card]
    refine card_lt_card (inter_subset_left.ssubset_of_ne fun h => hBC (Subtype.ext ?_))
    exact eq_of_subset_of_card_le (inter_eq_left.1 h) (by rw [B.2.card, C.2.card])
  have h2 : A = B.1 ∩ C.1 := eq_of_subset_of_card_le (subset_inter hB hC) (by omega)
  have h3 := card_le_card (subset_inter hB hC)
  exact ⟨h2 ▸ hA, by omega⟩

/-! ### Triangles and squares -/

/-- **Triangles of the first kind**: three bases `A ∪ x`, `A ∪ y`, `A ∪ z`, where `A` is a feasible
set with `r - 1` elements. -/
def IsFirstKind (B C D : Base F) : Prop :=
  ∃ A x y z, F.Feasible A ∧ A.card + 1 = F.rank ∧
    B.1 = insert x A ∧ C.1 = insert y A ∧ D.1 = insert z A

/-- **Triangles of the second kind**: three bases `A ∪ x ∪ y`, `A ∪ x ∪ z`, `A ∪ y ∪ z`, where `A`
is a feasible set with `r - 2` elements. -/
def IsSecondKind (B C D : Base F) : Prop :=
  ∃ A x y z, F.Feasible A ∧ A.card + 2 = F.rank ∧
    B.1 = insert x (insert y A) ∧ C.1 = insert x (insert z A) ∧ D.1 = insert y (insert z A)

/-- **Squares**: four bases `A ∪ x ∪ u`, `A ∪ x ∪ v`, `A ∪ y ∪ v`, `A ∪ y ∪ u` in this cyclic order,
where `A` is a feasible set with `r - 2` elements. -/
def IsBasisSquare (B C D D' : Base F) : Prop :=
  ∃ A x y u v, F.Feasible A ∧ A.card + 2 = F.rank ∧ B.1 = insert x (insert u A) ∧
    C.1 = insert x (insert v A) ∧ D.1 = insert y (insert v A) ∧ D'.1 = insert y (insert u A)

variable (F) in
/-- **The triangles and squares of the basis graph**: the circuits of the basis graph through the
bases of a triangle of the first or second kind or of a square. -/
def basisCycles : Set (basisGraph F).Subgraph :=
  {S | (∃ (B C D : Base F) (h₁ : (basisGraph F).Adj B C) (h₂ : (basisGraph F).Adj C D)
      (h₃ : (basisGraph F).Adj D B), (IsFirstKind B C D ∨ IsSecondKind B C D) ∧
        (triangle h₁ h₂ h₃).toSubgraph = S) ∨
    ∃ (B C D D' : Base F) (h₁ : (basisGraph F).Adj B C) (h₂ : (basisGraph F).Adj C D)
      (h₃ : (basisGraph F).Adj D D') (h₄ : (basisGraph F).Adj D' B), B ≠ D ∧ C ≠ D' ∧
        IsBasisSquare B C D D' ∧ (square h₁ h₂ h₃ h₄).toSubgraph = S}

/-! ### Bases that contain a large feasible set -/

omit [Finite E] in
/-- The elements in the representation of a base by two further elements. -/
theorem insert_insert_ne_notMem {B A₁ : Finset E} {x y : E} (hB : B = insert x (insert y A₁))
    (hc : B.card = A₁.card + 2) : x ≠ y ∧ x ∉ A₁ ∧ y ∉ A₁ := by
  subst hB
  have h1 := card_insert_le x (insert y A₁)
  have h2 := card_insert_le y A₁
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rintro rfl
    rw [insert_eq_of_mem (mem_insert_self _ _)] at hc
    omega
  · rw [insert_eq_of_mem (mem_insert_of_mem h)] at hc
    omega
  · rw [insert_eq_of_mem h] at h1 hc
    omega

/-- A base that contains a set with `r - 1` elements arises from it by adding one element. -/
theorem exists_eq_insert (hr : A.card + 1 = F.rank) (hB : A ⊆ B.1) : ∃ x, B.1 = insert x A := by
  have h : (B.1 \ A).card = 1 := by rw [card_sdiff_of_subset hB, B.2.card]; omega
  obtain ⟨x, hx⟩ := card_eq_one.1 h
  exact ⟨x, by rw [insert_eq, ← hx, sdiff_union_of_subset hB]⟩

/-- Three different bases that contain a feasible set with at least `r - 1` elements form a triangle
of the first kind. -/
theorem triangle_mem_basisCycles (hA : F.Feasible A) (hr : F.rank ≤ A.card + 1) (hB : A ⊆ B.1)
    (hC : A ⊆ C.1) (hD : A ⊆ D.1) (h₁ : (basisGraph F).Adj B C) (h₂ : (basisGraph F).Adj C D)
    (h₃ : (basisGraph F).Adj D B) : (triangle h₁ h₂ h₃).toSubgraph ∈ basisCycles F := by
  have hr' : A.card + 1 = F.rank := by
    have := card_le_card (subset_inter hB hC)
    have := h₁.2
    omega
  obtain ⟨x, hx⟩ := exists_eq_insert hr' hB
  obtain ⟨y, hy⟩ := exists_eq_insert hr' hC
  obtain ⟨z, hz⟩ := exists_eq_insert hr' hD
  exact .inl ⟨B, C, D, h₁, h₂, h₃, .inl ⟨A, x, y, z, hA, hr', hx, hy, hz⟩, rfl⟩

/-- **Walks through the bases that contain a feasible set with at least `r - 1` elements** are
homotopic if they have the same ends. -/
theorem homotopic_of_forall_subset (hA : F.Feasible A) (hr : F.rank ≤ A.card + 1)
    {p q : (basisGraph F).Walk B C} (hp : ∀ D ∈ p.support, A ⊆ D.1)
    (hq : ∀ D ∈ q.support, A ⊆ D.1) : WalkHomotopic (CellLoop (basisCycles F)) p q := by
  have key : ∀ {B C : Base F} (p : (basisGraph F).Walk B C), (∀ D ∈ p.support, A ⊆ D.1) →
      (∀ h : B = C, WalkHomotopic (CellLoop (basisCycles F)) p (Walk.nil.copy rfl h)) ∧
      ∀ h : (basisGraph F).Adj B C, WalkHomotopic (CellLoop (basisCycles F)) p (.cons h .nil) := by
    intro B C p hp
    induction p with
    | nil => exact ⟨fun _ => .refl _, fun h => absurd rfl h.ne⟩
    | @cons B D C h p ih =>
      rw [Walk.support_cons, List.forall_mem_cons] at hp
      have ih := ih hp.2
      have hD := hp.2 D p.start_mem_support
      have hC := hp.2 C p.end_mem_support
      constructor
      · rintro rfl
        exact ((ih.2 h.symm).append_left (.cons h .nil)).trans
          (homotopic_nil_of_mem (.backtrack h))
      · intro h'
        by_cases hDC : D = C
        · subst hDC
          exact (ih.1 rfl).append_left (.cons h .nil)
        · have h2 := basisGraph_adj_of_subset hA hr hD hC hDC
          exact ((ih.2 h2).append_left (.cons h .nil)).trans (homotopic_of_triangle
            (triangle_mem_basisCycles hA hr hp.1 hD hC h h2 h'.symm))
  by_cases h : B = C
  · exact ((key p hp).1 h).trans ((key q hq).1 h).symm
  · have h' := basisGraph_adj_of_subset hA hr (hp _ p.start_mem_support) (hp _ p.end_mem_support) h
    exact ((key p hp).2 h').trans ((key q hq).2 h').symm

/-- Two bases that contain a feasible set with at least `r - 1` elements are connected by a walk
through such bases. -/
theorem exists_walk_forall_subset (hA : F.Feasible A) (hr : F.rank ≤ A.card + 1) (hB : A ⊆ B.1)
    (hC : A ⊆ C.1) : ∃ p : (basisGraph F).Walk B C, ∀ D ∈ p.support, A ⊆ D.1 := by
  by_cases h : B = C
  · subst h
    exact ⟨.nil, by simpa using hB⟩
  · refine ⟨.cons (basisGraph_adj_of_subset hA hr hB hC h) .nil, ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro D (rfl | rfl)
    exacts [hB, hC]

/-! ### Connectedness -/

/-- In a 2-connected greedoid any two bases that contain a feasible set `A` are connected by a walk
in the basis graph. -/
theorem reachable_of_subset (hF : F.IsKConnected 2) (hA : F.Feasible A) (hB : A ⊆ B.1)
    (hC : A ⊆ C.1) : (basisGraph F).Reachable B C := by
  induction hn : F.rank - A.card using Nat.strong_induction_on generalizing A B C with
  | _ n ih =>
  by_cases hr : F.rank ≤ A.card + 1
  · exact ⟨(exists_walk_forall_subset hA hr hB hC).choose⟩
  obtain ⟨T, hT, hAT, hTc, hI⟩ := hF hA
  rw [min_eq_left (by omega)] at hTc
  obtain ⟨x, y, hxy, hTA⟩ := card_eq_two.1 hTc
  have hx : x ∉ A := (mem_sdiff.1 (hTA ▸ mem_insert_self x _ : x ∈ T \ A)).2
  have hy : y ∉ A := (mem_sdiff.1 (hTA ▸ mem_insert_of_mem (mem_singleton_self y) : y ∈ T \ A)).2
  have hT' : T = insert x (insert y A) := by
    rw [← sdiff_union_of_subset hAT, hTA]
    ext
    simp
  subst hT'
  have hAx := hI (insert x A) (subset_insert _ _) (insert_subset_insert _ (subset_insert _ _))
  have hAy := hI (insert y A) (subset_insert _ _) (subset_insert _ _)
  obtain ⟨M, hM, hTM, -⟩ := exists_isBase_superset hT F.exists_isBase.choose_spec
  -- a base through `A ∪ p` is connected to the base `M`
  have key : ∀ B : Base F, A ⊆ B.1 → (basisGraph F).Reachable B ⟨M, hM⟩ := by
    intro B hB
    obtain ⟨p, hp, hpA, hAp⟩ := F.exists_insert B.2.feasible hA (by rw [B.2.card]; omega)
    have ih' : ∀ q ∉ A, F.Feasible (insert q A) → ∀ C D : Base F, insert q A ⊆ C.1 →
        insert q A ⊆ D.1 → (basisGraph F).Reachable C D := fun q hq h C D hC hD =>
      ih _ (by rw [card_insert_of_notMem hq]; omega) h hC hD rfl
    have hpB : insert p A ⊆ B.1 := insert_subset hp hB
    by_cases hpT : p ∈ insert x (insert y A)
    · exact ih' p hpA hAp _ _ hpB (insert_subset (hTM hpT)
        (((subset_insert _ _).trans (subset_insert _ _)).trans hTM))
    · obtain ⟨s, hs, hsp, h⟩ := F.exists_insert hT hAp (by
        rw [card_insert_of_notMem hpA, card_insert_of_notMem (by simp [hxy, hx]),
          card_insert_of_notMem hy]
        omega)
      obtain ⟨M', hM', hsM', -⟩ := exists_isBase_superset h F.exists_isBase.choose_spec
      have hsA : s ∉ A := fun h => hsp (mem_insert_of_mem h)
      have hAs : F.Feasible (insert s A) := by
        rcases mem_insert.1 hs with rfl | hs
        · exact hAx
        · rcases mem_insert.1 hs with rfl | hs
          · exact hAy
          · exact absurd hs hsA
      refine (ih' p hpA hAp B ⟨M', hM'⟩ hpB ((subset_insert _ _).trans hsM')).trans
        (ih' s hsA hAs _ _ ((insert_subset_insert _ (subset_insert _ _)).trans hsM')
          (insert_subset (hTM hs) (((subset_insert _ _).trans (subset_insert _ _)).trans hTM)))
  exact (key B hB).trans (key C hC).symm

/-- **The basis graph of a 2-connected greedoid is connected.** -/
theorem connected_basisGraph (hF : F.IsKConnected 2) : (basisGraph F).Connected :=
  have : Nonempty (Base F) := ⟨⟨_, F.exists_isBase.choose_spec⟩⟩
  ⟨fun _ _ => reachable_of_subset hF F.feasible_empty (empty_subset _) (empty_subset _)⟩

/-- The members of `basisCycles` are cycles. -/
theorem isCycleFamily_basisCycles : ∀ S ∈ basisCycles F,
    ∃ (B : Base F) (w : (basisGraph F).Walk B B), w.IsCycle ∧ w.toSubgraph = S := by
  rintro S (⟨B, C, D, h₁, h₂, h₃, -, rfl⟩ | ⟨B, C, D, D', h₁, h₂, h₃, h₄, h, h', -, rfl⟩)
  · exact ⟨B, _, isCycle_triangle h₁ h₂ h₃, rfl⟩
  · exact ⟨B, _, (isCycle_square_iff h₁ h₂ h₃ h₄).2 ⟨h, h'⟩, rfl⟩

end TopComb.Greedoids
