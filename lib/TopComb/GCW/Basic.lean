module

public import TopComb.GCW.CellAttachment

/-!
# Relative `G`-CW complexes

A relative `G`-CW complex, or relative `G`-complex (T. tom Dieck, *Transformation Groups*,
Section II.1, p. 98), is a `G`-space `X` with a closed invariant subspace `A` and a filtration
`A = X_{-1} ⊆ X_0 ⊆ X_1 ⊆ ⋯` of `X` such that `X_n` is obtained from `X_{n-1}` by attaching
equivariant `n`-cells `G/H × Dⁿ` and `X` carries the colimit topology.

## Design

* **Ambient sets.** As Mathlib's `Topology.RelCWComplex C D`, a relative `G`-complex is a pair of
  subsets `C ⊇ D` of an ambient `G`-space `X`: `TopComb.RelGCWComplex G C D`. The book's relative
  `G`-complex `(X, A)` is `RelGCWComplex G univ A`, a `G`-complex is `GCWComplex G C`
  (`D = ∅`). Subcomplexes, skeleta and unions of subcomplexes then live in the same ambient space,
  without subtypes, and `G` acts on `X` itself, with no invariant-subtype actions.
* **Filtration as data, cells as property.** The book: "the filtration `(X_n)` is part of the
  structure whereas the characteristic maps are not". The structure stores the skeleta
  `skeletonLT n = X_{n-1}` (Mathlib's indexing, `skeletonLT 0 = D`; `skeleton n = X_n`) and, for
  each `n`, the proposition `IsGCellAttachment G (skeletonLT n) (skeletonLT (n + 1)) n` that some
  family of `n`-cells presents `X_n` over `X_{n-1}`. A presentation is chosen when needed
  (`cells n`, with index type `cell n`, isotropy groups `isotropy n j`, characteristic maps
  `charMap n j`, open and closed cells `openCell n j`, `closedCell n j`).
* **Cells.** An equivariant cell `G/H × Dⁿ` is given by a closed subgroup `H` and a map
  `φ : Dⁿ → X^H` (the adjoint of the characteristic map `G/H × Dⁿ → X`, tom Dieck p. 97); the
  disk is the cube `[-1, 1]ⁿ` (`TopComb.CubeDisk`), the domain of Mathlib's characteristic maps. See
  `TopComb.GCellAttachment`.
* **Topology.** All closedness conditions refer to the ambient space: the skeleta and `C` are
  closed in `X` (`isClosed_skeletonLT`, `isClosed`), and the colimit topology reads: a subset of
  `C` meeting each skeleton in a closed set is closed (`isClosed_of_inter`). For `C = univ` this is
  the book's condition. No separation axiom is part of the definition; the book's standing
  hypothesis that `A` is Hausdorff is a hypothesis of the results that use it.
* **Groups.** Definitions and the elementary theory need only a topological group; constructions
  with adjunction spaces and induced spaces need local compactness (tom Dieck's standing
  hypothesis in Section II.1), fixed point sets (II(1.14)) a compact Lie group, and the comparison
  with CW complexes with cellular action a discrete group.

## Main definitions

* `TopComb.RelGCWComplex G C D`, `TopComb.GCWComplex G C`.
* `RelGCWComplex.skeletonLT`, `skeleton`, `cells`, `cell`, `isotropy`, `charMap`, `openCell`,
  `closedCell`.

## Further modules

Subcomplexes are the predicate `TopComb.RelGCWComplex.IsSubcomplex` (`TopComb.GCW.Subcomplex`),
quotients and attachments are in `TopComb.GCW.Constructions`, and the comparison with Mathlib's
CW complexes for discrete groups in `TopComb.GCW.Discrete`. Induced complexes are in
`TopComb.GCW.Induced`, fixed point sets in `TopComb.GCW.FixedPoints` and `TopComb.GCW.Weyl`.
Cellular approximation and the equivariant Whitehead theorem (`TopComb.GCW.Whitehead`,
`TopComb.GCW.WhiteheadSets`) proceed by induction over the skeleta, extending maps and homotopies
over one family of cells at a time (`TopComb.GCW.Extension`); cellular chains and Bredon homology
will use the index types `cell n`, the isotropy groups and the open cells, which do not depend on
the chosen presentation up to reindexing (`TopComb.GCellAttachment.openCell_injective` and the
fact that open cells are the `G`-components of `X_n ∖ X_{n-1}`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

variable (G) in
/-- A **relative `G`-CW complex** `(C, D)` in a `G`-space `X` (tom Dieck, p. 98): skeleta
`skeletonLT n = X_{n-1}` with `skeletonLT 0 = D`, each obtained from the previous one by attaching
equivariant cells, exhausting `C`, with the colimit topology. See the module docstring. -/
structure RelGCWComplex (C D : Set X) : Type u where
  /-- The skeleton `X_{n-1}`, the union of `D` and the cells of dimension `< n`. -/
  skeletonLT : ℕ → Set X
  skeletonLT_zero : skeletonLT 0 = D
  isGCellAttachment : ∀ n, IsGCellAttachment G (skeletonLT n) (skeletonLT (n + 1)) n
  isClosed_base : IsClosed D
  iUnion_skeletonLT : ⋃ n, skeletonLT n = C
  isClosed_of_inter : ∀ S ⊆ C, (∀ n, IsClosed (S ∩ skeletonLT n)) → IsClosed S

variable (G) in
/-- A **`G`-CW complex** (`G`-complex): a relative `G`-CW complex with empty base. -/
abbrev GCWComplex (C : Set X) : Type u := RelGCWComplex G C ∅

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex G C D)

/-- The `n`-skeleton `X_n`. -/
def skeleton (n : ℕ) : Set X := K.skeletonLT (n + 1)

/-- A chosen presentation of `X_n` as obtained from `X_{n-1}` by attaching `n`-cells. -/
def cells (n : ℕ) : GCellAttachment.{u, v, u} G (K.skeletonLT n) (K.skeletonLT (n + 1)) n :=
  (K.isGCellAttachment n).some

/-- The index type of the chosen `n`-cells. -/
abbrev cell (n : ℕ) : Type u := (K.cells n).ι

/-- The isotropy group `H` of the `n`-cell `G/H × Dⁿ` with index `j`. -/
abbrev isotropy (n : ℕ) (j : K.cell n) : Subgroup G := (K.cells n).isotropy j

/-- The map `φ : Dⁿ → X^H` of the `n`-cell `j`, adjoint to its characteristic map. -/
abbrev charMap (n : ℕ) (j : K.cell n) : C(CubeDisk n, X) := (K.cells n).charMap j

/-- The open `n`-cell `G • φ(int Dⁿ)` with index `j`. -/
abbrev openCell (n : ℕ) (j : K.cell n) : Set X := (K.cells n).openCell j

/-- The closed `n`-cell `G • φ(Dⁿ)` with index `j`. -/
abbrev closedCell (n : ℕ) (j : K.cell n) : Set X := (K.cells n).closedCell j

theorem skeletonLT_subset_succ (n : ℕ) : K.skeletonLT n ⊆ K.skeletonLT (n + 1) :=
  (K.cells n).subset

theorem skeletonLT_mono : Monotone K.skeletonLT :=
  monotone_nat_of_le_succ K.skeletonLT_subset_succ

theorem base_subset_skeletonLT (n : ℕ) : D ⊆ K.skeletonLT n :=
  K.skeletonLT_zero.symm.subset.trans (K.skeletonLT_mono (Nat.zero_le n))

theorem skeletonLT_subset (n : ℕ) : K.skeletonLT n ⊆ C :=
  (subset_iUnion K.skeletonLT n).trans K.iUnion_skeletonLT.subset

include K in
theorem base_subset : D ⊆ C :=
  K.skeletonLT_zero.symm.subset.trans (K.skeletonLT_subset 0)

theorem skeleton_eq (n : ℕ) : K.skeleton n = K.skeletonLT (n + 1) := rfl

theorem isClosed_skeletonLT (n : ℕ) : IsClosed (K.skeletonLT n) := by
  induction n with
  | zero =>
    rw [K.skeletonLT_zero]
    exact K.isClosed_base
  | succ n ih => exact (K.cells n).isClosed ih

include K in
/-- A relative `G`-complex is closed in the ambient space. -/
theorem isClosed : IsClosed C := by
  refine K.isClosed_of_inter C Subset.rfl fun n ↦ ?_
  rw [inter_eq_right.2 (K.skeletonLT_subset n)]
  exact K.isClosed_skeletonLT n

theorem smul_mem_skeletonLT {n : ℕ} (g : G) {x : X} (hx : x ∈ K.skeletonLT n) :
    g • x ∈ K.skeletonLT n :=
  (K.cells n).smul_mem_base g x hx

include K in
theorem smul_mem_base (g : G) {x : X} (hx : x ∈ D) : g • x ∈ D :=
  K.skeletonLT_zero.subset (K.smul_mem_skeletonLT g (K.skeletonLT_zero.symm.subset hx))

include K in
theorem smul_mem (g : G) {x : X} (hx : x ∈ C) : g • x ∈ C := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset hx)
  exact K.skeletonLT_subset n (K.smul_mem_skeletonLT g hn)

theorem openCell_subset_skeletonLT (n : ℕ) (j : K.cell n) :
    K.openCell n j ⊆ K.skeletonLT (n + 1) :=
  (K.cells n).openCell_subset j

theorem closedCell_subset_skeletonLT (n : ℕ) (j : K.cell n) :
    K.closedCell n j ⊆ K.skeletonLT (n + 1) :=
  (K.cells n).closedCell_subset j

theorem openCell_subset (n : ℕ) (j : K.cell n) : K.openCell n j ⊆ C :=
  (K.openCell_subset_skeletonLT n j).trans (K.skeletonLT_subset _)

theorem closedCell_subset (n : ℕ) (j : K.cell n) : K.closedCell n j ⊆ C :=
  (K.closedCell_subset_skeletonLT n j).trans (K.skeletonLT_subset _)

theorem disjoint_openCell_skeletonLT {n m : ℕ} (h : m ≤ n) (j : K.cell n) :
    Disjoint (K.openCell n j) (K.skeletonLT m) :=
  ((K.cells n).openCell_disjoint_base j).mono_right (K.skeletonLT_mono h)

theorem disjoint_openCell_base (n : ℕ) (j : K.cell n) : Disjoint (K.openCell n j) D := by
  have := K.disjoint_openCell_skeletonLT (Nat.zero_le n) j
  rwa [K.skeletonLT_zero] at this

/-- Open cells of different dimension, or of the same dimension and different index, are
disjoint. -/
theorem disjoint_openCell {n m : ℕ} {j : K.cell n} {j' : K.cell m}
    (h : (⟨n, j⟩ : Σ n, K.cell n) ≠ ⟨m, j'⟩) : Disjoint (K.openCell n j) (K.openCell m j') := by
  rcases lt_trichotomy n m with hnm | rfl | hnm
  · exact ((K.disjoint_openCell_skeletonLT hnm j').mono_right
      (K.openCell_subset_skeletonLT n j)).symm
  · exact (K.cells n).disjoint_openCell fun h' ↦ h (by rw [h'])
  · exact (K.disjoint_openCell_skeletonLT hnm j).mono_right (K.openCell_subset_skeletonLT m j')

/-- A point of `X_{m-1}` lies in `D` or in an open cell of dimension `< m`. -/
theorem mem_base_or_exists_mem_openCell {m : ℕ} {x : X} (hx : x ∈ K.skeletonLT m) :
    x ∈ D ∨ ∃ n < m, ∃ j : K.cell n, x ∈ K.openCell n j := by
  induction m with
  | zero =>
    rw [K.skeletonLT_zero] at hx
    exact .inl hx
  | succ m ih =>
    by_cases hxm : x ∈ K.skeletonLT m
    · rcases ih hxm with h | ⟨n, hn, j, hj⟩
      exacts [.inl h, .inr ⟨n, hn.trans (Nat.lt_succ_self m), j, hj⟩]
    · obtain ⟨j, hj⟩ := (K.cells m).exists_mem_openCell hx hxm
      exact .inr ⟨m, Nat.lt_succ_self m, j, hj⟩

/-- `C` is the union of `D` and the open cells. -/
theorem mem_iff {x : X} : x ∈ C ↔ x ∈ D ∨ ∃ n, ∃ j : K.cell n, x ∈ K.openCell n j := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 (K.iUnion_skeletonLT.symm.subset hx)
    rcases K.mem_base_or_exists_mem_openCell hm with h | ⟨n, -, j, hj⟩
    exacts [.inl h, .inr ⟨n, j, hj⟩]
  · rintro (h | ⟨n, j, hj⟩)
    exacts [K.base_subset h, K.openCell_subset n j hj]

/-- A point of an open `n`-cell lies in `X_m` exactly when `n < m`. -/
theorem mem_skeletonLT_of_mem_openCell {n m : ℕ} {j : K.cell n} {x : X}
    (hx : x ∈ K.openCell n j) : x ∈ K.skeletonLT m ↔ n < m := by
  refine ⟨fun h ↦ ?_, fun h ↦ K.skeletonLT_mono h (K.openCell_subset_skeletonLT n j hx)⟩
  by_contra hnm
  exact disjoint_left.1 (K.disjoint_openCell_skeletonLT (not_lt.1 hnm) j) hx h

/-- The same complex, with `C` and `D` replaced by equal sets (the skeleta are unchanged). -/
@[simps]
def copy {C' D' : Set X} (hC : C' = C) (hD : D' = D) : RelGCWComplex G C' D' where
  skeletonLT := K.skeletonLT
  skeletonLT_zero := K.skeletonLT_zero.trans hD.symm
  isGCellAttachment := K.isGCellAttachment
  isClosed_base := hD ▸ K.isClosed_base
  iUnion_skeletonLT := K.iUnion_skeletonLT.trans hC.symm
  isClosed_of_inter S hS h := K.isClosed_of_inter S (hC ▸ hS) h

end RelGCWComplex

end TopComb
