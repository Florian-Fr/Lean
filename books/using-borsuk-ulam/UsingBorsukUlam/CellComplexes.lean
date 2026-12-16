module

public import TopComb.CellAction.GIndex

/-!
# Cell complexes: Proposition 5.3.2(v), Lemma 6.2.2, Proposition 6.2.4(ii), (v), Theorems 6.2.5
and 6.2.6

The clauses about cell complexes of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext,
2003; corrected 2nd printing 2008), pp. 96 and 149–153. The simplicial clauses are in
`Chapter5.lean` and `Chapter6.lean`.

Conventions:
* A finite CW complex is a Hausdorff space `E` (`T2Space E`) with a finite CW structure on all of
  `E` (Mathlib's `Topology.CWComplex (univ : Set E)` with `Topology.RelCWComplex.Finite`); its
  `k`-skeleton is `skeleton univ k`, and its `n`-cells are `cell univ n`.
* A cell `G`-complex (p. 94 for `ℤ₂`, p. 149) is a finite CW complex with an action of `G` by
  homeomorphisms (`MulAction` with `ContinuousConstSMul`) each of which is a cellular map: it maps
  every skeleton into itself (`hcell`). It is free if no `g ≠ 1` fixes a point
  (`IsFreeAction G E`). "Of dimension at most `n`" means that there are no cells of dimension
  above `n` (`hdim`).
* A cell `E_n G` space (Definition 6.2.1) is `TopComb.CellAction.IsCellEnG E G n`: a free finite
  cell `G`-complex (the finiteness is the field `finite`) with an `n`-cell and no cells above `n`,
  and `(n − 1)`-connected (`IsConnBelow n E`).
* `G` is a finite group, `ℤ₂` is `ℤˣ`, and "`X` is `k`-connected" is `IsConnBelow (k + 1) X`, as in
  `Chapter5.lean` and `Chapter6.lean`.
-/

@[expose] public section

namespace UsingBorsukUlam

open Set Topology Topology.RelCWComplex TopComb TopComb.GIndex TopComb.CellAction
  AbstractSimplicialComplex

/-- **Proposition 5.3.2(v)** (cell complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 96. A free cell `ℤ₂`-complex of dimension at most `n` has `ind E ≤ n`. -/
theorem proposition_5_3_2_v_cell {E : Type*} [TopologicalSpace E] [T2Space E]
    [CWComplex (univ : Set E)] [RelCWComplex.Finite (univ : Set E)] [MulAction ℤˣ E]
    [ContinuousConstSMul ℤˣ E]
    (hcell : ∀ (g : ℤˣ) (k : ℕ),
      MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))
    (hfree : IsFreeAction ℤˣ E) {n : ℕ} (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) :
    Z2.ind E ≤ n :=
  ind_le_of_cellular hcell hfree hdim

section Section62

variable {G : Type} [Group G]

/-- **Lemma 6.2.2** (cell complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150. Let
`X` be an `(n−1)`-connected `G`-space and `E` a free finite cell `G`-complex of dimension at most
`n`. Then there is a `G`-map `E → X`. -/
theorem lemma_6_2_2_cell [Finite G] {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {n : ℕ} (hX : TopologicalSpace.IsConnBelow n X) {E : Type*}
    [TopologicalSpace E] [T2Space E] [CWComplex (univ : Set E)]
    [RelCWComplex.Finite (univ : Set E)] [MulAction G E] [ContinuousConstSMul G E]
    (hcell : ∀ (g : G) (k : ℕ),
      MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))
    (hfree : IsFreeAction G E) (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) :
    Nonempty (EquivariantMap G E X) :=
  nonempty_equivariantMap_of_cellular hcell hfree hdim hX

variable {E F : Type*} [TopologicalSpace E] [T2Space E] [CWComplex (univ : Set E)]
  [MulAction G E] [ContinuousConstSMul G E]
  [TopologicalSpace F] [T2Space F] [CWComplex (univ : Set F)] [MulAction G F]
  [ContinuousConstSMul G F]

/-- **Lemma 6.2.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150, second sentence (cell
`E_n G` spaces): there is a `G`-map between any two cell `E_n G` spaces. -/
theorem lemma_6_2_2_enG_cell [Finite G] [Nontrivial G] {n : ℕ} (hE : IsCellEnG E G n)
    (hF : IsCellEnG F G n) : Nonempty (EquivariantMap G E F) :=
  hE.nonempty_equivariantMap hF.isConnBelow

/-- **Lemma 6.2.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150, second sentence, from a
cell `E_n G` space to a simplicial `E_n G` space. -/
theorem lemma_6_2_2_enG_cell_simplicial [Finite G] [Nontrivial G] {n : ℕ} (hE : IsCellEnG E G n)
    {W : Type*} {L : AbstractSimplicialComplex W} [MulAction G W] [L.IsSimplicialAction G]
    (hL : IsSimplicialEnG G L n) :
    let _ := L.realizationMulAction G
    Nonempty (EquivariantMap G E L.Realization) :=
  let _ := L.realizationMulAction G
  have := L.continuousConstSMul_realization G
  hE.nonempty_equivariantMap hL.isConnBelow

/-- **Lemma 6.2.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 150, second sentence, from a
simplicial `E_n G` space to a cell `E_n G` space. -/
theorem lemma_6_2_2_enG_simplicial_cell [Finite G] [Nontrivial G] {n : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]
    (hK : IsSimplicialEnG G K n) (hF : IsCellEnG F G n) :
    let _ := K.realizationMulAction G
    Nonempty (EquivariantMap G K.Realization F) :=
  hK.nonempty_equivariantMap_of_isConnBelow hF.isConnBelow

/-- **Proposition 6.2.4(ii)** (cell `E_n G` spaces), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 151. `ind_G (E_n G) = n` for every cell `E_n G` space. -/
theorem proposition_6_2_4_ii_cell [Finite G] [Nontrivial G] {n : ℕ} (hE : IsCellEnG E G n) :
    gIndex G E = n :=
  hE.gIndex_eq

/-- **Proposition 6.2.4(v)** (cell complexes), J. Matoušek, *Using the Borsuk–Ulam Theorem*,
p. 151. A free finite cell `G`-complex of dimension at most `n` has `ind_G E ≤ n`. -/
theorem proposition_6_2_4_v_cell [RelCWComplex.Finite (univ : Set E)] [Finite G] [Nontrivial G]
    (hcell : ∀ (g : G) (k : ℕ),
      MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))
    (hfree : IsFreeAction G E) {n : ℕ} (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) :
    gIndex G E ≤ n :=
  gIndex_le_of_cellular hcell hfree hdim

/-- **Theorem 6.2.5** (cell `E_n G` spaces), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151.
There is no `G`-map from a cell `E_{n+1} G` space into a cell `E_n G` space. -/
theorem theorem_6_2_5_cell [Finite G] [Nontrivial G] {n : ℕ} (hE : IsCellEnG E G (n + 1))
    (hF : IsCellEnG F G n) : IsEmpty (EquivariantMap G E F) :=
  hF.isEmpty_equivariantMap_of_isConnBelow hE.isConnBelow

/-- **Theorem 6.2.5**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151, from a cell
`E_{n+1} G` space into a simplicial `E_n G` space. -/
theorem theorem_6_2_5_cell_simplicial [Finite G] [Nontrivial G] {n : ℕ}
    (hE : IsCellEnG E G (n + 1)) {W : Type*} {L : AbstractSimplicialComplex W} [MulAction G W]
    [L.IsSimplicialAction G] (hL : IsSimplicialEnG G L n) :
    let _ := L.realizationMulAction G
    IsEmpty (EquivariantMap G E L.Realization) :=
  L.isEmpty_equivariantMap_realization hE.isConnBelow hL.free hL.dimension_eq.le

/-- **Theorem 6.2.5**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 151, from a simplicial
`E_{n+1} G` space into a cell `E_n G` space. -/
theorem theorem_6_2_5_simplicial_cell [Finite G] [Nontrivial G] {n : ℕ} {V : Type*}
    {K : AbstractSimplicialComplex V} [MulAction G V] [K.IsSimplicialAction G]
    (hK : IsSimplicialEnG G K (n + 1)) (hF : IsCellEnG F G n) :
    let _ := K.realizationMulAction G
    IsEmpty (EquivariantMap G K.Realization F) :=
  let _ := K.realizationMulAction G
  have := K.continuousConstSMul_realization G
  hF.isEmpty_equivariantMap_of_isConnBelow hK.isConnBelow

/-- **Theorem 6.2.6** (Dold's theorem; cell complexes), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 153. Let `G` be a finite group with `|G| > 1`, `X` an `n`-connected `G`-space and `E`
a free finite cell `G`-complex of dimension at most `n`. Then there is no `G`-map `X → E`. -/
theorem theorem_6_2_6_cell [RelCWComplex.Finite (univ : Set E)] [Finite G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
    (hX : TopologicalSpace.IsConnBelow (n + 1) X)
    (hcell : ∀ (g : G) (k : ℕ),
      MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k))
    (hfree : IsFreeAction G E) (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) :
    IsEmpty (EquivariantMap G X E) :=
  isEmpty_equivariantMap_of_cellular hcell hfree hdim hX

end Section62

end UsingBorsukUlam
