module

public import TopComb.CellAction.EquivariantExtension
public import TopComb.CellAction.PermuteCells
public import TopComb.CellAction.CellStabilizer
public import TopComb.Index.GIndexBounds
public import TopComb.Index.Relations

@[expose] public section

/-!
# The `G`-index of free cell `G`-complexes

A free cell `G`-complex in the sense of J. Matoušek, *Using the Borsuk–Ulam Theorem* (2003),
pp. 94 and 149, is a finite CW complex `E` (here: a Hausdorff space with a finite CW structure
on `univ`) with an action of a finite group `G` by homeomorphisms that are cellular maps
(`TopComb.CellAction.IsCellularAction`: each maps every skeleton into itself) and that fix no
point except for `g = 1`. Such an action permutes the open cells
(`TopComb.CellAction.exists_smul_openCell_eq`) with free orbits
(`TopComb.CellAction.eq_one_of_smul_openCell_eq`), so the equivariant extension over cell orbits
applies (`TopComb.CellAction.nonempty_equivariantMap_of_isConnBelow`).

Main results, for a nontrivial finite group `G`:
* `nonempty_equivariantMap_of_cellular`: Lemma 6.2.2, a free cell `G`-complex of dimension at most
  `n` maps equivariantly to every `(n − 1)`-connected `G`-space;
* `gIndex_le_of_cellular`: Proposition 6.2.4(v), `ind_G E ≤ n`;
* `IsCellEnG.gIndex_eq`: Proposition 6.2.4(ii) for cell `E_n G` spaces (`IsCellEnG`);
* `isEmpty_equivariantMap_of_cellular`: Theorem 6.2.6 (Dold's theorem) for cell complexes;
* `IsCellEnG.isEmpty_equivariantMap_of_isConnBelow`: Theorem 6.2.5 for a cell `E_n G` space as
  the target (the domain only needs to be `n`-connected);
* `IsCellEnG.nonempty_equivariantMap`: the second sentence of Lemma 6.2.2 for a cell `E_n G`
  space as the domain;
* `ind_le_of_cellular`: Proposition 5.3.2(v) for free cell `ℤ₂`-complexes.

`Covering/FreeCells.lean` (`TopComb.EquivariantMorse.FreeCells`) asks for more: a free action on
the cell labels translating the characteristic maps; Dold's theorem for such targets is
`TopComb.ConnectedCover.finite_cell_dold` (`Covering/FiniteDold.lean`).
-/

noncomputable section

open Set Topology Topology.RelCWComplex TauCeti AbstractSimplicialComplex

universe u

namespace TopComb.CellAction

variable {E : Type u} [TopologicalSpace E] [T2Space E] [CWComplex (univ : Set E)]

variable (G E) in
/-- Every element of `G` acts on `E` by a cellular map: it maps each skeleton into itself. -/
def IsCellularAction (G : Type*) [SMul G E] : Prop :=
  ∀ (g : G) (k : ℕ), MapsTo (g • ·) (skeleton (univ : Set E) k : Set E) (skeleton (univ : Set E) k)

section Map

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- **Lemma 6.2.2 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for cell complexes.** A free
finite cell `G`-complex of dimension at most `n` maps equivariantly to every `(n − 1)`-connected
`G`-space. -/
theorem nonempty_equivariantMap_of_cellular [RelCWComplex.Finite (univ : Set E)] [Finite G]
    (hcell : IsCellularAction E G)
    (hfree : IsFreeAction G E) {n : ℕ} (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m))
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hY : TopologicalSpace.IsConnBelow n Y) : Nonempty (EquivariantMap G E Y) :=
  nonempty_equivariantMap_of_isConnBelow (exists_smul_openCell_eq hcell)
    (fun _ _ _ h ↦ eq_one_of_smul_openCell_eq hfree h) hdim hY

end Map

section GIndex

open TopComb.GIndex

variable {G : Type} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- **Proposition 6.2.4(v) for cell complexes.** A free finite cell `G`-complex of dimension at
most `n` has `ind_G E ≤ n`. -/
theorem gIndex_le_of_cellular [RelCWComplex.Finite (univ : Set E)] [Finite G]
    (hcell : IsCellularAction E G) (hfree : IsFreeAction G E) {n : ℕ}
    (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) : gIndex G E ≤ n := by
  obtain ⟨f⟩ := nonempty_equivariantMap_of_cellular hcell hfree hdim (isConnBelow_E G n)
  exact gIndex_le_of_map f

/-- **Dold's theorem for cell complexes** (Theorem 6.2.6). For a nontrivial finite group `G`,
there is no `G`-map from an `n`-connected `G`-space to a free finite cell `G`-complex of dimension
at most `n`. -/
theorem isEmpty_equivariantMap_of_cellular [RelCWComplex.Finite (univ : Set E)] [Finite G]
    [Nontrivial G] (hcell : IsCellularAction E G) (hfree : IsFreeAction G E) {n : ℕ}
    (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m))
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hX : TopologicalSpace.IsConnBelow (n + 1) X) : IsEmpty (EquivariantMap G X E) := by
  obtain ⟨f⟩ := nonempty_equivariantMap_of_cellular hcell hfree hdim (isConnBelow_E G n)
  exact ⟨fun φ ↦ (isEmpty_map_of_isConnBelow hX le_rfl).elim (f.comp φ)⟩

variable (G E) in
/-- A cell `E_n G` space (Definition 6.2.1 of J. Matoušek, *Using the Borsuk–Ulam Theorem*, for
cell complexes): a finite cell `G`-complex, free, of dimension `n`, and `(n − 1)`-connected. -/
structure IsCellEnG (n : ℕ) : Prop where
  finite : RelCWComplex.Finite (univ : Set E)
  cellular : IsCellularAction E G
  free : IsFreeAction G E
  nonempty_cell : Nonempty (cell (univ : Set E) n)
  isEmpty_cell : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)
  isConnBelow : TopologicalSpace.IsConnBelow n E

/-- **Proposition 6.2.4(ii) for cell `E_n G` spaces**: `ind_G E = n`. -/
theorem IsCellEnG.gIndex_eq [Finite G] [Nontrivial G] {n : ℕ} (hE : IsCellEnG E G n) :
    gIndex G E = n :=
  have := hE.finite
  le_antisymm (gIndex_le_of_cellular hE.cellular hE.free hE.isEmpty_cell)
    (natCast_le_gIndex_of_isConnBelow hE.isConnBelow)

/-- **Lemma 6.2.2, second sentence, for cell `E_n G` spaces**: there is a `G`-map from a cell
`E_n G` space to every `(n − 1)`-connected `G`-space, in particular to every `E_n G` space. -/
theorem IsCellEnG.nonempty_equivariantMap [Finite G] {n : ℕ} (hE : IsCellEnG E G n)
    {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
    (hY : TopologicalSpace.IsConnBelow n Y) : Nonempty (EquivariantMap G E Y) :=
  have := hE.finite
  nonempty_equivariantMap_of_cellular hE.cellular hE.free hE.isEmpty_cell hY

/-- **Theorem 6.2.5 for cell `E_n G` spaces**: there is no `G`-map from an `n`-connected
`G`-space, in particular from an `E_{n+1} G` space, to a cell `E_n G` space. -/
theorem IsCellEnG.isEmpty_equivariantMap_of_isConnBelow [Finite G] [Nontrivial G] {n : ℕ}
    (hE : IsCellEnG E G n) {X : Type*} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (hX : TopologicalSpace.IsConnBelow (n + 1) X) :
    IsEmpty (EquivariantMap G X E) :=
  have := hE.finite
  isEmpty_equivariantMap_of_cellular hE.cellular hE.free hE.isEmpty_cell hX

end GIndex

/-! ### The `ℤ₂`-index -/

/-- The sphere `Sⁿ` is `(n − 1)`-connected. -/
theorem _root_.TopComb.Examples.isConnBelow_sphere (n : ℕ) :
    TopologicalSpace.IsConnBelow n (Examples.Sphere n) := by
  rcases n with _ | m
  · exact (TopologicalSpace.isConnBelow_zero _).2 (TopComb.sphere_nonempty 0)
  · exact (isConnBelow_iff_connectedBelow (by omega)).2 (ConnectedCover.sphere_connectivity m)

/-- **Proposition 5.3.2(v) for cell complexes.** A free finite cell `ℤ₂`-complex of dimension at
most `n` has `ind E ≤ n`. -/
theorem ind_le_of_cellular {E : Type u} [TopologicalSpace E] [T2Space E]
    [CWComplex (univ : Set E)] [RelCWComplex.Finite (univ : Set E)] [MulAction ℤˣ E]
    [ContinuousConstSMul ℤˣ E] (hcell : IsCellularAction E ℤˣ) (hfree : IsFreeAction ℤˣ E)
    {n : ℕ} (hdim : ∀ m, n < m → IsEmpty (cell (univ : Set E) m)) : Z2.ind E ≤ n := by
  obtain ⟨f⟩ := nonempty_equivariantMap_of_cellular hcell hfree hdim (Examples.isConnBelow_sphere n)
  exact (Z2.ind_le_of_equivariantMap f).trans (Z2.ind_sphere n).le

end TopComb.CellAction
