module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TopComb.Greedoids.BasisGraph
public import TopComb.HigherBasisComplexes.Fibers
public import Mathlib.Combinatorics.Matroid.Constructions

/-!
# Higher basis complexes

Let `F` be a greedoid of rank `r` on a finite set `E`. A set `c` of bases is a *cell of order `k`*
if there are a feasible set `A` with at least `r - (k - 1)` elements and a matroid `M` on `E` such
that `c` is the set of the bases of `M`, all of them contain `A`, and every independent set of `M`
that contains `A` is feasible. The cells of order `k`, ordered by inclusion, form the *higher basis
complex*.

* `TopComb.HigherBasisComplexes.basisCells F k`: the cells of order `k`.
* `TopComb.HigherBasisComplexes.isConnBelow_basisCells`: **for a `k`-connected interval greedoid
  the higher basis complex is `(k - 2)`-connected**.
* `TopComb.HigherBasisComplexes.basisSimplices F k`: the simplicial complex on the set of bases
  whose simplices are the sets of bases that are upper ends of free intervals with a common lower
  end with at least `r - (k - 1)` elements;
  `TopComb.HigherBasisComplexes.isConnBelow_basisSimplices`: it is `(k - 2)`-connected as well.

The definition is one reading of the higher-dimensional basis complexes that are mentioned in the
second reference. The triangles and squares of the basis graph are cells of order `3`, see
`TopComb.HigherBasisComplexes.LowDimension`.

## References

* A. Björner, B. Korte, L. Lovász, *Homotopy properties of greedoids*, Adv. in Appl. Math. 6 (1985),
  447–494.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Section 6, p. 1833.
-/

@[expose] public section

noncomputable section

open Finset TauCeti.AbstractSimplicialComplex TopologicalSpace

namespace TopComb.HigherBasisComplexes

open Greedoids Greedoid

variable {E : Type*} [DecidableEq E] {F F' : Greedoid E} {A B S : Finset E} {k k' : ℕ}

/-- `c` is the set of the bases of a matroid all of whose bases contain `A` and are bases of `F`,
and whose independent sets that contain `A` are feasible. -/
structure IsMatroidCell (F : Greedoid E) (A : Finset E) (c : Set (Finset E)) (M : Matroid E) :
    Prop where
  /-- The members of `c` are the bases of the matroid. -/
  mem_iff : ∀ B : Finset E, B ∈ c ↔ M.IsBase (B : Set E)
  /-- The members of `c` are bases of the greedoid. -/
  isBase : ∀ B ∈ c, F.IsBase B
  /-- The members of `c` contain `A`. -/
  subset : ∀ B ∈ c, A ⊆ B
  /-- The independent sets that contain `A` are feasible. -/
  feasible : ∀ I : Finset E, M.Indep (I : Set E) → A ⊆ I → F.Feasible I

/-- **The higher basis complex of order `k`**: the sets of bases of `F` that are the sets of bases
of a matroid whose independent sets that contain a common subset `A` of the bases with at least
`r - (k - 1)` elements are feasible. The order is the inclusion. -/
def basisCells (F : Greedoid E) (k : ℕ) : Set (Set (Finset E)) :=
  {c | ∃ A M, F.rank ≤ A.card + (k - 1) ∧ IsMatroidCell F A c M}

theorem mem_basisCells {c : Set (Finset E)} : c ∈ basisCells F k ↔
    ∃ A M, F.rank ≤ A.card + (k - 1) ∧ IsMatroidCell F A c M := Iff.rfl

/-- Cells of a greedoid are cells of every greedoid of the same rank with more feasible sets. -/
theorem basisCells_mono [Finite E] (h : ∀ A, F.Feasible A → F'.Feasible A) (hr : F.rank = F'.rank)
    (hk : k ≤ k') : basisCells F k ⊆ basisCells F' k' := by
  rintro c ⟨A, M, hA, hc⟩
  exact ⟨A, M, by omega, hc.mem_iff, fun B hB => isBase_iff.2
    ⟨h _ (hc.isBase B hB).feasible, (hc.isBase B hB).card.trans hr⟩, hc.subset,
    fun I hI hAI => h _ (hc.feasible I hI hAI)⟩

theorem IsMatroidCell.isFree {c : Set (Finset E)} {M : Matroid E} (h : IsMatroidCell F A c M)
    (hB : B ∈ c) : IsFree F A B :=
  ⟨h.subset B hB, fun C hAC hCB => h.feasible C
    (((h.mem_iff B).1 hB).indep.subset (coe_subset.2 hCB)) hAC⟩

section Finite

variable [Finite E]

/-- **Cells from the exchange property**: a nonempty set of bases with the exchange property, whose
members are upper ends of free intervals with the lower end `A`, is the set of the bases of a
matroid as in `IsMatroidCell`. -/
theorem exists_isMatroidCell {c : Set (Finset E)} (hne : c.Nonempty)
    (hc : ∀ B ∈ c, F.IsBase B ∧ IsFree F A B)
    (hex : ∀ X ∈ c, ∀ Y ∈ c, ∀ a ∈ X, a ∉ Y → ∃ b ∈ Y, b ∉ X ∧ insert b (X.erase a) ∈ c) :
    ∃ M, IsMatroidCell F A c M := by
  let P : Set E → Prop := fun X => ∃ B ∈ c, (B : Set E) = X
  have hP : ∀ B : Finset E, P B ↔ B ∈ c := fun B =>
    ⟨fun ⟨_, hC, h⟩ => coe_injective h ▸ hC, fun h => ⟨B, h, rfl⟩⟩
  have hex' : Matroid.ExchangeProperty P := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ a ⟨haX, haY⟩
    obtain ⟨b, hbY, hbX, hb⟩ := hex X hX Y hY a (mem_coe.1 haX) fun h => haY (mem_coe.2 h)
    exact ⟨b, ⟨hbY, hbX⟩, _, hb, by simp⟩
  refine ⟨Matroid.ofIsBaseOfFinite Set.finite_univ P ?_ hex' fun _ _ => Set.subset_univ _, ?_, ?_,
    ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hne
    exact ⟨B, B, hB, rfl⟩
  · exact fun B => (hP B).symm
  · exact fun B hB => (hc B hB).1
  · exact fun B hB => (hc B hB).2.1
  · rintro I ⟨_, ⟨B, hB, rfl⟩, hIB⟩ hAI
    exact (hc B hB).2.2 I hAI (coe_subset.1 hIB)

/-- **The full cells are matroids**: the bases `B ⊇ S` of an interval greedoid for which `[A, B]` is
free are the bases of a matroid. -/
theorem exists_isMatroidCell_fullCell (hF : F.IsInterval) (hAS : A ⊆ S)
    (hne : (fullCell F A S).Nonempty) : ∃ M, IsMatroidCell F A (fullCell F A S) M := by
  refine exists_isMatroidCell hne (fun B hB => ⟨hB.1, hB.2.2⟩) fun X hX Y hY a haX haY => ?_
  have haS : a ∉ S := fun h => haY (hY.2.1 h)
  have hAX : A ⊆ X.erase a := fun x hx =>
    mem_erase.2 ⟨fun h => haS (hAS (h ▸ hx)), hX.2.2.1 hx⟩
  have hpos := card_pos.2 ⟨a, haX⟩
  obtain ⟨b, hbY, hbX, hb⟩ := F.exists_insert hY.1.feasible
    (hX.2.2.2 _ hAX (erase_subset _ _)) (by
      rw [card_erase_of_mem haX, hY.1.card]
      rw [hX.1.card] at hpos ⊢
      omega)
  have hbase : F.IsBase (insert b (X.erase a)) := by
    refine isBase_iff.2 ⟨hb, ?_⟩
    rw [card_insert_of_notMem hbX, card_erase_of_mem haX, ← hX.1.card]
    omega
  refine ⟨b, hbY, fun h => hbX (mem_erase.2 ⟨fun h' => haY (h' ▸ hbY), h⟩), hbase, fun x hx =>
    mem_insert_of_mem (mem_erase.2 ⟨fun h => haS (h ▸ hx), hX.2.1 hx⟩), ?_⟩
  refine (isFree_iff hF hX.2.2.feasible_left hb (hAX.trans (subset_insert _ _))).2
    fun x hx _ => ?_
  rcases mem_insert.1 hx with rfl | hx
  · exact hY.2.2.insert_feasible hbY
  · exact hX.2.2.insert_feasible (mem_of_mem_erase hx)

/-- The cells of order `k` satisfy the conditions of the connectivity theorem. -/
theorem isCellFamily_basisCells (hF : F.IsInterval) : IsCellFamily F k (basisCells F k) where
  nonempty := by
    rintro c ⟨A, M, -, hc⟩
    obtain ⟨B, hB⟩ := M.exists_isBase
    refine ⟨B.toFinite.toFinset, (hc.mem_iff _).2 ?_⟩
    rwa [Set.Finite.coe_toFinset]
  exists_isFree := by
    rintro c ⟨A, M, hA, hc⟩
    exact ⟨A, hA, fun B hB => ⟨hc.isBase B hB, hc.isFree hB⟩⟩
  fullCell_mem A S _ hAk hAS hne :=
    ⟨A, _, hAk, (exists_isMatroidCell_fullCell hF hAS hne).choose_spec⟩

/-- **The connectivity of higher basis complexes.** Let `F` be a `k`-connected interval greedoid,
`k ≥ 1`. Then the higher basis complex of order `k` is `(k - 2)`-connected. -/
theorem isConnBelow_basisCells (hF : F.IsInterval) (hk : F.IsKConnected k) (hk1 : 1 ≤ k) :
    IsConnBelow (k - 1) (orderComplex (basisCells F k)).Realization :=
  isConnBelow_of_isCellFamily hF hk hk1 (isCellFamily_basisCells hF)

end Finite

/-! ### The simplicial version -/

variable (F k) in
/-- **The simplicial basis complex of order `k`**: the vertices are the bases, and a nonempty finite
set of bases is a face if its members are upper ends of free intervals with a common lower end `A`
with at least `r - (k - 1)` elements. -/
def basisSimplices [Finite E] : AbstractSimplicialComplex (Base F) where
  faces := {σ | σ.Nonempty ∧ ∃ A, F.rank ≤ A.card + (k - 1) ∧ ∀ B ∈ σ, IsFree F A B.1}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτ hne =>
    ⟨hne, hσ.2.imp fun _ h => ⟨h.1, fun B hB => h.2 B (hτ hB)⟩⟩⟩
  singleton_mem := fun B => ⟨singleton_nonempty B, B.1, by rw [B.2.card]; omega, fun C hC => by
    rw [mem_singleton.1 hC]
    exact isFree_self B.2.feasible⟩

theorem mem_basisSimplices [Finite E] {σ : Finset (Base F)} : σ ∈ basisSimplices F k ↔
    σ.Nonempty ∧ ∃ A, F.rank ≤ A.card + (k - 1) ∧ ∀ B ∈ σ, IsFree F A B.1 := Iff.rfl

variable (F k) in
/-- The sets of bases that are faces of the simplicial basis complex. -/
def basisFaces : Set (Set (Finset E)) :=
  {c | c.Nonempty ∧ ∃ A, F.rank ≤ A.card + (k - 1) ∧ ∀ B ∈ c, F.IsBase B ∧ IsFree F A B}

theorem isCellFamily_basisFaces : IsCellFamily F k (basisFaces F k) where
  nonempty _ hc := hc.1
  exists_isFree _ hc := hc.2
  fullCell_mem A _ _ hA _ hne := ⟨hne, A, hA, fun _ hB => ⟨hB.1, hB.2.2⟩⟩

/-- The faces of the simplicial basis complex as sets of bases. -/
def faceIso [Finite E] : TauCeti.SetLike.Face (basisSimplices F k) ≃o basisFaces F k where
  toFun σ := ⟨Subtype.val '' (σ.1 : Set (Base F)), by
    obtain ⟨⟨B, hB⟩, A, hA, h⟩ := mem_basisSimplices.1 σ.2
    refine ⟨⟨B.1, B, hB, rfl⟩, A, hA, ?_⟩
    rintro _ ⟨C, hC, rfl⟩
    exact ⟨C.2, h C hC⟩⟩
  invFun c := ⟨(Set.toFinite {B : Base F | B.1 ∈ c.1}).toFinset, by
    obtain ⟨⟨B, hB⟩, A, hA, h⟩ := c.2
    refine mem_basisSimplices.2 ⟨⟨⟨B, (h B hB).1⟩, ?_⟩, A, hA, fun C hC => (h C.1 ?_).2⟩
    · simpa using hB
    · simpa using hC⟩
  left_inv σ := by
    refine Subtype.ext (Finset.ext fun B => ?_)
    simpa using fun _ => B.2
  right_inv c := by
    obtain ⟨-, A, hA, h⟩ := c.2
    refine Subtype.ext (Set.ext fun B => ?_)
    simp only [Set.Finite.coe_toFinset, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_left, exists_prop, exists_eq_right_right]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', (h B h').1⟩⟩
  map_rel_iff' {σ τ} := by
    change Subtype.val '' (σ.1 : Set (Base F)) ⊆ Subtype.val '' (τ.1 : Set (Base F)) ↔ σ.1 ⊆ τ.1
    rw [Set.image_subset_image_iff Subtype.val_injective, coe_subset]

/-- For a `k`-connected interval greedoid, `k ≥ 1`, the simplicial basis complex of order `k` is
`(k - 2)`-connected. -/
theorem isConnBelow_basisSimplices [Finite E] (hF : F.IsInterval) (hk : F.IsKConnected k)
    (hk1 : 1 ≤ k) : IsConnBelow (k - 1) (basisSimplices F k).Realization := by
  classical
  rw [← IsConnBelow.homeomorph_iff
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph _)]
  refine (IsConnBelow.homeomorph_iff (Nerve.orderComplexHomeomorphOfOrderIso
    (faceIso (F := F) (k := k))) _).2 ?_
  exact isConnBelow_of_isCellFamily hF hk hk1 isCellFamily_basisFaces

end TopComb.HigherBasisComplexes
