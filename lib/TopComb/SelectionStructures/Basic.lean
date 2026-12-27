module

public import TopComb.Nerve.Polyhedron
public import TopComb.Connectivity.Polyhedron

/-!
# Selection structures

Let `W` be a finite set. The elements of `W` are called sources. A *`d`-admissible selection
structure* on `W` is a simplicial complex `K` on `W` with a nonempty upward closed family `L` of
subsets of `W`, such that for every `U ∈ L` all parallel expansions of the induced complex `K[U]`
are `(d - 1)`-connected, and all facets of `K[U]` are facets of `K`. The model is the complex of
independent sets with at most `d + 1` elements of a matroid of rank at least `d + 1`, where `L`
consists of the sets of rank at least `d + 1`.

* `inducedComplex K U`: the faces of `K` contained in `U`;
* `parallelExpansion K D`: every vertex `w` of `K` is replaced by the finite set `D w`. The sets
  `D w` may be empty, so that this is the expansion of the complex induced on `{w | D w ≠ ∅}`;
* `IsSelectionStructure d K L`: the definition.

The definitions are those of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832.
-/

@[expose] public section

namespace TopComb

open TopologicalSpace

namespace SelectionStructures

variable {W : Type*} [DecidableEq W]

omit [DecidableEq W] in
/-- The complex `K[U]` induced on the set `U`: the faces of `K` that are contained in `U`. -/
def inducedComplex (K : PreAbstractSimplicialComplex W) (U : Finset W) :
    PreAbstractSimplicialComplex W where
  faces := {σ | σ ∈ K ∧ σ ⊆ U}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨(K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτ =>
      ⟨(K.isRelLowerSet_faces hσ.1).2 hτσ hτ, hτσ.trans hσ.2⟩⟩

omit [DecidableEq W] in
@[simp]
theorem mem_inducedComplex {K : PreAbstractSimplicialComplex W} {U σ : Finset W} :
    σ ∈ inducedComplex K U ↔ σ ∈ K ∧ σ ⊆ U := Iff.rfl

/-- The *parallel expansion* of `K` by the finite sets `D w`: every vertex `w` is replaced by the
vertices `(w, i)` with `i ∈ D w`. A set of these vertices is a face if it contains at most one
vertex for each `w` and the set of the `w` that occur is a face of `K`. The sets `D w` may be empty;
with `U = {w | D w ≠ ∅}` this is the complex `K(U; D)` of arXiv:2606.16832. -/
def parallelExpansion (K : PreAbstractSimplicialComplex W) (D : W → Finset ℕ) :
    PreAbstractSimplicialComplex (W × ℕ) where
  faces := {τ | τ.image Prod.fst ∈ K ∧ Set.InjOn Prod.fst (τ : Set (W × ℕ)) ∧ ∀ v ∈ τ, v.2 ∈ D v.1}
  isRelLowerSet_faces := fun _ hσ =>
    ⟨Finset.image_nonempty.1 (K.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτ =>
      ⟨(K.isRelLowerSet_faces hσ.1).2 (Finset.image_subset_image hτσ) (hτ.image _),
        hσ.2.1.mono (Finset.coe_subset.2 hτσ), fun v hv => hσ.2.2 v (hτσ hv)⟩⟩

@[simp]
theorem mem_parallelExpansion {K : PreAbstractSimplicialComplex W} {D : W → Finset ℕ}
    {τ : Finset (W × ℕ)} : τ ∈ parallelExpansion K D ↔
      τ.image Prod.fst ∈ K ∧ Set.InjOn Prod.fst (τ : Set (W × ℕ)) ∧ ∀ v ∈ τ, v.2 ∈ D v.1 := Iff.rfl

/-- A **`d`-admissible selection structure** on the finite set `W` (Definition 2 of P. Soberón, *KKM
theorems and discrete geometry beyond matroids*, arXiv:2606.16832): a complex `K` on `W` and a
nonempty upward closed family `L` of subsets of `W` such that for every `U ∈ L`

* all parallel expansions of `K[U]` are `(d - 1)`-connected, and
* every face of `K[U]` is contained in a facet of `K` that is contained in `U`; equivalently, the
  facets of `K[U]` are facets of `K`. -/
structure IsSelectionStructure [Fintype W] (d : ℕ) (K : PreAbstractSimplicialComplex W)
    (L : Set (Finset W)) : Prop where
  nonempty : L.Nonempty
  isUpperSet : IsUpperSet L
  isConnBelow : ∀ D : W → Finset ℕ, (Finset.univ.filter fun w => (D w).Nonempty) ∈ L →
    IsConnBelow d (Nerve.Poly (parallelExpansion K D))
  exists_facet : ∀ U ∈ L, ∀ σ ∈ K, σ ⊆ U → ∃ τ, Maximal (· ∈ K.faces) τ ∧ σ ⊆ τ ∧ τ ⊆ U

/-- For an upward closed family the set of all sources belongs to `L`. -/
theorem IsSelectionStructure.univ_mem [Fintype W] {d : ℕ} {K : PreAbstractSimplicialComplex W}
    {L : Set (Finset W)} (h : IsSelectionStructure d K L) : Finset.univ ∈ L := by
  obtain ⟨U, hU⟩ := h.nonempty
  exact h.isUpperSet (Finset.subset_univ U) hU

end SelectionStructures

end TopComb
