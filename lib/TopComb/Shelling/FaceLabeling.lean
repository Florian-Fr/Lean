module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Cover
public import Mathlib.Data.Finset.Lattice.Basic

@[expose] public section

/-!
# Posets of simplices with labelled vertices

The nonempty simplices of an abstract simplicial complex, of a generalized simplicial complex (in
which several simplices may have the same vertices) and of a regular trisp form a poset in which
each element `τ` has a finite nonempty set of vertices `vert τ`, such that the elements `σ ≤ τ` are
given by the nonempty subsets of `vert τ`. This is a `TopComb.FaceLabeling P V`. Statements about
shellings are proved for such posets, so that they hold for all three kinds of complexes.

The empty simplex is not an element of `P`. If `s` is a nonempty subset of the vertices of `τ`, the
face of `τ` spanned by `s` is `L.faceOn τ s`.

* `FaceLabeling.facesOrderIso`: the faces of `τ` form the poset of the nonempty subsets of `vert τ`.
* `FaceLabeling.induced L S`: the simplices all of whose vertices lie in `S`; this is the *induced*
  subcomplex on `S`.
* `FaceLabeling.OppositeLE τ x ρ`: the face of `τ` that is opposite to its vertex `x` is a face of
  `ρ`. This is stated in terms of the faces of `τ` that do not contain `x`, so that it is true if
  `x` is the only vertex of `τ` and the opposite face is empty.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Definitions 2.40 and 2.41.
-/

universe u v

namespace TopComb

/-- A partially ordered set `P` of simplices with vertices in `V`: every element `τ` has a finite
nonempty set of vertices, and each nonempty subset of it is the vertex set of exactly one element
`σ ≤ τ`. -/
structure FaceLabeling (P : Type u) (V : Type v) [PartialOrder P] where
  /-- The vertices of a simplex. -/
  vert : P → Finset V
  vert_nonempty (σ : P) : (vert σ).Nonempty
  vert_mono {σ τ : P} : σ ≤ τ → vert σ ⊆ vert τ
  existsUnique_face (τ : P) (s : Finset V) (hs : s.Nonempty) (h : s ⊆ vert τ) :
    ∃! σ : P, σ ≤ τ ∧ vert σ = s

namespace FaceLabeling

variable {P : Type u} {V : Type v} [PartialOrder P] (L : FaceLabeling P V)

section

variable {L}

/-- Faces of one simplex with the same vertices are equal. -/
theorem eq_of_vert_eq {σ σ' τ : P} (h : σ ≤ τ) (h' : σ' ≤ τ) (hv : L.vert σ = L.vert σ') :
    σ = σ' :=
  (L.existsUnique_face τ (L.vert σ) (L.vert_nonempty σ) (L.vert_mono h)).unique ⟨h, rfl⟩
    ⟨h', hv.symm⟩

/-- Among the faces of one simplex, the order is the inclusion of the vertex sets. -/
theorem le_iff_vert_subset {σ σ' τ : P} (h : σ ≤ τ) (h' : σ' ≤ τ) :
    σ ≤ σ' ↔ L.vert σ ⊆ L.vert σ' := by
  refine ⟨L.vert_mono, fun hv => ?_⟩
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := L.existsUnique_face σ' (L.vert σ) (L.vert_nonempty σ) hv
  rwa [eq_of_vert_eq h (h1.trans h') h2.symm]

/-- A face with all vertices of `τ` is `τ`. -/
theorem eq_of_le_of_vert_subset {σ τ : P} (h : σ ≤ τ) (hv : L.vert τ ⊆ L.vert σ) : σ = τ :=
  eq_of_vert_eq h le_rfl (Finset.Subset.antisymm (L.vert_mono h) hv)

/-- Smaller simplices have fewer vertices. -/
theorem vert_ssubset {σ τ : P} (h : σ < τ) : L.vert σ ⊂ L.vert τ :=
  Finset.ssubset_iff_subset_ne.mpr ⟨L.vert_mono h.le, fun e =>
    h.ne (eq_of_le_of_vert_subset h.le e.superset)⟩

end

/-- The number of vertices is strictly monotone. -/
theorem card_vert_strictMono : StrictMono fun σ : P => (L.vert σ).card := fun _ _ h =>
  Finset.card_lt_card (vert_ssubset h)

/-- The face of `τ` with the set of vertices `s`. -/
noncomputable def faceOn (τ : P) (s : Finset V) (hs : s.Nonempty) (h : s ⊆ L.vert τ) : P :=
  (L.existsUnique_face τ s hs h).choose

section

variable {L}

theorem faceOn_le {τ : P} {s : Finset V} (hs : s.Nonempty) (h : s ⊆ L.vert τ) :
    L.faceOn τ s hs h ≤ τ := (L.existsUnique_face τ s hs h).choose_spec.1.1

@[simp]
theorem vert_faceOn {τ : P} {s : Finset V} (hs : s.Nonempty) (h : s ⊆ L.vert τ) :
    L.vert (L.faceOn τ s hs h) = s := (L.existsUnique_face τ s hs h).choose_spec.1.2

theorem le_faceOn_iff {σ τ : P} {s : Finset V} (hs : s.Nonempty) (h : s ⊆ L.vert τ) (hσ : σ ≤ τ) :
    σ ≤ L.faceOn τ s hs h ↔ L.vert σ ⊆ s := by
  rw [le_iff_vert_subset hσ (faceOn_le hs h), vert_faceOn]

theorem faceOn_le_iff {σ τ : P} {s : Finset V} (hs : s.Nonempty) (h : s ⊆ L.vert τ) (hσ : σ ≤ τ) :
    L.faceOn τ s hs h ≤ σ ↔ s ⊆ L.vert σ := by
  rw [le_iff_vert_subset (faceOn_le hs h) hσ, vert_faceOn]

/-- A simplex that covers another one has exactly one vertex more. -/
theorem card_vert_of_covBy {σ τ : P} (h : σ ⋖ τ) : (L.vert τ).card = (L.vert σ).card + 1 := by
  classical
  obtain ⟨x, hx, hxσ⟩ := Finset.exists_of_ssubset (vert_ssubset (L := L) h.lt)
  have hs := Finset.insert_subset hx (L.vert_mono h.le)
  let ρ := L.faceOn τ _ (Finset.insert_nonempty x _) hs
  have h₁ : σ < ρ := by
    refine lt_of_le_of_ne ((le_faceOn_iff _ hs h.le).mpr (Finset.subset_insert _ _)) fun e => ?_
    exact hxσ (by rw [e, vert_faceOn]; exact Finset.mem_insert_self x _)
  have e : ρ = τ := (faceOn_le _ hs).eq_of_not_lt (h.2 h₁)
  rw [← e, vert_faceOn, Finset.card_insert_of_notMem hxσ]

end

/-- The faces of a simplex form the poset of the nonempty subsets of its set of vertices. -/
noncomputable def facesOrderIso (τ : P) :
    Set.Iic τ ≃o {s : Finset V // s.Nonempty ∧ s ⊆ L.vert τ} where
  toFun σ := ⟨L.vert σ.1, L.vert_nonempty _, L.vert_mono σ.2⟩
  invFun s := ⟨L.faceOn τ s.1 s.2.1 s.2.2, faceOn_le _ _⟩
  left_inv σ := Subtype.ext (eq_of_vert_eq (faceOn_le (L.vert_nonempty σ.1) (L.vert_mono σ.2)) σ.2
    (vert_faceOn (L.vert_nonempty σ.1) (L.vert_mono σ.2)))
  right_inv s := Subtype.ext (vert_faceOn s.2.1 s.2.2)
  map_rel_iff' {σ σ'} := (le_iff_vert_subset σ.2 σ'.2).symm

/-- Transport of a labelling along an isomorphism of posets and an injective map of the vertices. -/
def transport {Q W : Type*} [PartialOrder Q] (e : Q ≃o P) (f : V ↪ W) : FaceLabeling Q W where
  vert σ := (L.vert (e σ)).map f
  vert_nonempty σ := (L.vert_nonempty _).map
  vert_mono h := Finset.map_subset_map.mpr (L.vert_mono (e.monotone h))
  existsUnique_face τ s hs h := by
    obtain ⟨t, ht, rfl⟩ := Finset.subset_map_iff.mp h
    have ht' := Finset.map_nonempty.mp hs
    refine ⟨e.symm (L.faceOn (e τ) t ht' ht), ⟨?_, ?_⟩, fun σ hσ => ?_⟩
    · exact e.symm_apply_le.mpr (faceOn_le ht' ht)
    · rw [e.apply_symm_apply, vert_faceOn]
    · refine e.eq_symm_apply.mpr (eq_of_vert_eq (L := L) (e.monotone hσ.1) (faceOn_le ht' ht) ?_)
      rw [vert_faceOn]
      exact Finset.map_injective f hσ.2

@[simp]
theorem vert_transport {Q W : Type*} [PartialOrder Q] (e : Q ≃o P) (f : V ↪ W) (σ : Q) :
    (L.transport e f).vert σ = (L.vert (e σ)).map f := rfl

/-! ### Opposite faces -/

/-- The face of `τ` opposite to the vertex `x` is a face of `ρ`: all faces of `τ` that do not
contain `x` are faces of `ρ`. If `x` is the only vertex of `τ`, the opposite face is the empty
simplex, and the condition is true. -/
def OppositeLE (τ : P) (x : V) (ρ : P) : Prop := ∀ σ ≤ τ, x ∉ L.vert σ → σ ≤ ρ

section

variable {L}

/-- `OppositeLE` in terms of the opposite face, for a simplex with at least two vertices. -/
theorem oppositeLE_iff [DecidableEq V] {τ ρ : P} {x : V} (h : ((L.vert τ).erase x).Nonempty) :
    L.OppositeLE τ x ρ ↔ L.faceOn τ _ h (Finset.erase_subset x _) ≤ ρ := by
  constructor
  · intro H
    exact H _ (faceOn_le _ _) (by rw [vert_faceOn]; exact Finset.notMem_erase x _)
  · intro H σ hσ hx
    exact ((le_faceOn_iff h _ hσ).mpr (Finset.subset_erase.mpr ⟨L.vert_mono hσ, hx⟩)).trans H

/-- If the face of `τ` opposite to `x` is a face of `ρ`, the vertices of `τ` other than `x` are
vertices of `ρ`. -/
theorem OppositeLE.mem_vert {τ ρ : P} {x y : V} (h : L.OppositeLE τ x ρ) (hy : y ∈ L.vert τ)
    (hyx : y ≠ x) : y ∈ L.vert ρ := by
  have hs : ({y} : Finset V) ⊆ L.vert τ := Finset.singleton_subset_iff.mpr hy
  refine L.vert_mono (h _ (faceOn_le (Finset.singleton_nonempty y) hs) ?_) ?_
  · rw [vert_faceOn, Finset.mem_singleton]
    exact hyx.symm
  · rw [vert_faceOn]
    exact Finset.mem_singleton_self y

end

/-! ### Induced subcomplexes -/

/-- **Induced subcomplexes**: the simplices all of whose vertices lie in the set `S`. -/
def induced (S : Set V) : FaceLabeling {σ : P // (L.vert σ : Set V) ⊆ S} V where
  vert σ := L.vert σ.1
  vert_nonempty σ := L.vert_nonempty σ.1
  vert_mono h := L.vert_mono h
  existsUnique_face τ s hs h := by
    refine ⟨⟨L.faceOn τ.1 s hs h, ?_⟩, ⟨faceOn_le hs h, vert_faceOn hs h⟩, fun σ hσ => ?_⟩
    · rw [vert_faceOn]
      exact (Finset.coe_subset.mpr h).trans τ.2
    · exact Subtype.ext (eq_of_vert_eq hσ.1 (faceOn_le hs h) (hσ.2.trans (vert_faceOn hs h).symm))

@[simp]
theorem vert_induced (S : Set V) (σ : {σ : P // (L.vert σ : Set V) ⊆ S}) :
    (L.induced S).vert σ = L.vert σ.1 := rfl

end FaceLabeling

end TopComb
