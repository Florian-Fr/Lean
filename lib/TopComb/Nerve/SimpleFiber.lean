module

public import TopComb.Nerve.ClosureCollapse
public import TopComb.Nerve.FiberLemma
public import TopComb.Simplicial.IteratedStellar

/-!
# The fiber lemma for simple homotopy types

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2; the method is that of J. A. Barmak,
*On Quillen's Theorem A for posets*, arXiv:1005.0538, with collapses in place of homotopy
equivalences.

Let `f : P →o Q` be an order-preserving map of finite posets, and let `B(f)` be its non-Hausdorff
mapping cylinder (`TopComb.Nerve.MappingCylinder`), the poset on `P ⊕ Q` in which `x ≤ y` for
`x ∈ P`, `y ∈ Q` if `f x ≤ y`.

* `TopComb.Nerve.collapsesTo_range_inr`: `Δ(B(f))` always collapses to `Δ(Q)`.
* `TopComb.Nerve.collapsesTo_range_inl`: `Δ(B(f))` collapses to `Δ(P)` if the order complex of the
  fiber `{x | f x ≤ y}` is collapsible for every `y`.
* `TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_fiber`: **the fiber lemma with collapsible
  fibers**. In this case `Δ(P)` and `Δ(Q)` have the same simple homotopy type. The form with the
  fibers `{x | y ≤ f x}` is `sameSimpleHomotopyType_of_collapsible_fiber_ge`.
* `TopComb.Nerve.sameSimpleHomotopyType_of_collapsible_preimage`: the simplicial form. If the
  preimage of every simplex under a simplicial map `K → L` of finite complexes is collapsible, then
  `K` and `L` have the same simple homotopy type.
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap TauCeti.SetLike

namespace TopComb.Nerve

section Poset

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

open MappingCylinder

/-- The mapping cylinder of a map of finite posets collapses to its target. -/
theorem collapsesTo_range_inr [Finite P] [Finite Q] (f : P →o Q) :
    CollapsesTo (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
      (fullSub (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
        (Set.range (inr f))) := by
  have h := collapsesTo_range_of_ascending
    ((inr f : Q →o MappingCylinder f).comp (retract f)) (fun x => ?_)
    (id_le_inr_comp_retract (f := f))
  · have hrange : Set.range ((inr f : Q →o MappingCylinder f).comp (retract f)) =
        Set.range (inr f) := by
      ext t
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨inr f y, rfl⟩
    rwa [hrange] at h
  · rfl

/-- If all fibers `{x | f x ≤ y}` have collapsible order complexes, the points of `A ⊆ Q` can be
removed from the order complex of `P ∪ A` in the mapping cylinder by collapses, from the bottom
up. -/
theorem collapsesTo_range_inl_union {f : P →o Q}
    (hf : ∀ y : Q, Collapsible (orderComplex {x : P // f x ≤ y}).toPreAbstractSimplicialComplex)
    (A : Finset Q) :
    CollapsesTo (fullSub (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
        (Set.range (inl f) ∪ inr f '' ↑A))
      (fullSub (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
        (Set.range (inl f))) := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simpa using CollapsesTo.refl _
    obtain ⟨y, hy, hmin⟩ := A.finite_toSet.exists_minimal hne
    have hmem : inr f y ∈ Set.range (inl f) ∪ inr f '' ↑A := Or.inr ⟨y, hy, rfl⟩
    refine CollapsesTo.trans (collapsesTo_fullSub_diff_singleton hmem ?_) ?_
    · have hlink : {t | t ∈ Set.range (inl f) ∪ inr f '' ↑A ∧ (t < inr f y ∨ inr f y < t)} =
          Set.range (fiberEmbedding f y) ∪ inr f '' {y' | y' ∈ A ∧ y < y'} := by
        rw [range_fiberEmbedding]
        ext t
        constructor
        · rintro ⟨ht, h⟩
          rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y', rfl⟩
          · refine Or.inl ⟨x, ?_, rfl⟩
            rcases h with h | h
            · exact inl_lt_inr.1 h
            · exact (not_inr_le_inl h.le).elim
          · have hy' := mem_of_inr_mem_range_inl_union ht
            refine Or.inr ⟨y', ⟨hy', ?_⟩, rfl⟩
            rcases h with h | h
            · have hlt := (inr f).lt_iff_lt.1 h
              exact (hlt.not_ge (hmin hy' hlt.le)).elim
            · exact (inr f).lt_iff_lt.1 h
        · rintro (⟨x, hx, rfl⟩ | ⟨y', ⟨hy', hlt⟩, rfl⟩)
          · exact ⟨Or.inl ⟨x, rfl⟩, Or.inl (inl_lt_inr.2 hx)⟩
          · exact ⟨Or.inr ⟨y', hy', rfl⟩, Or.inr ((inr f).lt_iff_lt.2 hlt)⟩
      rw [hlink]
      have hfin : {y' | y' ∈ A ∧ y < y'}.Finite := A.finite_toSet.subset fun _ h => h.1
      refine collapsible_fullSub_union (hfin.image _) ?_
        ((collapsible_fullSub_range_iff _).2 (hf y))
      rintro _ ⟨x, rfl⟩ _ ⟨y', ⟨-, hlt⟩, rfl⟩
      exact Or.inl (inl_le_inr.2 (x.2.trans hlt.le))
    · rw [range_inl_union_image_inr_diff]
      exact ih _ (Finset.erase_ssubset hy)

/-- If all fibers `{x | f x ≤ y}` have collapsible order complexes, the mapping cylinder of `f`
collapses to the source `P`. -/
theorem collapsesTo_range_inl [Finite Q] {f : P →o Q}
    (hf : ∀ y : Q, Collapsible (orderComplex {x : P // f x ≤ y}).toPreAbstractSimplicialComplex) :
    CollapsesTo (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
      (fullSub (orderComplex (MappingCylinder f)).toPreAbstractSimplicialComplex
        (Set.range (inl f))) := by
  have := Fintype.ofFinite Q
  have h := collapsesTo_range_inl_union hf Finset.univ
  have huniv : Set.range (inl f) ∪ inr f '' ↑(Finset.univ : Finset Q) = Set.univ := by
    ext t
    rcases eq_inl_or_eq_inr t with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> simp
  rwa [huniv, fullSub_univ] at h

/-- **The fiber lemma with collapsible fibers.** Let `f : P →o Q` be an order-preserving map of
finite posets. If the order complex of `{x | f x ≤ y}` is collapsible for every `y`, then `Δ(P)` and
`Δ(Q)` have the same simple homotopy type. -/
theorem sameSimpleHomotopyType_of_collapsible_fiber [Finite P] [Finite Q] (f : P →o Q)
    (hf : ∀ y : Q, Collapsible (orderComplex {x : P // f x ≤ y}).toPreAbstractSimplicialComplex) :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  have h₁ := SameSimpleHomotopyType.of_collapsesTo finite_faces_orderComplex
    (collapsesTo_range_inl hf)
  have h₂ := SameSimpleHomotopyType.of_collapsesTo finite_faces_orderComplex
    (collapsesTo_range_inr f)
  rw [← map_orderComplex_eq_fullSub] at h₁ h₂
  exact ((SameSimpleHomotopyType.map finite_faces_orderComplex (inl f).injective).trans
    (h₁.symm.trans h₂)).trans
      (SameSimpleHomotopyType.map finite_faces_orderComplex (inr f).injective).symm

/-- **The fiber lemma with collapsible fibers**, for the fibers `{x | y ≤ f x}`. -/
theorem sameSimpleHomotopyType_of_collapsible_fiber_ge [Finite P] [Finite Q] (f : P →o Q)
    (hf : ∀ y : Q, Collapsible (orderComplex {x : P // y ≤ f x}).toPreAbstractSimplicialComplex) :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  refine sameSimpleHomotopyType_orderComplex_orderDual.trans
    ((sameSimpleHomotopyType_of_collapsible_fiber f.dual fun y => ?_).trans
      sameSimpleHomotopyType_orderComplex_orderDual.symm)
  let e : {x : P // OrderDual.ofDual y ≤ f x}ᵒᵈ ≃o {x : Pᵒᵈ // f.dual x ≤ y} :=
    { toFun := fun x => ⟨OrderDual.toDual (OrderDual.ofDual x).1, (OrderDual.ofDual x).2⟩
      invFun := fun x => OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact (collapsible_orderComplex_congr e).1
    (collapsible_orderComplex_orderDual_iff.2 (hf (OrderDual.ofDual y)))

end Poset

/-- **The simplicial fiber lemma with collapsible fibers.** Let `φ : K → L` be a simplicial map of
finite complexes such that for every simplex `τ` of `L` the preimage of `τ`, the full subcomplex of
`K` on `φ⁻¹(τ)`, is collapsible. Then `K` and `L` have the same simple homotopy type. -/
theorem sameSimpleHomotopyType_of_collapsible_preimage {α β : Type*} [DecidableEq α]
    [DecidableEq β] {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (φ : SimplicialMap K L)
    (hφ : ∀ τ ∈ L, Collapsible (fullSub K (φ ⁻¹' (τ : Set β)))) : SameSimpleHomotopyType K L := by
  have := finite_face hK
  have := finite_face hL
  refine (sameSimpleHomotopyType_barycentricSubdivision hK).trans
    (SameSimpleHomotopyType.trans ?_ (sameSimpleHomotopyType_barycentricSubdivision hL).symm)
  exact sameSimpleHomotopyType_of_collapsible_fiber (faceOrderHom φ) fun τ =>
    (collapsible_orderComplex_congr (fiberFaceOrderIso φ τ)).2 (hφ τ.1 τ.2).barycentricSubdivision

end TopComb.Nerve
