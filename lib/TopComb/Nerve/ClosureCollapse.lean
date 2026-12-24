module

public import TopComb.Nerve.MappingCylinder
public import TopComb.Simplicial.SimpleHomotopy
public import Mathlib.Order.Closure
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Collapses of order complexes, and closure operators

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.2, pp. 232–234.

The order complex of a subset `S` of a poset `X` is the full subcomplex `fullSub (orderComplex X) S`
on the vertices in `S`. All collapses are sequences of elementary collapses
(`PreAbstractSimplicialComplex.CollapsesTo`).

* `TopComb.Nerve.collapsesTo_deletion_singleton_of_collapsible_link`: a complex collapses to the
  deletion of a vertex with collapsible link.
* `TopComb.Nerve.collapsesTo_fullSub_diff_singleton`: the same for a point of a subset of a poset.
* `TopComb.Nerve.collapsesTo_fullSub_of_exists_dominated`: a finite set of points collapses to a
  subset `T` if at each stage some point outside `T` is dominated by a point of `T`.
* `TopComb.Nerve.collapsesTo_fullSub_of_descending`, `collapsesTo_fullSub_of_ascending`: closure
  operators on a finite subset of a poset.
* `TopComb.Nerve.collapsesTo_range_of_descending`, `collapsesTo_range_of_ascending`: if `φ` is a
  closure operator on a finite poset `P`, then `Δ(P)` collapses to `Δ(φ(P))`.
* `TopComb.Nerve.collapsible_fullSub_union`: if the order complex of `A` is collapsible and `B` is
  a finite set all of whose points are comparable to all points of `A`, then the order complex of
  `A ∪ B` is collapsible (it is a join if `A` and `B` are disjoint).
-/

@[expose] public section

open PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TopComb

namespace TopComb.Nerve

/-! ### Vertices with collapsible link -/

/-- A complex collapses to the deletion of a vertex whose link is collapsible. -/
theorem collapsesTo_deletion_singleton_of_collapsible_link {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {x : ι} (h : Collapsible (link K {x})) :
    CollapsesTo K (deletion K {x}) := by
  have hx : ({x} : Finset ι) ∉ deletion K {x} := fun h =>
    (mem_deletion.1 h).2 Finset.Subset.rfl
  have hxK : ({x} : Finset ι) ∈ K :=
    mem_of_link_ne_bot (Finset.singleton_nonempty x) h.ne_bot
  have hle : link K {x} ≤ deletion K {x} :=
    link_le_deletion_of_nonempty (Finset.singleton_nonempty x)
  have hsup : deletion K {x} ⊔ coneOn (link K {x}) x = K := by
    refine le_antisymm (sup_le deletion_le fun σ hσ => ?_) fun σ hσ => ?_
    · rcases mem_coneOn_iff.1 hσ with h | rfl | ⟨τ, hτ, rfl⟩
      · exact link_le h
      · exact hxK
      · have := (mem_link.1 hτ).2.2
        rwa [Finset.union_comm, ← Finset.insert_eq] at this
    · by_cases hxσ : x ∈ σ
      · refine Or.inr (mem_coneOn_iff.2 (Or.inr ?_))
        rcases (σ.erase x).eq_empty_or_nonempty with he | hne
        · exact Or.inl (((Finset.erase_eq_empty_iff _ _).1 he).resolve_left
            fun h0 => by simp [h0] at hxσ)
        · exact Or.inr ⟨_, erase_mem_link_singleton hσ hxσ hne, (Finset.insert_erase hxσ).symm⟩
      · exact Or.inl (mem_deletion.2 ⟨hσ, fun h => hxσ (Finset.singleton_subset_iff.1 h)⟩)
  have := (collapsesTo_sup_coneOn_iff hle hx).2 h
  rwa [hsup] at this

/-! ### Subsets of a poset -/

section Poset

variable {X : Type*} [PartialOrder X]

/-- The order complex of a finite subset has finitely many faces. -/
theorem finite_faces_fullSub {ι : Type*} (K : PreAbstractSimplicialComplex ι) {S : Set ι}
    (hS : S.Finite) : (fullSub K S).faces.Finite :=
  (hS.toFinset.powerset.finite_toSet).subset fun σ hσ => by
    rw [Finset.mem_coe, Finset.mem_powerset, Set.Finite.subset_toFinset]
    exact hσ.2

/-- The order complex of a finite poset has finitely many faces. -/
theorem finite_faces_orderComplex [Finite X] :
    (orderComplex X).toPreAbstractSimplicialComplex.faces.Finite :=
  Set.toFinite _

/-- **Removing a point with collapsible link.** If the points of `S` that are comparable to and
different from `x` have a collapsible order complex, the order complex of `S` collapses to that of
`S ∖ {x}`. -/
theorem collapsesTo_fullSub_diff_singleton {S : Set X} {x : X} (hx : x ∈ S)
    (h : Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex
      {y | y ∈ S ∧ (y < x ∨ x < y)})) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S \ {x})) := by
  classical
  rw [← link_fullSub_orderComplex hx] at h
  rw [← deletion_fullSub]
  exact collapsesTo_deletion_singleton_of_collapsible_link h

/-- The order complex of a finite set with a point comparable to all others is collapsible. -/
theorem collapsible_fullSub_of_comparable {S : Set X} (hS : S.Finite) {c : X} (hc : c ∈ S)
    (h : ∀ y ∈ S, y ≤ c ∨ c ≤ y) :
    Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex S) := by
  classical
  exact (isCone_fullSub_orderComplex hc h).collapsible (finite_faces_fullSub _ hS)

/-- **Removing a dominated point.** If `c ≠ x` in the finite set `S` is comparable to every point
of `S` that is comparable to `x`, the order complex of `S` collapses to that of `S ∖ {x}`. -/
theorem collapsesTo_fullSub_diff_singleton_of_dominated {S : Set X} (hS : S.Finite) {x c : X}
    (hx : x ∈ S) (hc : c ∈ S) (hcx : c ≠ x) (hcomp : c ≤ x ∨ x ≤ c)
    (h : ∀ y ∈ S, y ≤ x ∨ x ≤ y → y ≤ c ∨ c ≤ y) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex (S \ {x})) :=
  collapsesTo_fullSub_diff_singleton hx <|
    collapsible_fullSub_of_comparable (hS.subset fun _ h => h.1)
      ⟨hc, hcomp.imp (lt_of_le_of_ne · hcx) (lt_of_le_of_ne · hcx.symm)⟩
      fun y hy => h y hy.1 (hy.2.imp le_of_lt le_of_lt)

/-- If for every set `S'` strictly between `T` and the finite set `S`, and for `S' = S`, some point
of `S'` outside `T` is dominated by a point of `T`, then the order complex of `S` collapses to that
of `T`. -/
theorem collapsesTo_fullSub_of_exists_dominated {S T : Set X} (hS : S.Finite) (hTS : T ⊆ S)
    (h : ∀ S' ⊆ S, T ⊆ S' → (S' \ T).Nonempty → ∃ x ∈ S' \ T, ∃ c ∈ T, (c ≤ x ∨ x ≤ c) ∧
      ∀ y ∈ S', y ≤ x ∨ x ≤ y → y ≤ c ∨ c ≤ y) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex T) := by
  induction hn : (S \ T).ncard using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨x, hx, c, hc, hcomp, hdom⟩ := h S Set.Subset.rfl hTS hne
      have hcx : c ≠ x := fun e => hx.2 (e ▸ hc)
      refine (collapsesTo_fullSub_diff_singleton_of_dominated hS hx.1 (hTS hc) hcx hcomp
        hdom).trans ?_
      have hsub : T ⊆ S \ {x} := fun y hy => ⟨hTS hy, fun e => hx.2 ((e : y = x) ▸ hy)⟩
      refine ih _ ?_ (hS.subset Set.sdiff_subset) hsub
        (fun S' hS' => h S' (hS'.trans Set.sdiff_subset)) rfl
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun y hy => ⟨hy.1.1, hy.2⟩, fun hle => ?_⟩ (hS.subset
        Set.sdiff_subset)
      exact (hle hx).1.2 rfl
    · rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      rw [Set.Subset.antisymm hne hTS]

/-- **Descending closure operators.** Let `φ` be order-preserving on the finite set `S`, with
`φ(S) ⊆ T ⊆ S`, `φ = id` on `T` and `φ(x) ≤ x`. Then the order complex of `S` collapses to that of
`T`. -/
theorem collapsesTo_fullSub_of_descending {S T : Set X} (hS : S.Finite) (hTS : T ⊆ S) (φ : X → X)
    (hmono : MonotoneOn φ S) (hmaps : Set.MapsTo φ S T) (hid : ∀ x ∈ T, φ x = x)
    (hle : ∀ x ∈ S, φ x ≤ x) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex T) := by
  refine collapsesTo_fullSub_of_exists_dominated hS hTS fun S' hS' _ hne => ?_
  obtain ⟨x, hx, hmin⟩ := (hS.subset (Set.sdiff_subset.trans hS')).exists_minimal hne
  refine ⟨x, hx, φ x, hmaps (hS' hx.1), Or.inl (hle x (hS' hx.1)), ?_⟩
  rintro y hy (hyx | hxy)
  · by_cases hyT : y ∈ T
    · exact Or.inl ((hid y hyT).ge.trans (hmono (hS' hy) (hS' hx.1) hyx))
    · exact Or.inr ((hle x (hS' hx.1)).trans (hmin ⟨hy, hyT⟩ hyx))
  · exact Or.inr ((hle x (hS' hx.1)).trans hxy)

/-- **Ascending closure operators.** Let `φ` be order-preserving on the finite set `S`, with
`φ(S) ⊆ T ⊆ S`, `φ = id` on `T` and `x ≤ φ(x)`. Then the order complex of `S` collapses to that of
`T`. -/
theorem collapsesTo_fullSub_of_ascending {S T : Set X} (hS : S.Finite) (hTS : T ⊆ S) (φ : X → X)
    (hmono : MonotoneOn φ S) (hmaps : Set.MapsTo φ S T) (hid : ∀ x ∈ T, φ x = x)
    (hle : ∀ x ∈ S, x ≤ φ x) :
    CollapsesTo (fullSub (orderComplex X).toPreAbstractSimplicialComplex S)
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex T) := by
  refine collapsesTo_fullSub_of_exists_dominated hS hTS fun S' hS' _ hne => ?_
  obtain ⟨x, hx, hmax⟩ := (hS.subset (Set.sdiff_subset.trans hS')).exists_maximal hne
  refine ⟨x, hx, φ x, hmaps (hS' hx.1), Or.inr (hle x (hS' hx.1)), ?_⟩
  rintro y hy (hyx | hxy)
  · exact Or.inl (hyx.trans (hle x (hS' hx.1)))
  · by_cases hyT : y ∈ T
    · exact Or.inr ((hmono (hS' hx.1) (hS' hy) hxy).trans (hid y hyT).le)
    · exact Or.inl ((hmax ⟨hy, hyT⟩ hxy).trans (hle x (hS' hx.1)))

/-- **Joins with a collapsible factor.** If the order complex of `A` is collapsible and every point
of the finite set `B` is comparable to every point of `A`, the order complex of `A ∪ B` is
collapsible. -/
theorem collapsible_fullSub_union {A B : Set X} (hB : B.Finite)
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, a ≤ b ∨ b ≤ a)
    (hA : Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex A)) :
    Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex (A ∪ B)) := by
  induction hn : B.ncard using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rwa [Set.union_empty]
    · have hlt : (B \ {b}).ncard < n := by
        rw [← hn]
        exact Set.ncard_sdiff_singleton_lt_of_mem hb hB
      have hdiff := ih _ hlt (hB.subset Set.sdiff_subset)
        (fun a ha b' hb' => hcomp a ha b' hb'.1) rfl
      by_cases hbA : b ∈ A
      · convert hdiff using 2
        ext y
        by_cases hy : y = b
        · simp [hy, hbA]
        · simp [hy]
      · have hset : (A ∪ B) \ {b} = A ∪ B \ {b} := by
          ext y
          by_cases hy : y = b
          · simp [hy, hbA]
          · simp [hy]
        rw [← hset] at hdiff
        refine Collapsible.of_collapsesTo (collapsesTo_fullSub_diff_singleton (Or.inr hb) ?_) hdiff
        have hlink : {y | y ∈ A ∪ B ∧ (y < b ∨ b < y)} = A ∪ {y | y ∈ B ∧ (y < b ∨ b < y)} := by
          ext y
          constructor
          · rintro ⟨h | h, h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, h'⟩
          · rintro (h | h)
            · have hne : y ≠ b := fun e => hbA (e ▸ h)
              exact ⟨Or.inl h, (hcomp y h b hb).imp (lt_of_le_of_ne · hne)
                (lt_of_le_of_ne · hne.symm)⟩
            · exact ⟨Or.inr h.1, h.2⟩
        rw [hlink]
        refine ih _ ((Set.ncard_le_ncard ?_ (hB.subset Set.sdiff_subset)).trans_lt hlt)
          (hB.subset fun _ h => h.1) (fun a ha b' hb' => hcomp a ha b' hb'.1) rfl
        rintro y ⟨hy, hyb⟩
        exact ⟨hy, fun e => hyb.elim (fun h => h.ne e) fun h => h.ne' e⟩

end Poset

/-! ### Closure operators on a finite poset -/

section Closure

variable {P : Type*} [PartialOrder P]

/-- The order complex of a subset, as a complex on that subset, has the simple homotopy type of the
full subcomplex on it. -/
theorem sameSimpleHomotopyType_orderComplex_fullSub {X : Type*} [PartialOrder X] {S : Set X}
    (hS : S.Finite) :
    SameSimpleHomotopyType (orderComplex S).toPreAbstractSimplicialComplex
      (fullSub (orderComplex X).toPreAbstractSimplicialComplex S) := by
  classical
  have : Finite S := hS
  have h := SameSimpleHomotopyType.map (K := (orderComplex S).toPreAbstractSimplicialComplex)
    finite_faces_orderComplex Subtype.val_injective
  have hmap := map_orderComplex_eq_fullSub (OrderEmbedding.subtype (· ∈ S))
  rw [OrderEmbedding.coe_subtype, Subtype.range_coe] at hmap
  exact hmap ▸ h

/-- An isomorphism of posets carries the order complex to the order complex. -/
theorem map_orderIso_orderComplex {Q : Type*} [PartialOrder Q] [DecidableEq Q] (e : P ≃o Q) :
    (orderComplex P).toPreAbstractSimplicialComplex.map e =
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  have hmap := map_orderComplex_eq_fullSub e.toOrderEmbedding
  rwa [show Set.range e.toOrderEmbedding = Set.univ from e.surjective.range_eq, fullSub_univ]
    at hmap

/-- The order complexes of a poset and of its dual are the same. -/
theorem map_toDual_orderComplex [DecidableEq Pᵒᵈ] :
    (orderComplex P).toPreAbstractSimplicialComplex.map OrderDual.toDual =
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hne, hτ⟩ := mem_orderComplex_iff'.1 hτ
    refine mem_orderComplex_iff'.2 ⟨hne.image _, ?_⟩
    simp only [Finset.forall_mem_image, OrderDual.toDual_le_toDual]
    exact fun x hx y hy => (hτ x hx y hy).symm
  · intro hσ
    obtain ⟨hne, hσ⟩ := mem_orderComplex_iff'.1 hσ
    refine ⟨σ.image OrderDual.ofDual, mem_orderComplex_iff'.2 ⟨hne.image _, ?_⟩, ?_⟩
    · simp only [Finset.forall_mem_image, OrderDual.ofDual_le_ofDual]
      exact fun x hx y hy => (hσ x hx y hy).symm
    · rw [Finset.image_image]
      exact Finset.image_id

/-- Isomorphic finite posets have order complexes of the same simple homotopy type. -/
theorem sameSimpleHomotopyType_orderComplex_of_orderIso {Q : Type*} [PartialOrder Q] [Finite P]
    (e : P ≃o Q) : SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  exact map_orderIso_orderComplex e ▸ SameSimpleHomotopyType.map finite_faces_orderComplex
    e.injective

/-- The order complexes of a finite poset and of its dual have the same simple homotopy type. -/
theorem sameSimpleHomotopyType_orderComplex_orderDual [Finite P] :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex := by
  classical
  exact map_toDual_orderComplex (P := P) ▸ SameSimpleHomotopyType.map finite_faces_orderComplex
    OrderDual.toDual.injective

/-- Collapsibility of the order complex is invariant under isomorphisms of posets. -/
theorem collapsible_orderComplex_congr {Q : Type*} [PartialOrder Q] (e : P ≃o Q) :
    Collapsible (orderComplex P).toPreAbstractSimplicialComplex ↔
      Collapsible (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderIso_orderComplex e, Collapsible.map_iff_of_injective _ e.injective]

/-- The order complex of a poset is collapsible if and only if that of its dual is. -/
theorem collapsible_orderComplex_orderDual_iff :
    Collapsible (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex ↔
      Collapsible (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_toDual_orderComplex, Collapsible.map_iff_of_injective _ OrderDual.toDual.injective]

/-- Collapsibility of the order complex of a subset does not depend on whether it is considered on
the subset or on the whole poset. -/
theorem collapsible_fullSub_range_iff {X : Type*} [PartialOrder X] (e : P ↪o X) :
    Collapsible (fullSub (orderComplex X).toPreAbstractSimplicialComplex (Set.range e)) ↔
      Collapsible (orderComplex P).toPreAbstractSimplicialComplex := by
  classical
  rw [← map_orderComplex_eq_fullSub, Collapsible.map_iff_of_injective _ e.injective]

variable [Finite P] (φ : P →o P)

/-- **Descending closure operators give collapses.** Let `φ` be an order-preserving map of a finite
poset `P` to itself with `φ² = φ` and `φ(x) ≤ x` for all `x`. Then `Δ(P)` collapses to `Δ(φ(P))`. -/
theorem collapsesTo_range_of_descending (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, φ x ≤ x) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) := by
  have h := collapsesTo_fullSub_of_descending (Set.finite_univ (α := P))
    (Set.subset_univ (Set.range φ)) φ (φ.monotone.monotoneOn _) (fun x _ => ⟨x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact hidem x) fun x _ => hle x
  rwa [fullSub_univ] at h

/-- **Ascending closure operators give collapses.** Let `φ` be an order-preserving map of a finite
poset `P` to itself with `φ² = φ` and `x ≤ φ(x)` for all `x`. Then `Δ(P)` collapses to `Δ(φ(P))`. -/
theorem collapsesTo_range_of_ascending (hidem : ∀ x, φ (φ x) = φ x) (hle : ∀ x, x ≤ φ x) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range φ)) := by
  have h := collapsesTo_fullSub_of_ascending (Set.finite_univ (α := P))
    (Set.subset_univ (Set.range φ)) φ (φ.monotone.monotoneOn _) (fun x _ => ⟨x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact hidem x) fun x _ => hle x
  rwa [fullSub_univ] at h

/-- For a closure operator `c` in the sense of Mathlib (which is ascending) on a finite poset, the
order complex collapses to that of the closed elements. -/
theorem collapsesTo_isClosed_of_closureOperator (c : ClosureOperator P) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex {x | c.IsClosed x}) := by
  have h := collapsesTo_range_of_ascending c.toOrderHom c.idempotent c.le_closure
  have hrange : Set.range c.toOrderHom = {x | c.IsClosed x} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ c.isClosed_closure y, fun hx => ⟨x, hx.closure_eq⟩⟩
  rwa [hrange] at h

end Closure

end TopComb.Nerve
