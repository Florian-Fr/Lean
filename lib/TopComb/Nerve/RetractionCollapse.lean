module

public import TopComb.Nerve.ClosureCollapse
public import TopComb.Nerve.OrderComplex
public import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Retractions of posets that are compositions of closure operators

Let `e : Q ↪o P` be an order embedding and `ρ : P →o Q` an order-preserving map with `ρ ∘ e = id`.
Often `e ∘ ρ` is the composition of an ascending and a descending closure operator. This is
expressed by the condition `ClosureRetraction e ρ`: there is an ascending closure operator `α` of
`P` with `e (ρ x) ≤ α x` for all `x` and `α = id` on `e(Q)`. For `α = e ∘ ρ` it says that `e ∘ ρ` is
itself an ascending closure operator.

* `ClosureRetraction.collapsesTo`: if `P` is finite, then `Δ(P)` collapses to `Δ(e(Q))`.
* `ClosureRetraction.homotopyRetraction`: for arbitrary posets the maps of realizations induced by
  `e` and `ρ` are inverse homotopy equivalences.
* `HomotopyRetraction e ρ`: the conditions `ρ ∘ e = id` and `|e| ∘ |ρ| ≃ id`, which are preserved by
  compositions (`HomotopyRetraction.trans`); `HomotopyRetraction.homotopyEquiv` is the homotopy
  equivalence.
* `CollapseRetraction e ρ`: the conditions `ρ ∘ e = id` and `Δ(P) ↘ Δ(e(Q))`. They are preserved by
  compositions (`CollapseRetraction.trans`). For finite `P`, the complexes `Δ(P)` and `Δ(Q)` have
  the same simple homotopy type (`CollapseRetraction.sameSimpleHomotopyType`), and `ρ` induces a
  strong deformation retraction: `|e| ∘ |ρ|` is homotopic to the identity relative to the image
  of `|e|` (`CollapseRetraction.homotopicRel`).

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 13.12, p. 232, and its
  applications in Sections 18.4 and 18.5, pp. 320–325.
-/

@[expose] public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Nerve

variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-! ### Homotopy equivalences -/

/-- The map of realizations induced by `ρ` is a left inverse of that induced by `e`. -/
theorem realizationMap_comp_of_leftInverse {e : Q ↪o P} {ρ : P →o Q} [DecidableEq P]
    [DecidableEq Q] (h : ∀ q, ρ (e q) = q) :
    (orderComplexMap ρ).realizationMap.comp (orderComplexMap (e : Q →o P)).realizationMap =
      ContinuousMap.id _ := by
  rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp,
    show ρ.comp (e : Q →o P) = OrderHom.id from OrderHom.ext _ _ (funext h), orderComplexMap_id,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]

/-- The order-preserving map `ρ` is a left inverse of the embedding `e`, and the induced maps of the
realizations of the order complexes are inverse to each other up to homotopy. -/
structure HomotopyRetraction (e : Q ↪o P) (ρ : P →o Q) : Prop where
  /-- The map `ρ` is a left inverse of `e`. -/
  left_inv : ∀ q, ρ (e q) = q
  /-- The composition `|e| ∘ |ρ|` is homotopic to the identity. -/
  homotopic : ∀ [DecidableEq P] [DecidableEq Q],
    ((orderComplexMap (e : Q →o P)).realizationMap.comp
      (orderComplexMap ρ).realizationMap).Homotopic
      (ContinuousMap.id (Realization (orderComplex P)))

namespace HomotopyRetraction

variable {e : Q ↪o P} {ρ : P →o Q}

/-- The homotopy equivalence of the realizations of the order complexes induced by `ρ`, with the
map induced by `e` as homotopy inverse. -/
noncomputable def homotopyEquiv [DecidableEq P] [DecidableEq Q] (h : HomotopyRetraction e ρ) :
    Realization (orderComplex P) ≃ₕ Realization (orderComplex Q) where
  toFun := (orderComplexMap ρ).realizationMap
  invFun := (orderComplexMap (e : Q →o P)).realizationMap
  left_inv := h.homotopic
  right_inv := by rw [realizationMap_comp_of_leftInverse h.left_inv]

/-- The identity, or more generally an isomorphism of posets with its inverse. -/
theorem of_orderIso (e : Q ≃o P) : HomotopyRetraction e.toOrderEmbedding (e.symm : P →o Q) where
  left_inv := e.symm_apply_apply
  homotopic := by
    intro _ _
    have h := realizationMap_comp_of_leftInverse (e := e.symm.toOrderEmbedding)
      (ρ := (e : Q →o P)) e.apply_symm_apply
    exact h ▸ .refl _

/-- Compositions of retractions that are homotopy equivalences. -/
theorem trans (h : HomotopyRetraction e ρ) {e' : R ↪o Q} {ρ' : Q →o R}
    (h' : HomotopyRetraction e' ρ') : HomotopyRetraction (e'.trans e) (ρ'.comp ρ) where
  left_inv q := (congrArg ρ' (h.left_inv (e' q))).trans (h'.left_inv q)
  homotopic := by
    classical
    intro _ _
    have h₁ : (orderComplexMap ((e'.trans e : R ↪o P) : R →o P)).realizationMap =
        (orderComplexMap (e : Q →o P)).realizationMap.comp
          (orderComplexMap (e' : R →o Q)).realizationMap := by
      rw [← PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp, ← orderComplexMap_comp]
      rfl
    rw [h₁, orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]
    have h₂ := ((ContinuousMap.Homotopic.refl
      (orderComplexMap (e : Q →o P)).realizationMap).comp h'.homotopic).comp
        (ContinuousMap.Homotopic.refl (orderComplexMap ρ).realizationMap)
    exact h₂.trans h.homotopic

end HomotopyRetraction

/-! ### Collapses to the image of an embedding -/

/-- The order-preserving map `ρ` is a left inverse of the embedding `e`, and the order complex of
`P` collapses to that of the image of `e`. -/
structure CollapseRetraction (e : Q ↪o P) (ρ : P →o Q) : Prop where
  /-- The map `ρ` is a left inverse of `e`. -/
  left_inv : ∀ q, ρ (e q) = q
  /-- The order complex collapses to the chains in the image of `e`. -/
  collapsesTo : CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
    (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range e))

/-- The image of a chain complex in the image of an embedding, under a further embedding. -/
theorem map_fullSub_orderComplex_range [DecidableEq P] (e : Q ↪o P) (e' : R ↪o Q) :
    (fullSub (orderComplex Q).toPreAbstractSimplicialComplex (Set.range e')).map e =
      fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range (e'.trans e)) := by
  classical
  rw [← map_orderComplex_eq_fullSub, ← map_orderComplex_eq_fullSub]
  refine SetLike.ext fun σ => ?_
  simp only [mem_map_iff]
  constructor
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨τ, hτ, by rw [Finset.image_image]; rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨_, ⟨τ, hτ, rfl⟩, by rw [Finset.image_image]; rfl⟩

namespace CollapseRetraction

variable {e : Q ↪o P} {ρ : P →o Q}

/-- An isomorphism of posets, with its inverse. -/
theorem of_orderIso (e : Q ≃o P) :
    CollapseRetraction e.toOrderEmbedding (e.symm : P →o Q) where
  left_inv := e.symm_apply_apply
  collapsesTo := by
    rw [show Set.range e.toOrderEmbedding = Set.univ from e.surjective.range_eq, fullSub_univ]

/-- Compositions of retractions that come from collapses. -/
theorem trans (h : CollapseRetraction e ρ) {e' : R ↪o Q} {ρ' : Q →o R}
    (h' : CollapseRetraction e' ρ') : CollapseRetraction (e'.trans e) (ρ'.comp ρ) where
  left_inv q := (congrArg ρ' (h.left_inv (e' q))).trans (h'.left_inv q)
  collapsesTo := by
    classical
    refine h.collapsesTo.trans ?_
    have := h'.collapsesTo.map e e.injective
    rwa [map_fullSub_orderComplex_range, map_orderComplex_eq_fullSub] at this

/-- The two order complexes have the same simple homotopy type. -/
theorem sameSimpleHomotopyType [Finite P] (h : CollapseRetraction e ρ) :
    SameSimpleHomotopyType (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Q).toPreAbstractSimplicialComplex := by
  classical
  have : Finite Q := .of_injective e e.injective
  refine (SameSimpleHomotopyType.of_collapsesTo finite_faces_orderComplex h.collapsesTo).trans ?_
  rw [← map_orderComplex_eq_fullSub]
  exact (SameSimpleHomotopyType.map finite_faces_orderComplex e.injective).symm

/-- **The strong deformation retraction.** If `Δ(P)` collapses to `Δ(e(Q))` and `ρ ∘ e = id`, then
`|e| ∘ |ρ|` is homotopic to the identity of `|Δ(P)|` relative to the image of `|e|`. So `|ρ|` itself
is a strong deformation retraction of `|Δ(P)|` onto the copy `|Δ(Q)|`. -/
theorem homotopicRel [DecidableEq P] [DecidableEq Q] (h : CollapseRetraction e ρ) :
    (ContinuousMap.id (Realization (orderComplex P))).HomotopicRel
      ((orderComplexMap (e : Q →o P)).realizationMap.comp (orderComplexMap ρ).realizationMap)
      (Set.range (orderComplexMap (e : Q →o P)).realizationMap) := by
  obtain ⟨r, hr, H⟩ := exists_retraction_realization_of_collapsesTo h.collapsesTo
  let E := (orderComplexMap (e : Q →o P)).realizationMap.comp (orderComplexMap ρ).realizationMap
  let Y : Set (Realization (orderComplex P)) :=
    {x | x.1.support ∈ fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range e)}
  -- the composition is the identity on the points supported on the image of `e`
  have hE (y : Realization (orderComplex P)) (hy : y ∈ Y) : E y = y := by
    refine Subtype.ext ?_
    change ((orderComplexMap (e : Q →o P)).realizationMap ((orderComplexMap ρ).realizationMap y)).1
      = y.1
    rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap,
      coe_orderComplexMap, ← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun p hp => ?_).trans Finsupp.mapDomain_id
    obtain ⟨q, rfl⟩ := hy.2 hp
    exact congrArg e (h.left_inv q)
  have hrE : E.comp ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp r) =
      (ContinuousMap.mk Subtype.val continuous_subtype_val).comp r :=
    ContinuousMap.ext fun x => hE _ (r x).2
  have h₁ : E.HomotopicRel ((ContinuousMap.mk Subtype.val continuous_subtype_val).comp r) Y := by
    have := H.comp_continuousMap E
    rwa [hrE, ContinuousMap.comp_id] at this
  refine (H.trans h₁.symm).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨AbstractSimplicialComplex.support_mem _ _, fun p hp => ?_⟩
  rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at hp
  rw [coe_orderComplexMap] at hp
  obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  exact ⟨q, hq⟩

end CollapseRetraction

/-! ### Closure operators -/

/-- The order-preserving map `ρ` is a left inverse of the embedding `e`, and there is an ascending
closure operator `α` above `e ∘ ρ` that is the identity on the image of `e`. Then `e ∘ ρ` is the
composition of `α` and of a descending closure operator on the image of `α`. -/
structure ClosureRetraction (e : Q ↪o P) (ρ : P →o Q) : Prop where
  /-- The map `ρ` is a left inverse of `e`. -/
  left_inv : ∀ q, ρ (e q) = q
  /-- There is an ascending closure operator above `e ∘ ρ`. -/
  exists_closure : ∃ α : P →o P, (∀ x, x ≤ α x) ∧ (∀ x, α (α x) = α x) ∧
    (∀ x, e (ρ x) ≤ α x) ∧ ∀ q, α (e q) = e q

namespace ClosureRetraction

variable {e : Q ↪o P} {ρ : P →o Q}

/-- The case in which `e ∘ ρ` is an ascending closure operator. -/
theorem of_le (h : ∀ q, ρ (e q) = q) (hle : ∀ x, x ≤ e (ρ x)) : ClosureRetraction e ρ :=
  ⟨h, (e : Q →o P).comp ρ, hle, fun _ => congrArg e (h _), fun _ => le_rfl,
    fun _ => congrArg e (h _)⟩

/-- For finite `P`, the order complex of `P` collapses to that of the image of `e`: first to that of
the image of the ascending closure operator, then by the descending one. -/
theorem collapseRetraction [Finite P] (h : ClosureRetraction e ρ) : CollapseRetraction e ρ := by
  obtain ⟨h₀, α, hle, hidem, hge, hfix⟩ := h
  refine ⟨h₀, (collapsesTo_range_of_ascending α hidem hle).trans ?_⟩
  refine collapsesTo_fullSub_of_descending (Set.toFinite _) ?_ (fun x => e (ρ x))
    (fun x _ y _ hxy => e.monotone (ρ.monotone hxy)) (fun x _ => ⟨ρ x, rfl⟩) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨e q, hfix q⟩
  · rintro _ ⟨q, rfl⟩
    exact congrArg e (h₀ q)
  · rintro _ ⟨x, rfl⟩
    exact (hge (α x)).trans (hidem x).le

/-- For finite `P`, the order complex of `P` collapses to that of the image of `e`. -/
theorem collapsesTo [Finite P] (h : ClosureRetraction e ρ) :
    CollapsesTo (orderComplex P).toPreAbstractSimplicialComplex
      (fullSub (orderComplex P).toPreAbstractSimplicialComplex (Set.range e)) :=
  h.collapseRetraction.collapsesTo

/-- For arbitrary posets, `ρ` and `e` induce homotopy equivalences of the realizations of the order
complexes, inverse to each other. -/
theorem homotopyRetraction (h : ClosureRetraction e ρ) : HomotopyRetraction e ρ := by
  obtain ⟨h₀, α, hle, -, hge, -⟩ := h
  refine ⟨h₀, ?_⟩
  intro _ _
  have h₁ := PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le
    (show (e : Q →o P).comp ρ ≤ α from hge)
  have h₂ := PaperLib.AbstractSimplicialComplex.orderComplexMap_homotopic_of_le
    (show OrderHom.id ≤ α from hle)
  have h₃ := h₁.trans h₂.symm
  rwa [orderComplexMap_comp, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp,
    orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id] at h₃

end ClosureRetraction

end TopComb.Nerve
