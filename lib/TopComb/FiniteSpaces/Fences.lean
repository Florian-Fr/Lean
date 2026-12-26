module

public import Mathlib.Topology.Order.UpperLowerSetTopology
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Continuous maps and homotopies between finite spaces

A preorder on a set `X` gives a topology on `X` whose open sets are the lower sets; the smallest
open set that contains `x` is `U_x = {y | y ≤ x}`. Every finite topological space arises in this way
from exactly one preorder, and it is a `T₀` space if and only if the preorder is a partial order
(P. Alexandroff, *Diskrete Räume*, 1937). Mathlib's class `Topology.IsLowerSet X` says that the
topology of `X` is the one given by the preorder; the type synonym `Topology.WithLowerSet X` carries
this topology for an arbitrary preorder `X`. Continuous maps between such spaces are the monotone
maps (`Topology.IsLowerSet.monotone_iff_continuous`).

* `TopComb.FiniteSpaces.instIsLowerSetSubtype`: a subspace has the topology of the induced order.
* `TopComb.FiniteSpaces.homotopyOfLe`, `homotopicRel_of_le`: if `f x ≤ g x` for all `x`, then `f`
  and `g` are homotopic, relative to the set on which they agree. The source is any space.
* `TopComb.FiniteSpaces.Fence f g`: there are continuous maps `f = f₀ ≤ f₁ ≥ f₂ ≤ ⋯ fₙ = g`.
* `TopComb.FiniteSpaces.homotopic_iff_fence`: **homotopies are fences.** Maps from a finite space
  to a space `Y` of this kind are homotopic if and only if there is a fence between them. The
  relative form is `homotopicRel_iff_fenceRel`.
* `TopComb.FiniteSpaces.orderIsoHomeomorph`, `nonempty_homeomorph_iff_orderIso`: homeomorphisms are
  the isomorphisms of the orders.
* `TopComb.FiniteSpaces.specializationOrder`: the partial order of a `T₀` space in which every
  intersection of open sets is open, for instance of a finite `T₀` space.

## References

* R. E. Stong, *Finite topological spaces*, Trans. Amer. Math. Soc. 123 (1966).
* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 4.
-/

@[expose] public section

open Set Topology unitInterval

namespace TopComb.FiniteSpaces

/-! ### Subspaces and homeomorphisms -/

section Basic

variable {X Y : Type*} [Preorder X] [TopologicalSpace X] [Topology.IsLowerSet X]
  [Preorder Y] [TopologicalSpace Y] [Topology.IsLowerSet Y]

/-- A subspace of a space whose open sets are the lower sets is a space of the same kind, for the
induced order. -/
instance instIsLowerSetSubtype (p : X → Prop) : Topology.IsLowerSet {x // p x} :=
  Topology.isLowerSet_iff_nhds.2 fun a => by
    rw [nhds_subtype, IsLowerSet.nhds_eq_principal_Iic, Filter.comap_principal]
    rfl

/-- The set `U_x` of the points `y ≤ x` is open. -/
theorem isOpen_lowerSet_Iic (x : X) : IsOpen (Iic x) :=
  IsLowerSet.isOpen_iff_isLowerSet.2 (IsLowerSet.Iic x)

/-- An isomorphism of preorders is a homeomorphism. -/
def orderIsoHomeomorph (e : X ≃o Y) : X ≃ₜ Y where
  toEquiv := e.toEquiv
  continuous_toFun := IsLowerSet.monotone_iff_continuous.1 e.monotone
  continuous_invFun := IsLowerSet.monotone_iff_continuous.1 e.symm.monotone

@[simp]
theorem orderIsoHomeomorph_apply (e : X ≃o Y) (x : X) : orderIsoHomeomorph e x = e x := rfl

/-- A homeomorphism is an isomorphism of the preorders. -/
def homeomorphOrderIso (e : X ≃ₜ Y) : X ≃o Y where
  toEquiv := e.toEquiv
  map_rel_iff' {a b} := by
    refine ⟨fun h => ?_, fun h => IsLowerSet.monotone_iff_continuous.2 e.continuous h⟩
    simpa using IsLowerSet.monotone_iff_continuous.2 e.symm.continuous h

@[simp]
theorem homeomorphOrderIso_apply (e : X ≃ₜ Y) (x : X) : homeomorphOrderIso e x = e x := rfl

/-- Two such spaces are homeomorphic if and only if their preorders are isomorphic. -/
theorem nonempty_homeomorph_iff_orderIso : Nonempty (X ≃ₜ Y) ↔ Nonempty (X ≃o Y) :=
  ⟨fun ⟨e⟩ => ⟨homeomorphOrderIso e⟩, fun ⟨e⟩ => ⟨orderIsoHomeomorph e⟩⟩

/-- The space of a preorder is a `T₀` space if and only if the preorder is a partial order. -/
theorem t0Space_iff_antisymm : T0Space X ↔ ∀ x y : X, x ≤ y → y ≤ x → x = y := by
  refine ⟨fun h x y hxy hyx => ?_, fun h => ⟨fun x y hxy => ?_⟩⟩
  · exact ((IsLowerSet.specializes_iff_le.2 hxy).antisymm
      (IsLowerSet.specializes_iff_le.2 hyx)).eq
  · exact h x y (IsLowerSet.specializes_iff_le.1 hxy.specializes)
      (IsLowerSet.specializes_iff_le.1 hxy.specializes')

/-- The space of a partial order is a `T₀` space. -/
theorem t0Space_of_partialOrder {P : Type*} [PartialOrder P] [TopologicalSpace P]
    [Topology.IsLowerSet P] : T0Space P :=
  t0Space_iff_antisymm.2 fun _ _ => le_antisymm

end Basic

section Specialization

/-- The partial order of a `T₀` space in which `x ≤ y` means that every open set that contains `y`
contains `x`. For a finite space the open sets are the lower sets of this order
(`isLowerSet_specializationOrder`). -/
@[instance_reducible]
def specializationOrder (X : Type*) [TopologicalSpace X] [T0Space X] : PartialOrder X where
  le x y := x ⤳ y
  le_refl x := specializes_refl x
  le_trans _ _ _ := Specializes.trans
  le_antisymm _ _ h h' := (h.antisymm h').eq

/-- The topology of a finite `T₀` space is the topology of its order. This holds for all `T₀` spaces
in which intersections of open sets are open. -/
theorem isLowerSet_specializationOrder (X : Type*) [TopologicalSpace X] [T0Space X]
    [AlexandrovDiscrete X] : @Topology.IsLowerSet X _ (specializationOrder X).toPreorder := by
  let _ := specializationOrder X
  refine ⟨TopologicalSpace.ext_iff.2 fun s => ?_⟩
  rw [isOpen_iff_forall_specializes]
  exact ⟨fun h x y hxy hx => h y x hxy hx, fun h x y hxy hy => h hxy hy⟩

end Specialization

/-! ### Comparable maps are homotopic -/

section Homotopy

variable {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
  [Preorder Y] [TopologicalSpace Y] [Topology.IsLowerSet Y]

/-- If `f ≤ g` pointwise, then `H(t, w) = f w` for `t < 1` and `H(1, w) = g w` is a homotopy from
`f` to `g`. It is constant at the points where `f` and `g` agree. -/
noncomputable def homotopyOfLe (f g : C(W, Y)) (h : ∀ w, f w ≤ g w) :
    f.HomotopyRel g {w | f w = g w} := by
  classical
  exact {
    toFun := fun p => if p.1 = 1 then g p.2 else f p.2
    continuous_toFun := ⟨fun O hO => by
      have hO' : IsOpen (({(1 : I)}ᶜ ×ˢ (f ⁻¹' O)) ∪ (univ ×ˢ (g ⁻¹' O))) :=
        (isOpen_compl_singleton.prod (hO.preimage f.continuous)).union
          (isOpen_univ.prod (hO.preimage g.continuous))
      convert hO' using 1
      ext ⟨t, w⟩
      have hl := IsLowerSet.isOpen_iff_isLowerSet.1 hO (h w)
      by_cases ht : t = 1
      · simp [ht]
      · simpa [ht] using hl⟩
    map_zero_left := fun w => by simp
    map_one_left := fun w => by simp
    prop' := fun t w hw => by
      have hw' : f w = g w := hw
      by_cases ht : t = 1 <;> simp [ht, hw'] }

/-- **Comparable maps are homotopic**, relative to the set on which they agree. -/
theorem homotopicRel_of_le {f g : C(W, Y)} (h : ∀ w, f w ≤ g w) {S : Set W}
    (hS : ∀ w ∈ S, f w = g w) : f.HomotopicRel g S :=
  ⟨{ homotopyOfLe f g h with prop' := fun t w hw => (homotopyOfLe f g h).prop' t w (hS w hw) }⟩

theorem homotopic_of_le {f g : C(W, Y)} (h : ∀ w, f w ≤ g w) : f.Homotopic g :=
  ⟨(homotopyOfLe f g h).toHomotopy⟩

/-- `Fence f g`: there are continuous maps `f = f₀, f₁, …, fₙ = g` such that any two consecutive
ones are comparable, `fᵢ ≤ fᵢ₊₁` or `fᵢ ≥ fᵢ₊₁`. -/
def Fence (f g : C(W, Y)) : Prop :=
  Relation.ReflTransGen (fun a b : C(W, Y) => (∀ w, a w ≤ b w) ∨ ∀ w, b w ≤ a w) f g

/-- A fence of maps that agree with `f` on `S`. -/
def FenceRel (f g : C(W, Y)) (S : Set W) : Prop :=
  Relation.ReflTransGen (fun a b : C(W, Y) =>
    ((∀ w, a w ≤ b w) ∨ ∀ w, b w ≤ a w) ∧ ∀ w ∈ S, a w = b w) f g

omit [Topology.IsLowerSet Y] in
theorem fenceRel_empty_iff {f g : C(W, Y)} : FenceRel f g ∅ ↔ Fence f g := by
  simp [FenceRel, Fence]

/-- The maps in a fence are homotopic; the source may be any space. -/
theorem FenceRel.homotopicRel {f g : C(W, Y)} {S : Set W} (h : FenceRel f g S) :
    f.HomotopicRel g S := by
  induction h with
  | refl => exact ContinuousMap.HomotopicRel.refl f
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with ⟨h | h, hS⟩
    · exact homotopicRel_of_le h hS
    · exact (homotopicRel_of_le h fun w hw => (hS w hw).symm).symm

theorem Fence.homotopic {f g : C(W, Y)} (h : Fence f g) : f.Homotopic g := by
  obtain ⟨H⟩ := (fenceRel_empty_iff.2 h).homotopicRel
  exact ⟨H.toHomotopy⟩

omit [Topology.IsLowerSet Y] in
theorem FenceRel.symm {f g : C(W, Y)} {S : Set W} (h : FenceRel f g S) : FenceRel g f S := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .head ⟨hstep.1.symm, fun w hw => (hstep.2 w hw).symm⟩ ih

omit [Topology.IsLowerSet Y] in
theorem Fence.symm {f g : C(W, Y)} (h : Fence f g) : Fence g f :=
  fenceRel_empty_iff.1 (fenceRel_empty_iff.2 h).symm

/-- A homotopy between maps defined on a finite space gives a fence. -/
theorem fenceRel_of_homotopicRel [Finite W] {f g : C(W, Y)} {S : Set W}
    (h : f.HomotopicRel g S) : FenceRel f g S := by
  obtain ⟨H⟩ := h
  let F : I → C(W, Y) := fun t => H.toHomotopy.curry t
  have hF : ∀ t w, F t w = H (t, w) := fun _ _ => rfl
  have hloc : ∀ t₀ : I, ∀ᶠ t in 𝓝 t₀, ∀ w, F t w ≤ F t₀ w := fun t₀ => by
    refine Filter.eventually_all.2 fun w => ?_
    have hc : Continuous fun t => F t w := by
      simp only [hF]
      fun_prop
    exact hc.continuousAt.eventually_mem
      ((isOpen_lowerSet_Iic (F t₀ w)).mem_nhds (mem_Iic.2 le_rfl))
  have hstep : ∀ t₀ t : I, (∀ w, F t w ≤ F t₀ w) → FenceRel (F t₀) (F t) S := fun t₀ t ht =>
    .single ⟨Or.inr ht, fun w hw => by rw [hF, hF, H.eq_fst t₀ hw, H.eq_fst t hw]⟩
  have hclopen : IsClopen {t : I | FenceRel (F 0) (F t) S} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t₀ ht₀
      filter_upwards [hloc t₀] with t ht hmem
      exact ht₀ (Relation.ReflTransGen.trans hmem (hstep t₀ t ht).symm)
    · rw [isOpen_iff_mem_nhds]
      intro t₀ ht₀
      filter_upwards [hloc t₀] with t ht
      exact Relation.ReflTransGen.trans ht₀ (hstep t₀ t ht)
  have huniv := hclopen.eq_univ ⟨0, Relation.ReflTransGen.refl⟩
  have h1 : FenceRel (F 0) (F 1) S := by
    have h : (1 : I) ∈ {t : I | FenceRel (F 0) (F t) S} := huniv ▸ mem_univ _
    exact h
  have e0 : F 0 = f := ContinuousMap.ext fun w => (hF 0 w).trans (H.apply_zero w)
  have e1 : F 1 = g := ContinuousMap.ext fun w => (hF 1 w).trans (H.apply_one w)
  rwa [e0, e1] at h1

/-- **Homotopies relative to a subset are fences relative to it** (Barmak and Minian,
arXiv:0907.2954, Proposition 4.1; the absolute case is due to Stong). -/
theorem homotopicRel_iff_fenceRel [Finite W] {f g : C(W, Y)} {S : Set W} :
    f.HomotopicRel g S ↔ FenceRel f g S :=
  ⟨fenceRel_of_homotopicRel, FenceRel.homotopicRel⟩

/-- **Homotopies are fences.** Two continuous maps from a finite space `W` to a space whose open
sets are the lower sets of a preorder are homotopic if and only if there is a fence
`f = f₀ ≤ f₁ ≥ f₂ ≤ ⋯ fₙ = g` of continuous maps. -/
theorem homotopic_iff_fence [Finite W] {f g : C(W, Y)} : f.Homotopic g ↔ Fence f g := by
  refine ⟨fun ⟨H⟩ => fenceRel_empty_iff.1 (fenceRel_of_homotopicRel ⟨{ H with
    prop' := fun _ _ h => h.elim }⟩), Fence.homotopic⟩

/-- A nonempty finite space is contractible if and only if there is a fence from the identity to a
constant map. -/
theorem contractibleSpace_iff_fence [Finite Y] :
    ContractibleSpace Y ↔ ∃ y : Y, Fence (ContinuousMap.id Y) (ContinuousMap.const Y y) := by
  rw [contractible_iff_id_nullhomotopic]
  exact exists_congr fun y => homotopic_iff_fence

/-- A space with a point that is comparable with all others is contractible. -/
theorem contractibleSpace_of_comparable (y₀ : Y) (h : ∀ y, y ≤ y₀ ∨ y₀ ≤ y) :
    ContractibleSpace Y := by
  classical
  rw [contractible_iff_id_nullhomotopic]
  let f : C(Y, Y) := ⟨fun y => if y ≤ y₀ then y₀ else y, by
    refine IsLowerSet.monotone_iff_continuous.1 fun a b hab => ?_
    by_cases ha : a ≤ y₀ <;> by_cases hb : b ≤ y₀ <;> simp only [ha, hb, ite_true, ite_false]
    · exact le_rfl
    · exact (h b).resolve_left hb
    · exact (ha (hab.trans hb)).elim
    · exact hab⟩
  have h1 : ∀ y, ContinuousMap.id Y y ≤ f y := fun y => by
    by_cases hy : y ≤ y₀ <;> simp [f, hy]
  have h2 : ∀ y, ContinuousMap.const Y y₀ y ≤ f y := fun y => by
    by_cases hy : y ≤ y₀
    · simp [f, hy]
    · simpa [f, hy] using (h y).resolve_left hy
  exact ⟨y₀, (homotopic_of_le h1).trans (homotopic_of_le h2).symm⟩

end Homotopy

end TopComb.FiniteSpaces
