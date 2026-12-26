module

public import TopComb.FiniteSpaces.BeatPoints
public import Mathlib.Topology.Inseparable

/-!
# Homotopy types of finite topological spaces

The classification of the homotopy types of finite spaces, stated for topological spaces without
mentioning an order.

* `TopComb.FiniteSpaces.separationQuotientHomotopyEquiv`: every topological space `X` is homotopy
  equivalent to its `T₀` quotient `SeparationQuotient X`.
* `TopComb.FiniteSpaces.IsMinimalFinite X`: `X` is a finite `T₀` space, and only the identity of `X`
  is homotopic to the identity.
* `TopComb.FiniteSpaces.exists_isMinimalFinite`: every finite space is homotopy equivalent to a
  minimal finite space.
* `TopComb.FiniteSpaces.IsMinimalFinite.exists_homeomorph`: homotopy equivalences between minimal
  finite spaces are homeomorphisms; so the minimal finite space of a homotopy type is unique.
* `TopComb.FiniteSpaces.isMinimalFinite_iff_forall_natCard_le`: the minimal finite spaces are the
  finite spaces with the smallest number of points in their homotopy type.

## References

* R. E. Stong, *Finite topological spaces*, Trans. Amer. Math. Soc. 123 (1966).
* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 4.
-/

@[expose] public section

open Set Topology unitInterval
open scoped ContinuousMap

namespace TopComb.FiniteSpaces

universe u

section Quotient

variable (X : Type*) [TopologicalSpace X]

/-- A map `X → X` that sends every point to a point with the same open neighbourhoods is homotopic
to the identity. -/
theorem homotopic_id_of_inseparable {f : C(X, X)} (h : ∀ x, Inseparable (f x) x) :
    f.Homotopic (ContinuousMap.id X) := by
  classical
  refine ⟨{
    toFun := fun p => if p.1 = 1 then p.2 else f p.2
    continuous_toFun := ⟨fun O hO => ?_⟩
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩
  convert hO.preimage (continuous_snd (X := I) (Y := X)) using 1
  ext ⟨t, x⟩
  by_cases ht : t = 1
  · simp [ht]
  · simpa [ht] using (h x).mem_open_iff hO

/-- **Every space is homotopy equivalent to its `T₀` quotient.** -/
noncomputable def separationQuotientHomotopyEquiv : X ≃ₕ SeparationQuotient X where
  toFun := ⟨SeparationQuotient.mk, SeparationQuotient.continuous_mk⟩
  invFun := ⟨Function.surjInv SeparationQuotient.surjective_mk,
    SeparationQuotient.isInducing_mk.continuous_iff.2 <| by
      rw [Function.comp_surjInv]
      exact continuous_id⟩
  left_inv := homotopic_id_of_inseparable X fun x => SeparationQuotient.mk_eq_mk.1
    (Function.surjInv_eq SeparationQuotient.surjective_mk _)
  right_inv := by
    rw [show ContinuousMap.comp _ _ = ContinuousMap.id (SeparationQuotient X) from
      ContinuousMap.ext (Function.surjInv_eq SeparationQuotient.surjective_mk)]

end Quotient

/-- A *minimal finite space*: a finite `T₀` space `X` such that only the identity of `X` is
homotopic to the identity. For the space of a finite poset this means that there are no beat points
(`isMinimalFinite_iff_forall_not_isBeatPoint`). -/
structure IsMinimalFinite (X : Type*) [TopologicalSpace X] : Prop where
  finite : Finite X
  t0Space : T0Space X
  eq_id : ∀ f : C(X, X), f.Homotopic (ContinuousMap.id X) → f = ContinuousMap.id X

variable {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- The space of a finite poset is minimal if and only if it has no beat points. -/
theorem isMinimalFinite_iff_forall_not_isBeatPoint {P : Type*} [PartialOrder P] [TopologicalSpace P]
    [Topology.IsLowerSet P] [Finite P] : IsMinimalFinite P ↔ ∀ x : P, ¬ IsBeatPoint univ x := by
  rw [forall_not_isBeatPoint_iff]
  exact ⟨fun h => h.eq_id, fun h => ⟨inferInstance, t0Space_of_partialOrder, h⟩⟩

/-- **Homotopy equivalences between minimal finite spaces are homeomorphisms** (Stong). -/
theorem IsMinimalFinite.exists_homeomorph (hX : IsMinimalFinite X) (hY : IsMinimalFinite Y)
    (e : X ≃ₕ Y) : ∃ h : X ≃ₜ Y, ⇑h = e.toFun :=
  ⟨⟨⟨e.toFun, e.invFun, DFunLike.congr_fun (hX.eq_id _ e.left_inv),
    DFunLike.congr_fun (hY.eq_id _ e.right_inv)⟩, e.toFun.continuous, e.invFun.continuous⟩, rfl⟩

/-- **Every finite space is homotopy equivalent to a minimal finite space**, its core (Stong). The
core is a subspace of the `T₀` quotient of `X`. -/
theorem exists_isMinimalFinite (X : Type u) [TopologicalSpace X] [Finite X] :
    ∃ T : Set (SeparationQuotient X), IsMinimalFinite T ∧ Nonempty (X ≃ₕ T) := by
  have : Finite (SeparationQuotient X) := Finite.of_surjective _ SeparationQuotient.surjective_mk
  let _ := specializationOrder (SeparationQuotient X)
  have := isLowerSet_specializationOrder (SeparationQuotient X)
  obtain ⟨T, hT⟩ := exists_isCore (toFinite (univ : Set (SeparationQuotient X)))
  obtain ⟨e⟩ := hT.strongCollapsesTo.nonempty_homotopyEquiv
  exact ⟨T, isMinimalFinite_iff_forall_not_isBeatPoint.2 fun x hx =>
    hT.not_isBeatPoint x (isBeatPoint_subtype.1 hx),
    ⟨((separationQuotientHomotopyEquiv X).trans
      (Homeomorph.Set.univ _).symm.toHomotopyEquiv).trans e⟩⟩

/-- **The minimal finite spaces are the smallest finite spaces of their homotopy type.** -/
theorem isMinimalFinite_iff_forall_natCard_le [Finite X] : IsMinimalFinite X ↔
    ∀ (Y : Type u) [TopologicalSpace Y] [Finite Y], Nonempty (X ≃ₕ Y) →
      Nat.card X ≤ Nat.card Y := by
  constructor
  · intro h Y _ _ ⟨e⟩
    obtain ⟨T, hT, ⟨e'⟩⟩ := exists_isMinimalFinite Y
    obtain ⟨g, -⟩ := h.exists_homeomorph hT (e.trans e')
    rw [Nat.card_congr g.toEquiv]
    have : Finite (SeparationQuotient Y) :=
      Finite.of_surjective _ SeparationQuotient.surjective_mk
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
      (Nat.card_le_card_of_surjective _ SeparationQuotient.surjective_mk)
  · intro h
    obtain ⟨T, hT, he⟩ := exists_isMinimalFinite X
    have : Finite (SeparationQuotient X) :=
      Finite.of_surjective _ SeparationQuotient.surjective_mk
    have h1 := h T he
    have h2 : Nat.card T ≤ Nat.card (SeparationQuotient X) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h3 := Nat.card_le_card_of_surjective _ (SeparationQuotient.surjective_mk (X := X))
    -- the quotient map `X → X₀` and the inclusion `T → X₀` are bijective
    have hinj : Function.Injective (SeparationQuotient.mk : X → SeparationQuotient X) :=
      ((Nat.bijective_iff_surjective_and_card _).2
        ⟨SeparationQuotient.surjective_mk, le_antisymm (h1.trans h2) h3⟩).1
    have hsurj : Function.Surjective (Subtype.val : T → SeparationQuotient X) :=
      ((Nat.bijective_iff_injective_and_card _).2
        ⟨Subtype.val_injective, le_antisymm h2 (h3.trans h1)⟩).2
    have hTu : T = univ := eq_univ_of_forall fun x => by
      obtain ⟨t, rfl⟩ := hsurj x
      exact t.2
    subst hTu
    let g : X ≃ₜ (univ : Set (SeparationQuotient X)) :=
      (Equiv.ofBijective _ ⟨hinj, SeparationQuotient.surjective_mk⟩).toHomeomorphOfIsInducing
        SeparationQuotient.isInducing_mk |>.trans (Homeomorph.Set.univ _).symm
    refine ⟨inferInstance, ⟨fun x y hxy => hinj (SeparationQuotient.mk_eq_mk.2 hxy)⟩,
      fun f hf => ?_⟩
    let a : C(X, (univ : Set (SeparationQuotient X))) := ⟨g, g.continuous⟩
    let b : C((univ : Set (SeparationQuotient X)), X) := ⟨g.symm, g.symm.continuous⟩
    have := hT.eq_id (a.comp (f.comp b)) (by
      have h' := (ContinuousMap.Homotopic.refl a).comp (hf.comp (ContinuousMap.Homotopic.refl b))
      convert h' using 1
      exact ContinuousMap.ext fun x => (g.apply_symm_apply x).symm)
    refine ContinuousMap.ext fun x => g.injective ?_
    simpa [a, b] using DFunLike.congr_fun this (g x)

end TopComb.FiniteSpaces
