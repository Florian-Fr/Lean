module

public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Homotopy.MappingCylinder

@[expose] public section

/-!
# Cofibrations

A continuous map `i : A ⟶ X` is a cofibration if every homotopy of maps on `A` that starts at the
restriction `f ∘ i` of a map `f` on `X` extends to a homotopy on `X` that starts at `f`. The library
has this property for subsets (`TauCeti.HasHomotopyExtensionProperty`); this file relates the two.

* `TopComb.IsCofibration`: the homotopy extension property of a map.
* `TopComb.IsCofibration.isEmbedding`: a cofibration is a homeomorphism onto its image.
* `TopComb.isCofibration_iff`: `i` is a cofibration if and only if it is an embedding and its image
  has the homotopy extension property.
* `TopComb.isCofibration_subtypeVal_iff`: the case of the inclusion of a subset.
* `TopComb.IsCofibration.isClosedEmbedding`: the image is closed if `X` is a Hausdorff space.

The definition quantifies over test spaces in the universe of the mapping cylinder of `i`. See
A. Hatcher, *Algebraic Topology*, Proposition 4H.1.
-/

noncomputable section

open Set Topology TauCeti
open scoped unitInterval

universe u v

namespace TopComb

variable {A : Type u} {X : Type v} [TopologicalSpace A] [TopologicalSpace X]

/-- A continuous map `i : A ⟶ X` is a **cofibration** if it has the homotopy extension property: a
map `f : X ⟶ Y` and a homotopy `H : I × A ⟶ Y` with `H (0, a) = f (i a)` have a common extension
`G : I × X ⟶ Y`, that is `G (0, x) = f x` and `G (t, i a) = H (t, a)`. -/
def IsCofibration (i : C(A, X)) : Prop :=
  ∀ (Y : Type max u v) [TopologicalSpace Y] (f : C(X, Y)) (H : C(I × A, Y)),
    (∀ a, H (0, a) = f (i a)) →
      ∃ G : C(I × X, Y), (∀ x, G (0, x) = f x) ∧ ∀ t a, G (t, i a) = H (t, a)

/-- **Cofibrations are embeddings.** A cofibration is a homeomorphism onto its image. -/
theorem IsCofibration.isEmbedding {i : C(A, X)} (hi : IsCofibration i) : IsEmbedding i := by
  obtain ⟨G, -, hG⟩ := hi (MappingCylinder i) (MappingCylinder.mkBase i)
    ((MappingCylinder.mkCyl i).comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩)
    fun a => by
      change MappingCylinder.mkCyl i (unitInterval.symm 0, a) = _
      rw [unitInterval.symm_zero, MappingCylinder.mkCyl_one]
  have h : (fun x => G (1, x)) ∘ i = MappingCylinder.incl i := by
    ext a
    refine (hG 1 a).trans ?_
    change MappingCylinder.mkCyl i (unitInterval.symm 1, a) = _
    rw [unitInterval.symm_one, MappingCylinder.incl_apply]
  refine IsEmbedding.of_comp i.continuous (g := fun x => G (1, x)) (by fun_prop) ?_
  rw [h]
  exact MappingCylinder.isClosedEmbedding_incl.isEmbedding

/-- A continuous map `i : A ⟶ X` between spaces in the same universe is a cofibration if and only if
it is an embedding and its image has the homotopy extension property. -/
theorem isCofibration_iff {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)} :
    IsCofibration i ↔ IsEmbedding i ∧ HasHomotopyExtensionProperty (range i) := by
  constructor
  · refine fun hi => ⟨hi.isEmbedding, hasHomotopyExtensionProperty_iff.2 fun {Y} _ f H hH => ?_⟩
    obtain ⟨G, h₀, hG⟩ := hi Y f
      (H.comp ⟨fun p => (p.1, ⟨i p.2, mem_range_self p.2⟩), by fun_prop⟩) fun a => hH ⟨i a, _⟩
    refine ⟨G, h₀, fun t => ?_⟩
    rintro ⟨-, a, rfl⟩
    exact hG t a
  · rintro ⟨hi, h⟩ Y _ f H hH
    obtain ⟨G, h₀, hG⟩ := h.exists_extension f
      (H.comp ⟨fun p => (p.1, hi.toHomeomorph.symm p.2), by fun_prop⟩) (by
        rintro ⟨-, a, rfl⟩
        have := hi.toHomeomorph.symm_apply_apply a
        exact (congrArg (fun a => H (0, a)) this).trans (hH a))
    refine ⟨G, h₀, fun t a => (hG t ⟨i a, mem_range_self a⟩).trans ?_⟩
    exact congrArg (fun a => H (t, a)) (hi.toHomeomorph.symm_apply_apply a)

/-- The inclusion of a subset is a cofibration if and only if the subset has the homotopy extension
property. -/
theorem isCofibration_subtypeVal_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsCofibration (ContinuousMap.subtypeVal A) ↔ HasHomotopyExtensionProperty A := by
  rw [isCofibration_iff]
  have h : range (ContinuousMap.subtypeVal A) = A := Subtype.range_coe
  rw [h]
  exact and_iff_right IsEmbedding.subtypeVal

/-- A cofibration with values in a Hausdorff space is a closed embedding. -/
theorem IsCofibration.isClosedEmbedding {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [T2Space X] {i : C(A, X)} (hi : IsCofibration i) : IsClosedEmbedding i :=
  ⟨hi.isEmbedding, (isCofibration_iff.1 hi).2.isClosed⟩

end TopComb
